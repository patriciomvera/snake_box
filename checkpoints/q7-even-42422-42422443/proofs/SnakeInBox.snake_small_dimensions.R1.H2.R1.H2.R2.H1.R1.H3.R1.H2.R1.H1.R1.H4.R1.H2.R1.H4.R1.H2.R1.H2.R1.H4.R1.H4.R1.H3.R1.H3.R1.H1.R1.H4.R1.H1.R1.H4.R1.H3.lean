import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30583 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227973) (lf 84672327663636) (lf 155653)) (node (lf 15503515811) (lf 1035951068523839584) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323533) (lf 131949851967534) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 9150666044325327929434) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3219847) (lf 107762474844186) (lf 9597722763)) (node (lf 1450033) (lf 112155286781982) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 1080976068271767610) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980484325) (lf 1022413882368851988) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403111059) (lf 94566926499884) (lf 122058407919676) (lf 10403111059)) (node (lf 12416622761) (lf 126452293746718) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043081) (lf 8412679180088710447180) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389599349) (lf 1022418282294476848) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093861901) (lf 112155823800325) (lf 4093861901) (lf 4093861901)) (node (lf 1630279) (lf 1008900882987483180) (lf 1630279) (lf 1630279)) (node (lf 123710025195727) (lf 1080981565829988436) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162371) (lf 8191093036038052151308) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3375445) (lf 96766955749396) (lf 1335435)) (node (lf 11879653541) (lf 125353386295396) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929432590) (lf 8265060178308352278580) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835899561) (lf 1135030259856408672) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552868493) (lf 138547391594503) (lf 7674674284960909033504) (lf 112711552868493)) (node (lf 1466419) (lf 1026932871938015262) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 138546787287098) (lf 5973385237) (lf 5973385237)) (node (lf 7449731119) (lf 1022431474689376278) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836387863) (lf 125353251864622) (lf 127558247841886) (lf 47830836387863)) (node (lf 1548349) (lf 8412526040109193527340) (lf 1548349) (lf 1548349)) (node (lf 1126021967331868874) (lf 9298167931624653324364) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1135043461982748852) (lf 1044959920737026108) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 52229017165851) (lf 113258758045774) (lf 52229017165851) (lf 52229017165851)) (node (lf 1646665) (lf 1008905279020367918) (lf 1646665) (lf 1646665)) (node (lf 123710025179345) (lf 1035953265466703956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260687) (lf 5682263785514463297550) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3514795) (lf 8191048005539336503318) (lf 188423)) (node (lf 33538393350181) (lf 1135043454465704056) (lf 33538393350181) (lf 33538393350181)) (node (lf 8191291231262545068174) (lf 8265105214304626065460) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 811051) (lf 1135039055949430896) (lf 811051) (lf 811051))) (node (node (lf 113259295359110) (lf 136348502523934) (lf 96768029491236) (lf 113259295359110)) (node (lf 93091568025198314593337364) (lf 123151745450014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 1117015860944044090) (lf 135804653084887) (lf 135804653084887)) (node (lf 132506789224625) (lf 1022439171539320858) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972959257) (lf 981883683739484212) (lf 5972959257) (lf 5972959257)) (node (lf 1548473) (lf 8486421102795223040044) (lf 1548473) (lf 1548473)) (node (lf 8389402709) (lf 1008919572671791182) (lf 8389402709) (lf 8389402709)) (node (lf 13872496543863466164312) (lf 15235416144) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813465) (lf 126452897726548) (lf 15100813465) (lf 15100813465)) (node (lf 14564270277) (lf 112155823800366) (lf 14564270277) (lf 14564270277)) (node (lf 1876069) (lf 8412697199984778100822) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 6493974567954688507918) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1253511) (lf 3408241) (lf 118757322850326) (lf 1253511)) (node (lf 103915460010125) (lf 112155286683678) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595533) (lf 8855473082258443518004) (lf 132505178595533) (lf 132505178595533)) (node (lf 1663147) (lf 16845471756) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 927836090298646572) (lf 103365904662576) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 1035947767908483102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 927853679062138956) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056437) (lf 1130525562998865952) (lf 2056437) (lf 2056437))) (node (node (lf 6107389979) (lf 117656804573242) (lf 6107389979) (lf 6107389979)) (node (lf 14161584323) (lf 8043744281021662281772) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001951) (lf 8855446074954330406990) (lf 53332690001951) (lf 53332690001951)) (node (lf 1007707) (lf 7969660049559096819724) (lf 1007707) (lf 1007707))) (node (node (lf 99517413531813) (lf 1080981567373705302) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893198019) (lf 1008923970718318638) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798918) (lf 9298239994716249522262) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260721) (lf 108861181181966) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 6936696429023057936404) (lf 286739)) (node (lf 3288670247) (lf 1135030260460388448) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 927840484519788596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751488355205353373736) (lf 1135026961321525338) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403045515) (lf 3441021) (lf 118757591285786) (lf 10403045515)) (node (lf 62125695672361) (lf 119852807700510) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 113255335444538) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 1022431474555158548) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 8925954094) (lf 118760409858116) (lf 14161240211)) (node (lf 12416622761) (lf 1135043453861691422) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454570696) (lf 9298122895628379537484) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389566565) (lf 1022435874480783408) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911061) (lf 963882479503720524) (lf 4093911061) (lf 4093911061)) (node (lf 56630687948871) (lf 9298185928430976794668) (lf 56630687948871) (lf 56630687948871)) (node (lf 123160269373654) (lf 1026940568519524436) (lf 123160269373654) (lf 123160269373654)) (node (lf 3514795) (lf 96766418878476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3178841) (lf 8191237155624174780436) (lf 1597603)) (node (lf 15637815465) (lf 1135033558861054054) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300559) (lf 918833288486420532) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052579048063144) (lf 9298240002412830916708) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918828891648401540) (lf 98965106622494) (lf 103364830920736) (lf 918828891648401540)) (node (lf 1482931) (lf 1135019264605519902) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1035945568885194810) (lf 1761367) (lf 1761367)) (node (lf 131957436235982) (lf 1044959918186889238) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14429659287) (lf 138547391594542) (lf 14429659287) (lf 14429659287)) (node (lf 4094124077) (lf 94563637608492) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 9150611993433217990732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8121147479) (lf 15235317828) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044242358287) (lf 1035941172919189582) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047028807) (lf 112155286781998) (lf 7047028807) (lf 7047028807)) (node (lf 123709958062288) (lf 125352782102612) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227925) (lf 5682272792713718054926) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3457381) (lf 7969714098252183502870) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 136348502573176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092016033906830) (lf 9150566944242804670516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941731) (lf 1022399588180606988) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 138547525812254) (lf 103365099356196) (lf 3288473615)) (node (lf 103915996995733) (lf 136347495596062) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631495) (lf 1135032458745249850) (lf 122609976631495) (lf 122609976631495)) (node (lf 1085498367919390896) (lf 16845586458) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393367) (lf 1026919680013271092) (lf 12416393367) (lf 12416393367)) (node (lf 1515681) (lf 918828890439909420) (lf 1515681) (lf 1515681)) (node (lf 1024097) (lf 8043744299713359953998) (lf 1024097) (lf 1024097)) (node (lf 136905775456473) (lf 15235481688) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2617548835) (lf 136348502523988) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 113255335444526) (lf 15638143177) (lf 15638143177)) (node (lf 107598678058756990325784612) (lf 981902374967394390) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195173) (lf 87970459942926) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3359091) (lf 6789122479731647971354) (lf 1253509)) (node (lf 8707709976289488486564) (lf 125351036829726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573265) (lf 9298239976024551850036) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389533805) (lf 1022413881966198798) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 981879285827190828) (lf 118759067680816) (lf 14027071633)) (node (lf 16577405079) (lf 119855223881758) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769431) (lf 9298086866831360507980) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 1022408385884373028) (lf 2056439) (lf 2056439))) (node (node (lf 119857170497674) (lf 125353251864634) (lf 119857170497674) (lf 119857170497674)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 9298185947122674466894) (lf 52232909938767) (lf 52232909938767)) (node (lf 2072701) (lf 5903633720499123699724) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 1135024762902249558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 1135026961187029038) (lf 14698504331) (lf 14698504331)) (node (lf 135805324288199) (lf 8412724223781565628506) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473717) (lf 118756785979406) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 87970862596116) (lf 1204357)) (node (lf 3825541157) (lf 1035953267681312868) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 1035926877187293236) (lf 1695823) (lf 1695823)) (node (lf 132506789404873) (lf 1026943868799320160) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624369291) (lf 3383707) (lf 6789140497428692369440) (lf 13624369291)) (node (lf 11879686313) (lf 136347495383070) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 1135020364117164090) (lf 14698602707) (lf 14698602707)) (node (lf 8523751535) (lf 1130525562193559572) (lf 8523751535) (lf 8523751535))) (node (node (lf 83418980840614172431630340) (lf 113258757996590) (lf 122059079008326) (lf 83418980840614172431630340)) (node (lf 16711622809) (lf 94563637510188) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 8486484170782192386124) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564533) (lf 16845766704) (lf 7852564533) (lf 7852564533))) (node (node (lf 499745) (lf 1026932874287022156) (lf 499745) (lf 499745)) (node (lf 127008023060679) (lf 9150666019036560490540) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 1135026961187029076) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 8560172032700990390284) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3293529) (lf 108861583835156) (lf 172037)) (node (lf 3959791659) (lf 1117024658043895920) (lf 3959791659) (lf 3959791659)) (node (lf 131406606508239) (lf 981883680853753908) (lf 131406606508239) (lf 131406606508239)) (node (lf 9150666052578913616040) (lf 1135032458879664228) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43433863667727) (lf 9060384798) (lf 8560262115688654241824) (lf 43433863667727)) (node (lf 1466515) (lf 981897974504865822) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 1035947767908483130) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510992432) (lf 1130491477735243802) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 98964972453940) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1135001672419328044) (lf 68723570810925) (lf 68723570810925)) (node (lf 794715) (lf 9150621000632472748108) (lf 794715) (lf 794715)) (node (lf 16712130791) (lf 1022439174492110918) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960966121102983190) (lf 113258758389838) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 5973352521) (lf 119852807700526) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976446263456) (lf 126452293746772) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162391) (lf 8191029986742780477454) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204817) (lf 3457383) (lf 91269531746326) (lf 204817)) (node (lf 97318390292621) (lf 94563637493790) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 9150593965840568942644) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958115) (lf 1022408384273760268) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 94567060062252) (lf 127554355527716) (lf 5435957261)) (node (lf 134702591025301) (lf 1008923970718318622) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 1135033558256894010) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958515) (lf 1022418281220735008) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 1135006071070359604) (lf 14563877013) (lf 14563877013)) (node (lf 12685025441) (lf 963864884029325356) (lf 12685025441) (lf 12685025441)) (node (lf 1024077) (lf 9298122896727891165262) (lf 1024077) (lf 1024077)) (node (lf 1121531563521933496) (lf 15571116136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476983971) (lf 138547525812308) (lf 11476983971) (lf 11476983971)) (node (lf 5167996939) (lf 119852807913518) (lf 5167996939) (lf 5167996939)) (node (lf 128108474179749) (lf 9298167937122211463254) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 91268994875406) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3539315) (lf 87971265249306) (lf 1384593)) (node (lf 8707709976289488437388) (lf 918833285130780702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353741) (lf 1135006070600597556) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315693645) (lf 1130525561790906382) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 107764488110136) (lf 1543675923)) (node (lf 1107986675349635222) (lf 1135030259721961502) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769417) (lf 1008918473160163404) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056419) (lf 1044959919126413348) (lf 2056419) (lf 2056419))) (node (node (lf 119857170497674) (lf 131950455947322) (lf 119857170497674) (lf 119857170497674)) (node (lf 97926681079912863791333380) (lf 8855419034664868462636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 52232909873183) (lf 9298239990318203011150) (lf 52232909873183) (lf 52232909873183)) (node (lf 139105000128700) (lf 6936669403027247153164) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 8412526040113757855876) (lf 1026940570868416602) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436448837) (lf 1080987063388209198) (lf 5436448837) (lf 5436448837)) (node (lf 9076870068535266394278) (lf 9298167939321234718810) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 6789077440436839301140) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 8191093040436098662420) (lf 1204359)) (node (lf 7046897705) (lf 1117018060974129252) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784527) (lf 7600977391653600460852) (lf 52232238784527) (lf 52232238784527)) (node (lf 136905372803301) (lf 9298240000213807661152) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5167751181) (lf 3506559) (lf 6789194540624220913696) (lf 5167751181)) (node (lf 132503030833297) (lf 112155823800350) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 125351037141050) (lf 14698569875) (lf 14698569875)) (node (lf 7449927759) (lf 1022401787874983958) (lf 7449927759) (lf 7449927759))) (node (node (lf 810731505810817156) (lf 119855693643822) (lf 8560289163674697580624) (lf 810731505810817156)) (node (lf 11585104750433446281242) (lf 810742494819418156) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6376087579) (lf 8412724216084984234060) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 15235219512) (lf 16712114357) (lf 16712114357))) (node (node (lf 499725) (lf 1135019265209892940) (lf 499725) (lf 499725)) (node (lf 8486430125394151096454) (lf 1116987274044571692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510288929) (lf 1080987063388209236) (lf 6510288929) (lf 6510288929)) (node (lf 3195149) (lf 118756651761676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3539291) (lf 118757188632596) (lf 1220741)) (node (lf 11611234467) (lf 1135039056553410672) (lf 11611234467) (lf 11611234467)) (node (lf 131406606491847) (lf 1116991671688134708) (lf 131406606491847) (lf 131406606491847)) (node (lf 892971) (lf 1117019159881777254) (lf 892971) (lf 892971))) (node (node (lf 79174434898054) (lf 126452897726494) (lf 6936723459416915230756) (lf 79174434898054)) (node (lf 33538930286613) (lf 1135020364117164062) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 119855223881786) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192074449) (lf 1130506870898262042) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797333) (lf 927840488210939956) (lf 2214797333) (lf 2214797333)) (node (lf 16980091061) (lf 7896125292435443646508) (lf 16980091061) (lf 16980091061)) (node (lf 8389353549) (lf 1080976069211586636) (lf 8389353549) (lf 8389353549)) (node (lf 2023655) (lf 16845946950) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 123154362794068) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 131948912001070) (lf 14027399367) (lf 14027399367)) (node (lf 1876195) (lf 1135043453861691476) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 6936669404126758780942) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598057) (lf 3457387) (lf 101165136543766) (lf 598057)) (node (lf 97318390243469) (lf 1026915279751708702) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 8855464075059188760628) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859787) (lf 1022435872064864268) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 94567060160556) (lf 108862791794726) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 1135024762163740702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 131949851967546) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811059) (lf 1022425977802244128) (lf 811059) (lf 811059))) (node (node (lf 7969822190145161576596) (lf 112159112134714) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 1080958476085788716) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 9150566958536455831630) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121530463204868280) (lf 8190993956846249820172) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 55528894341157) (lf 9060728916) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 136347495596078) (lf 13893214411) (lf 13893214411)) (node (lf 9003056068993060733092) (lf 1026938371241181270) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 101164599672846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3424633) (lf 8560081968405024210970) (lf 1646761)) (node (lf 91277957880799342247591950) (lf 1008905279020367902) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132506252353681) (lf 981896874993221690) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177957) (lf 1022399588717477908) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 1135001672419213317) (lf 108864268189756) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 1135032458745249822) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 1117004865827668044) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859763) (lf 1022418281623388198) (lf 1859763) (lf 1859763))) (node (node (lf 270363) (lf 138547525812282) (lf 270363) (lf 270363)) (node (lf 8412634141899923931268) (lf 8412724198492798189612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825364418591) (lf 981902372551442516) (lf 69825364418591) (lf 69825364418591)) (node (lf 1720444884832141422) (lf 6936696424625011425292) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10846892702916925472774) (lf 1135026961925505114) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724082885) (lf 1135032458745249838) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 9298185953719744233562) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 6493947549655459119124) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 6051252713483388846100) (lf 155659)) (node (lf 1035920284480454790) (lf 1035951068658057312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 1135043453861691438) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500755017) (lf 9298239996915272777818) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403029131) (lf 3375485) (lf 8191246166121964421146) (lf 10403029131)) (node (lf 62125695688749) (lf 113254932627486) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609906933904) (lf 1117004865827602490) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 15906676941) (lf 1022418280415428628) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 94567060717612) (lf 127555966140476) (lf 12013723795)) (node (lf 16711622837) (lf 1117024657037197342) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 8486466156383682871372) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131109) (lf 1022424879364341808) (lf 8121131109) (lf 8121131109))) (node (node (lf 221197) (lf 112159112200268) (lf 221197) (lf 221197)) (node (lf 47834058006599) (lf 8486529189186280128556) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025162959) (lf 1117010363385823316) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195139) (lf 90169349013516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3424597) (lf 101165002326036) (lf 1597579)) (node (lf 12416524453) (lf 1080990363466727526) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 8412634130898297126964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803273) (lf 9298194966416557129828) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 774698310208405636) (lf 94567060045854) (lf 7969822190140798730272) (lf 774698310208405636)) (node (lf 3959857203) (lf 1035940071326973982) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 8456405050) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 1022435872735952918) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256524826167014998022) (lf 126452897726510) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126021967331868826) (lf 1008918475173527628) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023543) (lf 12617277500) (lf 2023543) (lf 2023543))) (node (node (lf 18144022421519) (lf 963883579015348302) (lf 18144022421519) (lf 18144022421519)) (node (lf 4899528773) (lf 1116991671687872558) (lf 4899528773) (lf 4899528773)) (node (lf 123710025179297) (lf 1080989262411497556) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293455) (lf 5903624714399380570126) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3375461) (lf 84672461881366) (lf 319495)) (node (lf 26941055082509) (lf 1135043453861691399) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781587041621250719886) (lf 9150548929844295155764) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 614443) (lf 1135043453995942008) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 138546786844677) (lf 8191183121224739258404) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 125351037141022) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 1135030259721961530) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587536) (lf 1130525562596212762) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5973155865) (lf 981883683873701940) (lf 5973155865) (lf 5973155865)) (node (lf 1548465) (lf 8855355984270085161004) (lf 1548465) (lf 1548465)) (node (lf 794709) (lf 1117005965339295822) (lf 794709) (lf 794709)) (node (lf 13872496543863466164280) (lf 16846028880) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813457) (lf 131950321729620) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 963882476215304238) (lf 15638012101) (lf 15638012101)) (node (lf 57731139018789) (lf 8855419057754612645974) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 6936696425724523053070) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384583) (lf 3457393) (lf 122055857782806) (lf 1384583)) (node (lf 130303739076749) (lf 5637521438) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 9150620987438333214772) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224444023323630321834) (lf 1022399588314824718) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 94566926155820) (lf 107763951239216) (lf 11879456909)) (node (lf 12416606359) (lf 1080983764853276702) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882133) (lf 8043708269816829296716) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 1044959918857977888) (lf 2007267) (lf 2007267))) (node (node (lf 32437673615371) (lf 119855693643834) (lf 32437673615371) (lf 32437673615371)) (node (lf 13624729795) (lf 8265105209906579554348) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701903) (lf 9150593980134220103758) (lf 69825498701903) (lf 69825498701903)) (node (lf 1007675) (lf 8191020978444014092300) (lf 1007675) (lf 1007675))) (node (node (lf 125905692598437) (lf 1117010364392734806) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698537163) (lf 1117010363385823278) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798886) (lf 1080981566769725526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 8191291195521168441358) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 7305631310497920057364) (lf 548883)) (node (lf 3825541159) (lf 123154228822112) (lf 3825541159) (lf 3825541159)) (node (lf 1062963875027697804) (lf 98961684119604) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506789404901) (lf 8486529217773582450784) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3473789) (lf 122056126218266) (lf 11476787339)) (node (lf 62125695672337) (lf 123151745237022) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 981897974504865850) (lf 6107603027) (lf 6107603027)) (node (lf 15906480301) (lf 972858890016981012) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 9060171822) (lf 114362497499206) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 136347898544158) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 963882478899740748) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566549) (lf 1044959919931719728) (lf 8389566549) (lf 8389566549))) (node (node (lf 270357) (lf 981896877879017548) (lf 270357) (lf 270357)) (node (lf 98530627489893313900199942) (lf 1026915281496997932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123160269373646) (lf 1035947767908483156) (lf 123160269373646) (lf 123160269373646)) (node (lf 3383707) (lf 101164465455116) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 8560172037099036901396) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1135033558995271782) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945543) (lf 9150512901047276126260) (lf 122609573945543) (lf 122609573945543)) (node (lf 8855486620552901755048) (lf 1080989263351119972) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171471) (lf 9060171806) (lf 107762877497376) (lf 1171471)) (node (lf 12148170915) (lf 112158642372638) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 1135024762163740730) (lf 52232775721031) (lf 52232775721031)) (node (lf 1974385) (lf 15234940950) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 138547525812270) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 1008900880973905964) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305365) (lf 9298185946023162839116) (lf 6510305365) (lf 6510305365)) (node (lf 8523800679) (lf 16845930564) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882915351) (lf 1117005966346223694) (lf 52228882915351) (lf 52228882915351)) (node (lf 5436416069) (lf 113254932627502) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976446263456) (lf 1080990361923141716) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277077) (lf 5903633721598635327502) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3539301) (lf 8191075027137100775446) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 138547391611004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 981883683269722164) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 1022401787203895308) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 8926511134) (lf 107763145932836) (lf 5435957263)) (node (lf 103916265447573) (lf 138546787287070) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 125352782102586) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367650955440) (lf 1022407286104293408) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563877015) (lf 1026919680147488820) (lf 14563877015) (lf 14563877015)) (node (lf 1450145) (lf 8265069181109560524844) (lf 1450145) (lf 1450145)) (node (lf 8389304397) (lf 8265105228598277226574) (lf 8389304397) (lf 8389304397)) (node (lf 136905641238745) (lf 16846094424) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11208532131) (lf 138546787287045) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 981897974504865838) (lf 1663051) (lf 1663051)) (node (lf 107598678076771388835266596) (lf 8412724221582542372950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 6936714440123032567822) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384581) (lf 3391859) (lf 6936696432321592819738) (lf 1384581)) (node (lf 8707655931444491223180) (lf 138546786975774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595473) (lf 1080962875072053300) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194637) (lf 1022425976594284558) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 1008900883457245228) (lf 122057602613296) (lf 14027202705)) (node (lf 1466519) (lf 1026943867054456862) (lf 1466519) (lf 1466519)) (node (lf 66526963769429) (lf 927853681880711244) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 1022413883442593828) (lf 2023651) (lf 2023651))) (node (node (lf 14631002258) (lf 125353386082362) (lf 14631002258) (lf 14631002258)) (node (lf 55531042054213) (lf 963864886713696300) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825364451415) (lf 1026933973194670158) (lf 69825364451415) (lf 69825364451415)) (node (lf 14020088513050675347516) (lf 82472767504396) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412490009117514285188) (lf 117656804900950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 119855223881774) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 8486511200076538052698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227961) (lf 122055320911886) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 6125057704176870785044) (lf 1335429)) (node (lf 7046766629) (lf 1080989263820882020) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784587) (lf 1116991671687921716) (lf 52232238784587) (lf 52232238784587)) (node (lf 132506789404841) (lf 8855473106447699329120) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7305649331493499338784) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 138546787074078) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 117653516222522) (lf 14430134467) (lf 14430134467)) (node (lf 7584211023) (lf 1044959918052671508) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516071190675) (lf 8926167086) (lf 8191327260602071187536) (lf 99516071190675)) (node (lf 33539064487979) (lf 1026915279751725100) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454455960) (lf 8855419052257054507084) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7852433461) (lf 1022420481854636088) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093812749) (lf 1035940073407561804) (lf 4093812749) (lf 4093812749)) (node (lf 118211393151171) (lf 9298239971626505338924) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510338137) (lf 119855223881812) (lf 6510338137) (lf 6510338137)) (node (lf 3260681) (lf 107761535320076) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3342681) (lf 8191291198819703324692) (lf 303109)) (node (lf 3154468899) (lf 1135039055815114757) (lf 3154468899) (lf 3154468899)) (node (lf 122609573945487) (lf 1008905279020630068) (lf 122609573945487) (lf 122609573945487)) (node (lf 909421) (lf 9298240003512342544486) (lf 909421) (lf 909421))) (node (node (lf 81604190059559036492267526) (lf 117656804573214) (lf 118757993938976) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 1008919572671741982) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1080983764853276730) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510795824) (lf 1022413882771505178) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 918833285130780677) (lf 2214797335) (lf 2214797335)) (node (lf 8389107765) (lf 94566456180780) (lf 8389107765) (lf 8389107765)) (node (lf 6107603021) (lf 1035940072937799756) (lf 6107603021) (lf 6107603021)) (node (lf 16712130775) (lf 1130525565549002822) (lf 16712130775) (lf 16712130775))) (node (node (lf 10551960966121102983182) (lf 117656804573268) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 7047094345) (lf 123151745237038) (lf 7047094345) (lf 7047094345)) (node (lf 123709555343520) (lf 1117024657037197396) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211543) (lf 82472901722126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335889) (lf 3309929) (lf 96767089967126) (lf 335889)) (node (lf 95119232770189) (lf 963864884028997662) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 9298167918430513791028) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056431) (lf 1022420478901846028) (lf 2056431) (lf 2056431))) (node (node (lf 3288604689) (lf 810742499852582956) (lf 96768163708966) (lf 3288604689)) (node (lf 103915996881045) (lf 1026938369496236062) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 126452293746746) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974947) (lf 1022420480244023328) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 1135006071204577332) (lf 12416458905) (lf 12416458905)) (node (lf 12416589985) (lf 981879282807242796) (lf 12416589985) (lf 12416589985)) (node (lf 1826911) (lf 963883578411368526) (lf 1826911) (lf 1826911)) (node (lf 1121531563521802424) (lf 16846225512) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8338730055520019054755) (lf 8456404997) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 123151745450030) (lf 6107553867) (lf 6107553867)) (node (lf 9003074085041039229124) (lf 1008923972731666518) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 7674638246268285353998) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3252619) (lf 8191093043734633545754) (lf 1646737)) (node (lf 26941189349391) (lf 98961684070430) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556881) (lf 927853678659469370) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315693613) (lf 1044959917650018318) (lf 7315693613) (lf 7315693613))) (node (node (lf 3422724115) (lf 1080958477495304236) (lf 122058139484216) (lf 3422724115)) (node (lf 1515577) (lf 123153758814238) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1026932871938080844) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 15235055652) (lf 2056403) (lf 2056403))) (node (node (lf 2214813717) (lf 136348368306234) (lf 2214813717) (lf 2214813717)) (node (lf 97926681115943860034904068) (lf 9150566939844758159404) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364451359) (lf 1080977168723214414) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105000063164) (lf 7969687071156861091852) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1368103) (lf 1117012563415990362) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1117015860944044078) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 1008926171754922074) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 8191029990041315360788) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 8560027921910960783380) (lf 1335431)) (node (lf 11342766245) (lf 1135032459349426276) (lf 11342766245) (lf 11342766245)) (node (lf 52232104501263) (lf 918833285667848244) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789388489) (lf 1080987064327864416) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 7674638256163890004000) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 963882476215304222) (lf 16174686377) (lf 16174686377)) (node (lf 981902380672499858) (lf 126450682986554) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449927727) (lf 1022405086409916438) (lf 7449927727) (lf 7449927727))) (node (node (lf 98966046916740) (lf 119855827861550) (lf 122059750096976) (lf 98966046916740)) (node (lf 11585104750433446215706) (lf 7527082324569524437036) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 104576584825607806998102042) (lf 8486511192379956658252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549861) (lf 16845832248) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478020867438598586380) (lf 1135019265344110668) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 8486466154191170060422) (lf 1135001672554086444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510223393) (lf 1117015860944044116) (lf 6510223393) (lf 6510223393)) (node (lf 3244301) (lf 122055186694156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3318163) (lf 122055723565076) (lf 1351813)) (node (lf 11611234443) (lf 131950321844336) (lf 11611234443) (lf 11611234443)) (node (lf 122609439662223) (lf 1135006070466052148) (lf 122609439662223) (lf 122609439662223)) (node (lf 909411) (lf 1135033558391292006) (lf 909411) (lf 909411))) (node (node (lf 927820697673220230) (lf 131950455947294) (lf 91270471270436) (lf 927820697673220230)) (node (lf 31339638464533) (lf 113258154016798) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 1026943867054456890) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507191877809) (lf 1022425977399590938) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410069) (lf 927840488345157684) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 8043699245025388494892) (lf 16980091053) (lf 16980091053)) (node (lf 745549) (lf 9298276018015710412876) (lf 745549) (lf 745549)) (node (lf 2023639) (lf 1022435876628267088) (lf 2023639) (lf 2023639))) (node (node (lf 6509830175) (lf 125353251864660) (lf 6509830175) (lf 6509830175)) (node (lf 14564270279) (lf 136347495383086) (lf 14564270279) (lf 14564270279)) (node (lf 1892579) (lf 136347898544212) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 8191048001141289992206) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3506539) (lf 8191201127926667378710) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 1135001672419213342) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461164236816) (lf 9150611980239078457396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859755) (lf 1022439170599796748) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 918828890909671468) (lf 118758396592166) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 117656200593438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 1135043453861691450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 679987) (lf 1022431475360464928) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 112159246352442) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 1116987273641623596) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034719) (lf 9298140911126400680014) (lf 53332690034719) (lf 53332690034719)) (node (lf 2056315) (lf 78074720927756) (lf 2056315) (lf 2056315))) (node (node (lf 88253503491431971867082756) (lf 981902375571374166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980291) (lf 138546787287086) (lf 13758980291) (lf 13758980291)) (node (lf 9003074083391570215076) (lf 9150621006130030886998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 8191201123528620867598) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7379454317793767374980) (lf 3449251) (lf 96767358402586) (lf 7379454317793767374980)) (node (lf 11142328842871013457934) (lf 1116991671687872542) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8855446076609906966728) (lf 1008918473160097850) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16980517101) (lf 1022401787740766228) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 114361826410556) (lf 10403094675)) (node (lf 1405189058262794264) (lf 125352782102558) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509769) (lf 1135019264605585484) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 1022435873809694758) (lf 1728691) (lf 1728691))) (node (node (lf 1812111373) (lf 8926511162) (lf 1812111373) (lf 1812111373)) (node (lf 1026930679425286276) (lf 8855446056262632734764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69825364353055) (lf 1008923970718318676) (lf 69825364353055) (lf 69825364353055)) (node (lf 1720444884832141406) (lf 7969714092754625363980) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 88859811084653856798556166) (lf 119855693938778) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 1080990361923141678) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243941) (lf 1026940570264436826) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 6936669407425293664276) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286731) (lf 3342661) (lf 6493974571253223391252) (lf 286731)) (node (lf 1384489) (lf 1080987064931844192) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697860) (lf 138546921832494) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528037642341) (lf 1080983765792981082) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3391869) (lf 8191291202118238208026) (lf 11476770955)) (node (lf 62125695688745) (lf 5637619742) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609772716176) (lf 1135019264605519930) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676909) (lf 1022420479438716948) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 98964972404782) (lf 114362363281476) (lf 14161207443)) (node (lf 2039993) (lf 1135039055815114782) (lf 2039993) (lf 2039993)) (node (lf 136904298930377) (lf 8855401037858544992332) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131093) (lf 1022425978875985968) (lf 8121131093) (lf 8121131093))) (node (node (lf 499739) (lf 112155823800327) (lf 499739) (lf 499739)) (node (lf 56630151028807) (lf 8855464070661142249516) (lf 56630151028807) (lf 56630151028807)) (node (lf 122610245099727) (lf 1135024762163740756) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326211) (lf 7231916387398939181068) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3424599) (lf 8191201126827155750932) (lf 1335443)) (node (lf 15637749925) (lf 1117019160351539302) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300615) (lf 8855355988668131672116) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803241) (lf 1035953267077333092) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918813498284261508) (lf 9060073502) (lf 101165807632416) (lf 918813498284261508)) (node (lf 3959840803) (lf 1080976068271767582) (lf 3959840803) (lf 3959840803)) (node (lf 5704818709) (lf 981902372551442490) (lf 5704818709) (lf 5704818709)) (node (lf 16175194319) (lf 1022439171270885398) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517438318590189256710) (lf 131950455947310) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124085) (lf 810742499382820908) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967331803290) (lf 8486529206778466173004) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8523817079) (lf 15235252284) (lf 8523817079) (lf 8523817079))) (node (node (lf 52229017165847) (lf 981897977524863054) (lf 52229017165847) (lf 52229017165847)) (node (lf 5436416071) (lf 1135006070465789998) (lf 5436416071) (lf 5436416071)) (node (lf 123710025113761) (lf 1117018059967332436) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178773) (lf 8191020979543525720078) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3391845) (lf 6789122477532624715798) (lf 581639)) (node (lf 33538393350157) (lf 1135043454599921784) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297806) (lf 8265123228703135580212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 109412288176133264657432618) (lf 1022395190134030348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 138547391594526) (lf 101166076067876) (lf 1140973581)) (node (lf 101716973740197) (lf 126450682986526) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 123153758814266) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587504) (lf 1044959918455324698) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893333) (lf 1008905281503756340) (lf 10268893333) (lf 10268893333)) (node (lf 1548449) (lf 9150503889449974857772) (lf 1548449) (lf 1548449)) (node (lf 8389402701) (lf 1135020364117213262) (lf 8389402701) (lf 8389402701)) (node (lf 13872496543863466033208) (lf 1022439175700070488) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 123156108083344) (lf 131950455947348) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564335817) (lf 1135019264605519918) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280644) (lf 9150566962934502342742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522847) (lf 7674566188674247294990) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646727) (lf 3482023) (lf 127553416003606) (lf 1646727)) (node (lf 130304812884109) (lf 117653515911198) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595529) (lf 1035926878798266420) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941613) (lf 1022401787338113038) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 963864887183458348) (lf 108863462883376) (lf 14026940557)) (node (lf 1515671) (lf 1117012562409111582) (lf 1515671) (lf 1515671)) (node (lf 48934106603545) (lf 8265069198701746569292) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007251) (lf 15235022880) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 119855827861562) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 8412679162496524402732) (lf 14161600707) (lf 14161600707)) (node (lf 53332689936415) (lf 9298167932724164952142) (lf 53332689936415) (lf 53332689936415)) (node (lf 2072827) (lf 81373255860236) (lf 2072827) (lf 2072827))) (node (node (lf 125906229469349) (lf 1135024762163740677) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 1135024762163740718) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563297027211302) (lf 9298276023513268551766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 114358739402766) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7674566191972782178324) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 123154363039840) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 1008905279020417076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136904835916005) (lf 8855464099248444571744) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3539325) (lf 127553684439066) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 126450682773534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1008919572671742010) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 1022435872601735188) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 112159112134702) (lf 8191327255104513048646) (lf 1220629)) (node (lf 16711622837) (lf 138546921832478) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570648) (lf 8265123241897275113548) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389566517) (lf 11811971120) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093911053) (lf 1008918475777507404) (lf 4093911053) (lf 4093911053)) (node (lf 98531217785703672605851654) (lf 9298194935630231552044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123160269340878) (lf 1080983764853276756) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178761) (lf 8191201122429109239820) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3227993) (lf 107762072190996) (lf 1089541)) (node (lf 1400875) (lf 126452763705446) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 9298086853637220974644) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150634525732254580904) (lf 9298276031209849946212) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 25840603766799) (lf 112159246352414) (lf 108862389141536) (lf 25840603766799)) (node (lf 12148170899) (lf 113255335444510) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1008926169741606970) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 16845553686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963853893275631750) (lf 8926511150) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107771) (lf 1026915279751823404) (lf 8389107771) (lf 8389107771)) (node (lf 6510305357) (lf 1026932873683042380) (lf 6510305357) (lf 6510305357)) (node (lf 8523800663) (lf 1022431477910601798) (lf 8523800663) (lf 8523800663))) (node (node (lf 52228882915343) (lf 1135020364721520718) (lf 52228882915343) (lf 52228882915343)) (node (lf 5973286981) (lf 5637619758) (lf 5973286981) (lf 5973286981)) (node (lf 123709958062240) (lf 1117019159478976596) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293461) (lf 6936651389728249266190) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3408231) (lf 87970996813846) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 138547525828732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 8412724202890844700724) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941707) (lf 1022405085738827788) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 9060728862) (lf 8191246171619522560036) (lf 2214731789)) (node (lf 101716973625493) (lf 8456405022) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1080990361923141690) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085497268139327664) (lf 1022408385615937568) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805780629) (lf 1080962875541815348) (lf 10805780629) (lf 10805780629)) (node (lf 12685090993) (lf 8412643133699505373228) (lf 12685090993) (lf 12685090993)) (node (lf 696397) (lf 8412679181188222074958) (lf 696397) (lf 696397)) (node (lf 136904835801273) (lf 15235530846) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476967587) (lf 138547391594580) (lf 11476967587) (lf 11476967587)) (node (lf 5302231115) (lf 1135020364117164078) (lf 5302231115) (lf 5302231115)) (node (lf 130307766132901) (lf 8855446079352376918102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211559) (lf 8191093037137563779086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3424627) (lf 7969714100451206758426) (lf 1646725)) (node (lf 8707709976289488486540) (lf 8456093726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 9298276004821570879540) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194605) (lf 1022431474152505358) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 1008900883591462956) (lf 127555160834096) (lf 7674638256168252850316)) (node (lf 1368215) (lf 1080987063388209182) (lf 1368215) (lf 1368215)) (node (lf 66526426865737) (lf 963882476215369804) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023635) (lf 1022418281489170468) (lf 2023635) (lf 2023635))) (node (node (lf 14631002250) (lf 126452763508794) (lf 14631002250) (lf 14631002250)) (node (lf 55531042086981) (lf 8265123224305089069100) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938719) (lf 9298194954321929224270) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105000128748) (lf 5903651734897633214476) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8412526037914533249156) (lf 1008926172358901850) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167996997) (lf 1026943867054456878) (lf 5167996997) (lf 5167996997)) (node (lf 131407143297191) (lf 8855446081551400173658) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277113) (lf 127552879132686) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 7231862348601457147924) (lf 1597573)) (node (lf 3825606697) (lf 1080989263955099748) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 1135006070465839156) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835915977) (lf 9298194964217533874272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3441023) (lf 7674584212968361459744) (lf 1155085)) (node (lf 11879686289) (lf 8456192030) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 119852807913530) (lf 14430134419) (lf 14430134419)) (node (lf 7584210991) (lf 15234924564) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 9060384814) (lf 8560262142076933308496) (lf 810731505810817156)) (node (lf 33539064487963) (lf 1135001672419229740) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 9298140910026889052236) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 1022425979412856888) (lf 16980582645) (lf 16980582645))) (node (node (lf 172045) (lf 1035940073541779532) (lf 172045) (lf 172045)) (node (lf 127008023109831) (lf 1080958477025542188) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510338081) (lf 1026943867054456916) (lf 6510338081) (lf 6510338081)) (node (lf 3293449) (lf 108861046964236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3391835) (lf 114359142055956) (lf 565253)) (node (lf 3959808043) (lf 1135039056419192944) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967695) (lf 1026919677798547508) (lf 131405666967695) (lf 131405666967695)) (node (lf 893027) (lf 1080990362862747750) (lf 893027) (lf 893027))) (node (node (lf 81605370651179753903570950) (lf 119855827861534) (lf 122056528871456) (lf 81605370651179753903570950)) (node (lf 31339638579237) (lf 1080977167783411742) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 1117012562409111610) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488242360368) (lf 1022418280818081818) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410071) (lf 918833288956182580) (lf 3825410071) (lf 3825410071)) (node (lf 8389107757) (lf 7600977387255553949740) (lf 8389107757) (lf 8389107757)) (node (lf 8389353557) (lf 9150666036628746534988) (lf 8389353557) (lf 8389353557)) (node (lf 2040055) (lf 1044959921408114758) (lf 2040055) (lf 2040055))) (node (node (lf 10551960966121102950414) (lf 119855693643860) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 7047159881) (lf 125351036928046) (lf 7047159881) (lf 7047159881)) (node (lf 827491) (lf 1135039055815114836) (lf 827491) (lf 827491)) (node (lf 3227927) (lf 5903651735997144842254) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598033) (lf 3359083) (lf 7674674279463350894614) (lf 598033)) (node (lf 103915460059277) (lf 981879282806915102) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192781) (lf 1008905281033994292) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958091) (lf 1022425976460066828) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 810742499986800684) (lf 101166210285606) (lf 5436088337)) (node (lf 134702859460773) (lf 1080981565829988382) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 1117024657037197370) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974931) (lf 1130506871300915232) (lf 974931) (lf 974931))) (node (node (lf 14563942553) (lf 98964973010996) (lf 14563942553) (lf 14563942553)) (node (lf 103366442483872) (lf 1008900880974118956) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690034775) (lf 8265123242996786741326) (lf 53332690034775) (lf 53332690034775)) (node (lf 9187586568371679461560) (lf 5682236762817187397644) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 8926511188) (lf 1351717) (lf 1351717)) (node (lf 6107521091) (lf 125351037141038) (lf 6107521091) (lf 6107521091)) (node (lf 9003074085041039229092) (lf 8486529212276024311894) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375405) (lf 96766553096206) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384601) (lf 3375481) (lf 90170288537626) (lf 1384601)) (node (lf 26941189316623) (lf 963869282075574302) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579089) (lf 112155823800378) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389500973) (lf 15234875406) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 1116987274514333740) (lf 8560172059089269456956) (lf 1812127763)) (node (lf 1405154423310975000) (lf 1035953265466703902) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048106303450790821912) (lf 1035940071327039564) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056371) (lf 16845668388) (lf 2056371) (lf 2056371))) (node (node (lf 2214813709) (lf 136348502523962) (lf 2214813709) (lf 2214813709)) (node (lf 125907840344261) (lf 9298140892434703007788) (lf 125907840344261) (lf 125907840344261)) (node (lf 69825364418639) (lf 9298276019115222040654) (lf 69825364418639) (lf 69825364418639)) (node (lf 1139548161054703804) (lf 8191048000041778364428) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 56628003282983) (lf 1135026961187028997) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436448781) (lf 1135030259721961518) (lf 5436448781) (lf 5436448781)) (node (lf 9076843046387410583718) (lf 8855464095949909688410) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 82473304375316) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 90169885884436) (lf 1597575)) (node (lf 11879653543) (lf 1135032459483644004) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465414) (lf 7896125296833490157620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789388457) (lf 9298276029010826690656) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743115) (lf 98965106622469) (lf 96767761055776) (lf 95117487743115)) (node (lf 16174686353) (lf 981896874993221662) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 131948912214074) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735119) (lf 1022413882503069718) (lf 8523735119) (lf 8523735119))) (node (node (lf 98966248267908) (lf 123154228576302) (lf 122060286967896) (lf 98966248267908)) (node (lf 94905178115550791936065562) (lf 810742496564248620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 8855446073854818779212) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549813) (lf 1022425979681292348) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454295) (lf 112159112544332) (lf 18144022454295) (lf 18144022454295)) (node (lf 8486466157489772093574) (lf 98959939239982) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332287299617) (lf 1135030259721961556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 127552744914956) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3342687) (lf 127553281785876) (lf 1613957)) (node (lf 94569476931722) (lf 131950456062064) (lf 94569476931722) (lf 94569476931722)) (node (lf 131406606491791) (lf 98964502904884) (lf 131406606491791) (lf 131406606491791)) (node (lf 909387) (lf 9298276037806919712880) (lf 909387) (lf 909387))) (node (node (lf 927820697673220230) (lf 136347495153669) (lf 6936768495413189017636) (lf 927820697673220230)) (node (lf 33538661720085) (lf 117653516222494) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 1035951066443415610) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 1022431474957811738) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972893717) (lf 98964972666932) (lf 5972893717) (lf 5972893717)) (node (lf 139100905971885) (lf 8265060173910305767468) (lf 139100905971885) (lf 139100905971885)) (node (lf 1024091) (lf 1135019264740130892) (lf 1024091) (lf 1024091)) (node (lf 2039929) (lf 1022439175163199568) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793625) (lf 125353386082388) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638012103) (lf 138546787074094) (lf 15638012103) (lf 15638012103)) (node (lf 1859779) (lf 138546921832532) (lf 1859779) (lf 1859779)) (node (lf 3391773) (lf 8559982882616152113166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1106053) (lf 3285391) (lf 103364159832086) (lf 1106053)) (node (lf 103915728511117) (lf 94566456066078) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858317001) (lf 9298185932829023305780) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056395) (lf 1044959917515800588) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 918828891043889196) (lf 101166881374256) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 1008926169741606942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 136347898544186) (lf 1777753) (lf 1777753)) (node (lf 111830139851395718072385586) (lf 1022435873407041568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3959676955) (lf 113258757996602) (lf 3959676955) (lf 3959676955)) (node (lf 13356277955) (lf 1135001672419541036) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001999) (lf 981897976920883278) (lf 53332690001999) (lf 53332690001999)) (node (lf 1024123) (lf 5903624713299868942348) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499043) (lf 1008923973335646294) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698520779) (lf 8456405038) (lf 14698520779) (lf 14698520779)) (node (lf 1892455) (lf 9298194958719975735382) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 103363622961166) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006739467) (lf 3473785) (lf 101165404979226) (lf 1006739467)) (node (lf 11142328842871013425166) (lf 1135006070465789982) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8265082710607389065360) (lf 1026932871938015290) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177933) (lf 1022405086275698708) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013707411) (lf 1135001672419213319) (lf 8191327249606954909756) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 1117019159478976542) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 112158642438220) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056518695862450) (lf 1044959919260631078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093861909) (lf 9060728890) (lf 4093861909) (lf 4093861909)) (node (lf 1026932878448541828) (lf 9150593961442522431532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 105784551419033653416149022) (lf 1026938369496236116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1720444884832075870) (lf 8191075021639542636556) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10847144904496058220550) (lf 119855828156506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 1135033558256893998) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 9298194960918998990938) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 7969687075554907602964) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548875) (lf 3162439) (lf 6789122476433113088020) (lf 548875)) (node (lf 2751782949) (lf 1135030260326170720) (lf 2751782949) (lf 2751782949)) (node (lf 936861435992506508) (lf 918833285130829876) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454227497) (lf 9298276025712291807322) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624254603) (lf 3416479) (lf 114359544709146) (lf 13624254603)) (node (lf 62125695688721) (lf 117653516009502) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 112158642372666) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 1022425976996937748) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013756563) (lf 98965106622510) (lf 8191327254005001420868) (lf 12013756563)) (node (lf 16711622809) (lf 131949851967518) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930329) (lf 9150548943038434689100) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131061) (lf 1022431476434206768) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214764557) (lf 112159246417996) (lf 2214764557) (lf 2214764557)) (node (lf 47834057990211) (lf 9150611975841031946284) (lf 47834057990211) (lf 47834057990211)) (node (lf 1008928926708973774) (lf 1008926169741606996) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3416479) (lf 8191147079233580695564) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3473751) (lf 103364025614356) (lf 1597587)) (node (lf 12416589993) (lf 1117019160485757030) (lf 12416589993) (lf 12416589993)) (node (lf 122609573945547) (lf 9150503893848021368884) (lf 122609573945547) (lf 122609573945547)) (node (lf 9150666052579048063176) (lf 9150666049822886068324) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828891447050372) (lf 98964972404766) (lf 8191201133424225517600) (lf 918828891447050372)) (node (lf 3959840787) (lf 1117004865827602462) (lf 3959840787) (lf 3959840787)) (node (lf 102762974708232082422267924) (lf 1008923970718318650) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040911055) (lf 1130525562327777302) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 136348502523950) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570860085) (lf 918828887084318764) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020317460381850) (lf 8855464088253328293964) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121147495) (lf 16845865020) (lf 8121147495) (lf 8121147495))) (node (node (lf 52229017165839) (lf 1026933973798649934) (lf 52229017165839) (lf 52229017165839)) (node (lf 5973286983) (lf 98964502642734) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 1135032458745249876) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195157) (lf 81373390077966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3424613) (lf 6936696430122569564182) (lf 1171591)) (node (lf 33538124849165) (lf 136348368355448) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 8855419039062914973748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958125) (lf 1022398488668962828) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 138546786844679) (lf 8191201135623248773156) (lf 2214731791)) (node (lf 103915996995749) (lf 131948912214046) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415255) (lf 1035953265466703930) (lf 135804250415255) (lf 135804250415255)) (node (lf 8892402629997261095088) (lf 15234973722) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805780631) (lf 1008905281637974068) (lf 10805780631) (lf 10805780631)) (node (lf 1515697) (lf 9298077842039919706156) (lf 1515697) (lf 1515697)) (node (lf 794701) (lf 113258154065998) (lf 794701) (lf 794701)) (node (lf 113643491687329514818043960) (lf 1044959922616074328) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1335331) (lf 136348368306260) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 112158642372654) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076773038304280612) (lf 9298140915524447191126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 8191075022739054264334) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187973) (lf 3539313) (lf 6493974574551758274586) (lf 1187973)) (node (lf 6936768500368374268044) (lf 119852807602206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353743) (lf 9150666023434607001652) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194661) (lf 1022405085873045518) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 963864887317676076) (lf 114361021104176) (lf 11879587985)) (node (lf 2023609) (lf 1135026961187029022) (lf 2023609) (lf 2023609)) (node (lf 53332287348809) (lf 8855365009061525962828) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007219) (lf 16845635616) (lf 2007219) (lf 2007219))) (node (node (lf 10403070090) (lf 123154362794042) (lf 10403070090) (lf 10403070090)) (node (lf 8338874188302428700867) (lf 8855401020266358947884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701855) (lf 1008919574685155406) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056411) (lf 5682272791614206427148) (lf 2056411) (lf 2056411))) (node (node (lf 125906229502117) (lf 1135024762768031830) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 1035947767908483118) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777063) (lf 1135024762298269782) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 8191327224318187470862) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 8191075026037589147668) (lf 1138821)) (node (lf 3288670245) (lf 1035953267547095140) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027648652) (lf 1026919677798334516) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905372803303) (lf 9298185957018279116896) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3359103) (lf 6493992592248802672672) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 131948912001054) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102157552558725185994768402) (lf 1035941170838618170) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211047) (lf 1022439171136667668) (lf 7584211047) (lf 7584211047))) (node (node (lf 5704687637) (lf 113258623778862) (lf 118760544075846) (lf 5704687637)) (node (lf 16711622825) (lf 918828887084220460) (lf 16711622825) (lf 16711622825)) (node (lf 1117012018962432152) (lf 8412697194487219961932) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852564565) (lf 15235153968) (lf 7852564565) (lf 7852564565))) (node (node (lf 270349) (lf 1026932874152804428) (lf 270349) (lf 270349)) (node (lf 98531217821732469624815622) (lf 1035922480751755308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122610177982670) (lf 1117012562409111636) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211529) (lf 103363488743436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3277145) (lf 8191246162823429537812) (lf 106501)) (node (lf 3154485291) (lf 126452897923174) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 963869282075836468) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579047833768) (lf 1117018060370149476) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43433863553039) (lf 113258757996574) (lf 114359947362336) (lf 43433863553039)) (node (lf 1466531) (lf 963883575726948382) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 1026940568519524410) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 1022405086678351898) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 9060728878) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1035922479140782124) (lf 4094074925) (lf 4094074925)) (node (lf 8389402715) (lf 8855473095452583051340) (lf 8389402715) (lf 8389402715)) (node (lf 7986798679) (lf 1022435875957178438) (lf 7986798679) (lf 7986798679))) (node (node (lf 52228882882575) (lf 1135020364855738446) (lf 52228882882575) (lf 52228882882575)) (node (lf 7047028805) (lf 117653516009518) (lf 7047028805) (lf 7047028805)) (node (lf 123709957996704) (lf 1135033558256894036) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326229) (lf 7305586271203111387150) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139271) (lf 3424615) (lf 8191093041535610290198) (lf 139271)) (node (lf 97318390292645) (lf 918828887084204062) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 8855446060660679245876) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941675) (lf 1022407284762116108) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 94566925844524) (lf 8191291207615796346916) (lf 3288473613)) (node (lf 134702591025317) (lf 981902372551442462) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 1117019159478976570) (lf 122609976533143) (lf 122609976533143)) (node (lf 974965) (lf 1022413883174158368) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 1116991672560844852) (lf 12416393365) (lf 12416393365)) (node (lf 12685090977) (lf 9298086849239174463532) (lf 12685090977) (lf 12685090977)) (node (lf 1024085) (lf 9150548944137946316878) (lf 1024085) (lf 1024085)) (node (lf 1121531563521933528) (lf 16846143582) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013838499) (lf 138546787287047) (lf 12013838499) (lf 12013838499)) (node (lf 5167996995) (lf 117653516222510) (lf 5167996995) (lf 5167996995)) (node (lf 134705812644037) (lf 9150593984532266614870) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227943) (lf 90169483231246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3473779) (lf 8191075029336124031002) (lf 1253521)) (node (lf 8707709974640019669132) (lf 98959939239966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579145) (lf 1116991672091082804) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389501029) (lf 1022439170734014478) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 1026915281966759980) (lf 103366441533496) (lf 1204243)) (node (lf 2023575) (lf 1117015860944044062) (lf 2023575) (lf 2023575)) (node (lf 66526426865689) (lf 981896874993287244) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023603) (lf 1022420480512458788) (lf 2023603) (lf 2023603))) (node (node (lf 119857170497674) (lf 131950321729594) (lf 119857170497674) (lf 119857170497674)) (node (lf 97926090784102505085681668) (lf 8412697176895033917484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364451407) (lf 9150666037728258162766) (lf 69825364451407) (lf 69825364451407)) (node (lf 1139548161054703804) (lf 6125012663782550487052) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8412526040113556504708) (lf 1026940570734198874) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 1035951066443415598) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 9150593986731289870426) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309881) (lf 5903633724897170210836) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 7305649324896429572116) (lf 1138823)) (node (lf 7046832169) (lf 1117018060839911524) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 98964502691892) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835915945) (lf 1035951068054077536) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5167521805) (lf 3473791) (lf 90170691190816) (lf 5167521805)) (node (lf 16174686381) (lf 927853678659469342) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 123151745450042) (lf 14698569923) (lf 14698569923)) (node (lf 8523735143) (lf 16845537300) (lf 8523735143) (lf 8523735143))) (node (node (lf 83572884127876) (lf 117656804573230) (lf 118761215164496) (lf 83572884127876)) (node (lf 11585104750433446281258) (lf 94566456082476) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6376087627) (lf 981896877409255500) (lf 6376087627) (lf 6376087627)) (node (lf 16712114405) (lf 1022435875017654328) (lf 16712114405) (lf 16712114405))) (node (node (lf 499733) (lf 1117004866834595916) (lf 499733) (lf 499733)) (node (lf 7896134315035445444742) (lf 9298276000423524368428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510288977) (lf 1035951066443415636) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 114358605185036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3490139) (lf 8191327227616722354196) (lf 1155205)) (node (lf 3154468875) (lf 1135039055815114759) (lf 3154468875) (lf 3154468875)) (node (lf 122609439695047) (lf 1080962874132299828) (lf 122609439695047) (lf 122609439695047)) (node (lf 893003) (lf 9298276032309361573990) (lf 893003) (lf 893003))) (node (node (lf 81605370723245044590043142) (lf 123154362794014) (lf 127554087092256) (lf 81605370723245044590043142)) (node (lf 33538930286629) (lf 1117005965339246622) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215052822) (lf 1135026961187029050) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312604388730732592) (lf 1022420479841370138) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893719) (lf 918833285130780679) (lf 5972893719) (lf 5972893719)) (node (lf 12685058221) (lf 918828887621337132) (lf 12685058221) (lf 12685058221)) (node (lf 745557) (lf 9298239989218691383372) (lf 745557) (lf 745557)) (node (lf 16577781975) (lf 15235334214) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960965571011592206) (lf 119855827861588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512069) (lf 126450682773550) (lf 13490512069) (lf 13490512069)) (node (lf 843875) (lf 131949851967572) (lf 843875) (lf 843875)) (node (lf 3277079) (lf 6051225688587089690638) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598041) (lf 3391851) (lf 7969822184643240591382) (lf 598041)) (node (lf 103915728511141) (lf 1008900880973791262) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 8486529193584326639668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958059) (lf 1022431474018287628) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 94566925942828) (lf 103365233573926) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 1117010363385823262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 1135039055815114810) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974899) (lf 1022424878290599968) (lf 974899) (lf 974899))) (node (node (lf 14564139161) (lf 98965107228724) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 1026915279752036396) (lf 1597507) (lf 1597507)) (node (lf 53332690034767) (lf 8412697195586731589710) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531562716496056) (lf 5903597691702104670220) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 55528894308389) (lf 8456404999) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107521035) (lf 131948912214062) (lf 6107521035) (lf 6107521035)) (node (lf 8707908163813707907236) (lf 9298185951520720978006) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440941) (lf 7674674275065304383502) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3408249) (lf 8560036932408750424090) (lf 1646745)) (node (lf 11142328842871013457958) (lf 981883680853491742) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132506252353737) (lf 963882476215304250) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315497005) (lf 16845488142) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570256915) (lf 1116987274648551468) (lf 107764756545596) (lf 5570256915)) (node (lf 1405189058262892568) (lf 1117018059967332382) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 103972048137830297584074776) (lf 1080976068271833164) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 1022413883576811558) (lf 1859795) (lf 1859795))) (node (node (lf 4093911067) (lf 138547391594554) (lf 4093911067) (lf 4093911067)) (node (lf 918844288368394372) (lf 981879285223211052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 52232641437727) (lf 1135020364251758670) (lf 52232641437727) (lf 52232641437727)) (node (lf 14093884496544902529118) (lf 84671790792716) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628003266595) (lf 1135026961791287386) (lf 56628003266595) (lf 56628003266595)) (node (lf 5167947789) (lf 123153758814254) (lf 5167947789) (lf 5167947789)) (node (lf 9076870067985174806694) (lf 9150612001129799385178) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 5903651739295679725588) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 8191147083631627206676) (lf 1204363)) (node (lf 15637749927) (lf 125353252077668) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 8043699249423435006004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835899593) (lf 1117015861346893920) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 113258757996549) (lf 7305739403486046912544) (lf 112711552835723)) (node (lf 1080961228892078224) (lf 1008918473160097822) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973385285) (lf 136347495596090) (lf 5973385285) (lf 5973385285)) (node (lf 8523735087) (lf 1022425977131155478) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 123154362794030) (lf 127557845188696) (lf 1237015)) (node (lf 11585104749883086422042) (lf 8264952087519248678956) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 9150593979034708475980) (lf 122610245001371) (lf 122610245001371)) (node (lf 16443547829) (lf 1022431477239513148) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454287) (lf 112159246762060) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486466157489704943750) (lf 98961684070446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 12986944728738332016672) (lf 123153758814292) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244303) (lf 5534689832924518449166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3490145) (lf 5903651740395191353366) (lf 122887)) (node (lf 1417261) (lf 1135043453861691397) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 8043744285419708792884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909355) (lf 1117024657439916144) (lf 909355) (lf 909355))) (node (node (lf 113259362508934) (lf 136347495153671) (lf 8191147092427720228900) (lf 113259362508934)) (node (lf 93091568025198314593337380) (lf 119852807913502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 1080987063388209210) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057660081) (lf 1022435873004388378) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825475609) (lf 963869285364187188) (lf 3825475609) (lf 3825475609)) (node (lf 138551150149804) (lf 8412634126500250615852) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510256205) (lf 981897974504915022) (lf 6510256205) (lf 6510256205)) (node (lf 66527500640313) (lf 1044959922079203408) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 53328528793617) (lf 126452763508820) (lf 53328528793617) (lf 53328528793617)) (node (lf 14027399365) (lf 8456192046) (lf 14027399365) (lf 14027399365)) (node (lf 1859747) (lf 8265123247394833252438) (lf 1859747) (lf 1859747)) (node (lf 3359007) (lf 84671925010446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1187975) (lf 3375473) (lf 114359276273686) (lf 1187975)) (node (lf 130304007577741) (lf 3892690974) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 1026919679543509044) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056363) (lf 15234859020) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 927836090164428844) (lf 8191201142220318539824) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 1026940568519524382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 138546921832506) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023669) (lf 1022439171941974048) (lf 2023669) (lf 2023669))) (node (node (lf 6107160603) (lf 8926167098) (lf 6107160603) (lf 6107160603)) (node (lf 13624713411) (lf 94566456393772) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701911) (lf 8412724217184495861838) (lf 69825498701911) (lf 69825498701911)) (node (lf 1040507) (lf 6493920523659648335884) (lf 1040507) (lf 1040507))) (node (node (lf 125906229436579) (lf 1026938371845161046) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980235) (lf 981902372551442478) (lf 13758980235) (lf 13758980235)) (node (lf 57731273252903) (lf 9150666042126304673878) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 107761669537806) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1812062219) (lf 3187075) (lf 103364428267546) (lf 1812062219)) (node (lf 11142328842320922066958) (lf 98964502642718) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8855378520966094717072) (lf 1035940071326974010) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177901) (lf 1022407285298987028) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161191059) (lf 1135001673158066220) (lf 118759872987196) (lf 14161191059)) (node (lf 1515701) (lf 1135033558256893982) (lf 1515701) (lf 1515701)) (node (lf 123709622509721) (lf 8265105227498765598796) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 16845684774) (lf 2007157) (lf 2007157))) (node (node (lf 221205) (lf 927853682484691020) (lf 221205) (lf 221205)) (node (lf 1026932878649892996) (lf 9298167914032467279916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025195735) (lf 1035945568885194836) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544902529118) (lf 87970325725196) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503532199) (lf 1026943869403299936) (lf 15503532199) (lf 15503532199)) (node (lf 114912724033677) (lf 1135039055815114798) (lf 114912724033677) (lf 114912724033677)) (node (lf 57731273498665) (lf 1035947769519194202) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195205) (lf 8191048004439824875540) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p30583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c4a5520f8ece37e450d8a1d00f611e423a8e0f0a5a34aa8b2c0e900f531764f7898f0dd21b843a886250c4631726a6ca1b143a481262ecf2718ba0c946a64c5d8ca625ac4b4921d18ba01ea6a6c6f50ca61b844f882db00720cb450e807b240a317636480e906a927c61968c5c93df263c37a86e90dc227bc30c8f2706221d4c78d815502a20b6c74b82b918ba303c1aa832b052e2c824f7c6e90dc21d3c0ab8750934f0cc4596498f8dd21b84182875313e2263c0aa8ee6931f27c437086e9060a1d443118625241e459477389ef0cba194c3648f43131e039c03d917d008e3ce42218e77082e269a4f8c6e10dd20c143a8860f0c4618943a9920f22ca1d9c32989f11a9a1b247a1921709fa487a90bc98f0cba194c90b807b22fa011c50889df1e72110c1c489a6a42f038c7308f430ece197420583f51a1e14d46794d4d8c4618944f7c767242e1d9c29a8541243627ba4f8c9f10dc21ba418287510c1e188c3a9920f22ca1d9c03480610a0e140c0a581511d5a3a5c9108d4d08c20dfc79584a5242f485c2978d889a9b1d9c2c3839d1e9e3ce46a684b11b8148863b38f43243f166c6f485351b2927c690786e10dd20c143a886250c461d9c6fd875322ca27c42978e1093e3288450f86530a0e484490284790d9127be4f889ef00f535362b5856f1a9948764b5896924091f263e4878ea4371d9c23a84791a3214e46f4521989f21e4e02d8793105d485e6c48d950a7211c46795213a4261e4290ac82d242721cc40c498f9e86197401e803708123cac73083f3131d484650f8a2100f5483e37486530dc21864362834d0ea1483606f807aa41707cc1785209912e21448f6416d82ae01ea0b5c16d003e05aa8b2c7671bf245942988e0ea2cb1d9c6fc8a1d1436459429d8d2aa40f15bc6a851658dd2197432986e108e21b24361840b0452188c071807b0a0e07048b25205853a0a6c03d520384620cac18d5201826a050c25a51fd863647f428d436589220d941cb51ffa3de149c3318499092e08ec11c802aa3fb1fe43fe8838904b21ec41251dfa37631b434391dea3f703ac03d51f98ffa1fe2428c86510a146d632291b50fed47de1ca85ee911f223c3f887798ebe1de436b8316a3eb455c44145e58b6e17928f9c72b0d2e1dda8f8c0dd017547be32c86f70a4d47b61c485e0a3d7118422151e987b210128f3c3c300f547963c9805a8fd721cc3f5483190621fbe41d87eea3c717ac316478b8f161f528f0c6910eed46c642c8644910b0f8c8ec4771a3621dc23c3c7871109477e613854d187147763c588830ed51df63af877ca3b701cc41fc07703891e2634e877c8a1b150c61c45098f1220fa26cc50900ee1432269c4d90dda134a8ecc6a50cc50f861f283e1005546b61f191aca3af46e48eac75f0e561a5c3bc51d38b761a9c1ca87370bed474610f821b0ba9473e2dd85bf040521563c588550c8920de3c48836a39b221c41a51cb87be0f6c0154481890220d2427c84f112947262de85bf0055471e39685750eed47163438772a387449442f51c18d2246fe3af8778a37b16e438d86810ba946ee2a78c38a37346ac447484f90f6213a894d1290c8946de19d916a8bcb0e242f2482790a2219441351a58efe469413b51b590ca21628d9c29704d145468a8877ea2a705848a942738c72190c3598273083d46c63728520a35f122425947778ebe1dda8d6c4910a4146ae4488882a35321943ee51a78ebe08d413f877f234b1f744328896a3470bec02d87ed0f2721743c951a186ba0e628cfc04b0bce080a170c03b0436072c0f642d785ae1b9c17040a3806e0974051519d8922148a07ec0ff01fa1bf28cdc73b0259466601c8719023910b61dc842d08fd465e2d286c8897712ec26086fca32b00e40a7807aa327072c0f55191809a0d8c1ec8396a31f012c11c8202a31b1a0c33e862a886f10dc1b183968c5318a48c5839d073610ac1ae8404a3170edc1dc84048c5310dc31451898d4e461e1ec8662822b03ec08a5185842a0bd28c1c51f0cc5460607d814f022913361ee86628993133426486fca2ff0ee42158482a2fb01341de807aa2f742dc35690aea2f309848ba5177a2ea02943458268a2eb00dc05147c991021f22403c87f100d45ce236807aa2e30c7c0db87f38fe6221c3e0516f816206ca8b6c0e3014945ae3b286810e361dba8b4c30f22cf0c4403d51658b661d4c3a780e5061e0c448b1c3c700f54586436887b0fe9457e07c811aa2831d9c2c09140a2bb1d7c8a4913b0efd456e037850aa2b3122426f84b2a2af22443f844818f0e224a23dc47b00e612028aac5431b5544d633b9134a2a71d7c34f82350efa454689d831aa29f16e42e9514d8ece0f74293514b879a19123bac7650d0e0f743ba86e50a4d45263af815d065208c418d5147861a0b6a8a2c71522871d943b851338ece44ca8a0c3e30a4144fe3b384910b0a0f8c294513d8e1a19d4198876aa26f1d7c89e512f8ebe44dc3c58883225e1fcc3c38893227b1dec3be86cf0c661daa897c3190da244ba89dc8932273221c3f951378ebe1fc444783190dae1dea89ac099049944ce24883e30b0a1482898c2a3062d44be18d86390ed544b61e1862ea2570f8c2488528a253221c42b512786ba0edc38b837aa24b224444751238f122262314c363073d189e31380790c51) (ReplayFast.packedGroup 6 0x10ac2308467072a266450389e70a16292c1b6855f09be441a322c85b0dbe1a8c36186c50bde003c02e8013002a01b405e89ad072e269c5038a4b0ac6191414b823d0cc5269e27e83050ead262e8fc831692d71a8c2f8494b8e6613f43a7485b860a1cd43a84857807200ec80d90170bbe404a2e9c5b90ba51e7601b803b04e20c8419b895104d61d7c11689770efe0a8c4499139062d19164d6844b006e00ec01e83cb0cc219642e98a1b0b6a216c30786c104d623ec339869d0ebe24a4117864510ae221c449879c90b700f432c85d3143616d432a83cb0d3a1d7c362829711f624a4339822f0c8a216442d88651082225c409841d07021e7439885ee8f3b1a743af8a290f231cac3bf45d38e2e18642e940bd817a00dc01e865d081a1d9c3ce879113ee14cc4e647918ece152c3c8482d90ca21223cec999131614d43c8c9830a7226d23adc30505b9194e01f887f0f3a02d22c3c6970bc11576439879100b5116622c921300b502f62c386e10dd225ac4d386250ca61574364894b017a3b0c915860f0bf217043ad86f50d561cf47a18ee701aa20b43a68f1b027e0a7403d8503029605447568e97008200c47958f39074a459c14b81f11dea08448d147c980b61f240ed51678e1219bc2da82dd05b6075419085c70ed6211c43d88889e570e6c01486f50dd2080c178482d9e861b84374922b1dce035439e87531e960ec40a0859d08b22064439882d09f213dc25491670736009c1ae8f2b09463a5c0a78116a2cf12a43b3865d0ca63ce425784ab1d5a3d3c0a4807b01ba110c2c745878dc21ba44b589a70c4a194c2ae86c91d8648ac30786ab0e7a10447a18ee701aa161c3a98f4b028216748b6839d245203748b3516d9e863d2c1d884110de61ba425484f7105a21cc40c845b22da48a426b80dd029201ea8b6c3eb073246840118f2b07e645b473045879e86161c281807b01ba39dc9148419097e3d3a2c3cf4308221d9c1ce92291e72037420a807b1e9e141c2c3522b98ba303c3a94eff90521ec643f87b09dc3141c03d4c0f82a6303a761c6530cba011c02684431d861d3477092291dfd21ae443886b0db948a67a18f39082e39da77fc6f30092013437484d713463d2c2578f389dc30124756455d929602f44d3896b1dc21ba4370855d0ea61b0431291671e963c4437986e90092011c025804d1d5a39dc77f8f3909ae09d425789168f4f22043d34ee192d6252c4d380bd0aba0394074847908ea3b82913c3271655481e592832716653b862e08f4b1dce39841bf8f2b093e0fdc2cc8cf08abb1b042e087670e7a1d3490380c301ca03a423c846b08ea15741bf92271e9e3cac7738e6107ee16547708d0ca44f489c25f8f38a44f011478d8f111e563b9c10a80350746489609f91a2a44714bc770455d8ece15723d1c7e310761e8a903c74d0c4a3b0c03d815502a23b9c0c58e969e67361c2a58d0c9dc314e429a8cf09d87012c02486e90dea0bc26a6c0f1024915762c38f4f0aba35342aa85570ab2354a6a6cd4d1ace15a46e94d4d8ad615bc6a5455d8ece15746f98d550aea36fa2aec7671a9a37242ae8d5c9a9b157c2b18d48817b269c307862512d6194c6a686c9060a02f2748ce911d8634842998d9c9d8714ac2968cfa9d2337c468a853f1b2139c63f587de817b1ba437087530dea1d9c4f892211e6639c406f807b0a0605540a880bd1d2216547734e918ece38846f8856b1ba102f605e84331e9d02f606f8767017a161c0448ec31dc205cc7484f33a4422fa45fa852b17b539c637486e10ea61bd44f88e711dfe39dc13a8f109ce348843b386f30dd2197432982ed040600a4010802502e23ccc2c583991ce2136c9034f33a44211ac03d85030b123a9e1cd84489ce31d9c37986e90b160e647388ea71d86136c79981a915b22bfc1c48ab8a443141c90fc47900f54876388886d90f621b436e521b90e620b2907c87f0f39481e3b392071c1235dc2b48de6a40f483c9038dc6a41f15ac2ba8d5a9a9b353490752178e561a5c26b84d50aa60e043bf884f0bc1483e37486e124130c143a94d4d9a9a482490748278e5e12cc41385e0a41f1d9c7048dbd0a563882904c96b134e18946a68a4d0d82141c03d8dbd01c61d9c704865d081614cc69e4d4d934e1b0430786250bf2252c2da896b0ece19743298d4d0a0e13f4907921724361cb43ad865d0ca6011c0268a2b08861a5c3bf9209135d486e62e807b01c63b9c0c78e608f3322043cc521793d24812907c553241e15ac2b789e91aa201ec06e8444a41f154c4fc8dc700f615d406e84451ab535363b3920f1be227e46a6520f934e1d34307896b241e385490b8503029637442b5872b0d2e330c140875b0dea1ba414b8b7f17ea08c490591a4a42f2824902520f934e1ba437a874d13e235364b589a70d82189462e8f430b363b9a62ec155181f039c03d49f18092012c17849ef86560c9c46949a78dc21ba44c7c3050ea1252e4b586f10dd2194c37089ef1296186436286c30ba61d442ea822701d600f403d801b044e0c3414b81e8929725ac3298c5d1296089c31286c492d71ba432986e10c461b0c1e2874e929731744f7898f12d63534793829d129525ae62e89ef131e197c32986c9241e3c9c4a580e504da0c344b589a7181d25ae19389f092970c344a5916912d20c9c4a4494b92d6)) (q (ReplayFast.packedGroup 6 0x214a3f1c83b0fc51f4e41d87d28f0722043c147ff91021ffa3c0c87f0f011b7643886dc8f2f21bc36e479590d21b72247c81f091d016e3cb805a8f1f1e5402d478d8f1e016a3c2c78d00b500363c2800c8f071e0c00651518d3e1d7c0b0823522a11fe63fc87fd11361dda41ac57302ca0c6436d875f0636190c36b863f0eee224c44388350a351e263af8788862f1d8c18b431f8ec60c7a18cc76306310c763b1831c8a371d8428d45c78b6a171a2e4c5b50b91172e2da85caa453011c914514b8cfe452a8f8c04723e125ae2dd896a9403118450049458cfa2512895c67d225502f63b280bc86cb01341b251ad8ece46b28cdc0492335467e10e919e8147038c05151d18b7247428d0c04d234147163b291c4a38f1a748e3519d8ece467221bc04d086d464e10d9192a30300e48c0411580720452919c08322f1080e0258202873701341cd439f809a0e7a1ccc04d07310e5e0268396873b01341ce41eb807607aa292c7670a49148e3b385228a531d9c29445218ece1482293c7670a4d029e01b80a6814b00dc05241d38b7e074a1b3c5bd06cd046e01c811a822f00e408b40c1808e03022fbc5bb0bed457e01c915e825b012409640bf808e02fa05cc047017102ee02380ba815300dc054411980720462918c039023917562dc85d48bb316e42ec45f58b7617d22f9c5bb0be517c62dd85f08bdf16ec2f741e9807607a20f8c03b03e107b601d81ec83df00ec0f74379807a0de21bbc03d06ed0df601e837c86f700f41bd437f807a0dfa89ec75d2279175e2dc85d68bb716e42ed47738eca1dca3b7c7650edd1db63b2876c8ba719e42e951ef8ece47ba8e7c04b239d449e01e9126a45f09141208f82a45b15e43c847818f02003222cc3a508b1448e05c808b011a198a249c493092a00aa409c6970bc51dfe3af869d083e1dfc8918812a4571b8c375874ea453023405d5213a42615d42bd8ad8a4272ae42bc8d50a3ef19cc0ec8248a3bb1ccc35285bb0c1e47da3c8c69b0f2146d62df865b03da09aa8b0c5b50b6e388a8a5c29912390c1e183812905e1279e09489e6a177408c0b9907ca0671b943a94ea78d3e1a5c5fe475980460f9475347578eae1b7c3ac4ee18b6634562828ee092db25b467d85371a293e960a581490ea53d6628184d694031a941ec844493cf140c26949b58316063c7b149a9a0663e9420b902e93273eec7d2817b1eb1262e00b801902d125b62a6853b1b21251635284610d912476352846b0d911d6e8928842802b1d6c00a405d846a223a00ac01500ba00dc01d83210f3a27bc498833111ad1e7614b827080bb00f42e9879d0cea01744828949126208bc3848955111f1a7c3f8c75d111d01763ae803d0ba601744908969217a1fc44488883227901763ae81d900ba24241518231062e1fc444891b512251f764ac854b12bd01760ec800f00ce017405c8305002600ec03587dd2192080c1a18fca8fbb00ec7e79161068642ec13a90c08f171e2c3f8479d806e00ec3ce87dd11a60a5c13586570d9215244a284710aa224d23eec7dd0e1a1d7401e85d3119e235c47790bd0cde279a3eec03700760a5c1358fcb045a195c32d86c90fba152448e847110b3154448647dd8e6a1d7401e85d310b21f744b448598d3e1d742da866f131625b485e85490fee2804432847108ce21644c9914b1351262e337870d13151e764aa803d0ba6287c4808297136a3f2c2fc879d1459475e2da88430fca171c15f85f905e61d428dac7090cde16d442187e50b96129416151ab8e1219bc3b5c75d0ed542e62dd90b8a2db1fa43ecc8650fb1458601c803b2263432481382bb21dd44ae01b803d08e2103a883c6a508ce111a85ec235226142e6307873112d51f7634f803d0ba608d415183170fee1fe443287fd0fba226c8ea8a0f0c1e25ac80bcfcb03e60a0413b5015a0223dfc0bd9070a0271a9423386c89f97183c4fbc6a30d89223e3b591ab111d2046432881092f715ac3bb479d8cde16d4386875d006e00f44bd879d125a08d4151831707961fc444888430b8a0fb4206899c93cf47743f8498b8eba475c3b5479d92f624b411a82a3062e1a6c8da40158f3a27dc035805d002a183c0098203131624a40338037001e017401d834b068a25dc13880b911f60c8c85c90bd04ea3f2a4c5c03d0ba6286c1828039006e00ec1a5834504e20b5c47d81d912a1212642488650fd11e7649489e713ee00f42e98a1b0e2200543078a290bf216d405e830520261e741aa88fb064219cc1178a4b12ee171c3af82a31316212a809c7110b6a0a0414b88fb0ce608bc2e3884710f61f5c1248f43864625da79cc84710f61f5a4f3c92913ce27de4a8875b8e321d6a4f3c0150c1e28a401e85d3143602f40ec88fb052e1e7634d8011001e23140b38a4b0e561e742a985730af215ec4fb89e7225626b2795c6570d913b0e8b086dc9d2f160c2d8475b807200ec154875a8c8b07647774015802a00ec3228ef2934f081c77e48578d4a119c361464590b61c644a8803d0ba63a5c50d4015934e1914514885b0e3225444e6803d0ba6286c01c805d002a00ec036810f1d86405442b836d073226643528ef588c21b0a761c9511d2f076447d8297136b00dc01d86c50cae09aa4d3c64500ba004c03582028c8b216c4e686df007a174c50d806900da1a8c2f786c30c8a) (ReplayFast.packedGroup 6 0x40c37e53638102036405c536182961314096535f89464d760788110a6b7191c32a8408881f103c32684068f5b1fbc3d65359829a045a9abc6850ba94d561e38485231b1af435c86628f331e643ff809b06e608fc2e081f0a30f0ef42f5918d230e0e629a9c80f0f75111e251835906dd11062208446a6a303ac242511f80de1442887d10f223d4d3e0728482a69b048c00481f8a2e30ef41ce51218c8e19542054653900a1eba13ec6ad224108de03f865284670ecc356827704fa08cc11b80cb22e14d2e326866104d14b7634492dca6930fec2008662a68f08440198041026a47929a2c1070df94d0e15486fc839f073c0f653418ba218c2174c0fb022d0b8e17482e30df94cfe2e8837aa67b020c052533b86ba4694306837a85630ac4015531fa63e1e7a99cc08101b202ea3bcd12522ae1de299bc6f90dd60bc236cc7630da6214c3fb88970ef11b4e36986d9266b46fc999d13b062d4cc611081eca65f0f84981532d834604cc99080f50f3e1ed409251e7807a479a995c49109a94ca641e8742a64f3b0c43453258f2a21d2991c6d7062d426e06480c721354c8603f80b49f8303540658fc0a63f1ed4091531d8e7217da98dc3b11e7d3bee7978efb0bbe3d1a40fc0cb0c131e3c40f8608a6331cac8ea884f0b0d09ee11a827aa34b0edc8d25317907a225298ac25903d54c4e1bd8404a62300f401b8408a61f0544918530d82aa142c03981c4a6170384054530981b602fa983c6a7040217da982c7a70f654c0e3538662a603020c0b452ff8d3e1dda97ec67125994bee77f8126a5ef479497b52f98e4a1dea97bc82f09e94bd639a92baa5e7040409652e5845e4ac2927c303249d4ae6344876e90731cd495c4837907220dc8fc889925c94bc60378116a5df1a24976c33b0edd224634f8890a5d707542e352e98d4e1cdc1ca85eea5cf076438885c6a5cb1df43bd863f0dae0c7a971c6d70eed4b861938868a5bf1a7c3be524f8552493a96ec71d0edd4b6e2fc85c6a5b30c1438a8752a5af1c9c43652d58e3a4b4e19c876ea5a30cb48d552cf85520c0c16c52cd86da172a965c4c908854b261f08662a4a71c7c92951b9a3721dea95fc4fd257d4b1e39b86fca52f1a9c94b52c58e3e453a961c08100552fee34f8bfaa5831cc495d52bf8e664aea95ec4e309694aee38c92b9861a1d4a95bc1e70ba94ad62fc85f0a5670a04958c0b10d4209ea957c07900ea144a8a3c719228d107e1e980b10d42107a956c07100ea0712738ce71051d4aae0378484a553057418c527d891249f2953c1e7254b1a142ed52a38d060dea950c23106354a7e04580c0a53b02148ba529b83ba09a294cc3dd0a414a5e1ca843ea52b1bf41b08376a5271c4c4365291a2761dea947c5f9070217ba946c5f9251713743a05289a3721daa187c7150e621834340916b246e175419d8339061e4a1e0e781e8a50b0d741cb52838ed647d418c52818bee17bc10f863086e31ffc1b8527f86de201402d527d89c612ca93dc6810e361db293cc7030b8949de4408442a4eb20f42fc8740a4e742cc85684af209949c63af82a30eee49be4358892a4db0bcc16c526b811202e2934c715246e0f243a95267845618aa932c7030bfa1d0a3f1c7e30f1d498e0a78118a4c31fe441a525f85460c6292ec1d92245496e04480c0a4b342dc859873f2149495e2fe91fd8ce247f292ac45f0b5d494e0f382d8a34f469c89052518432082c409524f8e320b6a3c2c1270f621e128f8c08923e1493604480baa49719343b6524988be0f6421f524789ba1d5a922c2a3063d490e343876ca483037c05f523f8d0e1dba91ec4e9223948ee07481c4a47312fc28852378e2a1d4291ac2290c5548b614a829100f5488638284eb0e81485e3c787e3051d480e2bf91ff892214828fec36d0b8947b62748740a3af08d418f51b5834642d28d8c8250965110632a8440a21f436c2ef910ea34f43cc39f911ca34b0d741cd51778bfa1d028b8c7810f09459e2718740a2471c448eb50bd8ebe485a22cc04508b13d663ae91669a9b1d9c8ff4c0f8ec647f2139c6a104e522463af91a4910f1d8c8b84881808e448a43fc5b923691d6600b8758904f16dc413487b88ee488243cc03722ed21ce39791ec8ee31d9c3b848718d3e469a314c04d0c5121be3af922c902716dc40947918ebe1e42183c733060d21a63b190bc90cb01046a645878b6e161a3cec67f0f39218e1138c0e90bb1ccc7ac48458ec6480a08ec03702392106041816686371d8c18d45c58b6a17122f0c5b70bc1076e01981da86e300d41b8436f806a0dba04dc02f0135049e0208126824b010409241238082048a088c031022102ce01f80b2816b00fc05a40b7807e02da0fdc04303f507f602181fc83f3010c0fc4373806a0dca1c6c04507190e3e022838e871701141c5477b8ebe1dea2f1c5b70bc51ef644387bc9037221c422479591221e523dfc8910f7d200e42e88028fa321743e847cb90ba1f2a3f0c85d0fc11e8642e87a09017217440d480190ba202a3fec87310011f3e43987ce8f6b21cc3da47a990e61ea23edc7fd0fb51f163fe87c48f8721043e1485390ca46c2423c86510c520f643d88788fcf21ec3f3482390f6208a3fdc87b108d123e3fd848e90771fec41e48058ff62012419c7fb106520763fd881c901f1fec407481f9076))) (q (q (ReplayFast.packedGroup 6 0x13caa34c3b908560e5aa33c3c306f551961de839aa79707a49e581eca8c7055c3a683c90a1d518607080a4a8bf03848ba545d86ba0edc1bb545b845601eaa2cc1350432048c17d94578fde1ee29b2d3650259515617582ef0df9514e1dd8396a8a3020406c80a4a89f03e409648cd844a45f2465c8cd119601eaa26c08310f150b607d942ca897004400c807aa893003c00b807aa333466408b42cf81fa045a162c2cf058a1bf2a23c06f00e6144aa22c3c501d211f2a21c35f06f146668cc80fca8831ccc398839aa87f01141ac927ea87b11a468a52638596498aa1dc2cb2301021604280870cc520c61e2814b0986142a17ec4f910620bf2a1cc5d106f14cfe1e1933ea787086c9e15437882e02d2990c1a926410e361ac85df07194b760a592f2a44703648ba4435806e038403d4429885210d43314f3387460d641c58e9186de1ffc404433d867a4b72677d2231d223ccc2a0854519dd488e9118e9092db25b42a7853d0aa233baa1ac07500ee17ac317534187864d02a19c14b098604b23c7c78f0fa71fbc17a41fd8fa607f2a18c07300e20dec01481ec8997132c082812ca85f084417a542d82a2045a8adc07322b550ae11582230ba9502e21d924ca2c7120c23e867d0819394e075916285a300d41d691e4831b0b449f341779ca606340bb8e4aa65b12bc7544f1381124722776c0c726593a0e32d940a9cff39fc7768f13057a3a0aa0ec0c71cd94bb634486e325d9502e137933104d936863008da09a6304c4078812298b316ec62c940b06da34d462dc5fb1a61316630285fd1a5e0db46d54c578b7216ec62b8c5b0c0231624d3d41d134e3bc2a14c14102723a32a13c0810171394e75b81751ca5509601d803704dd500e32d86f90b7216fc371826d04d24f64a015423803e045a998c5b90b7e4cc2a10c1510a25507e1e0837aa8070b6c0f64e85828a03e408b4c63a806318a73fd41f1d0a0adc73f541f85720aec777541d8426083477447c983921f22a0dd41b031205dc73d541b9d0a05cc75b5419819a035472b4f0b9e16394c0c38e849e1706247855417802e017c05242cd859a384a785c18d1c8d3bf6a0b8f0b04123bf2a0bc217041a3bda9f6c3bb27d950563db8124a8273b6c0b98ebc9cf33a1c2578e78a823214c3fb831ca81f05e476051c38cce470aa06c14d2461502e2dc85bb1b6636b66d285fb1b59502667c8cf50bfa33caa03c137095a3bfe0928eff09e5501607d811aa80717ec6334f45818a4792709c5b90b7e3d12705d4031c16181470954038bfa18047065401a2ae1f929ffc01f01493b5e2e18ed6a7fb04cc09253fb808a010474f4d7f8b7216ec6bf85fd1af94fe637586f70b7616f426b84d508560e629fbcf511e921cfc78c53f58b36166479d53f38b7216fc11281eca7e33ca42518f48a7df16e42de837a90ff019c03880e501d621fa9f6c5bb0b7a12fc1cd53eb877e0de24f8c6eb0df227c29ecc03927b14fa61df837aa7cf053c91853e5912644e418c4e939dc605e40c593db1d8a3a4c0308114a7c7062c0c78e46a7b705e49ed47e38fc60a329f0d235246d4f7e072847ca7bb15d45594d4b8af6352a7a2c22303d93cc67688ecb057639f2752cf311e8a12bc75253db9d8a062c0c78e931cba4f6607d808323914f5e2dc85bb00ee01d431553d581d6120a9e9c6910e4a46fa95bc71f256d478e1de91e2a78f01049e38fb28f271e4c27953d18f1e1fbc8c253cf85764f3608c8fa6a7971a148a751e3843e478a9e4c35d06f5200e401882ea78f010c1768fd0a78b0f8c22253c3839607a29e0c0e322e94df62ed8225229d437e381937ca18f3e34863824321bd4efe07180eb08114ef633e847501c2102a9ddc67d08c2110c9b1840aa773036c93553b78d7e1aec33153b587ba14929d9c6cb06a61d5a9d8d16900f618943ab5371a6e221d296dc6cb03aa4b6a9d7c67b0ee54eb69448776a7574eac3ab85050a0e1b3690286cb8d9a191c36553ab88f2168423b91690ead4ea633e84710d8521ce2db8872a74f051c09653a58e2a490a9d1c88b108e1aba9d0c49109a14e7e1ca873709a125ee396897aa73b18143a051898b7646229cdc895107a1d029ccc71f03ce4e5e19b82d8a33b15fc8ce53958afe4a6243bc8770e814e4e8df863f062d4e4633d876ca71f182c35186c28b6313fc2d8538d844a07c29c5c3c306fd4e263068754a70f0e24413538584620c5a9c1c68725a9470e34887250c0a470c8df429584d209bc14a80a4a6f7117c8f44839907246ac196926d8a9e2eb25ecc897112a20b441e85c70e86075493648398a9219a4348854f0a7a15445ea8bd3175a2f445e0832d26de1dac5cf86ff0d9e1c045ec87350d060f744898915061a20e4283937b0ea218848f384730386102c2d780a10aa62c448ae8a62a6eb4dd444b53818f8606c29bfc1e70d0a09a240dc81b10c14ca69948894a6fb18142e24877903621da975c82d25d5219e3ed8866a6f71a0c202840d229e0394310861f00f54de6138826d03ba08ec01553778bf617129bac8470d614dce3768754a6e344943bb536f8e1a0c9c3b5536d82a2142a95bc685256d470e8e186aea6d7455470941038206052c09684bd05d64da2081c103020a4da63a587490df91eb607e935880af015c02c82f90f5a04429b3c39b072e46449815365820a) (ReplayFast.packedGroup 6 0xf7c049544f828a513a418c5a110614d061129340a8730f0ca1c54458b4e511243fc64910fd437e33390de9d07192474148738d3221ca9c7c679271d4c1e39c9306a62b088498a509b8196426a7e0c0d71f814946395925090271cac4094865826221922c3c72b0b0d52e610e8202823b053408e52238102488aa5bc14d05d14f1e01f93c6a7930edc9e454b587824fba953c71f254d4a161db9284817b192c05e51a1876e46828c9c03b232535761568d5c883f15c420f54b3a2ae0c5aa57d45d0bdd5296a578d9d294a2d5433994b1a4f63652a57cd9f0cde365433a8b550cd2366464b94a71b361c949cc8c3305460c9ca55c6330c724cd29ccc2a905fe4e62a53c6190e2e216aa52c66506761dcaa51c0b10d4215ec3bb88972352204413f8643084552861e4851282db089c0b6418d829e0632a41c37729060deaa4dc0e50151521e1e2850ea8f30ee4215839ca8db0f0ca36418d831a0b3aa20c7370be94b160f492c503d54eee38b85d4a72f17ac1cc533b81be10cc92653218ba207b22aec1430ab94c7e08b9231003e512c0f09174a35b038ca4b516581ba49aa893c1eb00524cfa88fc6470cae09a21afc35f06ed40de39984daa05f0ffca2e4e538452394a814c091011e198a7f9c0e9090937c607294789abb0aac0154abb8d4a0f6433e8662940f051c8b2480390060dba41fc67d14021f1606e88808f7b0aa49cb45698dca1bb43a9450987720e6221ac43515b62aec2b48ae8886b10d46a985711b9110d62bb856d1ab90bf699080f5263d066e039911e80af5214284819b1b0e36745e98d9f0d3e44341ee93bd158206e41a2834b069210d44a28d990cd21ef48998d7b261a526c39687c5275a43848779027222643fc82e870d042a050c078805705f91f161968c968f7b154c2bc91ad1af510d66cf869f15823504203857b0162056c0d987c511361df2203c5250a4e12442c6419b8a125214a51854f15e237c40cd85210922374420385791c41101e28494a32942153ca428df1277a066c29086e50df628242a68d21092e101c0a984350922526c6e891db206e3fcc24f84e3095e40a470e902f2676521a21ac54f021e314c1a282da83371424a5194850a9e37c49de854d1a4252842a9819b1c3a1c1471087250f7a16149dd8dd11c32138c34890390eee065425288951f32442441e83ff08691ef62a78e210aa61634248852702b6359434e8e1d0e4a2bc40dc877711321f0c0d980b117e910d688b90390e82065c35690ff06a243a20cdc509290a153c6f894a30b3e1424a51854f15e252146f885531c4252842a68d21295620fc6e8858d27763864348873502a601bc9de91db086a10c40cd837b0e2e1d4a0cdc1b90a9e1cb42a68d211412281ca209127081a02548ba8d4d02b65294629810f0eee224c3de819b064a330aa52c337249d449e2a7854d224e3482a20d033081a449e3458b7f22ba330a819c7670802020c8f78084886b52ac41f858d02a601bc8ed9033086a5234202840f0102191c2214435a3b652ac1bd87170e6a10d2819d441294a40cca46912726761d52819c0832066149a41fc153028e1d9c8ed84910b0a1ccc42e85270b3e0e64a56883f294d52b63078756a91b523420254ab9412167c203443582a61d4a203d1db255a071421a80e9080d526e0a3949b025a126429054a98e76135a203c40725474a8c20554a7a94e01cc07094a4a94f071403b83990b765294041917502ce1a2c9a2912708095296203840b0d064f22a51d4850a9e15346f883dd1a4152860aa81c500e6038407494850a9e15346f88d210816101c341859f06f514262a18508a917522c0d953778cce4ddaa4fc5bd0b7201dc1bd549d81b64932a4dc147292b132c97985268a131524284548b8f8622629dec14d022e0ba407f85268a1352140dc8d911596151c67d83dd06960d246de85670a1236d49de867d128a07146a281550d3a522c293815b292a1ddc392872b1b723f2c6d75495928a351444c87c3036602c45ed548b959636f42b386e50dda12443a98d850b1a522a2cfc023004e125c0b385268a130d14a428d910a8e33ec1ee8acb0ace1a443be8897113246a428487c317b6167c0e2807301b603a4070840b080e4484341868b27922d742218283045e4ac46a2459f959652146c881b900de05540a68147292a167c2cb9039032e43fa2cfc59f2936527482e91010b0a10ac6c284af21f152760c28197036240ec2c2842b1b0a12bc818549ba1f6065c81a549597b61aac5658d45107e02fc2289494a77719f43528461277610141ae918b07364e3c9e4549981c2525e0419174a92b02c47f2483f81d220fc24154858a625212a49cd872923153c6f8548f8cd24dba889c7012759024e04f823b012544362a8854f19e13f9e7f39113082e4432a46c68b22ea103aa45d23d1b71522635185eea90f1bb4372874e904f0e242fe8826a90b14f429b8d9ca337466c26586fc905f133c09644f7a3ca20bc27b519188824694a2e91910d4e1112a2bd45702454d160849344a9071a0c2ea548184a6198aa3fc03507564792a3ec3bb00f550de03f9436a8f710ec99c547987fe029235ec6bd0c6150be15d942e84e30554289426784ce193c1385477824e51d69a9838ea8e7009c99f547185660442a37c155086951b62e8862ca8d7007c8ba48039006)) (q (ReplayFast.packedGroup 6 0x46fa6b2c54f1c421c9438282b305520bfc6618bf515e21a7c11a815d292246fc44a88931132209441e91390f86452418f8b7f0db64e6470780431c3235946e884e30af2459c25985f90bfa0e0470a873929113596578815d17ea388439d91331ac946c68d88894ab1717f48b34d659aca562c0588871241606da8a7c679229d567e33f826aab3b1bec15883e70a515356a6994d50a41566e34e857b0eed56662fe8812a51b4ba4946939eab2f19fc13655958bfa4b9a447c32b046219d44474ad18ad62b423c0c71f0f020b72ac9c21527a153ae39484e30912209441e84b3251e459a2eac1e929d6175205dc0db01750ac615782b0ab2343fc881873f21dd563e05394e1010e149aac6d49b29f61b22ac5ce2115e215ec6b25589858e1bf2ac3c54d1a4156162a68d22ab031d9c248873b2b01560e01d803905bd560638e9342854f1a8c15354afa7a61d6ca9547c78c164ba23c0c1e503be080a153c60b295e453a152c2a7054a1e043e381da9b7f15e46df557f8d3a4572abec6a508c21b1a31dc75f0c7555ee34f91beaaef1a7c5fa55598e7225aa9eec4612ab2416a6a5cd4b0af24f726a5cd4b15a14e4e34886692511190630290df093e1d0231dc63b0dba21b48fc8895272518ee320863a9aab55dcabd857b0ae63552abdcdf30ae2359aabcd3d31be520de0b288372a191b4e34886d2aaef2bcc56e856f1565026e87f90f70946409a03ec07d018a026aa48d485292155d61e08512aae7008ca335571907e2512ab7c10105e141868598fe903464182ab6d1011fba06bc82e555788c2555a905c11f24154c4630586c6a2c701b401e803700ce458c988505b8cfa118482d556b88c20f642045569877e0dfaa92d4a107925492992c729264a459aab3c3c106fd559601e803b0bb54af624492bcaac7072c13555618cfa557e1ee840aaabb1d0424f85c4a5af16dc96b555b8de61bdc55d555787b21a9433e843f14024f24aab8408aab3488c2215557813e028405c5555810a029aa8ac40b2a2a1032aa9c6590df9554635385eeaa9f357437e551f8912547aaa6c3e30a494cae27e873326554dce3729372aa971b942934955821e2552aa4c7310bdd551e3508852aa8b10542f0449d8e82127486f5543809601342fb47d18cc209aa0fcc1f90fa21edaaa0c1cb04051a3e34786010e4e178aa9fcbab175e4ba45db550d82ca5432a8fc5b72a3d54f603793feaa7703f408d553987c616042925537a68a059aa9ac3e907ce357401581dd05b14b3e38c92ceaa6719cc2e2553189221bf2a97c15b0639459e3829166aa5b1ce42fa47458e0a1d12a95c36d21bd54a61bd840ea2cf1ca48b3552780ee549603a8630aa47199c30286ae90371a4c302866706da113c86f881b0d5d54860b08ae8aa3f1cbc43652b5a352211c13b86b103e64ad2a8ec6011c45546e1e08376aa131934330826e89370f64a844171893605c2a8cc03b006e099aa8bc023004e059aa88c3612a214af639492bcaa2b11b41bd5513a54e4adca88c3c306ed34ae33586671a55416e1ec840a899b19f426646778e6e25aa125c0990cee092a823c67710a53f0e7e19047035e429a7d6d51120b6069c7d65511834a068c7ed4fa39fde403c0d78fa29ed33df47ab81af1ed1543e0a782e8aa1b122c2b8950b87a6146aa84c45f0889541e71e95059c5217f471955038c0a38daa80c085014953fe9ca8168852b0a54041826ea9fb1e5442154fb81c602a2a7cc64729ef195420250058d0e4dea7fccff903164012a7ac6950d614df69be94eb06ed419e013811a903b02149e0405b80b6207422b50059ff205fc8334ff99ff205e480247458e52138c3a254f381ca525a93bc6570cb6198493b54f1829604b28b9d1730a4153be3008e2481230244041840a8bab18bc2ea54eba6fa01e41e194eaa9db474410154eb83d21752a74c66d0495126e011849aa9cf1d84245886aa6fb176c9be81e8a9cb1c943968d82a9c719f435283d9140210fc91193c90811538604180a6a5d71814381866726ea4f4c140889725d609a2a6fc29729bb19fc364529b84724a6aa6dc82d108e171c12086b0a9b317e435854d78cde1c242e354d587d200aaa69c49707ce1482a68c68b081947262dd89c1239145ce37b866285a311cc8b94043a6ea4f4c1428287112e0b448d48043007e09faa67d139063d0b469e98897105a437c44a883d26ea181439294b30e82050c16887ed230953363528581088952ce3029329a6524f4aa08c76328214dd6348866727a618149ba5017845e47da607c8830c7e52ca36ad017217118f62b981650efa1dec31f863d0daa303aa65c3bd072d522e34f857b0162522c3bb539589224e52a64c6950d3e36daa63c6710cce33da3b8c7730c9a1dc2a62d31727a5530e198822f050644f48fb87db11194a2694491bea43f11dc90f54c1a6de47d497052a985460c94954538585460c8c9c24da18c0a36828c3c21f230d4cbe2dd932ea17b16dc85e4803875a200aa1fc3a3287d500e3249402a22701bc17442fd83520bf2369c725222518ee31d86d2a4c315cc9304a078092281a3dec2ff0f7950de0659436871b0ebc1c654bf8a9244322cfc3e70b3d111e1d38446a6bf04dc9af52558b024952932c72724c952f61e0850ea8db0894a3654bb886649029cbc3bd272d4c8611293208127) (q (ReplayFast.packedGroup 6 0x44d2addc69308a21abaadccaff0c022c12adbc235062d548e34984512a4554be39b952eab6b0d741bc55b38d4a110aa8ec6910d5d2fc634e8bf0a5d75414975951cab63114469b53118d464c42964c6a525913bfe09b8efeab5f16d433895aa891f123c0064d6da02635b2ad6c3e30b0214a2ad5c7630d3e08d442955a582ba2b8a9cec703273953de33e847107920f04a7b93a8ab431c0c33885c6ab0b0c2c90f55818b0616a231ec835227618f2abfc5791b8d55e63008872aaa319ec809552f872a136a77ac6a50cfa3bd2925c5230a4a1b94925552ba9be1b14309921ea8c31a7ca3054e38c9a195436254db864a2e92a44c24f04b6198aa30c69d179950462fc86caa80311c436546118c221cdc35183910bdd4f9623885aea5cb0a0c9725325a9564a22969c339258f1c748a14cbf8b7632fa947d15710d1329e653876c8583043c19282c0a4af1a94ab846418e0a19026f6c0191bd946de33f86c4a2c71c141b68876a08f1a243b94f398c9a149a761c60529b5383633e8e0c9d171a8ca754e0d807a00dcab591629bdb018408c4deb80de0a7a6f4c1530389372e01e80370819359628984d69ac352249e94cbf89224b1a65dc3dd247e329e3728520893b12749e94c55821e3732626c02502cd31061928b4a98430f34357928f083921de302887721bd2fc61e6904696c71c1492b42b58a6e0ad2545c72523c118ee14b894486331184a7142b5863218ec15a8bf11516329c30294c522cd2a2e62a831917e21a443af82b50c762a2c6b28c2116c63102610c6050cce16d48b38c4d10fa0a8c41688472a56437c3578c2106d2112c3438cad87ba101262ac31917e21c9431d86050cce359438282a90e3a0ce45ec93d297e3331415a863b0b6a1c143b18bf115e6374c62a92a909121ca41518ec2989b1c14244932497e30ad418c863b0c0a199c6b2870505521c7417f833905b207542e3882d10fa459c6e942b59aca2a2c31d85c117e2313418c870527a60ad4ad2868906761a44975822d00862e82646d14922764f4a627c5bb0c4e3d42626ccc5063218ec30286670b8216d45458d650e0a2fc462a810f064a0a8c4248b810d122bcc5fb815d255208d434a87f7282220b442383cb2a56437c3578d2306d23116225840497e31cec154871d05fe0ce4ac082db05b24bb45f6ce8516f7464c1784aeb8cce0a0c97387e99e7247da31dc7050fd22dec65d8aeb1b9612243948e1117da313419282a30c752fb619e8d6495d71fa45bd8cbb1aca4bb45459581189a0c945754b7b8fd246dc6b24b6d8e72554252bc08328c11fa63f48a5719751fa63f48a5716f231341948aeb85463844392933517d91fa65458d6505521c7417f833905b60b6474287e916f2464c99b82f12b021c8c6e58aeb25223842545ccad0632295c6f48a8b188a37cc5b1c2b527a52a2e6b2833d0632295c6f486050cce35943828b6d06522a2c622810f054621260ec92e710920b0a545cde90c0a199c154871d05fe0ce416c81d50b8e210c892957894af49ec6b247e99aca1b76340871b25a50c666b286dd1ac21fa418c8a5706764ebc65f4a578632295c53cc54d18f5295e18c8cbf1aca0f7434387250b824ebc96a9243064230343728b2b03b2149c29086730aa6056c59583dd14ae32345458bb3045e1deca4588970fb2063c1264a578d4a11849ee93c908090c666b2831914ae0cf462782a3064a1c9499a8bf094af359419d93ae86333594382831916f60ca452b8c4f021e56842a68dcd090e34740ad914c94af1c7419c854d247e347218ccd65275e0c8418c8a5714f2153459e4b4b8d3a05742bd93e50eed29e608787050a9a37340ae8a9e94af359433d92d50ff3153461043199aca19ec3b686e5275e0c84392875f0b6a1c141ee85270a42056c2a98a79021e0a8c6e687f916c6122443687f506311fe68998b4b14ae1a743fc92a89b9b0a8c11881d9063a50041614a799aca19ec3b686e507ba148496a8725163e29e42a9915d0d3e2e824fbc6a30e7253aa3f4ccad1aca37b433d92d5188a043c36e8705064a1fa45b6833b1bda4ebc6b247e9854608c433981d905861fa441687d90b8e56548fb85f91bd60a044fb4d618dba37cc6628d650e0a386c33d92d518aa043c19282a3275e0cec5c0823103b2561416183dd24861f9437291572a5e149a36ecd651c1a0cecad595ad0dba32fc5bd87251ac237349488aec9ac344cc6b08aed1abf1a742bd915c8dbb359436e927b19751b766b2833906760c846b2867b24f61db45bc86e50dba0f742a68d188dbb3134151810f04621c943af87050e7a1484293855302b6501418e91f91abe13646e5848909c63a2c36e4d5fa266357cabf8aeaab5b359493d8de8ab57359493d8e10a66b1a7c11a9334a52345242bc92909c1b38346b255a9a052059aad3c15d27ca46faad2c6050cce1a4444b82b5108e2c7c5d095a385061ac215ac6050cce1c943828897112a1274416883d0b8e0ad43a14e0da2d64ebc70655a18646568224ec6050b6a1c943af8705112e2254416883d093a21b2966c671259a47f40ea85f9223e1b12ad0c2a304621c943af85b50dba47e418b46a18d42210aabbc31d2a8f455c4215489912644e49c246a18d420f3442a43d387a6551a6b2c54f1c421c946b28c5319862bc4a449491a2764aa2a44ce212aee) (ReplayFast.packedGroup 6 0xcdc9664c038a9e331a521c29725b62e5a51fc54f1b351f2e4498787011e06dc8d5854f036e1c641968c9e8f830e54a979297260e04ac1f0475b8ae615bc55b463f8efa1dec31f932287a708d41e946d78cfe0a5c19b958489c3153c6c74319aaae0c620dbc7190e3a06dc72143d188c20f64352867d011e1c7c37f86e30dc20da49e484430f8a1b1c2fc92df0eb654ca0dbc71d0e32336c38e871918061b9c36f8b0907a2379439685790ef622643e1815d036e32a46ba41b78e3a1c6437284e11c0e36e48a081b689c31c7438c8daa87a31c7438c84e107a22c246018db902ba14dc7039395226638746ba85670376522c8b786d7299e1f021e8c7190e3a2c246018db9148628fc04782b30dfe34ec2998e07191a35d410987ca879f18b436542138d3e1d7c2da872d091215e43bd915d112e225441695af10da1c3c8fe83d1079e084c1524c8d879a15ecad7889725bd2e5e33f911f0d911f2e8998de48c0f1d7c34e83cd10a61fdc44b92e3062d138638e871919b61c7438c8235180512e60f98890896b1f2c3f640f38e3203cc64f8c8d0e3203cc6d98691011e1c746dc866f0dfe2b241c3c32d02ba4a2436b9282846717ec57e40f38a9e03cc2a98d690e321c743728e0725323332103d4e1279202647c940f38e3203cc38e854f036f150c70e40f38e3a35a438c80f30a9e381a079c54f191a36b47168691011e199c38c871d05661bfc3728a3f14864a3471b92d51bca1cb48e38489112e225441691a9102220942a68d3b07ba4a648a68b0901e612e4259812109c2127c2e58c03294602c4972820708a61082079c15b0e321c7458491c7112e46a420880f306d2127c601925b01624b945cb868b080a16847f440f3870e0e048e388990f8622544128823112e211c40891a9105a1bfc04785b50e5a1d7c244886d0e321c745218a3f0d22199c36f85c50bf2181c2fa81b703e6129c25a8c0301e604c4058823304e609fa96ac7190e3a4e54666528d8bf647cc44b882d10a247f44398d3b272a37920dbc72d0bea07cc60194a3016212bc0db4e2d8dca450438c871d0a9e35d26d6c7190e3a153c71e4dab8a6e36e26d0c6a70e3e1c6437286df0b064e7c1ca84fb250135a638c871d0a6e35a241bc56f106d35a629e8db89a571a443be4cd38a6a3562664ccc90e3a1c64667cdb9199b153469d4cc98a9e1c64663c55119f1323638c868f8e3a1a3c7214bd5aa8a1aba347c54f1b75023e38c808f0e3e1a3c6d2408f8d1e1c7c64c8c8d0d1e1c7c5ea808f0dfe36a4196805c997b1b6c18f4c8d8d1e1c7c04786390c6636a464c8725237e224c89c832d063605745614bf98dfe1b949464a078a820ad2347c54f011f1c7c38c871d1c5a369c047825b8a860ad2047c71d0e3e2be438e871f1b4e023c29b8df8811f1b9465e858107c614a438f87190dce1b7c17f808f08ce1a94988843f22ca0224365816723c655ba047c71f0e3a1c647168da719920bfc5fc82351c621a7c3728cbd0b024a641f1852902ba1c9450e8a1b0dce1b8436f8e2927a634ac6468897112a224c5c491a910a2209489c831f0db6023c17881f304fe1a3c0558e230d4e44cc2248dd70702138c2bc84b2811f0cdca8b8e8502020b5c0b381dd03c2023c044808304b64de4323844508c6281c1aa425ba7a6225c423828104b61ac499792ea997b1c7438f8d6917f21c7c38c871d1c5a38c43928cc90d3a15ec3bb88990f86057437386df195302c443881b703e6047c17f82f08c83225c44a882d107a190264dc0d72b2531fe6d18db30bfa36aa608cda11b592ede6da8db90c0a369a597c6010bf638b2546d5dd19a249ecaee8cd119521a5460895e1197a19ec6638cd3151a326c3b9832106762cbc2a681d90ce631fc1ed8bb7012a4b7c11788970fb20932320c7250c8132a66548ccc996313f496a4ca999a62a34aee8cd11936153463f93a5199e1c945458897112a20b441e864124f6331a647c16b2bc92a3654695f3197a334c2bc857b0ae632a464787c9196157ce546856719a557c634895ef8af21cb43bb55ed887e57ae1dd839aabd302240b355e7852e565aa2dc3c728b557960af908aabc73fac0d19062a3c3157c39691e0abc3150c64d55df860a1cd43a955dd8a9e326aaedc7250eed4d360aa807b07760f1422047cfa2ce4c5c4bd47c989224502103c2070f911ed63da87cf2699576612e91acabaf1c543b655d5a15642cc2519010822b053408a55d38f560442ae8cb6b272a2ddaae4c3d908c21012acac01f00de0462ab5c67d2b914f0e8de93c30be153363399594989f16e462744cd8ece1332988c46729994bf633c93109c1b44ac7064cbf8ece32fa387c70f25f94cae2bf932aa5cf19f4ab551fd8e1e47f2695c6691a554b6633992e6a5ab1cd496c46958cf64b52119c69504652f663818bd89efb19f436249b5936a403c0ca8f7cab0b0d5436483092b090e4639b86a325d21b1436185ef053a0e4423e55cf878a11f2ae6c02504790f6e238840b081e44841ed94672751572e1ee8687194d572623886c8ab8f153461446358c6a4dbaae2c3231735570e2a7854d25a634f2ae0c5371b8d56fe29b8e08a6ff16ec35186c7010a0a5c9e046818d0255928b1cb0522c62be26f8c297066e4a9c0f3937f223e1e7411d8df129bd56f630585d6a26b127c816478b8f16))))) (q (q (q (ReplayFast.packedGroup 6 0x8d43bd8897105a46a48fe92b1168e03cc5a74121812206dc16282b500860c5438e808f065a0c8439286ff0dce1b7c10980f32ad65184351877704f6225c44c812110a21f0c179959906aa07cc0dc82f1023e05740d84213812206dc16282b500860c5438e808f065a0c8439286ff04260bcc1aa81b906520574189867f202651843bb8897113220b43e18ca903662f140588ce8862715345a34213812206dc16282b500860c5438e808f065a0c8437f86df024209ec351954305fe0d540e0831f04260ca45a34213862a1c7404782c5065a0acc37f8533065223f458a88f904260c4a18fc6a30cfe5464a95431396ea2c545b48c8d22662d3a13dc32101221c9438e82ff06aa2ff40dc832902ba2e34a45867f1ad9048639285fd0d2e4dc43a340ad8e3a03cc9ca8d5b01622fa2021c08f01220b1402184ef03ea0244162804309de0c5438e81b7056a0cb4184827b112a0c7c4128de102424af2021c3150e3a023c04882c5036e0ad419687250e3e1c6415986ff0dce1b7c18980ad00860bfc1848897112a20b4412827b063e2ffc6f092bd091212cc08f838105e207cc43880ab016235c435392810bde118c2fc844323fa0f6469b427b8612225441e80910e4a1c7c38e86ff2a0a1d02056c313062a1c740478091058a06dc15a832d0e4a1c7c38c86ff0dce1b7c9ba8a3305fe0c2444b8895105a46a44288825107a0f443138e332a0a56645b186970bc21d1c0f98d3704160bc408f8bff257a08d413d8de1256202b46b884590b06117c88c43d1865a1c740478091058a06dc15a831526ea0c2444a882505fe1c9437386df063e2ffc6f082351122482c95e4313862a1c740478091058a06dc15a832d0e4a1c7c37286df09ba138c18993751bc20c2444b831f105a2144719950523fa1a5c2f08d3707024e542688e030b0620dc6b84313865a024416284e30e3a1bfc159808f036e0ad40218de1062a1c943bd8897112a214441e831f1c6649949288312863f224c8e68897011e1c746d08bff1ae2543470193951a6e0f34ad7431391321f0c44b882d09c6378451b8a3309da1cfc8c291fd0fda34dc8f2939501a6032470181650365010e3928a8b0cce1a4424e94b32386225c1898215230a035c76180430fda1f8414643158e3a023c04882c5065a1c9415986ff1186231c18a83d116090c56196871d01220b140db82b50e4a1bfc535869f046a1ddc44b88951126208c8e6831f0db60c5425c8aa90cfa11c40798ab90b3a542c573459d87ba4e542028ad906d2138c0cb84a689730244392869f0eee225c41682c5011e1c7437f86df19522d8c38791fd14b62bfc12085f90d4612e42f8431fa27208d404887250ebe023c2da871d0dfe1b9443694e709120c7c5738ad902b64e542bf852915520f2cad744f18e4a17e42fe8b8d12d607cc58a823511210f460fa93752966470c27684ef19350b1604780910e4a0f44162832d09c10b16278809107a2023c594859d064217dc1628c9c8bef19bc54586910c0a225c416884721be535c35786b106d20fc40ea844b050231d49a5868b08090b161e881b7192e2a142ce832109e22ca4048808f0cde1c9437f867f052e0b1480981c31912566c5d680bf112e02c44168feb0b4a290a2cec091011e19bc39286ff275a1a7c5d644f181220f44047866f0e4a1bfc19a93ad0d3e2eb404883d1011e1c9419584e1a37246aa1e8c71d159632841e8871d01222d74392877b096f224c89c914887a31c7404889cb139e1c9404782b30dfe0f446da81f526ea52cc8e181430762326a1e8c71d0122328456581b71b3a1c9433f8bdb052e0bfc19b901306aa35140dc815d291507d63928a8b262e4e720dfc381294506de2a48543036e0c2444c87c3112644e444a883d104a225c4238811011e1c7c38c871d19420f440df8daf03ea1a8c3538db5176e351433395ba83eb08d404887250e3a1b7c0fa85f90be217bc0f9838110e2528c6a292e91b0a13a425b84b3035232f20fac2350d3e1c744e589cf01221c9415986ff0e861d04179814309e207d40f9889110e2085405693d083eb1c7404884e91b0a1b9c36f85f705e20e041ca811f1a8a02c4210859d036906fe0db8309112e225441e88990f86150c38e83d11396273c42880910e4a023c15986ff0dce1b7c2fe959924ca4c643a081f303ea0bcc0a183a705e2047c17a87ed23ca06fc05681b487a31c745ed43198e4a2a3466b86a329d617c42f78cab03e60e045de92e929463242184d2f9012106de2a4871d0a862b2a048c1b70a921c64048868e81e718ec2704091999203cc38c87cb061202443ad8d6307b211845be867d0e3e2fcc18c855307a210123adc7cb0f121c643e58cc9061202442bd8aee812303cc38c86e50122138440e855325321d6c6ac481d8e32350c0db877b0e5a353c9ca8cd289c311c433e871f0dc61b843528abb128a0a7493b93c9103a4b9a048d1c701e611c433e871f0e321b9437184e107ba4a649ca914d080a154c5f180910f22376c3518b97099913866b481b70e3213825cbc657047a1b0c01494668613332418480f308e219f438c8297066e537c16286cb172e195c32a86a3038609b4a36809f29190c2638c8a3f036d0b1638f87190dca1b8c37086df0cfe0a5ca8c8355058a0c241858b97223e487c23b86c52a8618b2654c67f052e) (ReplayFast.packedGroup 6 0x1b8c3708abb0086024438e84cd0d1a1a8c0db82b5140e35dc71d8c0505fe06d20dbc0430122023c38e86e5272a4a642a9854f1aee38ec0db8de6836b010c38e8b0d0162024439380ad0dce1b7c910856510fa21d442887bf0bc607cc178811f037606d213dc67d08e232b2103c54d1a7902b610380ad0aa209ea103c2d5011e09ec04885fd0086081c25c8db0840f0b541f6808f04f6024430285f9008613841038d9289c309ec02185350a5e367a16ac5f909c20b540218091011e18146db83ed1c0a14d413d44f1a1c6170c86044e187da09ec04780910bfa010c6ff85351b6112e62a08e1687db024404780430bfa0fb425c8db087db010c048808f0c0a1b7c2fc83ed0bde1a8c27043ed8122023c302804307da13866db84b98a9e09ea22cc72924f90fb638f93c907ba17e4370867d07da09ec021847108b215246cf4459940e024213dc09100861c746de827b04b50fb69bf840884f71c74048808f0c0a010c72085f90bfa38ec6de86a32752570a103c5350a82381416a82b4815b010c67e871d0a9e34f2021c3ed011e116433880430122081c2bd87250b6a1c740568c91179a09ec1e595ab112e55ea13dc6e504f6010c2a98520815b12e4056808f08b2010c2a9827b0dca02441038567056a15e438e921307c656b4a578de10d4a119c988843f0112059c080871f0e321b9c36f82ff05e245948f186ca88b3010c2a9827b0dca081c94c857b0af21c7467491331a110c663928458840f0fb418c8207015a0244392875f011e16d438e86ff155219c4270869d10360f348df8b05112e20b44298a93195208c452d44e184f61c748998ab88633010c2a986e5253209ea103c27b0086154c372820709e21c741038ad90a9602b2103c31904f602b402185530122023c38f871d0dca157c2ba82b52532081c8a08a96840f154c2af82b52532138c392836d0a96458c90986a308ce0f8cad694df087e081c52d431984f602b40218091011e1c7437283190aa613842fe91d5112e2254416883d16c6459c27844e18aa6138457f44f1a5322a6a1e8c32123550c6613d80ad0086154c37283d109c2010c2a980910632023a270d2990a962a8a25cd13304f50f4602185530122023c38e8aff063317f439286ff0dca1b7c1e8427b812202b4021827b0ab20ad42b585730ade154c392808f0e3a1bfc37286df06322ae446288c915b212e457f85fd07a10c66056853504f70c645338091015a010c2b382b50af615e404784e10cde0c642a987250dfe2f7c48c891b179609ec25cc6e509723682270c3190e3a2fa225cc4670f810c6618c80430aa60244392871d07da2b9c2bc857b2af6371c6ad8895107a2fe218cc0ad0a9e010c2a980910e4a023c38e86ff0dca1b7c5738dfd0af255ec2fe83191b8d12762fc82d484f72f9c2fe827b23a91166a62939c87db153c056c043015a159c2ac8abf008602b42af85630ace2ab48998abc815b010c2a980910e4a023c2da86e5097219bc05683ed08b21a7c8df88972b560f2c290445994c615e42bd8bcf22662f221f6c0ad093a010a056c043015a2f442b98a62815b0244392869f015a46fc02185730972023c33785b5112e145cad58a84815b010c18a84a9012212e4047866f0e4a16d437f8d87157e15ec22c957b112e2254416883d015a362c64a85fd263256ac2e283ed1e6512e638e8043097236442b98aca89731c740218acb0af215ec6c284b3a266351218cc3192631127654285790af6324c8998c8888b315cc2bd8d3e87a34c648ea831987022254268883d25150c5618a8abf0ad62af218ac5730af235e2189c6a5087d0b163e987b8842713ac15a41b789c6122441340438426010c04882c5011e1c741848cd70426010c162871d062632140db8537196d06de10980430e3a2a4c04881b7058a0ad4392808f0dca1b7c8a09395192232ac34e959b09c6122441388951d163342189c21300861c74549808f01220b1418481b7056a1c9437286df0a6632dc8a08c912b36225c44a882d16c647f42fc83188613190454542d58d464ea20dfc6a30cee17bc0f981be84f7225c44a882d107a5572109c54f058902b62c18bf880871c74056821314d6010c048872509c2023a109c04301221c9404784e106120244056815d008606dc16282b5112e224c4169139063620d48a4822d0c7209ec2a6808f0122181438e86ff04260b5458a8bc517fe11c4521427b811e1bfc8fe85c703aa084e38e86e505fe2fa458a8bc50d160cdc137914d013e0b5c0d9c0fb02cd06c619b8268815b010c04887250d3e08d43bb889322720c6c0ae808f0122010c392869f0eee224c3c391ab046a44e418d815b058a1c74372915115ce45342a68aa880870c54048872504f606c416280430e3a06dc15a832d042606e405683290ef622643e1815d0a6e522c0d98b75169e02ac090c3e3262102b60d88213037202440db82c5056a010c0d8867f20261bfc04783150e4a09ec3bd8897105a32a444c87c30242138c38e832d02ba14dca4581b319d202b46a8427b83620244162812109c6137402183150e3a023c0db82b5065a0c8439286e50dbe084c0dc81c112562f94194815d162a0c7c13d8ea70bfa1ddc85e8899023e4e02109c32105fe0d52090c12103630ca4021829705020c5438e808f01220b140db82b5065a1c9436f84f1162a)) (q (ReplayFast.packedGroup 6 0xb6a411cb970df216e42df86e3066e178c5f141b797922e5c2dd85b90c4e2f1441886490dc631c49768b25182e208c3b7823106423a141a28a7f174e06dc14187f71d023b3c3ec818729d12f8e74282dc97bb1b8c42d8c4e979b38c40ec8b9a978b2f745e48bcd172e17e45e286eb0b7216ec3718753079218ac11286f90dc63c647798e851eb23a5415d8bdf8a9e30f25eec5b90a9e36a25e6cbc517971b8c42d4bc5978a20c25e4c831060a2f165b48c4e972f2df499b4b919d02128c7814b8d9de63c6415d8e9496fb087c8e74b758b7216ec03980710c552da62dd8b690c0a17ec71c4b698b7216eca778e2e969f1ab47874b478b7216fc12b822103d50afe1518711046207648fb916d057d2c0e32c85b90c9216f41df8aef88160df2418c5bb1c6a1bac32886590df216e42de86e31606189c9eb8305180233645838b470ea60bc41e4862b00e22d3c5b4812b1bc651945778d73088620c42244b69960e194432c812d26c250cc27e84491c3635cc05885651cdd2d3e58380bf017249ac00f812d286613f489f8e1b1c0a156c0b28ec096072c0c2dc8e2b147616ec71a8b4f060a0bfc26685fd1d252d8e0808f12969f16e471585bb1c6a1bac3718751099a17f47a84b03868a2c0a5a3c6eb0b7216ec3718627043e1d4c58ac3c90c552c0e0dc8b030b7238ac37c86e3162a33642668b470bf22d3c9768e410cde1c245b182d903aa171c3fd888925a12d8e9f98c6b1d06047473f4b4f8bf216e471585bf172a178c33992cf18d61c4473f82a3064604344244b4783722c0c58a84cd0dd61b8c3a84b1599b216e471585bb1c6a1924371873d0bfa189c790876f065a3902581c5b91c5616ec71a865b0c920c1417f8627099a384c63585fd1de23b8c0ec834f06a609a45ca4aef8b7616f420880b107120e7c7354aeba88e2a8e1e28482940f281c25c4a67845e2baa521c3c70a2d28fe6378c5f0bfa319251bcc71021e36f2519cdb71b7618146d44a07856a367a4ebc9d720e2060c7bf49d782f2063c7bb491b923640440c78f649237062c48d49d3878a48324e7c549290a150c6c849cba12e3dfc121909c92d70ad425c491b832a3dfa48cc10f03b24072014c02904020e6247ec039006e00ec80e8f83030e425a47cc59b0b32445a466c6230c4a01ea462c45f088122667f2841b2215224688d9111082e3faa43bc4912531214e03280610a152116352804d008e0f648f548378e4e45da41ac69d2bb5209e03080650a1d208e182873524d24f8240ec60f2a91206e01d88cc9027047c99584cc8fe3043c7b247e18092013426d47d3a2662ad23e5d44f249d161e2c38a8c8f871a2c9bd47bf8ef644ec8eb475b895612bc831442d814a02a433f8084884b0ee4216847f084a198a3a3c04d28f91c7e330864f1b95133626685431b651c7619492a0899b133425c470f865608c4357c69f0bdd13362668e010d5e14ec69a46af8d5e2e443878e3d0e330cec8e246af899a380466a86af0e3234d42668e010a6636ca38cc329099a38040b09383248649ec6338db30dfe3154713470f899a14f470046af8a7a38f2266c6af16061c3c71e8e3f0aa615fc6ef872d0b0235bc34e91c7112644e466a915d25521332357c6af1c7a1c3e2a78db28d5f572c6d9854d1a691676196912e899b2e4419e8c66897328fc70e86af0b3a12e46f78e1f19822bbc954913b09991b6e8ea884f10251abe68f854d1b351a3e1dc839a8cef1b443b544e18e5e1382320c0430ece19641f4954e8c771d9caa985288bef4e1489d91c68be3122c949431b846a0c6a28bc5bb0b7218b2266c5170af615e42668d628bdf1fc42f786d1266517be8df86cf0fe11796334876a8bc708940f545e1810a028a2ced38318a1146e82e81a31fb9145e3be869f17e5138634c85e4899b44cc6e744b98a6e366a1f6c713021e0b0a1ebc08300550f563b3953087a70cec82342dfa9564c94607876a854b010c01d803905b9063602182d9031a0b7a103c699104d03ce7ec905903464292056c5fd10e5024624681650a35023e195884523ea46aa021c0910086081c67e808f0e3a36f4337875d015a16d437f82a507aa46ac445882d0b8a0da46518bdd07ae367c079827b1a8e0f4c6c943d78122010c38e85491b790a9604880430e3a36f415283d5865a328a152c091008636dc047871d1b7a19bc3ae89d713a602b42da82b32356222c441882d108e455ca6b84b91b26328c5ee8161046a0fb4a648853063a1ac41ea83d7050a0a9225cc0430122081c67e83dd011e1c746de866f015a1bfc8d5888b105a17141b488471b6e2f741f694c916be1abc3458c4487db5324ad1425b8e5247b2103c0430e3a02442a88dbc836f08bc0ae8329063506d61ee8cad081a11cca4b40918086153c38e95bf0122096c0db808f0e3a06d4021854f1c82199c05680910dfe1b949ca91411bce35dc271872922ce1a4c43b887d06d2211c35886af089632b43458c0505062e6a0dbc08f0e3a06d4021854f1c8202443728d3d0a7e206c15a91411aed06d62a780430e3a081c04881b7036a0da413d825a85ab19f420241b58122096c0db81b50cc2195c33e80ad00860244047871d0dfe11c49ca840b0a9e379cab5916704a221f45cd882d2a6506de021871d036e153c70441b78a6a1c7402195be836b153c38e80432b7e) (ReplayFast.packedGroup 6 0x1bac2dc85bb0dc611c42d3862724ce1d4a581c5b90b762c0a2aec3a70ab92c0e360923487431964324840b18bd08de0558f290ca2196437b83a116063abc5ef86451db6032c29394b51dba165c1d88c6507d608dc2218ed9082e115c40a920f286e05740af8c8a846f032c05586510cb216ec8d091a50822111422b84cf102a2f1c11b4c658c8a3b6c05586510cb216e42de837900e60edc05484431db24bb46324bdf9d5e060c7264b039e522f7c5814c67a7ee13345a7cf51169e3d02632c41718c92f7e0558f290ca219642dd80e10c8a2f7c8d091a5088a160ca4f81c497bf0e8479494b50dee19642938bdf0cb2191432880ab088619243718c050eda48ac633834927ed319e6ba853d1ab131966328ce90a7a338a632c53b0aa2356a5efc6451e8216ec20891a1082e3aec0c2817f1e3a3a1c0a68bdf27dd06de32885b90c9216ec31381b70d912f7ea5a8f2f0c8a1bac32886490dc60f0c79a811716d2007c3aa8f1501461cfc5ef8f0498bf16e42de837c8c8b16e42de83bf0c892c0e58193ee89573a9462f84ab095a3a7a62fcf2f09623a8a62ac14725e53146024810107ad0e8679483a1188b0efc9f74c179cfa06547264b9982aa07121d0cf290b723b949e483a127de019458183d702023aaa1d0c6590ca202ac22186eb0dee16e42de811f27de0df4a5a83a123b60fac26b859117323cdc7a080cb082e115c40c921b1e9204dc25784f30a9e3542607c0e1038930162dc85bd28cd30069f78077022d14ce299854b15cd2ff637586f717f3012402684d697e7011c9614be984160be25f3c5b90b76382a5f1d42322e92f160238bc48d1f16ec2de868e87af16fc2de803707ad2f7e36386ad09992df609d942e85eb0aec17a44b584561d3452141db85f212d40ed48238ca219244118b7d0d892f7610f8a42979b17f42fd84cc978f2f1c0ce819f1cc52f1e74d81a91ccd2f1601c85bf0b7a022407d802a974f0574a904b9b973631c41968c1697370ccc1928cde94cf299c66f95c518e12e662dc85bd0dc6490c1be4b9197223b625cbcb97076a0ecc79d4b97a6363d1a5c8cecd0bbe3b8a5c7c5bb0b7a0e6c2c2839897032e046cf854f1c412e062a485431b792da616593e6968f3d4479485c31de52cce4188ee2964b2e44784408f95f6023a58bd2d92a8e4e12536d44922e90d1e1e481b6857f08ac52141b78452145a047c08f057e08ac0db86510c920c1452183470d910afe04781b7057e28fe3288649069a1b1215fc08f057e06dc2dc8f21147e384c7788a6d14ce2f346384a6794ce481a536c65b0c9246ca533c3310656305a51fc2ff011d28b69f88e9493e33a6473281a31d5d223610f82028bc70f2428b43d1843a473a047c3d1068a023a1e8c08f0bc606dc37c86e307a20b741a18a2d173121fe10882151dd50f461e8823f147d208e2dd85bf11190f4604785e30dc60f4441181b70df21b8c43f8b2505ba0d0c5cc8b97289e12a42a4853d0aa22e04ae88b4890ff1b8c3de8bde904731c43de8b9a87a3178c0db86510cb6192415983d119be2e6c14b826b17322e5c8af8f3129be3014586882310fe05742338471267235dc99e80b11cc9223614d820287a3178c0db865114ce0a5c5cc94df07a20acc0db8b9722be3cc453681bb17ee11c42a88bc687a3196c32485e3036e0a5c1358037057e0f4415981b71d262e5c8af8f31152a06ec6628471190e152c65143d18cb619242f181b7052e09ac01b82b313e20afc2dc85bb0b7e16f497087f723f2214444683d11c4a1544696809f08c23a4c0158d6b172e04ac4398dd887a30f440474a67856628fe19f808f8bc606dc37c86e305b2023c51b8297147e2e9c5924a3f836e023c14b85e314ce1b8c2f186f905b231c460b832b1e49023e32d86e30bc61be416c85b90c9209a451f8a6718e2317c60b8a7f02ba023a533c5b9162e337c5e68a66962f16e489e833111063bbc8ab81d9270a332a51fcb8b17362c9458b8b330cde53022f1c1b70ca219242f1933127e61b122f1c1b70b7216fc51f81b70ca2192436285e30df21b8c16d8a2d9d0a2e5a2f1c1b70ca216e432485bf168e0cdc2f186c4943f0cdc1aa42bf8dc617e442d82be8c8b0ffc1bc42bf8bf206dc32886490d8a16e43228e2f143e0afc2fc8b69036d191615f85f9036e16ec5168bc50c8a38e45b4cbdd27ed28fe110829703d5191615f8bc516d217f40db86f90b7216ec2df86e305360a5c0f58b8f0686337416c832b0c8a28fa5eeca37029627c43288649240a0f143614b998ca219243624a2d945a17f45234b8f973217f45c74bcba27a4dbc59942bf857e2f162fc8649036e194436242bf85e62da40db85b90b760a045e282ff069a0a5c51f82bf17160cc479242bf979617f454682bf171d2f2e5cc8cdd057f0cc415f4bc99b6217f46dd4bc58bf22f2a5b4c6e30bf216e471885bb1c7617f442d8e42946f16ec2df94b9266d20c676b8eca836f1b8c41881b70bf2216c5b441b79ea206dc1598bc9178a20c45cb93f3146e2e9e8af8e7e94cf0c8c7774a378b7616e43138321068a1bac371875305664fcc8af8f3114ce13f496e8afb19be2c3451b815d1cf52bee32486e30ed9299e2dc882325da2bec0dd8e1117ee299c5c04afb94da2bec5338a5c90472c340dd8e20836f2f740db8bc90df22e5c37188231d0a))) (q (q (ReplayFast.packedGroup 6 0x45c5b482690032007c11382d10149025e375800d00a2014c03f85a50dee169c32c852115a6135c2d2808f0b4e013c18a8f4c80ff4bb402b405395f6003402b800900a2526c0619175002e488c006803708da218c73a80c91e1d01460068009018608dc1b486590dee1924202930b267a4bb4293896c809f08dc1b48a2c801b00240a28097028a00240858eaf01ea0034061801f009e3b3c06480b91ccd013e00f8eaf014610ea006c1451d5e002401b80c30b7216fc0288e67019201fc7679315172e3b2c1e8800d009a1a3c1dc8c450bbd003611b81451db20d64771804f00a600d47668b91039200343c1880f0f9a0e3405781fa821700240a2823706d216e42dd85bf03fa3b6c08583d700a2012c0268e6701923b3c98a8b9716662e44508410b828a002407d810b1cce03241cf8ece821708dc0a281fd1db603ec73e84a50dee042c3758659085e4cec76c8edf0a42136c258853d1af10e7e73e95d9032e3b4a0fec14501860e7a085c1450186042c0fe8edb073f032c9358e6683fb0024061810b292e4bb40a2823706d21be42dc86e303fa03ec73e84a5101a369c0cb8ed304c22ccc25a82dd1e6230ea0fec1450b760f5c0288065009601345158e67172203245818ece821700240a2823706d216e432485bf0dc607f408580511cce03247679315172e2ccc3b68eaf178e16e457c41b188561422085c1fd028a3abc00480c3046e0da432c86f70cb61be4324801f021645d497685270946203498783c5073e2ccc58181b0901b08dc76e85df093e1a3c6c284af1db1128e0a2801f018645d4130843b830a3b4a1cfc5b91bf214c428c8e0f0b423b7a0fec1450012025e76d80cb1802399a028c0370b7e16f45f940099cbe033c1cf843b0946177c34780091e0a3a740678f09095e051476780c313ca033c0628e69018608dc1b48e81164a05ec04b8eb31e661044926400987a228dc2518b970876177c347814500a20154029823715360d4c76e8ecd17223b641ac84af071e51dc406800903f92a6e51b814506a63a6a2efc6eb0dee2d8c26b44a39cbe033c06881451db6177c783443b873e030c5cc81451dc90e7e72f80cf018a03440a2823706d2196432485bb073e10ec25185a70d1e168474d8ecf1db23b7c5cb83d109620fdc5c8840d1a05128e0688f4088773d0437586f70b4e1684733842f09b50e7e72f80d10dd61bdc1cf84d709aa160c2848f40873f397c0678145046e0e7c2518c8919522a6c21d8e9a995308dc2dd8edd1e1216945cb83d109563bec1fb8d02991308dc1b48bc58cb219242064a9b8b22033c0a2805100aa08dc2dc85bb15363b3c76c8b9707a20d642578b91071e340c6ea880706da20a42794a9b846e10ee2d284ab0875128e1cf8e5f01a208dc1b486590c9210247508f2d1e7612bc79d823708770fdc24f8cec873f164472f80c501a2015411b83690cb219242dd85bd0d1e51941cf84091d4239b479d8f3f08763cf42568a9b1d7a2f1474484a319512b4e2d38c88953712b411b85b901ea06ac77f8ad306da2a6a644c68f16c70ee49fc49e5829a07122efc353146d051602a8237019a031c4f28c89283239145cb83d11cba39442178e5506b2177c0a28e491992392c07a819d16c6331c1c7935327f9331e2178e55095212c42578e5b1cb216841e2936c96c7322406681451c920154a0c80c71c8a27941e88e51172e39742178e550bbe3324725819d198e08dc1ac80470186391c5b184af1cb20f146224cc9846e10bc72a8359178a4cec7238e5b034a12c45b1d47510c905160668c8913ca50645cb8e5d018e39141e88e51085e39542ef8cc7008e2d8c0a24cc7846e16e42dd803b1992283a0a2cc89019a27940638e4507a23944a0c8b971cba10bc72a85df008e08dc37586f70b7216ec7258cc700720514a2794bb09a2396c4e981a104422bd4664c5c31c9d331e0668c891c9605cc7234c89818e300473a4c4582da28da217c42f0a1316ec2de85089803020406180b8972f0f1c5814aef86b20e2a0fcc1f9024527960698f0e934f062c0bc8e8127b23aca322c3a523c90ea61d491e4846f3ca4a5a82368bff16e42df8efd262a269a11bcf29188a08da1d0c22b23cd08de79485b90b7a192411b865915dd08de11b8f290c8a0e8406a80d319123c1c04080a303223c7a1d0cf2918024fbc03980650b724f241d08645046e00f49ed85ff02f2062c73d45ff998250a437b8b9727ea1bac2dc85bb18a2525c26b93fb25da331c654854f1bae37744f285ff0bfa13da663ccc1031639e2660c18b1d1932a637586e31afe1d3c6c14c0199520ba46004cbd8b7216ec3028601142130066549231180208dc1658c6182f232f2600ccc107423ca432286510df216e432485bf0dc63184363931518020b62630c23702f208dc37583a10dc61d5479486451d8a3af46308191099a3adc3568eb31803028c00f8c00998332a49184cbd83223ada654d49f1e51326e388884899270ec422b921509e532362578792991704fc78b4c8981aa5072638cd970bfa3652631cf47265a3cd2630cebf1d8a1cfc75a4c578b76315c6318bcd0c0a3182602c54f2b810e866028f28846f08dc1d08ee498d708ac8ca43a19e5231ac73a80db284e0e82631c5bb18c6315a5f3cbe7097131ae6228f2898cb3cfc20b8f3498bf10442b18d5497bf) (ReplayFast.packedGroup 6 0x3c033803b00d6005414f90c0802b017400a8a410022003c51a868f0d3e00dc01d803d26ea4f4c50d88970d0a211c2eb85f90d621ad4335844b133225dc20488592a1100560098039007600540e4901c802b1a3c033800f00d6005414f805d146a0f5c50d866700221a7c39a8977046a0b3443486d90ef21cac3fb91f910be28a495a889b0d661a9c69584131359072615c802d860a072200ac011002600ec8604011802601740078a350d1e1a7c140828311f654641908977046a0a8c16687790d9e1f9400882c2802701740078a3511421a3c34f8039005a00f40098281050a0a0c14388fb2a320c8419b897712a208d442c82a3059a1de452086cf0fca0f5c50d89cd021e0b04816836b068a4894808401380ba004c02e868f002a08d44bb401580ba003c51a8277002a23ec1eb8a1b0cce00e401e831507de217c42a85c3205a0af415d90f7069a43c21f7c68f0d3e017418289770ef20adc0e4431580ba003c51a8277002a23ec1eb8a1b0cce1a3c34f8039007600f481084f1057a1ac44bb877910bd005613b805d001e28d4347869f0ebe019c01b803d00d608fc117866d03b20a7c50d90e31f123c3438b801510c621844cc83ef225109de02e8039006e290413b90211f12176447d824721c207ec4a882bb21ba0c544e645d980ba2904467951884ef01740078a3504ee4dd450d427780ce003c035829f0e4a017451a868f007600f434292a70bb6175c4a886ff0bf225dc16682b72651005601d803d2aca176433294d8802707ec4a8400f80ba00e401b80150026003c0fd8951101a090c3f889cc8023043c4e6400f8026005401c80370d2a09dc40682431f1e3d9400782bb06823e2a007c0370022003c49888a702ce05747bb480d802a004c3f4c277007643243cec34511f909de01b803b245d072601c803b218a0af4811401380260c849d780130642017413b81c912a109de02e80131e860052009c68f0d5601740fd801312a209dc3f48a410e4a0b344bb43158072043c1a69020859b0a8c99a427780ba004c0fd8951002a00ec0ec827721820d4447e427780764322009c68f0d3e005411781fb03fa01740098949071a4e1415187f7266a46a4392872b04ee285c4068a0e80271d7c347869f002a08bc0fd8037007600f43398013120a0b340ec83151f060fbc86542cd8d1e08bc34f89310f3a092a009c013001e005411f875f0d1e1a7c11781fb0cf608f43b28037007a1e149738909126225041669152921319cc01b803b007a076418a90c11de60f2c9db8408920b1a3c117869f126a25648fb879d8ef21f5200ac05d002a4ebc01b803b0f3a23ea46dc67b0dab1c543b7401580ba1b5447d867f11b6005452048db80ba233e4bb88598e4a0c84347805d266a0a8c19b89508dab0cec34a867b06421a3c34f88d311ae08d41518869266a1fdc392872b235223d436a88f08d1f1a3c02e892906720724347c90510b2241401c868f1226043c813468f920a017449488db119e1a3c48948db80ba0cec4944859864a24223eec33b2a311c7e38a92ee8d1f07f4569892080bb1f7442c88db0cd21a3c38f81fb127a017446b493d8e3e1f7446d8669127a243c4af896907ba14d44b149698fba1a2c6e5493d83f6153c49e490f864e1aba38fc71f03f6241238fc8db1212523c44588470fba1a3c46786690d2200dc01e871f05021acc225840e8e3f1a2c01b803b0e3e09aa347c8db0cd21a443478909111f0cac11885ee8d1f1f7442c88db0cd21a4401d803d111e0a0c0fd89310d1e530c4458969108e1a0ca6c85d690b31bfc385870910c626ea3eec85911b619a43ee890d865a1aba471c72d166501764f7805c91b715442a7890f03f6270c4c188e311b62434337893d122626ec59289bf23aa224c89c92e112bd243649e803700761c344e3890d11261e1c3b583212a1238324e3c7690e4a271a40ec6a31039270e2a789c2938f236c00a89c68d5f08d4357490f83f6243c2a78b631226223c4af4b638e021c344a7490f8a9e243c4e14b338abe1dda487c769002a19f44c1490d806e00f4abd91bf121a1a74973890e964b00ec01e95bc91b719f433f88da96070c143ab463fa2ae44942b3863e95a700e401d89189537225c423951c939f010c1868750927323ec0fe88ee90c700ec01e86830bb5215634886b0901f19ecaeb43d7807600f41eb480d83e642e23f4c03d1436174c51a47cd8d2219a49d647858d0e00dc01e83dd08191e0e19c81c88d1f44f43b5832b12611a0602087848a13158c41a44b58b6a4872255c245217d128e0d681a9209510ee7e381ab1f5510be4ea854d274a26721ebc71725490f461b680991f090e7e1c491ae871b25a40fe8976862b16d442a87d523ed0b3649c856f12810a9696c83230fd109a639d804305520f520fec71b0d0107ee15482ff0549072602182a92b05042e08588b30aea22ba085c5790af6268a04bc0970ae615ec4d24097915e15bc45a4053876e56d2028c02f007e3d12006d30f00860b3a004ceab0cb21bdc32486e3001a0144029800915a616943b685a70a4212ac04b83c717be25b204bc6e30dee1bac3a984d727ee30146c140098012014404b949b018645d432890330c921b8c3b6807e812f4bb402b800c80ff273ca42949280a7014c006815300a2002401b80c30cb6192403f8097059a)) (q (ReplayFast.packedGroup 6 0x27fc278916b128e0c8416689668d1317ec9bb8369080a26348fe89b889970de4296804d008e11042c483e30826007403285490d121014265854313a11a262a386888d1f1a3c51544cb89961c6c1bd468f8a8227022edc379085e013402384130bb6247c3478a090e1626e2347c6d10d9e1bfc3b78321266a259a2edc04d008e0de4220842f0a5a16242ec83e308861a3420985db0a92151c36886cf0dfe266c3b783212b4e256a2edc6ff0996150c2a489d089970de40268047088214b42c483e30826102c91f833b0995176645b8543116114b61bc91330a5a27b429b89b88a5b0de4899852d0aaf155c297852b13a1155e4db854113f114b61bc8047009a104c030804900ca1762217c379141a10bc899853113f910be50685570bb614b432a8047009a0de4209842f133e10143538a2f0d4a28f4506806100be018c03285970b361a3c524912d0a2218040e290b08d1f013402383790826575a2edc52d0caa011c0268379082610bc4cf84050d4a1a9caeb89eb145e28f4506806100c60194524912d0a22180427491148a5b2834023804d06f2110c1ec83e3133e14b44fe45d9abae1db436f86e51ac9104e323864d08850de61bc8a0d0826155e526854113b1104e1bc8a0d0826151c4cf44138826017c00b85d90d0e45acaaf833b22e910be2a38a0c86f3155c209837907ba176a1bcc379085e1a262a189868bb7017c00b801d00ca0deca464379885e176c2ab801d00ca0fac1bc844d07d6505c342cf9707ee4412318c6df0dca135a2edc557085e15244d785d90a8e25fa2ecc413003a01941ee85d78d0e4c4a2abc5570a9210ba2abc42f0bae17644d785630b72104c4d7804b009209a415482ff0aae0bc439a8a448bb316e4209805f002e0cf48ba826900be01840e280190b1a042c08b89b48baf17642eb44df809a012426f45d9885e176493d89530ac625e4a48878889bf124426f45d9a4f626ba2ebd27b1191155e39e8061009a011c032858d13d214442748fe6885f10bc4dc44f1867a259c8ae88ec89bf1ccc26b44cb80be005c8ba442f92d610bc9d2854d131910be2a78a08883b01340248491206d104e030805f038a162c2098097081201340238891115d104e0268047141a27f44d885571121102602380491fd646d48314365a5324ed41ee9395250a0d941dc83bb2316103c2d5868b29310fbe22f924908824d8c89043d79dea2514230867d07b21a942de85bb046e51941b4844325ce4efca1340dd801e3bd44a2822908c21a941ec8a01087e55c406e83bd22fa1b8c37b86eb0a2e140c7d284d485bb010c16e42e385c6084c25c84df15ad0b8e5608abd09d22b220a4c14909960b8a1e8c00f28b50f3639f8f9887171e8440080b5000e0e2a0f2c117004e01c403c81e5263e54a21e5d49b014a097c042438d820221021b5c07300e218ba18ec00f0382481218ac7010e16363a15ecabf0a9e2b9a13bc5750af62b3a006c151001909be2ba81f484931a4c4238811089e3082116c3cd0d2610720fec0890eb107ee336822f05060922092cda903b21c4433982a304620c8c09292d91092210c0b6c84b22ae1f6c18e817b049904960928da90ce608fc6de8bcb064608c415181d90e2219cc445888911061f643f39157049a0b0c0bd831c824b17e41918231054636a40ec8711056608fc0478765024a28cc5e4867b0d461b14140829b23ee07c43eb87d521921f9c8ab85e105860c740bd8f82824b17e438a885a80db409c0c38f8e80d71a2c11d809f04d501a604194ff2679019e09b812480bb003c03d816d04521d4201ec6790c324eea01dd3e9081900e6323865704dd00de7b381a31ea900561419016801f003c00a8a4b0a9e275200ac783001e00dc5238015141601a401c806d13aa144c2758955207100de007842e802b0054407800f13aa003c4968a3b007600549d2899d0e2a019c035876d0d12240414f8283006d005600a803b83fa003c035806900ce01b49084015802a003c5234037806e00f41e840158076003c00a912b0a9a267200ac00f03fa00e401b803d00d601b43188a3b0c0a017400a902b1f2225540c9833921e9017600787850a6e27ea01dc00f13a900b633d86c8802b003c4ce836d13a9004619481d90f164e12007c011005a1c7c00a81fb129e25cc192868f002200b438f801506761a24a12897303fa285c00784cd0cce195c1169519050207ec4a7869f059a21a4391872b0fee4ad4512402d802a07ec008800f0d1e1a7c02e8277057a0c5447988f50cce1c5401688d7046a0b3443487790db21cb439591f910be0f2c47288f110b6226c65885f91a5623aca8e85530ac6112c94b88de805b00ec00a831511ea1a3c00781fb04ee0af415b802c807700e401b803b203a3e0c3ce819321910c56347800f03f609dc15e801100ba07643f442bd929a0a0c4694277801e019c035829f007200dc81081c9832a3e2202ec06700d60a7c0fe8039006e00ec50988ef12920a0c86090211f12017415d90e121ba0d3c0c3909c80bb00e401b8247057a3d7a00ac06b001e01b400881fd0e7a18c439281fb0d1e017401c803b0392005414082830fba24e446b88d30e0618141669329056e0ae480d41c98e4a003c347896f0026253200ac01103fa1c940fd868f00ba4dd41c6894900270c94166401183f601744a880110026) (q (ReplayFast.packedGroup 6 0x156c6e445558bf62ba42aa8ada8bf7157c2ac8ace8bef08c4191816d83b2448c96c816d0f390c3e38f830f112644e42fb93852552293a2fbc71f164e0c3c44b882d0e2a216c2fc92d924f631f2187c94f061e17dc2fd8c870e3e0acc35389550e621c541518323270a455c4ac8d2c8bf717dc64385f71a6617dc4078d39129e17dc4af85fb162d17de187894f101e1c7c2fb82a306464e148ab894d1a3a19b44a891d51a35254615987150e621a9c92e89551a3125369c2915706460a8c159880f0e3e1c544a689511a2615648f991550e621a9c4aa8d2712b319cc92e49558e6225524a8d38522ae0c8c151866d1a5647048ea85590e46344492e83051226343a4a6c80f129a47848ea854319da07e467a494d8a8633da2fbc30f101e31ec2fb8c8123c231dc8ea81f9151917de63d880f190231e42ac8d2a861f0c3c63d830f19ca253c69191c719fe1ccc4078d1d0cda1c541518323270a455c92e927b1a310c3e1878ceb101e339c4a68a96861f253c40789510e2a25642fb85631a5647cc2988d0522aa344c65f885b061e17e458b8d2692b3203c69c938522ae0c8c15187150cda2564399925d12bf49ec69649598cda4e143fb885122ae0c8c15187150e6a216c92e85f91a1634b4439860d1a65255630693c292a331cc643880f0ac634ac640494f8e3e2cf438f880f1686253c59a8b490ac634aa4a7cb4923c234ac8ea8b390ab22d040fc8b3a8c0f158c3034949966a2d044398b388acb15942b08d52928f352c2b385630abe2aba4a0cc5f0ab2159c5584931a18604ec80c4641a082068c7dd43d780f201d428540dd81ba0f5c92b422d965a29644a48641164208b45c4842f11262c4c5c5894725bd08b63208b21171608b438a8b870e4a004c589422da72208b2320cb8b0c822e1c95f8b650e5a15e43bd8893227208b434a8b8911e22c4a320c22d0d2a2e245c58725162655ec13fc893227223c2116cb8b170a08b45b285791282224c89c815d2552167459092d3171108b65c28941129e225441e8897102246a45c58691045a137427e8b8716ae1c9438287410bf218045898b83046a4ba45a680b1256209fc35681f312621082116c73b170a25044a78897102219045b7857f272a4e843e48b3f070208b45a6494197161a44af78b65128234ac5c5494f928e2e2a4a6c5671a5525265bc854316ad0aae15581ea8d9b070c0e08949119a14142d386cc9293070c0e0886f119a11dc9d946418a6e2d5a1f3c3e70c81251e2b985670af215ec5b78b7916ca1f245a649418ae615ec5b791331699088e0c6804300ea088c16782da927b0aa418182dc927317ec96c49358e061fec41e85c70e86075417982d892630e04a20492d80ee4aaa494c22504560b72492d543144d248634b869117f51ed601780cf23c91e7e06d940a885f0c9c21741f98922161400740b38a8625aa002c2a905b1000e10487b50f3e02cc001800503f1244e398860d11b71c5c3a8434d91b619ec398860f1f960d3491b4909a00a22069e483ee8f83050c3c746bd94024d8c82d41df83be53b210dc21b2a810f963b286a30cf6198a100c1ff0c265562045c7390d4e550c8e9839525d2080410f800f0de6124c1f2929708920f1c06f808b00f622049aa89e70d061af2007d2e923a6087c10083950e721a9caa187c109a254bc095814b07c2003c2244905a81a4c2c7b04901a34a110a47ec28329e923ee05380a9003e4bc247acf6b1f3212bc7ca484f90e6213c8e348f381c60a7a253d247094d215e27e8733241116c62fc885a863b19e42c1846710ae404c30d831d0b622002478c32d0bb523be8b6824c801f003c4e948cd801e2332320c00f0c811d1e00787468f83003c3e046cd801e1b32475c00f26991b5e00786d691cb003c96442b1801e0ac246fc00f29a9235e007959c91a7003ca9a42d1801e0b42467c00f239122de007921e914f003c6ae48a1801e50f243dc00f1ca521be00793b090c7003c9ed4861801e4eaa42fc00f26f1124e007849290b3003c9164855801e3b82424c00f1a2920fe007887a901b003c6a64801801e48121f0c00f07c11fc600791ca8fd3003c8be402b801e00aa03dc00f00f51f7600791688fab1d9c0b547cf826e3232122c245242d09b6136823b02cd1ef600783c523f5048e09a81228ec304dc257841719250c7e14b831e89e3011427845f18ec217c2008c23100211576022855c8f431a443e7479d8ce6326a3acc6a50eb11e46379800c845b113c11642a584620a923c5c14703890b0638982c08d1b0c8c346478587462bba3c1c0430f790b6602182d885b7010c16d472180861c820a7c14f02a21d5a3bcc04317b10f6e33e83da8eb30f649ee46d98d4a20fa358c75f17e10b0615182c08d1b1c446e646898e5a4a42153c679054d19163b391728c7300d4a1f45d998b208da114c00f079208a462e452d84b246b2278c0d50c89132e0d7813101e212c41c59414885f1e1c89c82a326de18e418b4379808e01341bc84410aa6104c217852d0b120f8c22186a50d4e17642658a05124a27849b58791112a224c41e91390a9228e4278832112e2176e0ae831a89e31b548b589c51462562c50a44cb86f210bc296804d008e11042c485d907c6110c353868d0826154c2ed84cb123e280c2788a090a9e26e2278c9dd10de225c416872d0d12) (ReplayFast.packedGroup 6 0x192432c840485570b6c15582d6941f0aa416d4a0b914e0b6a21fc455087e113c5594939808224e24ffc07913fd2816039806f0a1d27fe03a850e93f7063c0bc8f708fa3078c3e8417782ee27be76981851d5d279e9f6844293ab027c050948c84bf094412f866293a7523405249cf93a6273c0cb81991eb9274e0c8806c939f3de40ca9008930718143008d24827304e44c149cd87760e724e3c68b0815271615482dc938716d42db8e2484c7098ca4047d18c9a1f42421c7110b8a4a3c42149bf8cd24e8c4df49c1965e540c71149bf8e1a17924ddd3310442095c94386fc93334f2c0e789989273011449c498393063fbc09a9006887f115454f43e187c210fa119c23315ee180457a49b7877648e2119c605046526b60d38fa88f03034c3c0496f80c60ac24b3c9670f0104e609c896e933b083c10a909092cf035c4b349998b7e1bf201fc041007d0876025821d00f526367ea907b0352414a01fc03f1f55034606880c51fc9260e09d81390262411222ac45508a22a5a4bbd0711f9206a482649738e6a273a4b8cfe50346417a4b7c13f02663fc23c0d09b1f823f4a35bc2f1232618343c046b58d6e18cc35a49698c96197420540eda4b603b24b3c0c91f8925461ff9438929301341db807a928303d40d59406927300fc7d748ef8192033c7ab48dd81e2049a3e7c0410f9d21ae83281a31fd90ea602283a8909b039424248218cfa57223fdc03524fd1fc63b3858881f303e49ac47e5a1aa082486e47db92d636623ebc73709ad000e13a8002899705d40b98f64861f10ec187819d03423ec220dc41b099510ee3eb830f08751f5e7da903f035e41ba3cec3a5082a132a342c68507ea0fc47c947959faa105c872471f9122106420a8fe08e1f3e9c20b90308d33084410a90c08cef1a649c3464783323dfa315c17f20210c5e19582310cea19dc18b45f7808616ec39c934287a3054c07483d08b87005425c45b18086562227bc6750e1d12d609a80f105720442253c3b504321cfc27b41cd839a07a2221c6590ca2110a0e5c1cb233e012c1e185d1232652243f8944289470554285430f833e128a141c0751bd505b658e8283173d00569d285f7061e1f6c0b68305228a0c8438f927b094e1f5c2a68b2718fa00545d444a7a4f61fec2a68b2712de31f21f6c54d18f10c3e3ed85f7021e05b4187914506421c541519243094e19b4118854d24f612d468081d90d1a0fb40c188ee896b05b43ce8691094e1e5c2fb871524f6153492187db0546043c8a283210b61129e38a92430bee0c3c38f84a70a9a2ce2253c71f12d21e7439685f709121c544a892430fb60a8c3b1810f0e260c148a283210e3e16d42e084b50f2a21ac44a87e5104221341f681d50a9a14dc59d862b0bf2170c253462b8b3e1c543b6864f0c8e1c7c92188dd0e5a0c14187880f12721d4c91b92690a0e18ac30b88490386250459a857525fe2c3a4a0c58108c616ba315c8dd129218ac8a085812a72087c37d849903fa074c01549398dda1cc48a089488f3b1c5492185f70e3e1e742a68b488f3b1c5492187db0bee05b418291450642259c3ce927b0e2a490c2a68d2c8f3b1224151810f0e2615343ce89390bf2250469949678e2a490c2fb830f0a9a342a4a8c7db12a217da49cc5b505461d8c39794fd12711f6e2fb914506721c543ed92432b8d1f6e0b686910e2a17dc187914506721c7c3b686870a9a301c58d8c1d0f2e29c22fbc16d061e451419c871f0bee302c61e8c2f163a1a443cb8a728bef451419c871f12ce170409285f70fb5212e954913b2bdd1f6e187871f16a21cb48a28b2906420b3458845f7a28a259c0b68305064217dc4b7884b0fb600545d6496fa5b224e42fc8941151917de4b3816d060a1cd43338715246e17e42fb496792ce49ec64c49678e3e259c4b4d27b0459259e0b6914506721c7c4b3927b0249259e187896724f635f24b3c6910f2e49ec56147978e5a15e48ae416da28a0ce4190880f0e3e1c544b38797186e2d6439a885b0bf205b493d8da282db08c4151867302d91e5e8a28339101e1e5c2a693a518491e5e40787150f2e15343b6927b0d0e349a3cbc96705461d8c18791450642203c38f8715021e216c2fc879d172a043c2da87130f3a2d9c244872d0f2e20b48fe93a51685259e38a880f193a15349218c80929f05845474931974e2a522aac931219e43347e69073209e105c17e44f9876213e2123c555048e2bcc6e9856d1be51fe63fc8f6302fe3dd23fcc183032a3ffa187ccb1060a1ccc91b85f9129e1fe48a283390e3e1c5418794a516aa30cca5885f7854617da187c547061d253e18787f91962151c64b430f99620c3c4a7496387b21a9c22149598a62364a4a7c7f9228a0ce49d28c1a8b6316c455047f98a864e943fc8cb114f11fe665891450672253c9d287f8929f4e944a785370a9a34324a7c10f274a253c38a854d22661db493d8d190c9a1a340ad84068b6316c43ce49558096087c03d494f929e32c44a8c54d061f4e94187494fa28a0ce438f854319622c7a4a0c731246d12ae881938d219111a62c8894088c711a4231807a889319343238047009a1122123c2471b7e2b72123c57315a1090686384ab0482091c7c344ab89563e024a6c07300f20a7a2fdd07b210e156e356908c824b30f45af8125194515562aa85670ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2334338914b17b6351411a860688eb0d8423a8541221911d600a85432b0d0d8646b87330b9e11d43108043061a1d4433e80bd002a0d82310c67d1f96251419086210a9230cc64b8d971a820a8c395867996962b02310c67d1f96251400a8d9d187632846a28daf0546158c395867917b512ee89d92fe88eb153c46b867d1f96173c39980150a06140425d83370c42236c36594e308ea1f743a886e500fe150c2908b6f18a6330c5fa8e150aa6056c151872b0f7d19e697f913b2b6d18862a18a088977235c3998015067e010c18687510cfa02f41b0c3610a0609a425d436188ea0d82163c0bd0e2e19e4163942b0c410d863648733001a0d84a7c49d5804231324d6c67f0a021b2c36286a527be511448d48db8cfe186446684750142537c9ad8657286209aa46bc84d00d6235c2a48d9891af153c426c01500d63864320c5431b69173e00a8b808aaf156457144c1954a113455a42c7807a1c5c2e982c7252912ee2ab88cc8877507ca7c44018cd21aba035c34300d50fa6742862a871712e415a8cf0861f089413082c684e314a41f488d6834b0c3c21d8641034a26b20b9c3d9245100de0b98036846756e458441bd90ca0e2c3db406b8d5609c40358b4f16ea08dc1b482d715f633bc8f7933d285a015c48d406b84e208dc1b486ab078a01ac0de8aeb178a3fca10bc23706d24d3c5e2847a837b2bec11b85b90b761aac7878ee5189e085c0a28be7046627042ca81bd0a8215147a68639097e3cda138ca1b097610041e4827088673e5c0ca90348803286c57784010866511c99e887702d510062608aef09760f2450d86ab080210cc3ea8b65288e549499e94970b9e275428f816a886712ec50d94a102a218aa200c4c3095203949a7884d080210cc208913307b210c40b58a591d923b9c7568eed1ced069e0d388da95df12ec50d94a102a2246a575c0e117312a8e742891a834f069caf1443388662a8a25dca1b288e2e645758b79143628a425d815115dd12ee514944709762bba5bccaeb1436511c5cc8a39031e28a2575ca1b078a144c0aa81510d562bac8998adc96df12448a64b678f62237257ac01500ad286e1a2806b0e66286c3b3800d15ea1d2c3158b6512352a7e25c82b5158125be7d68fc291fb0aa44b7466d8dd62a7a187c15b061d15962b385648adf19b447e41b3811206ca13bc56f04ed2d8e098935c9133038444c4a8f820e21024f3c9e7151d237609888dc93db053460743e58b760f923c8c6ed0f2106fe39b81be83b708440ed48d38086234a035c5010d5601ac5b1847b269e27b20d0cee71d9206847a74b63a266286a56ec16b0c5501ae00a806b226601fa25dd30f066e2f8a035c5010d5611ec9a78a1b16c61d9c1ee80150b3e2b7425d8305092245343b38733268a059c2cf801507ba1d4403582a9067d01ae345806b267e103256ec0430e2e0cfca0f94d09437005403f452f8a5e2bc456e8535158114be50d8abf0a5e2b2a5b2d345108129660428a5896c744cc43b847a93db52d45e246218e2e18843a845578aae26e4504853513d92d7e07484828f47511c57589d2851b0f4c03f40b7819202dc3d1828c9547037c551416f8eca05ba547c6590ca211120b7ca8f02dd1d261e487490a1d2d5e37586e914b329648ba427da23609f48754b278dea1be40064b1396262aa42a68aca96432c842a7853d1a7d28d651a8195147126764ce908f042242624b7c96f250d260e4c18b2696a316f42dd86590ca257b253cd4510f86488a512cb5114f228940c28ff696a329e45129008969b2d34837817f201d2d360bc818b1ffd1b4e33486d296870b5c006864b0cba10125a0c19102f23ae2209c3d90826101259fc841139d2cf64b18900967346b44e74b3590c63b8a599ca5929e52cbe196832914b507c615581f092030f648908901081d2c467de827520ed06760ce9071209a06ac85a419d962206740d09062965b3dfc1fb90aa964f316c6944899a7fe4d622fdca39030617ea448c30d06a9069e0d381a51f650af615e85370a7a2b2a38fc71f11322242568c6e705e12ace5598ad120212ace0c58ab2964b330c1928c529643351429b8d5a95a7032c06b8fd492cf28d40bf85fa91b7413485a81af1f9101b603690a88b632b4c51444cba02a132c4b3900086c30c0c49e85b106c2236a01bc187006d236ea0f933f11b52c764da8b1d034e06940c58f9e963b3da40ca8fa2962715442a78a989623410c0d2908a961f0f14207451b8a3642a20e6c1cd0cc52bd65148aef831628d2435c86b216d2b4e51c818714692b460c890269567065c8544a9f8dc64f5c3a841718a3a05c2547d2ed268925c64b890ae94f3065c512817f20d5291e2d1862b948e18ac0bc900094b31a2c12a866293e32f1c4f849a7934e3b3a525cee502f23b1a477c0d311dd291e0c5862b8c5641c2520c17b02fa3e3a4b3c1871eed1e063c08966800703240014a3d9fca421c0d4905e94770c141aa405d81c6017251ccf891f3a1ab47cb4a35a04240f435690349467408425290e292ef0974a7d419f92ee067c7df81a3208512161e28484833f067c0ce8fb29463504c7444a29a2f64272512c18b032205e47fd42c7858e4a1a50dc5410a562b9a1efc40f07820f7a001c1350005285ea5a82d687bf103c01183df254527ee0c889fa942706140cc8f6c85af) (ReplayFast.packedGroup 6 0xc6a320c0e304b229b230fc64d0caa1b0a30ec6e50dda1d4230dc59d0a4d173600f8337023116763b3864d0caa0f74a8042fd818a0bf22a2c20b042a434a260c297236d11565738a89064e29da1afc3bd286a25520b8c10902e10cf663a854519410cd622a84c0848b085412243318c3a186c03d430b877e0d7a133c64d0caa1b1a0fec60f1119079e39a846483bf1cd4568875281270f0c4aa407780721b8c324876f00fe00e437186490ede194432c865b23de19142a980770c8e056c11b83690dc619243b78bc527b22534185809b0b9901de55a803980ee00e404980150f95024e03b833d007301dc01c809300fe14941ee8646807300e403f403b81e23bfa01cc09302b601dc01c87790c820c3401d875507c6148437d86ed03be4dca01dc77900ee00e40498335129a429c0c78f8c80730cc404994d300ee16743bc830d129a00ec95b925303ce544c306861f114e54241338039138e07f49ea403ba9a6191c1ee868b0076271a3bcc07701261de43aa83e30a421264a028b3e8ef301dc049815b061650142e690fd094240922cec7cb2202064485a433182b6024c03b859d06624bd4320c7cb0c810cc603b809302b6167419887790eaa429ca02818b20491de603b80930ef11f2e25c8a07153e0ad42bc8d7a8ef31d9c92b86468b3b1de43aa87cb0972281c15a8d9d0b3a325a3e5c29714751de633f8a3e8eab251c6e98af30aee359a37fc6050ef1024e03b80930aa60cf619e93af002a12e415a8c97140e1f6c6bd8b55125a2a7a19ec01509720ad49d7916b25720cf437f8c97140e1f6ca528d9529ca30cc3488a8b0c0a0a8c44b8743105a171c15b933517a50cd63aa8335065a2caa3aacb7f0652330a320c4b9056a1902344c7570ea61c5c9c54093812601fa21ecf79030641aa049c7cb0ece01dc0498647229a1b9437d86ed170210f41828755144a54ec0efc1df000910f654f896b192e35ec3448b5481271f2c03b80930b19077608b8a2481271d9c1f185270b3e191c37d86ed09321a2c406843d012600ac0ee8b828f971f2c4e7c2911f1e063c85447cb8f96253604188412a2e03ec505492d8d221e5a3e5c07706162e040ad85530b9a153c6e88cc315e2314c5fa869f10950c2e185854f1649191e8868d210a9a3672200c327080119066ce8c9716aa0cac2e643318c8e190419892268c8f314c606832b163d19065bf8323198517366ce8c97225e367a241c4a520710c2e6ce8c97064e30ca03bca1b00ee1622075c0eb061504fe09b813e843b039410e949a827f050c8224133827e04cc82b430b8796097c10ed29d2691063674289ce80ef087403b818d11f2299c29386e52285077e8a38e8500861f2c17885cd0c1a077a03bc077031a2e042a4854308ba1a446508b5d15961e5c6c2429fa06645d203bc21d031a289447c876714ce149c29286e50dda0b3c03b806f125a120c345843110190a460c88646843b0874a878ab285071a1caaf421d91f208740c68355238a0f4c185421d91f2063453382910ece08741aa830b14361a0c3208a08843b0a440c68a1b06aa154c320858d01d60a7c4a6828308560884002821c94cf0f741f1847a941356a48148b6492430c94648464188621632148c29111f117ce2a4854317b511762a4864085231d9c2f9868b14360d542c684312b5203ac148845d020203ec0ac944a8d6b2a6c69546b381ca4cf22f9c18d08f624b43b38a1b06aa10c407583cb05d2273a232c043268508760758281089621ec42c821d0eae17cc5048b0f14ce24842328897108e1ad4359866913812c3e9b584cd221e166492c477d8dda0bc2235c13520911196490877c861725349a8418d91f2063450d84610b19063650d818d0b19088e2a48cfa831b2de43b383e308ca2c64293859f06ee126437686fb0dca11ac2328b830446063403d830b161e0b6c8a78bec9707046c5124b7996f2286a505c2ff14152de65bc858c96f70c9c1664b7988d64cf43528767139e543c07d83550d7e56a25b2d5cd0cc52d3ea0289ce96331a941f1867f10192c3e360835495df0cd458c47438e4a4dc43a14aeba9b62ef255acf490b323b923e5c7cb154b0aa418192cf0e6a2dea11cc239005523e647c90b30b2e42ba51fc76707c655343528521021256a250dca1b147d07760ee818c947f42d42cc911c9437164c2ca90b2941343fc2cc90a88c4312e415a8a07294a325c3108d9c93a319fc8ec49ad8c9a1954364491d8d8a24744aa48dba446029ca4d80870889235e12a93df07f6198a1e7c6a30aae0f3a426c23707ee0fc472b41b78ca219240db86c28ce3159c9c2913b25f118863578bd28c0f3ecc13a90508b9f0544aba455787920f1436543af87822c3a163c237075e0e8c79a4217802a085c39982c70aae208c32c86f900fe0bc426191fe8aaf1d3451f4217858e01fc28093ef0cb219248998217080a52fc42644b38ace155a14cc047009a1102149c293053201ea163c343058d11d63868c3286c319f4abe42c78b9e1ccc46b850106420d843108337058e11d4259854919e214ec1348d8689671ccc021830d0ea2183c00a8d9d19f62d746508da722c208c4339853b0c0e12cc6c84621802a0d842e7873311ae02f40068321067e11d431086710aa233c2338c5490c43529c33f8fcb002a140c6ce8cfb194227446d39161135a)) (q (ReplayFast.packedGroup 6 0x191419e465f8fe21b4a23dcb27123618ac01c83390642525ca79944708f5193e32b865f0c9e00e459380431666488c10e929d2aaa01bc5ab82c917e22bcc33086570cbe2394965858895e7198432f8af30a4d2d5e3158b271666195c32f864f010a275411e4b3393ae195c327865f2052059c07d891a964f0cdc01c4af38dda0b3a576cec902f23b9a537c767230528e611b836929c253cc16b47e5a3de01fa2a2c5450fc927ee3778b2691cb162c5b7858c910b150c2a48aca8b2f165c25c480d9fea068c7d341759cbe3b940ba8ec68da71624442858c884f1a9433184270d9118c67858e4d1da6064c73e45eda7c6305a2ebc0e922fd165e5768af10da62bca09fc021002e007c11d88e4814705845484039827e028c1a58038851b43fc2cb90fa81472acc01c828d0bda0cfc48d95d9014625dc04385d68bdb097448d4039807217b41ec93e70c611b7eaa5876c8c632acc1a080388bdb00e41a4803927ce132c01c91810bda0d3c5e445ed8072460448d45d7aa96490a2eac6df0dda3ce43b643bd833228e20cdc3a3075a3cba01cc19b007204fc5e34039877a00e4a4c83d300ad16762188b5e8a3f0d145e4433386660cb453744078ece47bc2ce84070a4e1a94216867d2ab6203494e44d7804207a21dec19b027e2f220cdc345007101de351862c807300e409f891a80730a346009517077a16143b38841004a006401c84d7292e53cc91194e100e601c40cd81e900ee0cfc34391e927de0dec38d91bd0baa4d142f4896289af0a3409f83bd180200e4420801907c616143b383e50642098419d8b8d13f610c426c847b91f2188201cc8410032161435284d708f6525ca79819b005a0cfc01c447b89ae1a941f1876713f611ea26bc23706d2208499e86b328a201cc5c7844288f7210400c858507cb136403b43bd827e246c1468c010a3e0d542c6849101060e341de83e508f64d3c07294f30d160f148c58b5687cb0ef41468c010a3e545c1aa858d027e1d9c1f29497067e5384039927b0bad0f961aa838d151e020c190833b04c22e344fd873b05e254dc35486210bda18c4035845c877b3004420802506aa0e34547828d2a2e1634248876707ca1acca79867d0e760bc441183bd1666135c35192af17bd0f964208025071a2a3c041851f0b1a1d9c5c38bfb06762bec1f2949729c201c45fa4bfb8d962fec4468bda980304fc3154bfba5fa2fea3bac7a70969186e072846ba3de186a09fd405281a1dd44eb4133827e04cc23590a297f71c8465f4bf5847a2f7c55d858c97e716ec3b383e3260510fe21f8aec8eeb0a345f8877517e627b48af8bf128a2067c5894bf396fe0a323baca7906761dd408d953d24612fc607d8840887310e45484bed8d4a162a5efc20317b71cec178478b8f163dcc0c7906c8f1705e40c18f7a851b1e2c146816b17b3132c5eac345178d1e2e3c5806f24611e2e14689e502d6275a297d18b073110e60b08ae487b303846f4428d82d6162c2c4852f13da03845cc878b051a4c2c94e8bd5068a1a1c3b283d9247e1b8c37284390cc52f5619f8bc695bb29e4315452f8a5e29e456e452f82d618ac5ea833b0a5d2f560b58bd507a629e45124bd582d62894297d36322be05ac0cf852e979f511c5cc47d7872a1f5a5e5c431043910e621c94a891af084410c90d08e2b1ccc38a86d5042e1d4a1dec3bd01ca0ee45e588d6877b1b2c36483bd17971a8c1cc45eb805217aa5e4cbc90332065c7b24bc7978e06140cb900097933e3c0ca9026978f41fc0bf9026971b313c5c68c568d0304d43404b9fa0422e760c5909c96af135c3eb86a916ad2e56399856909ad2e1e3278f2a96470aec86e4aef867629e20e8c1d12ac517ae2f5888c94f348c408d806f28d50e3e1ac83a31d220e3a509c73f28b1271e32c859c9243271c4908b8693f7095413286628937103ca7c8a79093510f64fd8a13087900ce01880332005105e20b8b2086bf0d7c2f5836a865f2c8c1978aee827f050409f408b8b76022a5c5c5030a0201ea5c4c3b10f252e1e4e38c2c96670fec5994b85970a41fa0e6d38d044a1a0c0e64b859482409a5c1c1570a150e7e397839e82f705ec8444b7fa80a046c24c914c889b1134ad84aef865a2bba4acc54312b12cc615d901e95d72bac199832d1739029e0538ab296470cbc5918c14865f0cbc1928333166128064eb94051235029e05395950151236e85d906902fe401a231c6a52446280446d43e188c60f82349c6930c022f525bcc4710cfa102a5b2c3ed19292d76a0294e112352cfe650854d190927064e0950696470c941948b2296571c043a04891866e21644484b258a9e2f3a58fc725002526fe2fc844b137d2c661c48458961f1d8c1518713264d2b46135833e953f1c94abd4a9b8a9e33b252cc54f1b0528fe39a92f5001a493a51dc15b0f7d282e44987871071282619284ba940f1c2c3848c98938f0ccc1968c08936f1bbc3a9496b8c0a4b62335d0ff20ba12b488042498cd6092223ac70b08e925565e9854f17e92536661854f192d1cc639887172711235e216867f04ba296446b89ac925b021c2024869a4ea22521e7c3cf0d911f6e0a889b68a230ebc0a885108f970a4c4668f7c8ef3506c76944bb897621a218dc31b238d061e76f8e8f030e396a3aac845282d05be041816f292d1916abd831ba276) (ReplayFast.packedGroup 6 0xf5a230c05d0b7216ec31393f708c1124e11b83690cb216e432485bd2a2a4dec9ec91ef0b1d11866018cce82ef16cc1c9847908e205dc4bb85ec887f480c4b641778726017432886490d8a1474521822512da47bc99e8176881b0124026805d0a2e2ff408b8c630b72101c65e85d91431101e5fe805d0a2e013402485b90b76278450a8a23179a318a1f2ce8509b50f5e9fb808f046e00d41b48ee51e323d445a3814511ae18220a0c1411dee085477c41778cb61be432481768727017411b8369145a0d4614a8c4e866b1b24313429580ba16e42dd8c110529085e1a78351042d0a5602e85b90b7631fa10bc05d0ca216e432485bb0d92189c633420f87e23d02104c49f1e91066e24f87ce830f196437b817d8a4225b20bbc2dd15a105d627e82168283082c1048f00822f08dc2dc898913660db44ef40e7833608da047c14119163b7202ec11707ca01740aa923b07ca01740aa8117011e039c0e2408f8ca21924364805d07ca045c2dc85bb0dc64ab458a885a80bb017404783e5285a31844f7405d87ca023c0a8805d078a045c10b850a811f023c08b86490daa01fc1f281750a06023c318805d02fa53cc072933d01060f1408b865122664d3c3e5801902cd05d6047863100ba05f4a7983e5078a045c37586e310a60f5c5c19403172e1d42047cafb07ca045c02e83c5042e2e0c2f680e50fca48cc51c823f10a6165c4d382370b7616f4af5808f0746142c0a593fb001204bc11b80350cda1aac4118175242d023e76c818b1d0d0176047805d12e60cd2047c3e5022e1bac37b85bb0b7a05dc04782170a0218c40be8c5109b60e649b189e6811f05dc1f28117052a023a0bbc3e5022e05dc10b8ab282ef17b41f2811726c6279c2c6405d87ca045c3a683c902ee01740a8850b022e1bac37b86f90c921b8c38a83930c7601fa02ec3e502ee023c08b805d0c62061c10b8b51128d01761f28177011e0f243a681170dd61bdc37c86e3052a085c3f0850302fa0b6c02e808327e6083a14acb51128e3d320bbc29507ca045c203840d042e0e4c0bb440d87ca0a540a883c9022e142a203c3e502a20f243a681170dd6194437c85b90c9216ec371833504ce142c02e82170d920b641128b14866b4c3c1f242958bda0f943a686f90b7216fc20383e527da1bdc14a84c310ba285c1f283c9022e1bac32886490dc6505ca28805d13ce1b245ba933d014a28c400f8335286627c214ad3f307ca045c11b83690ca2196c2dc86490b760f5c58a86c92bae0b5c3f28597052a53820c6c22505b105d60c68174880f24a416e82db04c207aa0a0c14302823b420bac87f1e01045e08b823706d21964324840d0dee05d429086e30eda25b208bc23706d219641f28507080e045c00f843f01c2169c4e9443f87ca141c2038175285a099c9878505087e285c072889117c510fe37c86e30dee1bac31d8e8528a223ec0d292ed0579101e1f2843f080e196437b81750a4205aa21fc6590dee05d429083e5046e0da432485a72bae0b5c4b6440782ea2d3432c86f702ea148427e823706d21924aeb808f12da09dc9bd8b2087cf330476e43e58dd61b8c904420f8ca2196c32486c916ea21e20bec77928363abc0be8e7c831b083c1048ee882eb05d40c68a4a82eb05d451c8841003208dc1b48083031a1bac32886590dc60f9428385050b4201744e994dd16ea263a1f2c6eb0ca216e42dd86e30e9e16cc3a983c7172e1accab5926682eb06340ba818d0bda0e4e37586e3285a543c3a9418d8b461b8c37583490ea5052609f81b3031a0e3432981b3027e00e40218e850292283a19ec4b9056a31c2133c01900c2045a09fc64f0366194c32785cf0366289409f80e3052e4a7419e88fa827f173c1f281b30c9e289401c82670b162fb409f867d157611841c982530bd104fe3aa88fb085a19fc94d813f00e601c403780e5288e124c08b86c70fae009ca89862c84cf2dbc2cf8491087e505ca8985270c36101c1f3826700e601c439b862c8ca72d0475881851da90f960d9858d0eaa0f92327c5cf010606cc01c816b02ce006413483e48bd30bfc00245cf8366273a2cbc5ed2bb21f9228ec6510c92165c362451780ca018c28b41b38a3a00e419c81b30b7216ec6278be70a9227022cbc2bf0d91147601c81b30df2192432883430d8a1b245218929078e01d428e8e850a26177a28ec1b310460d0437c86490ca20d0c36280390d92290c494944f266d05ee7cc817b2071144634c878e836700e40d984c98672015a23dc025022d0e4e02183790b162fb423d808509920e4c453443f892210fa23dc58b17da1d64aaa443fa29a563a1e6d35f0ca6111a19ac335087d0b2e9828b62836706cc57682ca867b2aec47242cb807211ec16581b30c9e0ce4593832111ca2aec4eb8e852446154c4728bcb033e165c47c85cf0fb6104a165c1b308f62c9c47d89d68593526c4eb41b3807205ac134847b007206cc19c86d3067a1f5402182c902d6147437e8e8517e20b2c19085530b1a1444579840f167a23e48d285e907992bce288858d0faa3a1407d8553089610c4ad486650d060ba4a9383cd0a92150c22e8b81176e1ad2369c33d0faa193c55d858d007209a40b543cd8972165c92c80f310d6063c1e6433d807211ec164833906421f5401c804302d6147437e815b0c8e1c8c5c085f30a86))) (q (q (ReplayFast.packedGroup 6 0x177e6cf9491238117666cf872b0bb2361c5e991331a8215ec50445d99b3e1cac15181650ae61efc5e945cf846a45bc3f992448b7f2a6c68485bf25a630722dfc5bf0b9e341a2dfcc770b7e2f0a2e7ca9b002a34222dfcb1f1a1516f63808725272510be39286ff27a503062b383270c7e10bc4418893226d023694f808d01810f0e92184712ad61c6c1ed94f90d961a8ca3383c3004618b403891748b774c5c91045b98cf61d9492191c52ad61c6c21283da85ef04d4a2b82f68b3b19d43b54435886a09dc583459b8e5a25ec2b5848d236116660cc81911ed1165e0218733061a4aec3a88503119908e611d82388b2b13ec27f88008b0b0d544e2833e84132e9c1048cb88a5f4f1422086a72bd502e605c88c489b7136c0ce430b8ad629d213bc277061510d613b8ad50af215ac57142778ae615e46e14237886a09dc11b451d855224f428bc21b05e109ae15881cf013a09aa13bc43504ee15ac2b98aae811b023419e410d821a132a0b6c16d186d09262bd82488a27057c4a740a382be028a280c15f02c22a1226dd26b034d135614b8a1e853f124423384770e764e8426a839902520a7a17dc2151ce20bea11bc277046d130e55685751579037e06f924c894b057c0b08a9280130024537449b80124632249c0090cbd04fe004813e829300240a444278012109a0e6c009039912160048a3e83cf00240f340eb801203aa12fc00904bd0876004821c88df00244e8446580121192230c00926c9098e0048262839700240e543cb80120f2a221c009233510b6004879084d30024134400d80120032214c0090859109600485e0881b00243e24407801210921eac00907a90fe600486d8810b002404243e7801210a2167c009059d0f96004919887af00243d643c580124d9a081c00902050e4e0049368871700248c3435180124d2207ec00901f90d1e00495a8867b0024331433580121bf214fc201116d07960f2829e861738142b68de285af0cb41c386cf0da2569a163c15f02ba32da15fcb0b159a138c56d429f9bce15b4704429595b215ac57342379a9215e4558421785520bc2107c54d155908260af893083cb15ccabf41b795ae471c55b41b185fe283a0cdc00928a9061e37389b682ef117c24d416f8abe48f20abc5a50b39051609a8be882830fe4185411780ea0792073c0cb0ec1023e1d387ce80bb2ce4512404f8cea223a004c04f00122bec02b404f809e002411b836905ae169c2388208809f002411b86510c9201742d3804f0d86083c19a405d95f6002432c86f712da47bc29093bd14ae169410b8bc8809f01742dd85b90c4e00242d383c9036d002602e823706d216e42dd85bf0012023c031804b009a145c0278b911dc6280c508883103d64bb4347404f811e099c047806100ca002402e8513009e0f9c2cc89b8811f3b9411b836901ce0b5c04783c500120174a1081410bf208dc1b480e705ae2f14072808f078a002402e86eb0dee196c37c86f10b72192437192af0a26055c0a581170ede0b6c03f899923de28dca264117811e017411b836901ce0b5c00485bb028216e419e8595178a039437586e3028a01fc0b78117281d051602e84d9046e0da416b85f9178a039432886590dee47bc2909033053e1614aec91b70f450506047800900ba4abc0a0886281cf00240a2805d0b7216ec19e854701cd0516047800900ba1b8c26c9447255e050477181451e7e573c2429133272233ba0a2c05d046e0fc42cd838a828301742f1411780ba06cc63040e78a860e4a047c00900ba16ec2dc808f156a0cf2047cb350012017411b83690b7216ec2de862701ce0fac16b846f10422e5c15f8bdd07322ad4047814109720ad46cb8d411e6e0d6431c8389028a200c76e40e780122bec55a86468013017437586f701ce05dc00485a10fc2209a004c05d0a2e01340248591046e16e43718bfd001211c40c3811718c6066c2a5836d272228720cdc019002e01742dc88cf139217f44de400980ba145c026804b009208dc1b486eb0ca210342038bc50bfe002414a8cbd093e3bec4924009858e002411b80351e8e3aa40cd8f3482ef039c11b836905ae05dc0d89417109906c602e85b90b76265c4ca85fd1321061e026804900ba145c5fe811718c6012c2dd8997132a0e4c2718efa82ef011c0268443046e0da416b805d0a2e3cfc73983f118ca25fa073cafb0362039c0bb8471030d05de11b83690cb219242dd85bd068e4dec29785a10dd6017411b86f702ee129474a815107ca521a1a3c5a10cb21bdc2908346866b017419a8c4e868f01741a341878b42061a19ac05d0b7616e44c18d27179a34ba0d8c3350ca21924361823706d20b5c02e81b1068f0d4462741b181ce08dc1b482d700ba19648f79203140a50b40d8433580ba039c32885b90c9216ec1a38334872701742dc85bb28110d4602e85b90b76270414a85d90a9614d46874209846e08240bbc05d06a1039e2d980e702ee0e4c74285df08ee119c2d6805d046e0da432886f90b7219242dd85bf0b1e47bca8782e9280a01d416c862d0dae4b121c9c5b308ce11c423c85ad0726196421f43938b1e47bc0d8d33d0bd905de2d685b307263a142ef849312da1184a8791ee81cf16b42d981b101ce01742dc85bb02ee2da474285df27f6124c23086ab08ce11dc2c791ef05d2501403a82d30c5a) (ReplayFast.packedGroup 6 0x414c175813b289e047a09dc045000e414c78884c7097a0cd4021915f023f408409d82e521b9011621281c921d2169c87385a321d6001c82981e3098a439420a83a5008a1644100907b296e408401882df293a2b4c17282ed0a8a047c02d42dfa7721102100c00720a6072487481e3097a131c1c241e3800e414c62a907b02820d7a0ebcc3f0af2312a0e4c00720a6072474290208393128426e800720a605fc83d8b9d18aa075c2d285830392439ca4e8ad283af001c8298c55020216a4074819500d23e220e4c00720a631542548147020216442d2882f0b06439ca4e87951926047e1f583f5023d065e10c83a88283116c003c0070849039e0b595170a5e514a01dc02306c6274a005c079040a0e5c1ab87fa800f0d4c00590e7000e438c9dc8fd515a600eca5b902107ee06547c48a5701ce065c875879d21ca0d94590927b279100ee01d94b7204100ee208800b21ce4ee45698fd50076001c87180410b223c440188131032a3e24070949914ae039c1fe840307d6065c22290eb118a195c0d783b706ba25241e282050952016c10093c90766078c87690c105be2c8a05ac195204100ee9dc94b72042128487485a321d6002c8738fd515a61e74872800721c652dc81084a121d20f042d1800b06ba00ec254919128a500eea5b9021094243a42d190eb1faa06bc00590e70832164443287bb107614dc2be400786d252dc51994b72042001c9b181c8800f002c87394b7204204c41fb803b075600d402085911faa2b4c22b805b1032205440b82050f521ff49078b6306e60dbc15981d7000e430405a8799035e3e240a090ea87ef1044a4e8fd5083243ac0ca8f890283039c0cb403b87d60fcc08f400b8b2216942d390eb21d204dc256803b21c6127c1d6894120f60e6477f800b10060fac1fb811f94ae3e2201dc03b204205fc83d811f039100ee253803a823f0ffc52b403b8b4a43ac2d390e90b2243941d3803b204252dc2d290eb0b4e43a41cc811f09a612b483d8519028214945674399835e06ac7ea93b920f500ee256803b035e06541cc8fd4894f52dc817907b03063e2222dce8520a500ee250803a884b0f6c84e440588564a121f2d42d20410f6e0dc8b9f02f2063c83d8bf11f110e669b18f88870b3c440bf902108ca457a1afc17f2041039e0a990dd028e414c0aa90e9029a408403a80e11faa039c87385a521d612840d784ad0402219415d87b321821e9c1c240e780ea16440a3905302aa43a40a6902102a604bc0708fd515a60ec41af90e50f2a12bc0de898d14ae0fac073435fa1d2408425083b115a600c486e9053278e0c4486083850f4a0d7c3d883eb267a2634698438596c612d415990e122f2098426b435f876243743d587af10164794419845b0a8a086427c86ab21da1cf41af431181e24d1c15d95d2832f52dc810803101c22b4c9e381c50b4643a41d88311032e4374870923321821a6415d87c086a741ec0c2834521c10c460cb834f21c10b7e11587e88527050c25340e78942039a113c1c3038201ea071c4fd0e66038c4a586e517f21d5c14984fd01c61d5c113873312961b945fc8311116e0b7a149c6cb08ee11e43ee427b8fba04a45ca40e389fa0a4c07186230c4a183c36692bf0b6611e445b87dd025209ea149c4672b0109ee5ca815920ce0e62071c03d09fa137c407896c807b038c01e861907b5038e071829301c6006400e83530e6a00f430c80bd001a507c13d930108e219f4a7c8a25084a55aa071c03d274a11c41a9862510aa16cc27e946300de02f439a83e50e96038c050861908c20d542c29193061e0bc21a9c6cd069655ac01e861908e20074a3394f885270c14024804b03bd00f6238867d2802187c5bc8405007a019400e837b05261c5ca41403d8d9a00f2149c06100c60194320403da80211c430f8b790cfa10142d985070a0a0a4c031801d283e190401e4293a80211c42d985070a0a0a4c30f8b790cfa1014071884904424eec1bd802327810b7e3ab83530b650b2e25084f2856b12e415a80d885573e9423042a1870a180c98c42018596219206ccc970542366406c8c331582367c1008d2b112644e416f84b716aa4e646ca8605097200541558d9c896f2b046cf80d9186608041508d99096e34aa16fcac11b3e03646198201054236646958897105a1a4425f8b55009e367400a82df097112fea5293990f0636540ea94d70b8e367438185c2840315e42b9820085bf036461983391b3e0a846cc8ac127a6224c89c88950e4a0aa4a5289351b2a4e648a48b548543367c16f8769065a188406c8c330542365c307897285430b7c34b82a11af62b04af7889322720aae4788bd285430b7c19684bf0e5602f406c8c33008626e439987510ea6189430c8175001a2e2c15582db22960a8433c8d40897f03641818c3288eb05d497a42df9b3a036434a8c32840335ec1348d8681b32b046cf80d91af61cb415182b305be08046ce42df9b3e03646bd872d05bd090634b884a81b303641208d9d05bf0b7c1e98b5485bf2f4c6cf83230599090606c8d9f05460acc100c475064e0b7a06cc5d91b2e177c6cc86110d46367c4dc872509720c14a538201002a183c85c881d23ba52b46ce84c123262f4c6a081750a0612fc5c5832716aa15ec0588fdb1002036412045df9b3e52942ef8725097200546ce890f17a5)) (q (ReplayFast.packedGroup 6 0x6940e280b90b4e047c04b89b10ae227f208fc26700be01840238017003205a4026806300ca1fe408f8a6d210642147dd83d3082d047e026804702be05fc4d489a48217092c030805f038a169c0858017014a007403283770d09042e0248047034e018402f804d008e07142d384410e3e25fa047c10b136215dc4f54037823e023c01e80370a9e15444c3408f847a08bc1a5804b069215140038047009a047c16d85a5135a56cc2d18591006e153c48a8047006a0324026804b009202c43038275113e436404790da85b708f41a5811f05b6169c36585f909ba01340239107006e1c7c4d889ab12221c945959317153d0b6e11e805f045e0d1408f8037009a005c023804909a60b6c23880a52ada0cb44b0804d00920bf60cc88f485b7013408f8047220e013402484d3008e1c7c4d889a302160bda14cc00d05b5095e02680470e3d092e0238049034d08f600c823d0487005c0b3411f806e152408f423d808e01240cf822f806e085e2a788b0827f099c2654121a2ea132a01bc037002a24ac026881d14561a6c526872b119229344958979042e254c19284bb109649842a989e9083a27e201bc04b0032005c023806300ca04844bc8a45125600dc47f829702ce23240ae8257145604fc4a99399143a18b42fe8b1120f104fe5228b1f149900de090892b027e017c00b823f22ea25e419482350032011c0248167119205742ed87f70fb246a4117899b108a26bc05892b11f723d5412183451f6e3ed416980371f4108be02f8017047e45d402580470132092c7aa82751edd04fe02f8017047e45d44bc832900c2006408c833f02ce2e12090c06100be006400b801b008e1d9433d86950232059c1e99175047a095c090813f1156242c4ba897d151a08bc39285b7053225742bd80b10ef6264c44b803923521ac4958895b05020f0a14cc8450d4a256c19e83e30a76259209fc329027e249c48388a5125e248c15187250ce21a5c5a5891f22ba24442a98467053104fe194813f12ae22a40a0869f0e4a45743cb92610af624fc4a1913f127504fe19482a3027e29244608a270d3e1cac3cb92611696278c4f9913f135504fe030805f00c6019409f8b1f119504fe194806100be011c02485db05fa071409f81a485fb1fdc41687f50e0e0a8c19487630cf6006c00e82fd145e27642db872725ae53342f88487144227f48a6871b26f90bf602680470e4a12ec2a991072496025a090c04711a2228c46c88f711aa240c19282a30d3e1c9425d92611696159c47488e1024223b217bc04d009244743ad911085d7017c03284490d0e11fa172c58305310b7e2c08298858b2a2c39285ba842f012c02487350606085a15cc019002e011c0248167033d0ade0238049006a418c0d4908a84af013402586a326390806083816683c71c949cd93d283931bec37982ff001a0b72045d2e923a6087c39b86a72a864c1c007808b092a13fc1f041938086229c19a41898e26547a0a2c69f2bdd050661c81410a6e31220a0d1df237631b43b686e50ee60c846098a7b02ba143425c914118de30ac0a0857f18860c6c5d14141a37631b461c95cb0a9a309a09ec1210d4a1034809413b8d4616e209bc3b9269d036e06d89e4823f153c06c40f985562a92077c2b501b200542a78af081a324f495d80bd001902d600a82b4806b00d47ee80b51f9206241338fa6806b00d47ec834f1f9200d47ec801924c6062c7d340b5806a0d247ec403580963f440248fb3026a082c01a80b504ce3e9c16288dc816b018400c801b00c60acc0688fcf03d202d41308fdd05724f3205ac0630566006c0688fcf03d200d402580491fa2082c7d98135009a3f849e38f5b005e02d47d388dd05721edc7ee8257000e033c3da83a907463fb49908fde81a30acc07740b5856637b201ac0491f6601347f084af1fd212a441380b501a20acc02482f30096007439e873505e237b43738fa70ea20aec01a8fcf267e3f7a068c0b500923ecc0268fe1095e3fa42548fe5104e01347f083a50092012c1798fb31fa2082c09a93c70e7a1cd40a282f10fda0aa444e80f923c900d67f2804900963ecc0268fe11fa2082c09a93c7006a03440a287ed28fe03e62788ad306963f22068c035009a3f847f283a500923ecc179804b05e20aa47e8820b026a005c00e93c701f20adc7e791a311fa034456982591eb503e60268fe106b200d41d286fb0dce012c7e8820b00923ecc09a80631cee4f1c7ee80ef1f9e073c4dd830f0b822b4c7ad878d07e60dc2077c06100324f3a05ac04d1fc201247d984af1fd2019403084a909623fac2d0850a80a34bec2794045a88e05d48ad400780a20f6c84e804520a6001c1cc90ea800f0f6c84e800700ae0054969803880a30f6c84e804520a602d487481370082001c07c9021029a27b44f2923b1f12030c06d90e7005e3f541d8811f21c20d3c86e813b022a046483d802701de0bf40918a1308221e543db90ed272e1514028413b85660b4c288411f87b6427400380f9204227944f68f890302444c83d40f981f2438408f81931f11047e07c90e107b6427400380b521d2011482983d921ba0ae4078812305ee1ecc109877481f30f6c1a2909c816b0f6c84e8155000e07140708f89030606541f2907a808b001c0a38c0f1f1203e405a4007808a001c874813d02824082003c045000e) (q (ReplayFast.packedGroup 6 0x1ec35580d719f6005467c872527a6225c44a88470ade2cdc9cc8cf3298e24d206bc07b0d220a7a045cc1b00f631d40458cf9002a100467d408b80f631d43488725056101ee54c802d99fa01ec679802d178101ee93d807a805b33dc03d8695183631d4151802d19ea1a5c00a8cf90e4e1c1c2db8981130a17f458b8b37052e022c2b3825b0db64c6493887bf03ee03dc1ad816302ca123a045ccf700f61a5460d82a3005a33d400a8cf90e4e0364aa88c4119c101ee54c808b19f233ec67e802d19ea06fc67082a117822a7c44a883d112e214440891a90d3633dc03d8981130a02c40ee857b0b7e035c2259241083e3fac2bf827a81af1c0439385910446001c36585f90e861d0492881430f26030c06b80bf1fc9088e1a582430b650776058869b0af20e244398421084617e4225864325661b2a0dfccfb19fa2f0403d8cf70d4a119ca6f8b3709ee31d2045cc75153233f403d8cf701c633b467d802d19ea15e48f98893227223c45e0407ba97e33ea016ccf700f62a6467e802d1836088c06c8bc1056e33e4392861109521c1c35185dd03ba33cc0df85f90c26089c1528ce10116119c74b42a58d3e15ec058877b112e20b440892d9166e537c225877f084218dc1c785c4837f0adc67c872525d206fa0eec2b719f21c940ee860b037d088e15b8cf919fa1c940168bc1044633cc30587c7037f06fc670422399fa159c2c892df112e20b4111802d183619ec1c885f925b20f4c59b402d99fa0adc67c802d19f633b43948c1b18ea2dec5e0402d99da306c15b86a30cf60a9c1e98b37059a00b49c786c3050233cc2fc82a518e90b3654c846719c21a743cb8c74854f33b467c80d904c7136401c816e80f733dc03d869519f501ee03d8a9918ea33f4134827b065a18f203dc73919da33f454c8579056e33e416687670e521c0402186a3054e33cc33785f705fe126424b8c750ef6224c89c8787062e1dac59b83210f060a5c11c959700f6098a166c53d04f50ade67e82b718e90ae601585ae856f0d3467d86a30c1e130459b832b103a51742e98cf30cde1abc5e042b198360a8c19295a7153109ee15b8d9104f6364c15b82b119290ade15b80151b1d0ade6c9872505320c8464a82b718620b345e842b786720a666c982b7192a0ac414c42b7992a00548b593af1b1e36246c6860525a630c41e98b53047e0acc19181d90955096e2af825b262e47ca158cd9117a21a7c55f82b1056e30c497091f911362a7caf78d8f01c635e215bcd9105fe2f441588abf0d3e13dc5a984d5273207a46c483150cde0e1a158c2350d3e363414fc669065a17ba14ccd9104f7152406c408b8b06022a076c84101d9022e1ca808a84e307a457a420f841e2a5a135d4f125ba1264ad64177910205da0c9c2992575005e00b819284cf005c13d4227802e089a12bc0170b2d08e600b82388497005c1354243802e165211ec017053d08be00b82708453005c1e84217802e0cc20f4c0170d99077600b831c838b005c1d04169802e1ef209fc01728dd048600b8228823f005c6354119802e2332085c017063d02e600b88ea812f005c158408f802e237a03dc01711a5019600b82d080c7005c45b4061802e228202fc01710f5013600b886e8097005c4304049802e217a023c01723cd00de00b8858806b005c424402b802e20fa00ec0171001006e00b802a803301ec00bc047009a005c00c8441003622bc00c801704ad006600e80350032090a01ac01b00c2017c03180651196006c01a88af1162006c00b82df116a00dc29d88ac806f006c02488b3006e22ec00b82df116a14d4464804d008e4e944b188c1117218043d040358036012445980371176154c026804b0822163c01a88c11516225c44a8851107a55e445c88b1011e459c8a685f90dda17d201ac01b011e4e9401a408f803622c42a688ac8093006c0268049003a025c269857f011d025e00d8097115e007400b804d008e02e44c5857f0e3d02e600d801d04ce025c4578017009a011c523871e812f007400b82e4811f22d429b88b0803b0de400bc019048600dc00b808f003a169417583450ee5007600b806100be071200bc06100be006400b801d02322894047833b0241023e00d8035842e232200ec01d00c2006419b81dc803b017c00b9175027d006e030805f0036071415c401b8572006400b8267003605a45ea401b811e16942d180470afe160400d801d006a025c2a789af016224aa04bc047006a26840588914803b099c02f8017003a019493d83d306f645d4141804d008e012434288f5086625fc0ca870e8037099c00d80631366153c4f492d324f60f4c49f81e913be2464473408f80be013400b8097011e047c05c810b009a0124269823c823f047c030805f038a1022085c10b023f005c02f804d011e047c05c8049012e134c117823d931215344d9422f809a005c047805f023e02e42bc899f0a9a276208fc04d0092025c269811f0af21584506411f93ba159c4f5408f823e023c085411f811e019401b805f023e11fc0268049012e134c0238989134627842278fe30162245a047c04d0092025c269808e823f0134024809709a6047c117823d0ada15dc4d2423d934615c44ed422f802e006408f8169056d042e17b80978216025c08fc019002e059c9da4097809a005c085805f00c20124023801902d2) (ReplayFast.packedGroup 6 0x35482e80ff204e03c409891010cd655b403387bb1066164c1654003800600dc1468003006e43fc04d80ff1566000c2c880d3019a00ec87c83b9006e43fc06a905d01fe409c078813100823c9c07485d708fa19f41f580310952139c942839728f210dc87b83570d46002c3fd836f067a006440281530f5e43bc088821504320acc89890e12206093c0e640318006164401d90f90bae03a4066803721fe035482e80ff204e03c4098804100b200c46f490ef042a086487086c1220500ee069803b1fba000c2c8803721fe035482e80ff204e03c40988041074e12bc20d9101019a00c408e80e900da43dc09383eb088e0f343ff82b3105600e439e84f4824f03a48ed847c81a700dc87f80ff204e128401d80d5006e43fc82e81cb21f212bc2088fdd01fe409c09381bd0a3603a4ab680030b2203c40988041006201b487b87851012201c3d388290222034c27a403180624bdc39e81788397000c01b90ff0856026a093c003006e43fc2738058807700dc87f80030076026e2c9910080db0efc10281cb02a6006201dd4bb000600dc1464003806e43fc07f80d520ba026c33584af21f200ec001812726c601b2093c0ff204e51ec3cf820a807700dc87f80d520ba12bc87c866b09520ec41d6821e8007026c254803701aa19ac08e8fdd21fe417425790f9019a03fc813813100620104793834921de0c448648003035241fc5e48a57293214b41f5868b04a6001c3149189042a4a1490c90f72b221fec1ab94ca800703fc81380d520ba04c404d80cd1fba12a401b866b023a0d248778311219243fc25790f90062010479380ef0b4a2f1c5e480e114ae5264296868b04a6001c3149189042a000c942921921ae00eca7c838b2b21026e01b90ff01aa417407f902701e2016404d80cd1dfe02dc1a4851a816f03fc05b409b80b2035482e80ff204e03c401890ef0d0200dc87f80d520ba03fc81381310396026c2798b671051016601b90ff01aa417407f902701e204c402c83b1075a0ed412490fb21ee440c559822921de049c3dc87b30fde1e9c13a913116c613b417c427592a22f2210fc29f21f5033601b90ff01fe033201bc11d0542035407f85a3006e55b405bd363179100de15085a32202169c87d81550b22035482e80ff204e04c40188041178e2f24070936314ae52647ee83eb047e032c3ce841921f20eec3a38037040a001c02d80b7076609d4881821f21ad0a8608e815501fe303c5e441798062479401c87ab28e1047655980ff81fe3e3c150818320fd03fe150907f02f2035482e811d11324d6496380ff229a4d8c7ee81a905790a86a5b8178853f101487b417982f2084607d8841139d05e6854817920fd03362509026818f03340638f8e8417290483f40d584160354a5b810118aa051c5e4806981c201a4607420b9d0a2f1a0e5d0ef0422072c86440d59d0a2aca069c73d056600e2063cf2701aa034c06390fb21c23f74a2892230d1609441f39338839743bc793820b042a086486b90e1220651cc0e5426f8b46128a131c2ad05b109261d383ad21f20d7487b4225844a174489341fb83f6219c2b742239ed63d6c0d18f7e840f1d443a982250a0e089c01b835483ef126400d41e18a6e07820f1d30f281a16ca0f0c1e10b82049429e87191b7902462b6809083c314dc02781e10a7236f20f0c5370b820f4c09241d787a62d2209dc13b03ae29da09dc5730615003e0fb81e303c22ebc007813b176613a49368bbd0d2a0ce45dc8bbf03ea45ac5da41f782762ecc0f08baf0abe2efa0f1cbbf02762ecc0f08baf001e1cf4131416f89b205ba09dc1e30aa60a942c08bbf17562eb409d854f177904ee00781e1175e138c244927b176a09bc1038bb9151a04ec0fb41e383c22ebc0f18223176215ac5df4223975a153c5de95cb03ed078e0f1926d1779078e0f195cb175a07de2a68ba883c7297c6478bb083c32efc0fb8bb3053e2eb40fb8bb303c607845de853f175221dc007873d03664eba0fbcbad0a9a2ea49ca81f683c7088c0f181e1177a092444b82a08493003c5dc8a8d0e4a2144423927b176a199c34983091759088e0f18bb9001e09245d98509112e211ca918bb504462ec45d981e1177a003c39e916b067200e42a388771751088e1118bb284930924152cbb10a6e2eb2124c7370542225c0f18bb9272a480c5d48a5f0caa0922150c1e3001e1c94acd8a5e83c7078c5d58bad0f9207de29b8bb083c7003c5dc8bb303ee18045d6870509d6078a0fbcbb31756003c5dc84a9151a54fc0fc85f9176215641628bac83c307842a88ba883c307dc5d99395176214d45d6400f977600545de81e1175a003c5dc803d0a962ea2007c015177a297c5df800f1756282c5df857b0f11003e00a8bbd14be2efc41c888b1106214489295f1175e1cd4182858309fa1d5c2b484d1001e17e41c0858683c307845dd429f9762088e2958bac83c307845d941f78a822eb20f0cbad0a8200545de409f864a497a024c09f009106fe12384d905c644720b2c543009d058e5388aa715022c7c53040f78602078400240d78e761192045c27b02d6140483e404f99fa2f0403d804f19f619a44868c74809f01ec348801519f21c9402782b118e9013e027807b002a33e430286dd19e5013e03d8691011631d406b8339066e33ec0278b3681af022c1548c75046a))))) (q (q (q (ReplayFast.packedGroup 6 0x490c372868724f645340da859f011601d41bd40dd8b2213ac5e7911c81a31a1402740c986961b2a062c4a12269030ea8d8377077e16a205ec551014f153c0274025814e00940f240a7846e091c2a980a724f62422053c0530af2004468b4053846e154c56780a704ee014c6e3876501ba09ec2a685be814f2b3c053805303c9029e6e48015017a32946e2833b0672029c6b0813a817b00548e2916b04f637142df94af1b81014e5678dc900a610d4348866905ae3292029c237048e154c23386a50b5e537c35e834b013a118c2df89ad0626014c34240a7814e02f42b9857916c102f65bb856d16d5029e52e8a550ad6294a050c285050e4792049c093038a0bc204ec1c103860d2c10b86ca810b19fc809858e80eb1a1c3b2807308da45d401180750109022e0b5951707ba545203ad2d324f610ec04b402180224b4c027802116fe01d448d80210022013c343876d0dca453404583d329e5022e008804f0d0e1db43728021229a01d496993a524f6025c6569517283d01d69698011009e4e9401095cb0d0e1db4372914d00ea0a0c1e994988043004402786870ee64e94969927b04f605ac28083d3013a18ac800853106960d3c0ca82b5000e022c7bb83c328be00840f79075057605b204ed2d307a605aca068a7913ad00461e98010812f16cc15a8039143500461f592d3002206e404b80110372246c00881b913ae4b4ca02409ba5a6026c5a7843c81374b4c0534097a9c22b72025d27b101e19ec025404da5a64c3c2d9403da9c202a48ce8a048023005496980970a9a49ec092803d09ba0134008822d06322d62008c011186a32646b08da280230c6461b80111939013664f8b5b028200446d2403d8a9a00f429d827b009a0d143b8404da4f600f41f5930b0a76153413d859f06fa151c02680d8807b153493d853b04f6167c2a380d907d600f42d94097802a14ec2a683eb24f619ec025827b0b3e0df45968077868a4eba03ac5a5007101362d286848097526ca7d80a92b1a1b2c039807100ed00f6a4d93eb165900ae9c595690d9500a670180258a9e09ea001c0d101460c1400a8003067e0d540f480568007028c182802503d2000c1aa4025804a025c00a895480070c1400187570c4a15a4a5680d1017a529c051873503d200f42d980290099000e068809b0006012c04b8025014619fc7e5800f02ea027401a80c300561b2c4d68b872026273401e823f017a1cd40068557294e1aac182873d068a01341bf8074813b03bc5fb8ba117de09045f0400381a2000a04dc0d1002a0cfc0014097802a025c01280d1067e03e204bc0150be5011619f809a804b03e41a280d101f2012c051867f1f9608fc18294a70e6a02f4355873d009a0094071803d20260114006802b006a559c4e68b87135a1b2c061807581d6092c08183930272126407688db05f63fe2022c67f0146009401e80d101f2012c02683051f96529c39a80bd0eae15a42d980298d7211e42cf84290052567c17081df22be246a014c661012e01d2012c0d101f2012c051804d060a19fc7e594a7008a15a401294d30a4627540f6820303be0e3408082392b3d009618280450ad2034407c804b0146013401280290cc2167c04bc527020208e2014c305008a03e406880a3009600948af82ed0eae15a40c3867f294e1cd42498129099e04ac08c802903da567c07280a1013a26b43448367003500a60e98261123500963ab86230cfe3f2c0ef802502b2080c8c780c50052124a022c0f90096028c026867f1f960c1439a855702ea142c0a580450926167c03a404581f205d4068804b014601342ab850b0296011433f8fcb060a529c39a80bd29a601d404b82f1040607444e3846f017a0c1406880f90096028c026867f1f9605d42ab850b02961cd4a5394d300ea025c178820313aa148c30e804503a2271c24d8487038e0b841cd812f001a08fc19086ab0e7a02fc0d280c9128e29fc0788b0115b6270c566872f161d03263c090f30aaa0bec59881da812f073c0648a8f2b3d01d68c7823b012e0bc2026c0a3009619fc00a807f01c6404c2c782b90b59012e18280a3002a01e403880750c4a0134a71861d02ea142c01e804b02f900a60148b9481f30c14051827106a9000e18280a306aa07a495691db002a05545cc813f2476030c5c395e7065e000a068c0bd061a034439a80f881a3010c42d84750c1e0342078c0f1152903461868043017a1cd415480d10556145a078c01501e233142a48cde81f30aa40c940d18e6a0342078c0f1002a2532078c54901e2005459f40f18ace06ec0518015128a19f47e58a8d0e5647cc44b91a9102221442a48c91291607740ad803116de32aa075c49706cd03563b3813c81a71f541a340378dca00da066c703106d032637d822e818f033c12240c58d4a247205bc1470885028e14e82970686028c05b40258e6a02f4918811b001a053c01281fd03bd02de00a809a8147529c39a80bd0086095c07c405f8242017c2d4409b865e002a036c4390146057465a406786722bba018c2c7006101660a894bc80ab144cad28cb280771ccc0ba8752806f1bb41674031894a2b9a005c0030016031c854400b8006030c79380b71fba032c06280c921f63e3c870800b0b4a00c401b91db02ad00de10e83cb04a20d42018c6bb08520fec075400b800602dc02a803721fe) (ReplayFast.packedGroup 6 0x15fc2548001004201444eb8bd9030a0d1407f405193ae2f640a68fbf284602ea010c9d700a2066401040519ed606a47bb40018b224ce49e3819f0b4a168c0708a3d069201e4844907d20863efc1d8814317aa05341a58007042a022c0008051000a153c29b89f48117032c1d880d301621f8c11f8be280f3061401040779d0a2f541f440759d92060c73040678afe0af202dc57f00af001415e404d800a013471085611bcd013600285670af23742025c057000b001403a403d8296016a010c3450015005622886b4800b04740024011818a120c8844005807a019c00a802107a6012c93d8005002232bc026808b1965013600e83c316c9004601e8021000a1c941e9927b002208b456f914923f2226c9e9959b1bea355c33d801d20250046025803d002a00840338005011605ac1e98095009a01dc0088b3b00f22dc204ac3d3238a026a045c12b0631013601e816b002a0f4c025804d25a628940088c47183e01e61a183c280ef19cc19482310e06076415193850fee1fd43ec87e7049a0b0c04a810c80cf00f40338345238a0fb414c4067807a0f4c1a291c5053201e42a68b3a80b71cd4230404b8096169401e83d302d6016c8e2862b00ce275a02dc16b0591012e01e816b25a602cc31585a701c500f601e805b07a6022c025924b0cf6329c02f85a725a65014071405f8b5e16a44d6861f02aa017a02dc03d101e19ec93d857f00b601dc2d989ff003a0f3a02dc3d301161694025c04b01e100f6002927b01160f4c02d92d30eca0084008803d0386025ca02804f01d6559c2d380ec81d703ac27185bf092215fc901873b09a216a43268661080d025e00892d3233a492c027940d0b7e168c08784e31ffa060c482403d8022008400a92d30eca013c5ae919d0baa16fc271803d123600343c5403d807a526c04b405b87a6022c93d8011027e4b4c4998a71184624dc58d8c25180e1a4401087250b22457418c9375238615ec02784ed09de0a2c144805a827f008439292d30cf603540088a711636301c6af8c1881170f4c34383dd0dbe4e549d2927b011653cca4b9499140a16ca095c4dd0b6503768ce857f02560372029c5790ae6014a09ed171073a11dc365413b80422c242a78ac88263117c9ca953924aa160405183ef01ce16a2097c25911e504ae37d82af020e023a048c091090257ba094c88501dd047e0f5847b03e1046e1e380e90031037639d83d4816b513c0d840b3a61e50342d64099897a035a03ac07525a6005401c80b50166151cae5804e80eb001400a80b525a601d4059856702d600e4845815f04f501d603a92d3002a00e40df407580ea4b4c04c8015007202d403583451435026600280b50132159c2ac80dd096611a400e894500222a7206ec005016a02642b1856725a6005401c80dd0cf6572c65383e3041d03763e9811a81334b4c00a80750072037404c833b280a572ca7083451369026604c92d3002a00e401080b52116057408f8021000a1c94539801314c5049e2a3816481bb02649698015007202d40b580dd0a8609ea06ec1612115026609380b5000a02642b385630abe2a245419133150d0266969801500ea00e419d8021016a04a409595cb01325384a028a8501ba26d2095d2d3002a01d401c833b016a00849da803901322a1408fc21301ba44749878b4c813300e405981bb005a2ca404c811e80eb01d4093c531016901d609392d3016a005401c8129197601d2094c27b024f005405940758a8e013a002c01100ea00144af4075800a01d493d85371b5101d6921871b00ea37ea002c005190e04a40958cb8800b00540028695024e04bc15a80392b962562097c0150e3200741e14127800a1a546148aab02ba013c087868d03ad001601080051a724b4c6148aab02ba049c0eb4005800a4e0c2e081e100ea3812002c129000a04ae9c181e08253170403ac71907ba4e0c34380152b9601d436f40058042181438c8b77065204a419c82ff000a07540fd8bea8253312c5d38127854625ac11883232aed008609386870ee60cec093812b27060054036814124f600840878537025600540939383028204a46fb868d16e504ae093801527061a1c8e295cb24860cec372871b229a01d601c808b293201d2093c015024e00446414129802a32d2093c127002a0f4c0088b44824f004400a804f065249ec6948129024e0502094c10f0d1a057455341278672002a08fd0b526163e6a03cc329001501c603c80711252006408f818c824b08ac0c64101a6c6067a034c10118aa051c034411d8a6e0082089d3950b020f8c341937b08be102c1ba93632321034e1d8805b0a9a2e22051c16b293a02248a0810902cd018e8d3827d099901762cc896e803b0d0c031829705360d2c02e8151003a05a41e083c90c3e028c16a94fa8147018c1a58297023a0172031c29b0696028c09281490b66018c14b86bf08e2526c35d8129024e044c06989d682530d2c48d41278696028c09281490b660a5c238949b280a275a092c0a3069616b4090ca1b05690476a16843c82372c1c077855f15a904660f282951619044607d8bf104d903e6845817f207503b607692d3281a147a078d2d3140103b6985945f0d0e24b2071c3d3004216a407580c5004249ecab483ff2b9605ac07140eba07206540bf8f9929324222071c17b09423d940c1900080eb)) (q (ReplayFast.packedGroup 6 0x14dc29e809480e728d4a4b896680b701040178135018d0166001853d004300841f58182804301cc0108143018a053c33e847107ba4e54aaf8cad0ece03540b483690176073c8e38895104a016404b938f028e2c6409f40598286471c44b8851105a1c0c056813f0d464ea4ab5825f0bf254cc059402180e6008454e805900b6160c35e405b80b201cc574872508e21c0405d805b27ca16cc2a984dd04865004434883480b711c402d834b29f255aa02dc05b069655aa02dc0bb08e21a8c98491a100b61c7a02ccae908e201cc02c807b0176163c94285af26121c7a03dc36900e61c9423887011dea17e403d93e50b66154c26e874110fa21d4416912523e61ddc57086330d3e4e3c93c8a6880f70d2c4a2405990422b3c57484710176163c8e385af112a20f402c85f9019101668b3827a8043008402c867d01aa11c4aaf933901764e5465692850e3e154c56d82bf159a122400e956b28021a8c2fc86771601016655580218d56008406a867d0a9e01ea010c059017600844419125106a471c2a985bf29a6480c028805f048608f2010c0590e0200842ce8a4f23562a846f8816280430cb4010405981761a7439284710cfa557c99c9395195a4a1438f85530eee225c428882d06d201642a78701157a2b0c33780ad0b8a1274562405981761a7439284710cfa557c99c9395195a4a1438f85530eee224c3c38701271e0164005859d0a9e294455e8ac504ba504442740598cfa11c46569395064202742d98059156501ce3558157117e22f45728087154e19f423893952abe32b406a8b0b00e6009c99c9285017606dc2ba8897112a224c42888250f0e46ac57b938f15fa2b2442784e1073e0e2410683b509ca3f8440f910a810f15440ab407395220cb40ab4015800a0054039814309fa05a43968161010e050400980d280e7005427e8169028e12240a1872d028207340b080e112e601cc06940e1802a050c0a384fd02d205040e68537029e1d9c39a800d060a02cc244872d0bf2040c070860d012e2c5c02a80d281c31cd40b0813f0b6e2c3c28e80d2802b050c00a813f0e564bd40a080d302c2004c0a140159606051c96080d30282183404b860f0256199c2fc8161002a03141b68325108500562fc860f0256183404b814702c2050c0a0823501c20c142b492c101a60a8c38886670b6a185430b801501d203bc07b81690fae0bb48e940f78ebe1cb493791e081d3089c22f85b2802b058418281870ad204ac2fc81430176005407782270b5a16cc2a9806508e603a42c78169229a1cb451d40e9860e17ac13340e18cce050c3af8489091605a40a781f901760384062939501de00562b1801481c316d435091fc817705942a78aac817309a402b40b782820c9406940a593ae0fa4911819e810f1cd41828043066e1e0c97a8505040d02061548735060a012605a82f080371a2c94d8049003501e6190848480eb1c0c2fe825a80e7038c7918b0e80ab1d9c39a8305008625cc15489c505561ada027c73900861d9c16740358686001a013ca5902bd008605380ba8033006407080e900e605348ad850f04de10b439a94b70a4600844b481788047422c83181a91fd500664f283450b4e009c1a480190046016403a8034803305341a28349004e169c0278055003201d69ac940d022e098a02acbe3075d013e0a68345085a168c1a580272532169c3458111009e006405c83c929ee08dc13e80552115013e1a280f72819009e5cc85a3085a0534174852302f1009608c853d0049008e0b9840f0102523200fd40d085a007c03a80d6803f2794a0689fb00864d64013814d09f600648ce81791d0a0d245f1868b003e507c8e88bda803f46740bc85a70e762d0a008cbd90c560384052808700462f1c985826102f214942938191003e150c00885a30325007e5ec862b26162f1c13080e1014a008c04381790a4e06443b386e5003e149437d80b7017a514402785470326051c2d28a3d00f20fc484041918dca0df4a889356825304a48ce8178825304a40058191030a22648384129a89e5144094819f030504a698580e1029a173405240178ece07dc00b4005800a04a208cc00502310746002843e839f00149094045800a0112014c005005100c60028030839b001459741cb800a0cba0e3c005173507160028aea837f001449041bd800a11320dac005138106660028454832b001422e4193800a191a0c6c0050465060e0028b1282ff0014590417d800a33ba0bdc0050a6501fe002807e82f300144b64175800a231a0b6c005118505a60028ad882cb001455c4161800a29aa0afc0051bc9055e0028b0882a7001470c414f800a2b9a0a4c00518d1051e0028aca828700145864141800a2a4a09fc00515fd04ae0028b04823b00146f0410f800a38a2086c0051ae103fe0028bfe81fb001472040f1800a335a076c0051c0503ae0028e3281c7001419f40d3800a29f2068c00519d1032e0028d36818b001455440bb800a3212059c00514b5026e0028b92812f001457c4095800a36d2045c0050e4101de00880d0801f003c41c8883224a01dcaf88b2480ef153c531400f800a1a445f28a6b174a212c007406785461d7444a889310da1e1c31a4051800a480ca6980dd00be538c390823d08f213fc10b40018afe05ac002800100cd00860f19359008603f2000c0770b06) (ReplayFast.packedGroup 6 0x457c0cf4005800a00c4006813b001e006c00985bd14e6004c1938a84801f003409d800f0061001600280290025003e0028013001e0c8400a853d0041005639280130e02001405c87cd0aa6015c0c1854f010e130a007c0050026006c0148a850552004c0078ac32732294427b8a62801f19a4217400d800a003c02b876700f2002c19b8767257e1cd497a800d00a9003e007809700260ccc00a800500b21c5c00c95de802b005400780590e2e001442b8013000a000c348804910b626fc2d7400f8026003c2a78a72801f0054009800500060ccc005866900362a14040890f001d006e2a78012802b004c001801b0666179444487e70016016438b8acd14fe2a5415182c105e6244c01d801480b3016402b40498aa6006c009800300920664567872d0f99012600980030d2214dc55e8a850e5a1234024897a812f004c539853514ed0166002801300b24afc0408333001501663b380130062016419084850665016600980030cd201643578a6914ca1c24396939280b300140098003150a281c543872d0a961f340538575026202ea018c0130a9e2b3200dc0130e1a1c2c539401580261d745808adb03122b32009c143002a055c3928059237e050402b88932272004c00d826901a60a8c8eb81608027051c018817b0036050c00a81570e4a09a4069801302c100c60ad801b018a2dbc018405980b2050a00dc1430036016634f81608037006c0b48143002a055c392817502da016405d81cf238e225c44a91a91022211c412883d012e04fc0a38489257a11643a2916701a203d41c083832402048c2fc952d0f6e05840f980a1032e02bc229827304f1025e02b8515012e050c0b480590176471c44b8851002a055cabc8020812f01640b4801502ae03bc2c6816f028501660c18059012e05a400a81570286051c271809f029e04644bd81f5112a20f406880cd027d027e0a38059012e05a40a1801502ae1c943b3809f112a1ddc4718553010e03ba04fc01502ae138c0a18725107a459c066939d0bf204fc06080d10aa602aa02cc169028600540ab8725028e027c08980ef0abe238c44a8825107a45648b3838100b1027e0b4801502ae051c2718143029e25ec2cd8895070220f48b380598bf22db405e80ac8037015c0a08059112644e404f8059112a20f40b4801502ae034c0738059003604fc0a08893227200540ab85f90bfa025c95b871d0165006e3b38141028600540ab87250bee125c24c81610c8a0c840e680730036060a073d167028d01660a1801502ae1c94abd8160805301640144021804200a2070c2d50051037609e8028805700ac0144003800600a2042c0850051027604e802881ab1aac09b40d193ee00a200ec01d0051032eab080288193109c01440c7935a00a2061c557005103061b08028817b1aac0c640b78d560daa058c10b005102b677a802881570fe401440a38d564d0204dd19700510256355862e81231a8c014408d8cfe00a203dc6ab0d5101c6238802880cf1b2c01440498e1a019a01bc6ed039100b63798036805301ec046802900e22b1c64e807104d230dc0248db7018203649ca8551005902360388049158e360464e8db717ae09fc0a24087822605da040c4fd0afe0d142d6407580e60d52038c54f00910176038811a8093021c024812b00ba03f42bd91330219017602e80490afe06540a9405d81e204ac02e810d01fe02c40248269029203f4151807502ba08d43df88870e4a204a03ac04904d20524095805d021a03fc058849102a601d4294815b0376173a03ac7670c9a19541ee8a67011a06f47f1405da266012608e80ff009207cc07e872d025615e402e810d016221c4078405d80ba03fc07e869f023a04ac2bc872d0eee224c89c8897105a06540a98075029203c48a4815d23ae025404d86d10bd24e640ea810f2a7203b4048853b0c6e032c2e583690f8501d607f80fd023a04ac2bc872d00e9017607880ff01fa1a7c08e812b0af21cb43bb8893227206540a9804903e6282443885db02d6052405580b106420bfc0868a0f016a16045f894b700b9012607e811d009215e40954049823a1cb407f8049029201d650480f0809301242ee80ff0d3e0474396812b0ef603c444b889302ba45743df882d10a244e404d86d1012a1e0c9cc808103aa043c0da84cd0b8e568403a80ad0b9219940658153021a0da49bd404981d61ce408e872d02561dec449913901e2028c15482ff012a0122051c0f101fe04743968a090291025619b91490135022e7eb905503464282039c34300160d2c0458a25087a4d8c0398e85012a067c19980b680e70d0c1a5808b087a00740394095868617a2045c34306962acc07d834300160d2c420829080e708840974063901a404202fd3c90e624682028d40d178d0116365875700c500f60218475007a4bd2012c6e100761fc200fd30d0033168c2d3834b02aa00640f4805f0aae0274287805103a22de44a282d5267205fc9e4871e8033070c2d185a7003e0064012859f008a028c29780e700e64cf406180bd0d0a1c7c0684073a53204240b3884107bd01169da8010804b05ac02b802501f1007e0e1834b09fa13ec113804500e605ac00f8bd480e74e548ce80dd24064cf43e8808a808b01cc134804480e7070c0b58087003e011427d82270386169c1a58073055224a2043c02900f7))) (q (q (ReplayFast.packedGroup 5 0x1bc04491f126722754a8b95e90012005c07d87490b6100ce0028033034d00e60d289d5163a10b407d808e8067008c96e85ac803744cc01c9539003652dc01940398b02008c004804310b600242c0803b285a00e42d7803b00c2450437d8928807700e42c085ac807300242c08023296e0d14927402982d600a2013c16b004700a400480231d0a00e2011c029068a00140138023035606b47d9800b26c606047b5402380463a14014803380720022011c029068a002c0028023004e06049b18f9a804f00a41a283490696009c0e080190b22001401986ef211241f4003908b0b522f1c7429043008206bc2568fbf26c63ddc004802f019e0174149908c806700240148039008600cc1eb802880730d140d840339d9200243b38029004e08243b386f50de61ba43708005003207040e18349068a1d4c16c806d1e9e3d2c78d80530e7e134440d8f52805300140d080270b5a001401481a5001200c60a5804301320bbc230402980523a140ce800480534d8c48d402780fe0014025819d004e012c294849909221bb4a78800925760482013c04b000a06740048027020a1d9c021819a804f3a140048269025a4e9c03789c71235008697a80088037160400285ad04d6281426d4015866e0022006c2a90a2e17a2004c009009600241a2800b00120d140068115179207140e580090386070400c8349037200340b5815b000a295c0348841138e1a2c9ca8131020e04240df85210b4a071c656948b0e461c9439680930eae009a004c009001a2d3c0068bf115660026500800d2bb2001c002800d02d6038c1c6936304aa09941a08015034e002454789d5003600845f984310b0245ec0d98735111a0bc2010c01b000a0034a8b838d26c62fc41a08015034e0084014800128d2514c2d940298366163406a806b11f2036402f95d48043006c002800d071a4d8c1a081a7004206cc2c6806b1729008600d8005001a05ac071838d26c60954aec826517e20d0400a81a700122a3c03d873905e2179c0ff8a290d6616840ac80648037001400687d502d6038c1c6936304aa57641328bf10682005413081a7001208fc0648091000600e400080dd003601c4359401b8066267401f81390f020a3c90b87df0fd6006c1d2900d01162df484a401ba13e424c17a900a802b00140068bf1071a4d8c0c58062801b0054006801b22be0404002401b801a18aa00ac9d7001b0d14006401383860d2c2d28013013a031c03380a928be55cc070400d801a002a009c08d003a070404d80010162195488f8085292a149c10d86fb0ef9003e2c580010b1d0036002800f064210f40068a24801f0c84028400da6c6) (ReplayFast.packedGroup 4 0x5ac1348017056a06ec85a85490099005e0028009004605ac4ea95170faa1cd497a803d002e022404180388007005400d80030051005600d8015003b000c013401589920054071401b868a00940028015003616cc01580a4803700940008031004a1684039803700120bfc00080150036030c03380c70a1e28140a889c5044a0384054891a8037168400480050002001c052801d0faa05ac2fb801b12e21ab443583c913fe025201bc025000a00240008015004200c40f387d5014900c60b8842d0c55009600a81b3060a1cd4004802500860aa495d8031066a0bc401b821b1226464a01ac127056900ce8798f9b20c6446c88e83b100b500be00c81c300020ef440d80a3081e1a1417e85be80571694015802f1236020c072917913aa545c004816b002e080417382dc805f0004015951728d20024002933b0b421694742943b17e20b4c01a822311de0a0409989390b2200bc0c7899d20c203cc4e58fc924e642b41d3855d0f261e6c2a6807c8057169455985a5042100761c68aa28037000c2bf801b140a02fa008c01d0006169400893bd0696031a00ec0030b461694a5b8a57003a0274015807680070024011800305fe0d14a5b8a0e8007000c1348008800700ec019801b0046493406f85ab0006281201dc01b0066008c06f85ab249a)) (q (ReplayFast.packedGroup 3 0xbfc15a800f29a60e6c2208565008a002c00380b70065003e0008009000606c400a814d009e09a491d80db13da00d4480858c8003002400a8003036205342f482ff055200640e1801d0b4a000405a8021001e013c10d82f10dda004c00d80cb0021004e5f8846a801f002400a801d0006000405a85a5038600141a581b1029a17a417f82a9001e05ac00b801300164d8c51e8007025206142ad81251036011c2094017801205ac00a8019003a008417f8003000202d42d2834b036205342f482a9002e049400d809d010a047a00dc5a5069600bc00540178bf6019a00ac00305fe01d2001c003002a006c00280230012) (q (ReplayFast.packedGroup 1 0x102c0be40058012005400181b1029a0bfc0278e85000a1cd400640058002002400a8269003e000c0d88e85029a013c91d91db13ca036c4f680050696) (ReplayFast.packedGroup 0 0x2400a80030362053400089ed247600140b580230b1200b406b864b0cba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30583 : (runProg 6 (evenMask 217) (s30583,get4 s30583 0) p30583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h91 h95 h96 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30583 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R (R Z7067 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u91 Z958 91),Z4654,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1966,(R (R Z5309 u87 87) u127 127),Z1966,Z1966⟩,⟨Z2671,Z5832,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z202 65),Z3868,(R (R Z7376 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z4967 u79 79) u93 93),Z1182,Z1182⟩,⟨Z2080,(R Z5528 u93 93),Z2080,Z2080⟩,⟨(R u117 Z2784 117),Z6122,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4186 u127 127),(R (R Z7767 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u91 Z1422 91),(R (R Z5050 u79 79) u127 127),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,Z5674,Z2276,Z2276⟩,⟨(R u57 Z2947 57),Z6450,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4473 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1765,(R Z5177 u127 127),Z1765,Z1765⟩,⟨Z2429,(R Z5757 u106 106),Z2429,Z2429⟩,⟨Z3317,Z6803,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R (R Z7117 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z4692 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2002,Z5356,Z2002,Z2002⟩,⟨Z2707,(R Z5852 u127 127),Z2707,Z2707⟩⟩,⟨⟨Z270,Z3967,Z7438,Z270⟩,⟨Z1235,(R Z4996 u79 79),Z1235,Z1235⟩,⟨(R u46 Z2149 46),(R (R Z5549 u93 93) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u53 Z2822 53),Z6210,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z500,(R Z4230 u87 87),(R (R Z7852 u64 64) u128 128),Z500⟩,⟨Z1500,Z5082,Z1500,Z1500⟩,⟨(R Z2342 u110 110),Z5691,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z2998 u106 106),Z6562,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z709,(R Z4516 u106 106),Z709,Z709⟩,⟨Z1818,(R Z5201 u87 87),Z1818,Z1818⟩,⟨Z2485,(R Z5774 u106 106),Z2485,Z2485⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,Z7185,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z4722,Z1087,Z1087⟩,⟨Z2025,Z5383,Z2025,Z2025⟩,⟨(R u53 Z2732 53),(R Z5871 u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4112 u79 79),(R (R Z7511 u64 64) u128 128),(R (R Z333 u79 79) u87 87)⟩,⟨Z1311,(R (R Z5014 u79 79) u106 106),Z1311,Z1311⟩,⟨Z2221,(R Z5569 u93 93),Z2221,Z2221⟩,⟨Z2904,Z6282,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z564 4),Z4282,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5133,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u46 Z2360 46),(R Z5710 u106 106),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3073 u64 64),(R (R Z6670 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4572 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1859 68),(R (R Z5248 u87 87) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2560,Z5790,Z2560,Z2560⟩,⟨Z3462,Z6934,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R (R Z7286 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1119,(R (R Z4925 u79 79) u87 87),Z1119,Z1119⟩,⟨Z2059,Z5408,Z2059,Z2059⟩,⟨(R u117 Z2751 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4148,(R (R Z7651 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1340,(R Z5031 u79 79),Z1340,Z1340⟩,⟨Z2244,(R Z5653 u106 106),Z2244,Z2244⟩,⟨(R u121 Z2931 121),Z6340,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4388 u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1694 65),Z5157,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2408,Z5734,Z2408,Z2408⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6743,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z901,Z4608,Z901,Z901⟩,⟨(R u117 Z1909 117),(R Z5278 u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2634,Z5812,Z2634,Z2634⟩,⟨Z3548,(R (R Z7021 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7072,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4668,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,(R Z5329 u93 93),Z1973,Z1973⟩,⟨Z2692,(R Z5837 u127 127),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z212 65),Z3876,(R (R Z7391 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1195,(R (R Z4971 u79 79) u93 93),Z1195,Z1195⟩,⟨(R u57 Z2086 57),(R (R Z5532 u93 93) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2788 117),Z6146,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4198 u87 87) u93 93),(R (R Z7811 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1431 96),(R Z5054 u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2289 u106 106),Z5678,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2951 57),Z6474,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4480,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1782,Z5181,Z1782,Z1782⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5762 u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3337,(R (R Z6828 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7149,(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z4702,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2007,(R Z5362 u127 127),Z2007,Z2007⟩,⟨Z2714,Z5858,Z2714,Z2714⟩⟩,⟨⟨(R Z280 u78 78),(R Z4060 u79 79),(R (R Z7452 u64 64) u128 128),(R Z280 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5000 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2189,(R Z5554 u93 93),Z2189,Z2189⟩,⟨(R (R Z2857 u87 87) u127 127),Z6226,(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4246 u87 87),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u14 Z1508 14),(R (R Z5105 u93 93) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2347,Z5695,Z2347,Z2347⟩,⟨(R u57 Z3002 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z716,Z4534,Z716,Z716⟩,⟨(R u4 Z1828 4),(R (R Z5223 u87 87) u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5778 u106 106) u127 127),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3415,Z6901,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,Z7197,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z4728 u127 127),Z1098,Z1098⟩,⟨Z2029,Z5394,Z2029,Z2029⟩,⟨(R u117 Z2738 117),Z5962,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4116 u79 79),(R (R Z7530 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1320,(R (R Z5018 u79 79) u106 106),Z1320,Z1320⟩,⟨Z2226,(R Z5575 u93 93),Z2226,Z2226⟩,⟨(R Z2909 u128 128),(R (R Z6292 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4290,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5137 u127 127),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5717,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3086,(R (R Z6686 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z814 1),(R Z4580 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),(R (R Z5258 u87 87) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2584,(R Z5795 u127 127),Z2584,Z2584⟩,⟨Z3489,(R (R Z6945 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3833,Z7296,(R u68 Z165 68)⟩,⟨Z1124,(R (R Z4931 u79 79) u87 87),Z1124,Z1124⟩,⟨Z2065,Z5413,Z2065,Z2065⟩,⟨(R u53 Z2755 53),Z6054,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4160,(R (R Z7681 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u91 Z1377 91),(R (R Z5035 u79 79) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2248,Z5661,Z2248,Z2248⟩,⟨(R u121 Z2935 121),Z6350,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4398 u93 93),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1712,Z5163,Z1712,Z1712⟩,⟨Z2412,Z5741,Z2412,Z2412⟩,⟨Z3158,Z6749,Z3158,Z3158⟩⟩,⟨⟨Z911,Z4616,Z911,Z911⟩,⟨(R u117 Z1917 117),(R Z5290 u87 87),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2647,Z5817,Z2647,Z2647⟩,⟨Z3568,(R (R Z7030 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7081 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4676,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R Z5335 u93 93),Z1977,Z1977⟩,⟨Z2698,(R Z5842 u127 127),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z219 65),Z3881,Z7400,(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R (R Z4976 u79 79) u93 93),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),(R Z5540 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2808 53),Z6160,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z464,(R Z4212 u87 87),(R (R Z7831 u64 64) u128 128),Z464⟩,⟨(R u96 Z1439 96),(R (R Z5063 u87 87) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2293,Z5682,Z2293,Z2293⟩,⟨(R u57 Z2955 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4492,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1799,Z5187,Z1799,Z1799⟩,⟨Z2454,(R Z5766 u106 106),Z2454,Z2454⟩,⟨Z3353,Z6861,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3730,(R (R Z7157 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z4712,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2011,(R Z5374 u106 106),Z2011,Z2011⟩,⟨Z2718,(R Z5862 u127 127),Z2718,Z2718⟩⟩,⟨⟨Z301,(R (R Z4084 u79 79) u106 106),Z7481,Z301⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5004 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,(R Z5561 u93 93),Z2207,Z2207⟩,⟨(R Z2881 u64 64),Z6236,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4258 u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,(R Z5113 u93 93),Z1518,Z1518⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5699,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 Z3027 121),Z6642,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z728 u31 31),(R Z4552 u127 127),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u4 Z1836 4),(R (R Z5227 u87 87) u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2505 u128 128),(R (R Z5782 u106 106) u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3422,Z6914,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R (R Z7226 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1105,(R (R Z4911 u79 79) u106 106),Z1105,Z1105⟩,⟨Z2038,Z5400,Z2038,Z2038⟩,⟨(R u117 Z2742 117),Z5978,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4124 u87 87),(R (R Z7566 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1330,(R Z5022 u79 79),Z1330,Z1330⟩,⟨Z2236,(R Z5579 u93 93),Z2236,Z2236⟩,⟨(R u57 Z2918 57),Z6306,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4306,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1646 96),(R Z5148 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5723,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R Z3100 u128 128),(R (R Z6710 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4584 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1881 53),(R (R Z5269 u87 87) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2602,Z5800,Z2602,Z2602⟩,⟨Z3503,(R (R Z6970 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R (R Z7306 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1128,(R Z4940 u79 79),Z1128,Z1128⟩,⟨Z2070,(R Z5417 u127 127),Z2070,Z2070⟩,⟨(R u53 Z2759 53),Z6092,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4170,(R (R Z7711 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u91 Z1391 91),(R Z5040 u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2259,(R Z5665 u106 106),Z2259,Z2259⟩,⟨(R u121 Z2939 121),Z6394,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4408 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1735,Z5168,Z1735,Z1735⟩,⟨Z2416,Z5748,Z2416,Z2416⟩,⟨(R (R Z3207 u110 110) u128 128),Z6769,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z916,Z4628,Z916,Z916⟩,⟨(R u46 Z1935 46),(R Z5294 u87 87),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2661,Z5821,Z2661,Z2661⟩,⟨Z3589,Z7042,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,Z7092,(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4684,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1986,Z5352,Z1986,Z1986⟩,⟨Z2703,Z5848,Z2703,Z2703⟩⟩,⟨⟨(R u14 Z248 14),Z3885,Z7423,(R u14 Z248 14)⟩,⟨Z1224,(R (R Z4992 u79 79) u106 106),Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R (R Z5545 u93 93) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2818 53),Z6170,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4222 u87 87),Z7840,(R Z490 u106 106)⟩,⟨(R Z1470 u31 31),(R Z5074 u93 93),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u46 Z2299 46),Z5687,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2976 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4506,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1814,(R Z5191 u127 127),Z1814,Z1814⟩,⟨(R u46 Z2467 46),(R Z5770 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3373,(R (R Z6877 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R (R Z7166 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z4716,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2020,(R Z5379 u106 106),Z2020,Z2020⟩,⟨(R u53 Z2725 53),(R Z5867 u127 127),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4104 u79 79),Z7491,(R (R Z328 u79 79) u87 87)⟩,⟨Z1300,(R Z5010 u79 79),Z1300,Z1300⟩,⟨Z2215,(R (R Z5565 u93 93) u127 127),Z2215,Z2215⟩,⟨Z2891,Z6256,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z557 4),Z4270,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1539 96),Z5129,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 Z2356 46),(R Z5704 u127 127),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6652 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z758,(R Z4564 u106 106),Z758,Z758⟩,⟨(R u68 Z1851 68),(R (R Z5231 u87 87) u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5786 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,Z6922,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R (R Z7247 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1114,(R Z4915 u79 79),Z1114,Z1114⟩,⟨Z2055,Z5404,Z2055,Z2055⟩,⟨(R u117 Z2747 117),Z6010,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4136 u93 93),(R (R Z7617 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1336,(R Z5027 u79 79),Z1336,Z1336⟩,⟨Z2240,(R (R Z5583 u93 93) u127 127),Z2240,Z2240⟩,⟨(R u57 Z2927 57),Z6322,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z595,(R Z4374 u93 93),Z595,Z595⟩,⟨(R u1 Z1663 1),(R Z5153 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z5729,Z2404,Z2404⟩,⟨(R Z3104 u128 128),Z6728,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z882,(R (R Z4588 u106 106) u127 127),Z882,Z882⟩,⟨(R u117 Z1900 117),(R (R Z5274 u87 87) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2610,(R Z5806 u127 127),Z2610,Z2610⟩,⟨Z3531,(R (R Z6991 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,Z7341,(R u68 Z173 68)⟩,⟨Z1152,(R Z4945 u79 79),Z1152,Z1152⟩,⟨Z2076,(R Z5524 u93 93),Z2076,Z2076⟩,⟨(R u117 Z2780 117),Z6102,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4181,(R (R Z7753 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1418 u27 27),(R Z5045 u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2268,(R Z5669 u106 106),Z2268,Z2268⟩,⟨(R u121 Z2943 121),Z6406,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4416 u93 93),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1761,Z5172,Z1761,Z1761⟩,⟨Z2420,(R Z5753 u106 106),Z2420,Z2420⟩,⟨(R (R Z3233 u31 31) u64 64),Z6783,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4644,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1951,(R Z5301 u87 87),Z1951,Z1951⟩,⟨Z2666,Z5826,Z2666,Z2666⟩,⟨Z3596,Z7056,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z7068,(R u1 Z12 1)⟩,⟨(R Z966 u87 87),Z4656,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1969,(R Z5310 u87 87),Z1969,Z1969⟩,⟨Z2674,Z5833,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z206 65),Z3873,Z7380,(R u65 Z206 65)⟩,⟨Z1186,(R (R Z4968 u79 79) u93 93),Z1186,Z1186⟩,⟨Z2081,(R Z5529 u93 93),Z2081,Z2081⟩,⟨(R u117 Z2785 117),Z6126,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4188 u127 127),(R (R Z7768 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u91 Z1424 91),(R Z5051 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2278,Z5675,Z2278,Z2278⟩,⟨(R u57 Z2948 57),Z6462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4474 u106 106),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1770,Z5178,Z1770,Z1770⟩,⟨Z2432,(R Z5758 u106 106),Z2432,Z2432⟩,⟨Z3319,(R (R Z6805 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R (R Z7127 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4696,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2003,Z5357,Z2003,Z2003⟩,⟨Z2709,Z5855,Z2709,Z2709⟩⟩,⟨⟨(R Z275 u78 78),(R Z4052 u79 79),Z7439,(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),(R Z4997 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2151,Z2151⟩,⟨(R u117 Z2833 117),Z6214,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4236 u87 87),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1505,Z5086,Z1505,Z1505⟩,⟨(R Z2344 u110 110),(R Z5692 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z2999,(R (R Z6565 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z710,Z4520,Z710,Z710⟩,⟨(R u4 Z1822 4),(R Z5205 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2487,(R Z5775 u106 106),Z2487,Z2487⟩,⟨Z3388,Z6886,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R (R Z7187 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4723,Z1088,Z1088⟩,⟨Z2026,Z5387,Z2026,Z2026⟩,⟨(R u53 Z2735 53),(R Z5872 u127 127),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,(R Z4113 u79 79),Z7519,Z334⟩,⟨Z1313,(R (R Z5015 u79 79) u106 106),Z1313,Z1313⟩,⟨Z2222,(R Z5570 u93 93),Z2222,Z2222⟩,⟨(R Z2906 u128 128),Z6284,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4284,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5134,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5714 u106 106),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R Z3074 u64 64),(R (R Z6672 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4574 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1860 68),(R Z5249 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2576,Z5792,Z2576,Z2576⟩,⟨Z3465,Z6936,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,(R (R Z7291 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1121,(R (R (R Z4927 u79 79) u87 87) u106 106),Z1121,Z1121⟩,⟨Z2061,Z5409,Z2061,Z2061⟩,⟨(R u117 Z2752 117),Z6034,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4150 u106 106),(R (R Z7666 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u91 Z1370 91),(R Z5032 u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2245,Z5655,Z2245,Z2245⟩,⟨(R u121 Z2932 121),Z6342,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z613,(R Z4390 u93 93),Z613,Z613⟩,⟨(R u65 Z1698 65),Z5158,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2409,Z5735,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6745,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z903,Z4612,Z903,Z903⟩,⟨(R u117 Z1911 117),(R Z5282 u87 87),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2635,(R Z5813 u127 127),Z2635,Z2635⟩,⟨Z3550,Z7024,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7075,(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4670 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1974 u110 110),(R (R Z5330 u93 93) u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2693,Z5838,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3877,(R (R Z7396 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1198,(R (R Z4972 u79 79) u93 93),Z1198,Z1198⟩,⟨(R u57 Z2089 57),(R Z5534 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2789 117),Z6149,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z436,(R (R Z4200 u87 87) u93 93),(R (R Z7822 u64 64) u128 128),Z436⟩,⟨(R u96 Z1432 96),(R (R Z5055 u79 79) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2290 u106 106),(R Z5679 u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2952 57),Z6486,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4482,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1787,(R Z5182 u127 127),Z1787,Z1787⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5763 u106 106),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3341,(R (R Z6838 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7150,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z4704,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2008,Z5370,Z2008,Z2008⟩,⟨Z2715,(R Z5859 u127 127),Z2715,Z2715⟩⟩,⟨⟨Z281,(R (R Z4068 u79 79) u93 93),(R (R Z7467 u64 64) u128 128),Z281⟩,⟨(R u121 Z1270 121),(R (R Z5001 u79 79) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z5557 u93 93),Z2194,Z2194⟩,⟨Z2859,(R (R Z6230 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z535 91),(R Z4248 u87 87),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1509,(R Z5108 u93 93),Z1509,Z1509⟩,⟨(R u46 Z2349 46),Z5696,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3010 57),(R (R Z6628 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z718,Z4544,Z718,Z718⟩,⟨(R u4 Z1831 4),(R (R Z5224 u87 87) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2502 u110 110),(R Z5779 u106 106),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3417,Z6902,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3783,Z7199,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R Z4730 u127 127),Z1100,Z1100⟩,⟨Z2030,(R Z5396 u127 127),Z2030,Z2030⟩,⟨(R u117 Z2739 117),Z5966,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4118 u79 79) u127 127),(R (R Z7545 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1326,(R (R Z5019 u79 79) u106 106),Z1326,Z1326⟩,⟨Z2228,(R (R Z5576 u93 93) u127 127),Z2228,Z2228⟩,⟨(R Z2910 u128 128),Z6294,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4292,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5141,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u46 Z2365 46),Z5718,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3092,(R (R Z6688 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z840 65),(R Z4581 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5260 u87 87),Z1871,Z1871⟩,⟨Z2585,Z5796,Z2585,Z2585⟩,⟨Z3493,Z6949,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3835,Z7297,(R u68 Z166 68)⟩,⟨Z1125,(R (R Z4935 u79 79) u87 87),Z1125,Z1125⟩,⟨Z2066,(R Z5414 u127 127),Z2066,Z2066⟩,⟨(R u53 Z2756 53),Z6074,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4162,(R (R Z7686 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5036 u79 79),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2254,(R Z5662 u127 127),Z2254,Z2254⟩,⟨(R u121 Z2936 121),Z6354,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u93 93),(R Z4400 u93 93),(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,⟨Z1726,(R Z5164 u127 127),Z1726,Z1726⟩,⟨Z2413,(R Z5742 u127 127),Z2413,Z2413⟩,⟨(R Z3180 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z913,(R Z4620 u127 127),Z913,Z913⟩,⟨Z1924,(R (R Z5291 u87 87) u127 127),Z1924,Z1924⟩,⟨Z2649,Z5818,Z2649,Z2649⟩,⟨Z3583,(R (R Z7035 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7082,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4678,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1979,(R Z5337 u93 93),Z1979,Z1979⟩,⟨Z2699,Z5843,Z2699,Z2699⟩⟩,⟨⟨Z225,Z3882,Z7404,Z225⟩,⟨Z1221,(R (R Z4977 u79 79) u93 93),Z1221,Z1221⟩,⟨(R u121 Z2123 121),(R (R Z5542 u93 93) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2809 53),Z6162,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z469,(R (R Z4214 u87 87) u106 106),Z7834,Z469⟩,⟨Z1452,(R Z5067 u87 87),Z1452,Z1452⟩,⟨(R Z2294 u106 106),Z5683,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2956 57),Z6494,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4494,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1802,Z5188,Z1802,Z1802⟩,⟨(R u46 Z2455 46),(R (R Z5767 u106 106) u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3355,(R (R Z6862 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,Z7160,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),Z4713,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2012,(R Z5375 u106 106),Z2012,Z2012⟩,⟨(R u53 Z2721 53),Z5864,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z302,(R Z4088 u79 79),(R (R Z7482 u64 64) u128 128),Z302⟩,⟨Z1288,(R Z5005 u79 79),Z1288,Z1288⟩,⟨Z2210,(R Z5562 u93 93),Z2210,Z2210⟩,⟨(R Z2883 u64 64),Z6246,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4265,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u14 Z1519 14),(R (R Z5114 u93 93) u127 127),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 Z2353 46),(R Z5701 u127 127),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z3028 121),Z6644,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z729 u31 31),(R Z4556 u106 106),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u4 Z1837 4),(R (R Z5228 u87 87) u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5783 u106 106),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3424,(R (R Z6916 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R (R Z7237 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1108,(R Z4912 u79 79),Z1108,Z1108⟩,⟨Z2040,Z5401,Z2040,Z2040⟩,⟨(R u117 Z2743 117),Z5990,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4126,(R (R Z7577 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1331,(R Z5023 u79 79),Z1331,Z1331⟩,⟨Z2237,(R (R Z5580 u93 93) u127 127),Z2237,Z2237⟩,⟨(R u57 Z2920 57),Z6310,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4308,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),(R Z5149 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z5724 u127 127),Z2401,Z2401⟩,⟨(R Z3101 u128 128),(R (R Z6712 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z859,(R (R Z4585 u106 106) u127 127),Z859,Z859⟩,⟨(R u53 Z1885 53),(R (R Z5270 u87 87) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2607,(R Z5801 u127 127),Z2607,Z2607⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,Z7317,(R u68 Z170 68)⟩,⟨Z1132,(R (R Z4942 u79 79) u106 106),Z1132,Z1132⟩,⟨Z2071,(R Z5521 u93 93),Z2071,Z2071⟩,⟨(R u53 Z2760 53),Z6094,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4174,(R (R Z7731 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1394,(R (R Z5041 u79 79) u127 127),Z1394,Z1394⟩,⟨Z2264,(R Z5666 u106 106),Z2264,Z2264⟩,⟨(R u121 Z2940 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4410 u93 93),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1738,Z5169,Z1738,Z1738⟩,⟨Z2417,(R Z5749 u127 127),Z2417,Z2417⟩,⟨(R (R Z3208 u110 110) u128 128),Z6774,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z917,Z4640,Z917,Z917⟩,⟨Z1937,(R Z5295 u87 87),Z1937,Z1937⟩,⟨Z2662,(R Z5822 u127 127),Z2662,Z2662⟩,⟨Z3591,Z7050,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,Z7093,(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z4686,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1995,(R Z5353 u106 106),Z1995,Z1995⟩,⟨Z2704,(R Z5849 u127 127),Z2704,Z2704⟩⟩,⟨⟨Z251,Z3886,Z7428,Z251⟩,⟨(R u96 Z1226 96),(R Z4993 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2131 u106 106),(R (R Z5546 u93 93) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2819 53),Z6174,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4224 u87 87),(R (R Z7841 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1471 u31 31),Z5076,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2321,Z5688,Z2321,Z2321⟩,⟨(R u121 Z2977 121),(R (R Z6532 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z673 14),Z4508,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1815,(R Z5192 u127 127),Z1815,Z1815⟩,⟨(R u46 Z2469 46),(R Z5771 u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3375,(R (R Z6882 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R (R Z7171 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4718 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2021,(R Z5380 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2726 53),(R Z5868 u127 127),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4108 u79 79),(R (R Z7500 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1302,(R (R Z5011 u79 79) u127 127),Z1302,Z1302⟩,⟨Z2216,(R Z5566 u93 93),Z2216,Z2216⟩,⟨Z2895,Z6266,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z560 4),Z4272,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1541 96),Z5130,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z5705,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6654,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4566 u106 106),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u68 Z1853 68),(R (R Z5232 u87 87) u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5787 u106 106) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,Z6929,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3808,Z7254,(R u4 Z158 4)⟩,⟨Z1115,(R Z4919 u79 79),Z1115,Z1115⟩,⟨Z2056,Z5405,Z2056,Z2056⟩,⟨(R u117 Z2748 117),Z6018,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4142,(R (R Z7626 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1337,(R (R Z5028 u79 79) u127 127),Z1337,Z1337⟩,⟨Z2241,(R Z5584 u93 93),Z2241,Z2241⟩,⟨(R u57 Z2928 57),Z6326,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,(R Z4376 u93 93),Z599,Z599⟩,⟨(R u1 Z1674 1),(R Z5154 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2405,Z5730,Z2405,Z2405⟩,⟨Z3105,(R (R Z6730 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z885,Z4592,Z885,Z885⟩,⟨(R u117 Z1903 117),(R (R Z5275 u87 87) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2611,Z5808,Z2611,Z2611⟩,⟨Z3534,Z6998,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,(R (R Z7342 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1153 u31 31),(R Z4949 u79 79),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2077,(R Z5525 u93 93),Z2077,Z2077⟩,⟨(R u117 Z2781 117),Z6106,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4182,(R (R Z7758 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5046 u79 79) u127 127),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2273,(R Z5670 u106 106),Z2273,Z2273⟩,⟨(R u121 Z2944 121),Z6430,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4418 u93 93) u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1762 u106 106),Z5174,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2421,(R Z5754 u106 106),Z2421,Z2421⟩,⟨(R (R Z3234 u31 31) u64 64),Z6788,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z940,(R Z4646 u127 127),Z940,Z940⟩,⟨Z1954,(R Z5303 u87 87),Z1954,Z1954⟩,⟨Z2667,(R Z5827 u127 127),Z2667,Z2667⟩,⟨Z3613,Z7058,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z7070,(R u1 Z13 1)⟩,⟨Z970,Z4660,Z970,Z970⟩,⟨(R Z1971 u110 110),(R (R Z5312 u87 87) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2677,(R Z5834 u127 127),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z207 65),Z3874,Z7385,(R u65 Z207 65)⟩,⟨Z1189,(R (R (R Z4969 u79 79) u93 93) u106 106),Z1189,Z1189⟩,⟨Z2082,(R Z5530 u93 93),Z2082,Z2082⟩,⟨(R u117 Z2786 117),Z6130,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4190 u87 87),(R (R Z7807 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5052 u79 79),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2285,Z5676,Z2285,Z2285⟩,⟨(R u57 Z2949 57),Z6466,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4475 u106 106),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1771,Z5179,Z1771,Z1771⟩,⟨Z2438,(R Z5759 u106 106),Z2438,Z2438⟩,⟨Z3327,Z6821,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7134,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z4698,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2004,Z5359,Z2004,Z2004⟩,⟨Z2710,(R Z5856 u127 127),Z2710,Z2710⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4056 u79 79) u87 87),(R (R Z7443 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u57 Z1253 57),(R Z4998 u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2154 46),(R Z5551 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2835 117),Z6222,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z515,(R Z4240 u87 87),Z515,Z515⟩,⟨(R u14 Z1506 14),(R Z5087 u127 127),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2345 u110 110),Z5693,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3000 57),(R (R Z6566 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z712,Z4524,Z712,Z712⟩,⟨(R u4 Z1825 4),(R Z5206 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2489,(R Z5776 u106 106),Z2489,Z2489⟩,⟨Z3412,Z6898,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,Z7191,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z4724,Z1090,Z1090⟩,⟨Z2027,Z5390,Z2027,Z2027⟩,⟨(R u53 Z2736 53),Z5954,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4114 u79 79),(R (R Z7521 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1316,(R (R Z5016 u79 79) u106 106),Z1316,Z1316⟩,⟨Z2224,(R (R Z5571 u93 93) u127 127),Z2224,Z2224⟩,⟨(R Z2907 u128 128),Z6286,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4286,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5135,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u46 Z2362 46),(R Z5715 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3075 u64 64),Z6678,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4576 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1862 68),(R Z5256 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2581,Z5793,Z2581,Z2581⟩,⟨Z3467,Z6940,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R (R Z7292 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1122,(R (R Z4928 u79 79) u87 87),Z1122,Z1122⟩,⟨Z2062,(R Z5411 u127 127),Z2062,Z2062⟩,⟨Z2753,Z6038,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z4154,(R (R Z7672 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5033 u79 79),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z2246,Z5656,Z2246,Z2246⟩,⟨(R u121 Z2933 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z615,(R Z4392 u93 93),Z615,Z615⟩,⟨(R u65 Z1700 65),Z5159,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2410,Z5736,Z2410,Z2410⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6747 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z905,Z4613,Z905,Z905⟩,⟨(R u117 Z1913 117),(R Z5283 u87 87),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2639,Z5814,Z2639,Z2639⟩,⟨Z3563,(R (R Z7026 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7076,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4672 u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1975 u110 110),(R Z5333 u93 93),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2694,Z5839,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3879,(R (R Z7397 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R (R Z4974 u79 79) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),(R Z5535 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z6150,Z2806,Z2806⟩⟩,⟨⟨Z440,(R Z4206 u87 87),Z7824,Z440⟩,⟨(R u96 Z1433 96),(R (R Z5056 u79 79) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2291 u106 106),Z5680,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2953 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4488,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1788,Z5185,Z1788,Z1788⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5764 u106 106),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3351,Z6845,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R (R Z7151 u64 64) u128 128),Z35⟩,⟨Z1023,(R Z4706 u127 127),Z1023,Z1023⟩,⟨Z2009,Z5371,Z2009,Z2009⟩,⟨Z2716,Z5860,Z2716,Z2716⟩⟩,⟨⟨Z289,(R Z4076 u79 79),(R (R Z7473 u64 64) u128 128),Z289⟩,⟨(R u121 Z1271 121),(R (R Z5002 u79 79) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z5559 u93 93),Z2196,Z2196⟩,⟨Z2878,(R (R Z6232 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4250 u87 87) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1510 14),(R Z5109 u93 93),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2350 46),(R Z5697 u127 127),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3011 57),Z6630,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z720,Z4546,Z720,Z720⟩,⟨(R u4 Z1833 4),(R (R (R Z5225 u87 87) u93 93) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5780 u106 106),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3418,Z6907,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R (R Z7201 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R Z4732 u127 127),Z1101,Z1101⟩,⟨Z2032,Z5397,Z2032,Z2032⟩,⟨(R u117 Z2740 117),Z5970,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4120 u79 79) u127 127),Z7549,(R u4 Z345 4)⟩,⟨Z1328,(R (R (R Z5020 u79 79) u106 106) u127 127),Z1328,Z1328⟩,⟨Z2232,(R Z5577 u93 93),Z2232,Z2232⟩,⟨(R Z2911 u128 128),Z6298,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4298,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1643 96),Z5142,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z5719,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3098,(R (R Z6706 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z843 65),(R Z4582 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),(R Z5266 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2599,Z5798,Z2599,Z2599⟩,⟨Z3500,Z6956,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3837,Z7302,(R u68 Z167 68)⟩,⟨Z1126,(R (R (R Z4936 u79 79) u87 87) u127 127),Z1126,Z1126⟩,⟨Z2067,Z5415,Z2067,Z2067⟩,⟨(R u53 Z2757 53),Z6078,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z384,Z4164,(R (R Z7687 u64 64) u128 128),Z384⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5038 u79 79),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2256,(R Z5663 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2937 121),Z6358,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z4402 u93 93),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1729,Z5165,Z1729,Z1729⟩,⟨Z2414,Z5745,Z2414,Z2414⟩,⟨(R (R Z3205 u110 110) u128 128),Z6764,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z914,Z4624,Z914,Z914⟩,⟨(R u46 Z1929 46),(R Z5292 u87 87),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2658,Z5819,Z2658,Z2658⟩,⟨Z3585,(R (R Z7036 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,Z7087,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4680,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,(R Z5338 u93 93),Z1982,Z1982⟩,⟨Z2700,Z5845,Z2700,Z2700⟩⟩,⟨⟨Z228,Z3883,Z7405,Z228⟩,⟨(R u96 Z1222 96),(R (R (R Z4978 u79 79) u93 93) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),(R (R Z5543 u93 93) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2810 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4216 u87 87) u106 106),Z7835,(R Z487 u78 78)⟩,⟨Z1453,(R Z5071 u87 87),Z1453,Z1453⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨(R u121 Z2973 121),Z6506,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4496,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1808,(R Z5189 u127 127),Z1808,Z1808⟩,⟨(R u46 Z2458 46),(R Z5768 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3357,(R (R Z6868 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z4714,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2013,(R Z5376 u106 106),Z2013,Z2013⟩,⟨(R u53 Z2722 53),(R Z5865 u127 127),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z303,(R Z4092 u79 79),(R (R Z7487 u64 64) u128 128),Z303⟩,⟨Z1290,(R Z5008 u79 79),Z1290,Z1290⟩,⟨Z2212,(R Z5563 u93 93),Z2212,Z2212⟩,⟨(R Z2884 u64 64),Z6250,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4266,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u14 Z1520 14),Z5127,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 Z2354 46),Z5702,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6646,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z730 u31 31),(R Z4558 u106 106),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u4 Z1838 4),(R (R Z5229 u87 87) u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5784 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3425,Z6917,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,Z7242,(R u4 Z154 4)⟩,⟨Z1110,(R Z4913 u79 79),Z1110,Z1110⟩,⟨Z2044,(R Z5402 u127 127),Z2044,Z2044⟩,⟨(R u117 Z2744 117),Z6002,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4128,(R (R Z7587 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1332,(R Z5025 u79 79),Z1332,Z1332⟩,⟨Z2238,(R Z5581 u93 93),Z2238,Z2238⟩,⟨(R u57 Z2921 57),Z6312,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4310 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5150 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2402,Z5725,Z2402,Z2402⟩,⟨Z3102,Z6715,Z3102,Z3102⟩⟩,⟨⟨Z864,(R (R Z4586 u106 106) u127 127),Z864,Z864⟩,⟨(R u53 Z1888 53),(R (R Z5271 u87 87) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2608,Z5802,Z2608,Z2608⟩,⟨Z3527,(R (R Z6981 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3858,(R (R Z7319 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1135,(R Z4943 u79 79),Z1135,Z1135⟩,⟨Z2072,(R (R Z5522 u93 93) u106 106),Z2072,Z2072⟩,⟨(R u53 Z2762 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4178,Z7746,(R u1 Z398 1)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5042 u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2266,(R Z5667 u106 106),Z2266,Z2266⟩,⟨(R u121 Z2941 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4412 u93 93),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1750,Z5170,Z1750,Z1750⟩,⟨Z2418,Z5750,Z2418,Z2418⟩,⟨(R Z3209 u110 110),Z6776,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z924,Z4641,Z924,Z924⟩,⟨(R u46 Z1939 46),(R Z5296 u87 87),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2663,Z5824,Z2663,Z2663⟩,⟨Z3593,(R (R Z7052 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R (R Z7094 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4688,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1998,Z5354,Z1998,Z1998⟩,⟨Z2705,Z5850,Z2705,Z2705⟩⟩,⟨⟨Z257,Z3910,(R (R Z7433 u64 64) u128 128),Z257⟩,⟨(R u96 Z1228 96),(R Z4994 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2138,(R (R Z5547 u93 93) u106 106),Z2138,Z2138⟩,⟨(R u53 Z2820 53),Z6186,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4226 u87 87),(R (R Z7847 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1472,(R Z5078 u106 106),Z1472,Z1472⟩,⟨Z2334,Z5689,Z2334,Z2334⟩,⟨(R u121 Z2979 121),Z6542,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z706,(R Z4510 u127 127),Z706,Z706⟩,⟨Z1816,(R (R Z5194 u87 87) u93 93),Z1816,Z1816⟩,⟨Z2472,(R Z5772 u106 106),Z2472,Z2472⟩,⟨Z3382,(R (R Z6883 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3757,(R (R Z7172 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4720 u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2023,(R (R Z5381 u106 106) u127 127),Z2023,Z2023⟩,⟨(R u53 Z2728 53),Z5869,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4109 u79 79),Z7502,(R Z330 u87 87)⟩,⟨Z1305,(R (R Z5012 u79 79) u106 106),Z1305,Z1305⟩,⟨Z2219,(R Z5567 u93 93),Z2219,Z2219⟩,⟨Z2897,Z6270,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z561 4),(R Z4274 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1544,Z5131,Z1544,Z1544⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z5707 u127 127),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3052,Z6662,Z3052,Z3052⟩⟩,⟨⟨Z765,(R Z4568 u106 106),Z765,Z765⟩,⟨(R u68 Z1854 68),(R (R Z5233 u87 87) u93 93),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5788 u106 106) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3452,Z6930,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3823,(R (R Z7256 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1116,(R (R Z4920 u79 79) u127 127),Z1116,Z1116⟩,⟨Z2057,Z5406,Z2057,Z2057⟩,⟨(R u117 Z2749 117),Z6022,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4144,(R (R Z7642 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1338,(R Z5029 u79 79),Z1338,Z1338⟩,⟨Z2242,(R (R Z5585 u93 93) u127 127),Z2242,Z2242⟩,⟨(R u57 Z2929 57),Z6330,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4380 u93 93),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1689 65),(R Z5155 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2406,(R Z5731 u127 127),Z2406,Z2406⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6733,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z895,Z4596,Z895,Z895⟩,⟨(R u117 Z1905 117),(R (R (R Z5276 u87 87) u106 106) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2613,Z5809,Z2613,Z2613⟩,⟨Z3540,(R (R Z7000 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3862,(R (R Z7352 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1154 u31 31),(R Z4950 u79 79),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2078,(R Z5526 u93 93),Z2078,Z2078⟩,⟨(R u117 Z2782 117),Z6110,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4183,Z7760,(R u65 Z421 65)⟩,⟨(R Z1420 u32 32),(R Z5048 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,(R (R Z5671 u106 106) u127 127),Z2274,Z2274⟩,⟨(R u121 Z2945 121),Z6442,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4420 u93 93) u127 127),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1763 u106 106),Z5175,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2423,(R Z5755 u106 106),Z2423,Z2423⟩,⟨(R (R Z3235 u31 31) u64 64),Z6790,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4648 u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1957,(R Z5305 u87 87),Z1957,Z1957⟩,⟨Z2668,Z5830,Z2668,Z2668⟩,⟨Z3620,Z7063,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7071,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4666,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1972 u110 110),(R Z5328 u93 93),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2679,Z5835,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R (R Z7387 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1192,(R (R Z4970 u79 79) u93 93),Z1192,Z1192⟩,⟨Z2083,(R (R Z5531 u93 93) u127 127),Z2083,Z2083⟩,⟨(R u117 Z2787 117),Z6142,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4192 u87 87),Z7809,(R u65 Z430 65)⟩,⟨(R u91 Z1430 91),(R (R Z5053 u79 79) u127 127),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2287,Z5677,Z2287,Z2287⟩,⟨(R u57 Z2950 57),Z6470,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4476 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1776,Z5180,Z1776,Z1776⟩,⟨(R Z2448 u127 127),(R Z5761 u106 106),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3331,Z6826,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R (R Z7136 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z4700,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2005,Z5360,Z2005,Z2005⟩,⟨Z2713,Z5857,Z2713,Z2713⟩⟩,⟨⟨(R Z279 u78 78),(R Z4058 u79 79),Z7450,(R Z279 u78 78)⟩,⟨(R u57 Z1254 57),(R Z4999 u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2160,(R Z5552 u93 93),Z2160,Z2160⟩,⟨(R u117 Z2844 117),Z6224,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4244 u87 87),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1507,(R Z5103 u93 93),Z1507,Z1507⟩,⟨(R Z2346 u110 110),Z5694,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3001 57),(R (R Z6568 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z714,Z4532,Z714,Z714⟩,⟨(R u4 Z1827 4),(R (R Z5207 u87 87) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2498,(R Z5777 u106 106),Z2498,Z2498⟩,⟨Z3413,(R (R Z6900 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,Z7192,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z4726 u127 127),Z1093,Z1093⟩,⟨Z2028,Z5393,Z2028,Z2028⟩,⟨(R u117 Z2737 117),Z5958,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4115 u79 79),Z7528,(R u4 Z339 4)⟩,⟨Z1319,(R (R Z5017 u79 79) u106 106),Z1319,Z1319⟩,⟨Z2225,(R Z5572 u93 93),Z2225,Z2225⟩,⟨Z2908,(R (R Z6290 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z577 68),Z4288,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5136,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R (R Z5716 u106 106) u127 127),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3076,Z6682,Z3076,Z3076⟩⟩,⟨⟨Z811,(R Z4578 u106 106),Z811,Z811⟩,⟨(R u68 Z1863 68),(R (R Z5257 u87 87) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2582,Z5794,Z2582,Z2582⟩,⟨Z3488,Z6943,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3832,Z7295,(R u68 Z164 68)⟩,⟨Z1123,(R (R Z4929 u79 79) u87 87),Z1123,Z1123⟩,⟨Z2064,Z5412,Z2064,Z2064⟩,⟨(R u53 Z2754 53),Z6042,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4156,(R (R Z7677 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R Z5034 u79 79),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨Z2247,Z5659,Z2247,Z2247⟩,⟨(R u121 Z2934 121),(R (R Z6348 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4396 u93 93),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1706,Z5161,Z1706,Z1706⟩,⟨Z2411,(R Z5737 u127 127),Z2411,Z2411⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6748,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z908,Z4614,Z908,Z908⟩,⟨(R u117 Z1914 117),(R Z5287 u87 87),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2646,(R Z5816 u127 127),Z2646,Z2646⟩,⟨Z3566,Z7028,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7079,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4674,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1976 u110 110),(R Z5334 u93 93),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2697,Z5841,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z218 65),Z3880,Z7399,(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),(R (R Z4975 u79 79) u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2105,(R Z5537 u93 93),Z2105,Z2105⟩,⟨(R u53 Z2807 53),Z6158,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4210 u87 87),(R (R Z7826 u64 64) u128 128),(R u14 Z459 14)⟩,⟨(R u96 Z1438 96),(R Z5061 u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2292 u106 106),Z5681,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2954 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4490,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1789,(R Z5186 u127 127),Z1789,Z1789⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5765 u106 106),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3352,(R (R Z6847 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,Z7155,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4708 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2010,(R Z5373 u106 106),Z2010,Z2010⟩,⟨Z2717,(R Z5861 u127 127),Z2717,Z2717⟩⟩,⟨⟨Z291,(R Z4080 u79 79),(R (R Z7478 u64 64) u128 128),Z291⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5003 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,(R Z5560 u93 93),Z2198,Z2198⟩,⟨(R Z2880 u64 64),Z6234,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4252 u87 87) u127 127),Z546,Z546⟩,⟨(R u14 Z1517 14),(R Z5110 u93 93),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 Z2351 46),Z5698,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3013 57),Z6634,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z723,Z4548,Z723,Z723⟩,⟨(R u4 Z1834 4),(R (R Z5226 u87 87) u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5781 u106 106),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3420,Z6910,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,Z7212,(R u4 Z144 4)⟩,⟨Z1103,(R Z4909 u79 79),Z1103,Z1103⟩,⟨Z2033,Z5399,Z2033,Z2033⟩,⟨(R u117 Z2741 117),Z5974,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4122 u87 87),Z7554,(R u4 Z346 4)⟩,⟨Z1329,(R Z5021 u79 79),Z1329,Z1329⟩,⟨Z2233,(R Z5578 u93 93),Z2233,Z2233⟩,⟨(R u57 Z2914 57),Z6302,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4302,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1644 96),Z5146,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5722,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R Z3099 u128 128),(R (R Z6708 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4583 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1877 53),(R (R Z5268 u87 87) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2600,Z5799,Z2600,Z2600⟩,⟨Z3501,(R (R Z6958 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3839,Z7304,(R u68 Z168 68)⟩,⟨Z1127,(R (R Z4938 u79 79) u93 93),Z1127,Z1127⟩,⟨Z2068,(R Z5416 u127 127),Z2068,Z2068⟩,⟨(R u53 Z2758 53),Z6090,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,Z4166,(R (R Z7696 u64 64) u128 128),Z387⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5039 u79 79),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2258,(R Z5664 u106 106),Z2258,Z2258⟩,⟨(R u121 Z2938 121),Z6362,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4406 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1734,Z5166,Z1734,Z1734⟩,⟨Z2415,Z5747,Z2415,Z2415⟩,⟨(R Z3206 u128 128),Z6766,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z915,Z4626,Z915,Z915⟩,⟨Z1931,(R Z5293 u87 87),Z1931,Z1931⟩,⟨Z2660,Z5820,Z2660,Z2660⟩,⟨Z3586,Z7038,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,Z7088,(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4682,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R (R Z5339 u93 93) u127 127),Z1984,Z1984⟩,⟨Z2701,(R Z5846 u127 127),Z2701,Z2701⟩⟩,⟨⟨(R u14 Z243 14),Z3884,(R (R Z7410 u64 64) u128 128),(R u14 Z243 14)⟩,⟨(R u96 Z1223 96),(R Z4991 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),(R (R Z5544 u93 93) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2817 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4220 u87 87),(R (R Z7836 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1469 u31 31),(R (R Z5072 u87 87) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u46 Z2297 46),(R Z5686 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z2974 121),Z6514,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4504,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1813,Z5190,Z1813,Z1813⟩,⟨(R u46 Z2465 46),(R Z5769 u106 106),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3359,(R (R Z6873 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,Z7164,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),Z4715,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2014,(R Z5378 u106 106),Z2014,Z2014⟩,⟨(R u53 Z2724 53),Z5866,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z306,(R Z4096 u79 79),(R (R Z7488 u64 64) u128 128),Z306⟩,⟨Z1299,(R Z5009 u79 79),Z1299,Z1299⟩,⟨Z2214,(R Z5564 u93 93),Z2214,Z2214⟩,⟨(R Z2885 u64 64),Z6254,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4267,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1537 96),(R Z5128 u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5703,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u121 Z3039 121),(R (R Z6650 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z731 u31 31),(R Z4560 u106 106),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u68 Z1848 68),(R (R Z5230 u87 87) u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5785 u106 106) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3427,Z6918,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,Z7243,(R u4 Z156 4)⟩,⟨Z1113,(R Z4914 u79 79),Z1113,Z1113⟩,⟨Z2052,Z5403,Z2052,Z2052⟩,⟨(R u117 Z2745 117),Z6006,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4134 u93 93),(R (R Z7596 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1335,(R Z5026 u79 79),Z1335,Z1335⟩,⟨Z2239,(R Z5582 u93 93),Z2239,Z2239⟩,⟨(R u57 Z2922 57),Z6318,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4312 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,(R Z5151 u106 106),Z1659,Z1659⟩,⟨Z2403,Z5726,Z2403,Z2403⟩,⟨(R Z3103 u128 128),Z6716,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z879,(R (R Z4587 u106 106) u127 127),Z879,Z879⟩,⟨(R u53 Z1891 53),(R (R Z5273 u87 87) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2609,Z5805,Z2609,Z2609⟩,⟨Z3530,Z6986,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,Z7330,(R u68 Z172 68)⟩,⟨(R Z1151 u31 31),(R Z4944 u79 79),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2073,(R Z5523 u93 93),Z2073,Z2073⟩,⟨(R u53 Z2763 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z405 1),Z4180,(R (R Z7747 u64 64) u128 128),(R u1 Z405 1)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5044 u79 79),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2267,(R Z5668 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2942 121),Z6402,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4414 u93 93),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1760 u106 106),(R Z5171 u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2419,(R Z5752 u127 127),Z2419,Z2419⟩,⟨(R Z3232 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z930,Z4642,Z930,Z930⟩,⟨(R u46 Z1942 46),(R (R Z5297 u87 87) u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2665,Z5825,Z2665,Z2665⟩,⟨Z3594,Z7053,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,Z7115,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z4690 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2001,Z5355,Z2001,Z2001⟩,⟨Z2706,(R Z5851 u127 127),Z2706,Z2706⟩⟩,⟨⟨Z264,Z3930,Z7437,Z264⟩,⟨(R Z1231 u87 87),(R Z4995 u79 79),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u46 Z2147 46),(R (R Z5548 u93 93) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2821 53),Z6206,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,(R Z4228 u87 87),(R (R Z7848 u64 64) u128 128),Z493⟩,⟨(R Z1473 u31 31),Z5081,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2336,Z5690,Z2336,Z2336⟩,⟨(R u121 Z2981 121),Z6546,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,(R Z4512 u127 127),Z707,Z707⟩,⟨Z1817,(R (R Z5198 u87 87) u106 106),Z1817,Z1817⟩,⟨(R Z2479 u64 64),(R (R Z5773 u106 106) u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,Z7173,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z4721,Z1076,Z1076⟩,⟨Z2024,Z5382,Z2024,Z2024⟩,⟨(R u53 Z2729 53),(R Z5870 u127 127),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4111 u79 79),Z7509,(R (R Z332 u79 79) u87 87)⟩,⟨Z1310,(R (R Z5013 u79 79) u106 106),Z1310,Z1310⟩,⟨Z2220,(R Z5568 u93 93),Z2220,Z2220⟩,⟨Z2901,Z6274,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z563 4),Z4280,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1551 u78 78) u93 93),Z5132,(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R u46 Z2359 46),(R Z5709 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3072,Z6666,Z3072,Z3072⟩⟩,⟨⟨Z767,(R Z4570 u106 106),Z767,Z767⟩,⟨(R u68 Z1857 68),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5789,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3460,(R (R Z6931 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R (R Z7282 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1118,(R (R (R Z4923 u79 79) u87 87) u93 93),Z1118,Z1118⟩,⟨Z2058,(R Z5407 u127 127),Z2058,Z2058⟩,⟨(R u117 Z2750 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4146,Z7649,(R u68 Z367 68)⟩,⟨Z1339,(R Z5030 u79 79),Z1339,Z1339⟩,⟨Z2243,(R (R Z5586 u93 93) u127 127),Z2243,Z2243⟩,⟨(R u121 Z2930 121),Z6338,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4382 u93 93) u106 106),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u65 Z1692 65),(R (R Z5156 u106 106) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2407,Z5732,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6736,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z899,Z4600,Z899,Z899⟩,⟨(R u117 Z1907 117),(R Z5277 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2623,Z5811,Z2623,Z2623⟩,⟨Z3547,(R (R Z7015 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3866,(R (R Z7361 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R Z1155 u31 31),(R (R Z4951 u79 79) u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2079,(R Z5527 u93 93),Z2079,Z2079⟩,⟨(R u117 Z2783 117),Z6114,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4184,(R (R Z7762 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5049 u79 79),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2275,Z5673,Z2275,Z2275⟩,⟨Z2946,(R (R Z6448 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4472,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R Z1764 u106 106),Z5176,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2428,(R Z5756 u106 106),Z2428,Z2428⟩,⟨(R Z3237 u31 31),(R (R Z6792 u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u91 Z952 91),Z4652,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1963,(R Z5308 u87 87),Z1963,Z1963⟩,⟨Z2670,(R Z5831 u127 127),Z2670,Z2670⟩,⟨Z3633,Z7065,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30583 ok30583)
