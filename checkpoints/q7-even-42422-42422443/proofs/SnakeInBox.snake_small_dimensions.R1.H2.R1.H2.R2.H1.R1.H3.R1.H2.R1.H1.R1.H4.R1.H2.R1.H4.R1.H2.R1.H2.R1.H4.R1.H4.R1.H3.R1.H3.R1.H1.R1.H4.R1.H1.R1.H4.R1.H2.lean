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
private def s35157 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2089087) (lf 8191075026037589147668) (lf 155653)) (node (lf 122606218076303) (lf 117661435486294) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124557991190806554) (lf 1144034163797508142) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862863) (lf 1022431474152505358) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1384601) (lf 3522875) (lf 122055857782806) (lf 1384601)) (node (lf 7046832169) (lf 131956428636167) (lf 7046832169) (lf 7046832169)) (node (lf 127007486189767) (lf 1026932877709574202) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 1130506871300915232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 3416479) (lf 7231970450385677025328) (lf 14027202705)) (node (lf 34637904994319) (lf 1135006072747491358) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 1035953272311824484) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 1022439175700070488) (lf 16980484325) (lf 16980484325))) (node (node (lf 102815008776339) (lf 810743599498428462) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 1035940076024807468) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 1080990369036763238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 8559955861018387841038) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597575) (lf 3227913) (lf 96766955749396) (lf 1597575)) (node (lf 15100813457) (lf 136353133158520) (lf 15100813457) (lf 15100813457)) (node (lf 139100906021045) (lf 981886985428222004) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161129118) (lf 1022431474555158548) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 13624369291) (lf 3375445) (lf 96767358402586) (lf 13624369291)) (node (lf 3959808043) (lf 1117018060839911524) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 123159933567034) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659657) (lf 1022439172210409508) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3556974613) (lf 112160790339614) (lf 882808885621538876) (lf 3556974613)) (node (lf 1071953480082866318) (lf 1008919576832491550) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297806) (lf 1135024767666667598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735087) (lf 666609714825691148) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111373) (lf 1144009971924451374) (lf 1812111373) (lf 1812111373)) (node (lf 6936804533563976614036) (lf 138553096241196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1144040764222718054) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 720654009865863182) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1613957) (lf 3391773) (lf 107762072190996) (lf 1613957)) (node (lf 125906229436579) (lf 138552290615374) (lf 125906229436579) (lf 125906229436579)) (node (lf 103366442483872) (lf 1008919578308886580) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892579) (lf 1022425977131155478) (lf 1892579) (lf 1892579))) (node (node (lf 96217938927759) (lf 3424613) (lf 90170691190816) (lf 96217938927759)) (node (lf 33538393350157) (lf 1144040758250029158) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 9150620990736868098106) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 1022435874480783408) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118208171548823) (lf 1144001175697211422) (lf 8560181070686570725444) (lf 118208171548823)) (node (lf 11879702673) (lf 1144037461258649630) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579089) (lf 1135043459364618318) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 7305631306099873546252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302559) (lf 1035926877187244037) (lf 1302559) (lf 1302559)) (node (lf 135252279607446) (lf 1135043457082916908) (lf 135252279607446) (lf 135252279607446)) (node (lf 123709622509721) (lf 1135043460975231078) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089207) (lf 891790796243058702) (lf 2089207) (lf 2089207)))) (node (node (node (lf 335889) (lf 3260721) (lf 84672461881366) (lf 335889)) (node (lf 11745435815) (lf 1144031962022789206) (lf 11745435815) (lf 11745435815)) (node (lf 6778593349) (lf 138553498959924) (lf 6778593349) (lf 6778593349)) (node (lf 9003074085041039229092) (lf 124804905025562) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731789) (lf 3457393) (lf 101166076067876) (lf 2214731789)) (node (lf 130304007577741) (lf 139654889250942) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697860) (lf 1035945575730430038) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958091) (lf 138003608223806) (lf 1958091) (lf 1958091))) (node (node (lf 5972959257) (lf 119858311258156) (lf 122060286967896) (lf 5972959257)) (node (lf 12550840499) (lf 1008905284120641580) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 1135033564296691798) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 9395748876) (lf 974947) (lf 974947))) (node (node (lf 52231030431771) (lf 927843786880041018) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711622809) (lf 9150422825756193669166) (lf 16711622809) (lf 16711622809)) (node (lf 1126020317460381850) (lf 1022420478901846028) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1121531563521933496) (lf 8191029990041315360788) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 286731) (lf 14093884496544365527102) (lf 6936714443421567451156) (lf 286731)) (node (lf 999887088878043286) (lf 15034056711) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1126003273486450842) (lf 138553498910766) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612375) (lf 15234875406) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1138699) (lf 3547567) (lf 720660606935629850) (lf 1138699)) (node (lf 12416524455) (lf 16913268741) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 138552156831802) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 1022435873407041568) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3422724115) (lf 3441023) (lf 107763951239216) (lf 3422724115)) (node (lf 91277957943850287122169870) (lf 8486340030305348829214) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1144039663368912996) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 1044959923018727518) (lf 16980484269) (lf 16980484269))) (node (node (lf 120409073901723) (lf 119858445459502) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025196665124454420) (lf 1144026467081895980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 1144046261378203760) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 6936651389728249266190) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335443) (lf 3162383) (lf 7305757411287486660628) (lf 1335443)) (node (lf 3422855203) (lf 139651668041854) (lf 3422855203) (lf 3422855203)) (node (lf 16980091053) (lf 1135009372758818868) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179297) (lf 1022439171136667668) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552835723) (lf 3424599) (lf 972862187813453850) (lf 112711552835723)) (node (lf 11611234467) (lf 138553767026788) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 1117012566838542394) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1022420480646676518) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83572884127876) (lf 963857190736281630) (lf 108864268189756) (lf 83572884127876)) (node (lf 62125695688749) (lf 8855401012569777553438) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1117012568180719694) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 81373255860236) (lf 16175194319) (lf 16175194319))) (node (node (lf 499739) (lf 112162266054663) (lf 499739) (lf 499739)) (node (lf 9002857884217955877012) (lf 1117015864433901612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 138555109933176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523817079) (lf 90169483231246) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 581639) (lf 3178789) (lf 8191291198819703324692) (lf 581639)) (node (lf 125906229502117) (lf 119861129814102) (lf 125906229502117) (lf 125906229502117)) (node (lf 12349472928) (lf 1008923976355463220) (lf 12349472928) (lf 12349472928)) (node (lf 57731139018789) (lf 1044959918186889238) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 113811198697611) (lf 3359079) (lf 103364830920736) (lf 113811198697611)) (node (lf 90673421238057828838834188) (lf 1144046255204073477) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 1135039059975864378) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 16845766704) (lf 909411) (lf 909411))) (node (node (lf 14429642899) (lf 810742494416699397) (lf 7969930297422576746566) (lf 14429642899)) (node (lf 11879686289) (lf 9150620975343705309214) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 1035947775424774230) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191877809) (lf 6936714439023520940044) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52229017165851) (lf 1116991671687872517) (lf 52229017165851) (lf 52229017165851)) (node (lf 1405154423310975000) (lf 1008905284254859310) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930329) (lf 9372063014101892137072) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 9529966606) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1106053) (lf 3473717) (lf 87970996813846) (lf 1106053)) (node (lf 15503515811) (lf 126458467762181) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 9150620987438333214772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1022435873004388378) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 3424627) (lf 11006361636) (lf 5436088337)) (node (lf 130304812884109) (lf 1008900885134540830) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062962225558880396) (lf 1144031966787518550) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056395) (lf 1022431477776384068) (lf 2056395) (lf 2056395))) (node (node (lf 12416393367) (lf 1026915281966759980) (lf 12416393367) (lf 12416393367)) (node (lf 1466531) (lf 9371756731943835041836) (lf 1466531) (lf 1466531)) (node (lf 729157) (lf 1144052858179534934) (lf 729157) (lf 729157)) (node (lf 111830139851395718072385586) (lf 114358605185036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52231030431759) (lf 1080966174210916410) (lf 52231030431759) (lf 52231030431759)) (node (lf 136901614280873) (lf 119860459061294) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232641437727) (lf 1022435872064864268) (lf 52232641437727) (lf 52232641437727)) (node (lf 1121530463204868280) (lf 6936669407425293664276) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204511772894) (lf 7969732111551181389844) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 125358016880740) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 1135033561612337198) (lf 1548349) (lf 1548349)) (node (lf 140202699612319) (lf 1022405086275698708) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9597722763) (lf 3342663) (lf 8560009910810986151962) (lf 9597722763)) (node (lf 15637749925) (lf 139653010202750) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 8486430117691059191866) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 1044959918857977888) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013707411) (lf 16912539653) (lf 122057602613296) (lf 12013707411)) (node (lf 97318524510351) (lf 119860458930206) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 1144040762880540774) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211047) (lf 5460875833932270125068) (lf 7584211047) (lf 7584211047))) (node (node (lf 981871590588432522) (lf 1080959577006932014) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103915996995733) (lf 1135020367338389548) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653084887) (lf 1035953273654001764) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131061) (lf 82472901722126) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1089541) (lf 3490065) (lf 103364025614356) (lf 1089541)) (node (lf 11476983971) (lf 119860592959566) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 119860459110452) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976446263456) (lf 1022401787874983958) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 918828891447050372) (lf 3277145) (lf 108861986488346) (lf 918828891447050372)) (node (lf 12550791339) (lf 1080990363466727526) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 1035951072080609338) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 1022439172344627238) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237015) (lf 1035914782559158277) (lf 127555966140476) (lf 1237015)) (node (lf 62125695672337) (lf 1080983767940464670) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573321) (lf 1117015866715603022) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 6936669403027247153164) (lf 16040911023) (lf 16040911023))) (node (node (lf 4093911053) (lf 963869285229969460) (lf 4093911053) (lf 4093911053)) (node (lf 16577405095) (lf 8855464070661142249516) (lf 16577405095) (lf 16577405095)) (node (lf 1777753) (lf 9371981942711529554020) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 8560081961807954444302) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1630343) (lf 3309863) (lf 118757188632596) (lf 1630343)) (node (lf 8412526040113556504708) (lf 123159664713814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 1080983769416859700) (lf 13356277955) (lf 13356277955)) (node (lf 107598678058756990325784612) (lf 1130491477735243802) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7600842263877932630150) (lf 3506535) (lf 108862389141536) (lf 7600842263877932630150)) (node (lf 103915460059301) (lf 138555109081093) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 1144052856300486714) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 1044959920468590648) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 8560262136579375169606) (lf 1677910037)) (node (lf 16174686353) (lf 9372026940224896368670) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 1026943874704900182) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 792710504392294412) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636831121423) (lf 138550545784884) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515701) (lf 918836590242381870) (lf 1515701) (lf 1515701)) (node (lf 1117012018962432152) (lf 1022398488668962828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466033208) (lf 114358739402766) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1646727) (lf 3227961) (lf 103364159832086) (lf 1646727)) (node (lf 2751782949) (lf 16913219589) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 15234973722) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3375481) (lf 122056797306916) (lf 10805715087)) (node (lf 8707709976289488486540) (lf 981880386881962014) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 136354073247864) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 1022435875957178438) (lf 1941613) (lf 1941613))) (node (node (lf 14563877013) (lf 1116987273641295877) (lf 14563877013) (lf 14563877013)) (node (lf 1482805) (lf 8412553061706957799468) (lf 1482805) (lf 1482805)) (node (lf 12544308436063285182484) (lf 136354476015736) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007251) (lf 127552744914956) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615255) (lf 138550947823621) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 981902378188587054) (lf 1531963) (lf 1531963)) (node (lf 1576329145188204574) (lf 16845471756) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 2089211) (lf 8191048004439824875540) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 747678906165018644) (lf 1597573)) (node (lf 10805829777) (lf 131955086458885) (lf 10805829777) (lf 10805829777)) (node (lf 4094074925) (lf 1135043457217134638) (lf 4094074925) (lf 4094074925)) (node (lf 140202699514015) (lf 1022418280415428628) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10403045515) (lf 3178833) (lf 8560036932408750424090) (lf 10403045515)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1008923976758116410) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 1022413883442593828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 810734803271188510) (lf 12348538936) (lf 14161207443)) (node (lf 96218744414351) (lf 1117004868378099742) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 138555109769336) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735143) (lf 78074720927756) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214813717) (lf 138550142418949) (lf 2214813717) (lf 2214813717)) (node (lf 101716973625493) (lf 123159933452332) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1144039664711090276) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 8191048001141289992206) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 565253) (lf 3277079) (lf 972858889278570516) (lf 565253)) (node (lf 88253503491431971867082756) (lf 1080977169192976462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685090993) (lf 1117004869854494772) (lf 12685090993) (lf 12685090993)) (node (lf 123709555343520) (lf 1022407285433204758) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 43433863667727) (lf 3342687) (lf 118757591285786) (lf 43433863667727)) (node (lf 6862972516324592599178) (lf 138553901228134) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 1144037463137697850) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 846773493613166640) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10256777027746147745798) (lf 138549068546053) (lf 13959299134) (lf 10256777027746147745798)) (node (lf 97318524526761) (lf 1026943870946803742) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556937) (lf 1135033563759820878) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 8559982881516640485388) (lf 1974385) (lf 1974385))) (node (node (lf 172045) (lf 123157382996020) (lf 172045) (lf 172045)) (node (lf 101167016493206) (lf 1135033561478119468) (lf 101167016493206) (lf 101167016493206)) (node (lf 8120901657) (lf 9372063007504822370404) (lf 8120901657) (lf 8120901657)) (node (lf 16712130775) (lf 846754799432466446) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 139269) (lf 3457325) (lf 5903651740395191353366) (lf 139269)) (node (lf 88859811084653856798556166) (lf 1117010364392734806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 1026943872423198772) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 1022418280818081818) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1140973581) (lf 3285391) (lf 127554087092256) (lf 1140973581)) (node (lf 97318390243469) (lf 1144050653720461432) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 138552291197006) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 999902478013808700) (lf 1941707) (lf 1941707))) (node (node (lf 2214797333) (lf 927836090298646572) (lf 8560262142076933308496) (lf 2214797333)) (node (lf 3557187603) (lf 1008901985585709100) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 138553499238486) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367650955440) (lf 846753699920838668) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 34636696870935) (lf 1144013270459334708) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515689) (lf 1008908582789791790) (lf 1515689) (lf 1515689)) (node (lf 122610245001371) (lf 1022407284762116108) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641238713) (lf 127552879132686) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1646725) (lf 3391803) (lf 108861718052886) (lf 1646725)) (node (lf 3288670245) (lf 139652607549566) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 927853685907243066) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1022413883174158368) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3473785) (lf 11140579366) (lf 11879456909)) (node (lf 34637904994347) (lf 918833290633707550) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232104501263) (lf 131956429389936) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177957) (lf 1022435876628267088) (lf 16175177957) (lf 16175177957))) (node (node (lf 7969822190145161576596) (lf 138550008930348) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 963882481986748460) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 1080989269525135460) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 6051198666989325418510) (lf 2023635) (lf 2023635))) (node (node (lf 122606352326807) (lf 1144016568994218042) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124558541550665770) (lf 1026940573485662254) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025195679) (lf 1130488178395004942) (lf 123710025195679) (lf 123710025195679)) (node (lf 1139548161054703804) (lf 6936696429023057936404) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 286725) (lf 14093884496544902529118) (lf 8560009907512451268628) (lf 286725)) (node (lf 122606218043535) (lf 14631403653) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399648923) (lf 1026943872020545582) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025097375) (lf 1022435872199081998) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 1646745) (lf 3162431) (lf 127553416003606) (lf 1646745)) (node (lf 7046897705) (lf 136354475319416) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 1035940076964331578) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1022424878290599968) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 8560136023695180660784) (lf 7674638256168252850316)) (node (lf 34637770711055) (lf 9371756724247253647390) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 1080989268585611364) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676941) (lf 1044959922616074328) (lf 15906676941) (lf 15906676941))) (node (node (lf 120407194820755) (lf 837765197128482862) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025198314593337380) (lf 1080976072298594348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 138553901924454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 81373390077966) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204363) (lf 3260681) (lf 8191183112428646236180) (lf 1204363)) (node (lf 1008894837821472912) (lf 16913104901) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139100906021037) (lf 1008908583192444980) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918370892693662) (lf 972858890016981012) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 8191183115727181119514) (lf 7453250302387237781643)) (node (lf 3154468875) (lf 1117018059967332359) (lf 3154468875) (lf 3154468875)) (node (lf 5973286981) (lf 1026940574290968634) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803303) (lf 1044959919126413348) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 434197) (lf 927828393583034398) (lf 1044938474622795836) (lf 434197)) (node (lf 1071953480082833550) (lf 1135020366398865438) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 123159933730894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 7305577262904345001996) (lf 7449731119) (lf 7449731119))) (node (node (lf 4093861909) (lf 837768495663366196) (lf 4093861909) (lf 4093861909)) (node (lf 9002857885867424759972) (lf 1144034163663290412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1117024664016584816) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 8191075022739054264334) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 122887) (lf 3408159) (lf 8191246162823429537812) (lf 122887)) (node (lf 99517413531813) (lf 138552290631758) (lf 99517413531813) (lf 99517413531813)) (node (lf 12617973936) (lf 9150512901047276126260) (lf 12617973936) (lf 12617973936)) (node (lf 1859779) (lf 1022431474689376278) (lf 1859779) (lf 1859779))) (node (node (lf 113810124972175) (lf 3457381) (lf 96767761055776) (lf 113810124972175)) (node (lf 33538124849165) (lf 138554572144645) (lf 33538124849165) (lf 33538124849165)) (node (lf 1486230763019452426) (lf 1135033562417643578) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 9150666052579047833768) (lf 1022439173015715888) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14429659287) (lf 1144001175831429150) (lf 108864805060676) (lf 14429659287)) (node (lf 16174686383) (lf 8486529181489698734110) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353737) (lf 1144052857642664014) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 7969714092754625363980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 18144022454295) (lf 1035926879268028468) (lf 18144022454295) (lf 18144022454295)) (node (lf 135251876954262) (lf 1144052855360962604) (lf 135251876954262) (lf 135251876954262)) (node (lf 136903762043081) (lf 9372063008604333998182) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781975) (lf 972855590743687182) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598033) (lf 3309873) (lf 6936696430122569564182) (lf 598033)) (node (lf 127005338443943) (lf 1144031962157006934) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907840311491) (lf 1144037462735044660) (lf 125907840311491) (lf 125907840311491)) (node (lf 8707908163813707907236) (lf 137999044558874) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473613) (lf 3482023) (lf 846766894060372004) (lf 3288473613)) (node (lf 103915460010125) (lf 139654889267326) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 1080981572004216918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958059) (lf 127558583386174) (lf 1958059) (lf 1958059))) (node (node (lf 5973155865) (lf 123156846125100) (lf 127557845188696) (lf 5973155865)) (node (lf 12148170915) (lf 8412526040109193527340) (lf 12148170915) (lf 12148170915)) (node (lf 729171) (lf 9150666042126304673878) (lf 729171) (lf 729171)) (node (lf 974899) (lf 107761535320076) (lf 974899) (lf 974899))) (node (node (lf 34636696838159) (lf 119859250765882) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416622761) (lf 1135009372356165678) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 124803965501452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521802424) (lf 82473304375316) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 548875) (lf 115457101795695841518534718) (lf 7231862348601457147924) (lf 548875)) (node (lf 999887088878043278) (lf 15034056839) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1126003273486385306) (lf 1144037462332391470) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245099679) (lf 16845488142) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5033271307) (lf 3227975) (lf 7674566195271317061658) (lf 5033271307)) (node (lf 15637749927) (lf 16913268869) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 1144026468021420090) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 999887084851019808) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 3473791) (lf 108863462883376) (lf 1812127763)) (node (lf 91277957943850287122137102) (lf 8855274911780210950174) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606508239) (lf 1080990368097239142) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906480301) (lf 15235530846) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073868947) (lf 123156980359214) (lf 120409073868947) (lf 120409073868947)) (node (lf 93091568025198314593222676) (lf 981897980007792684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 138555109884024) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 675618013592076302) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3260687) (lf 7969840197942238478356) (lf 1597587)) (node (lf 11208532131) (lf 963883578881130574) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 9371783757939645825076) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025113761) (lf 1044959918052671508) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552868493) (lf 3473751) (lf 999883785980330010) (lf 112711552868493)) (node (lf 12550774955) (lf 1144039658604183652) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 138553096355898) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 124805710331942) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 810731505810817156) (lf 119857371717662) (lf 114361826410556) (lf 810731505810817156)) (node (lf 62125695688745) (lf 1135024764445442078) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513254010252492816) (lf 138553096519758) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16175194287) (lf 5903633720499123699724) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214764557) (lf 112162266734644) (lf 2214764557) (lf 2214764557)) (node (lf 9002857885867424645268) (lf 138553498894380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1144050659827368056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 8560036925811680657422) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1171591) (lf 3195173) (lf 114359142055956) (lf 1171591)) (node (lf 6641602578041397330052) (lf 119861129830486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103366442483872) (lf 9150548929844295155764) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280644) (lf 15234940950) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 113811198828687) (lf 3408231) (lf 999887084515213344) (lf 113811198828687)) (node (lf 97318390292645) (lf 1144046255673950320) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 9372026955618059157562) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 1022420481854636088) (lf 909355) (lf 909355))) (node (node (lf 14429708439) (lf 810742499852582956) (lf 8560226107782356140102) (lf 14429708439)) (node (lf 16174686381) (lf 1135033560538595358) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 1080983771698561110) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 7231862344203410636812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18144022421519) (lf 1116991672560844852) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511308765289616048152) (lf 9150395804158429397038) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570696) (lf 1144052859924365424) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66527500640313) (lf 107761669537806) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1187975) (lf 3506485) (lf 96767089967126) (lf 1187975)) (node (lf 15503581351) (lf 126458468016230) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 1135033562014990388) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 1022439171539320858) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 3473779) (lf 8560172045895129923620) (lf 5436219409)) (node (lf 6936768500368374268044) (lf 8412490003615593103390) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 15034171596) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056363) (lf 1044959921273897028) (lf 2056363) (lf 2056363))) (node (node (lf 14563877015) (lf 1035922479140667397) (lf 14563877015) (lf 14563877015)) (node (lf 1466515) (lf 918836590108164140) (lf 1466515) (lf 1466515)) (node (lf 729109) (lf 125359359737956) (lf 729109) (lf 729109)) (node (lf 2023669) (lf 8191327223218675843084) (lf 2023669) (lf 2023669))) (node (node (lf 86441664369572614550798358) (lf 1116994970222804997) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614280857) (lf 138552156733486) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364418591) (lf 1022439170599796748) (lf 69825364418591) (lf 69825364418591)) (node (lf 1040507) (lf 693635710636474388) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138821) (lf 140204511707358) (lf 8191093040436098662420) (lf 1138821)) (node (lf 1297054836638023696) (lf 126457528238085) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 33539064504365) (lf 9150666020136072118318) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579599) (lf 1022407285298987028) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10403029131) (lf 3162443) (lf 87971265249306) (lf 10403029131)) (node (lf 12416589993) (lf 139653010219134) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 8855364999165921312826) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227497) (lf 15235022880) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161191059) (lf 774706006252159006) (lf 127555160834096) (lf 14161191059)) (node (lf 97318524477583) (lf 123158993813534) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 1117024662674407536) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751535) (lf 5903597691702104670220) (lf 8523751535) (lf 8523751535))) (node (node (lf 981886983952621714) (lf 1116988374025961518) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99517816152213) (lf 981902378054369324) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1080989269927788644) (lf 122610110881943) (lf 122610110881943)) (node (lf 958565) (lf 5903651735997144842254) (lf 958565) (lf 958565)))) (node (node (node (lf 106501) (lf 3162391) (lf 882786895388983316) (lf 106501)) (node (lf 8338730055520019054755) (lf 123159127826510) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 123158993993780) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958062240) (lf 1130488178931875862) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 918828891648401540) (lf 3244383) (lf 8191291202118238208026) (lf 918828891648401540)) (node (lf 11745452171) (lf 1117019160351539302) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 1080987068354396218) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 1044959919260631078) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 47830836387863) (lf 1035914784774340638) (lf 972886377069330494) (lf 47830836387863)) (node (lf 11215841098488869093392) (lf 1117012564959494174) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353743) (lf 138553499172942) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 693631312589963276) (lf 17114718415) (lf 17114718415))) (node (node (lf 270349) (lf 963869285364187188) (lf 270349) (lf 270349)) (node (lf 16577405079) (lf 9150611975841031946284) (lf 16577405079) (lf 16577405079)) (node (lf 5973401673) (lf 1135039062794436708) (lf 5973401673) (lf 5973401673)) (node (lf 7986798679) (lf 96766553096206) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 139271) (lf 3375405) (lf 8560289130689348747284) (lf 139271)) (node (lf 8412526040113757855876) (lf 1026938371845161046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624713411) (lf 1117012566435889204) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1022407285701640218) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7600842271574581174406) (lf 3309929) (lf 114359947362336) (lf 7600842271574581174406)) (node (lf 95119232770189) (lf 138555109187704) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 963883583645859918) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 15235219512) (lf 1958125) (lf 1958125))) (node (node (lf 2214797335) (lf 837764097751072812) (lf 118760544075846) (lf 2214797335)) (node (lf 8855234388183685070992) (lf 1135043456143392798) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 1035951073959657558) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 8191147079233580695564) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52229017165839) (lf 138550545121287) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622761) (lf 7600896323561772761134) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187843141784) (lf 1022399588180606988) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 113643491687329514818043960) (lf 8191327224318187470862) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1187973) (lf 3277113) (lf 999881586957074454) (lf 1187973)) (node (lf 3288670247) (lf 16913219717) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 1135043457619787828) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777095) (lf 16845586458) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456911) (lf 3408249) (lf 127554355527716) (lf 11879456911)) (node (lf 8707709974640019669132) (lf 1008901984646184990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 16913219788) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194661) (lf 1022439174492110918) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416458905) (lf 1116987274514333740) (lf 12416458905) (lf 12416458905)) (node (lf 31339638579237) (lf 8486340038001930223660) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 16913268954) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 5534689832924518449166) (lf 2007219) (lf 2007219))) (node (node (lf 88521357615247) (lf 138550948438074) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399027) (lf 1008923975952810030) (lf 34638710399027) (lf 34638710399027)) (node (lf 123710025195735) (lf 1022399588314824718) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056411) (lf 8559982885914686996500) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 6936768486617095995412) (lf 1138823)) (node (lf 123705863954577) (lf 131955086631024) (lf 123705863954577) (lf 123705863954577)) (node (lf 12685107381) (lf 9372062977818008420398) (lf 12685107381) (lf 12685107381)) (node (lf 9371954918371161194702) (lf 846758100450377748) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 11476787339) (lf 3244369) (lf 792718200973688858) (lf 11476787339)) (node (lf 3154485291) (lf 1080989263820882020) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 8486466146488078221370) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 1022420480512458788) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013756563) (lf 810734803405406238) (lf 107764488110136) (lf 12013756563)) (node (lf 792729753094504590) (lf 138552156602398) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125297862) (lf 139654889832574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 5903624713299868942348) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214813709) (lf 138550143131694) (lf 2214813709) (lf 2214813709)) (node (lf 103915996881045) (lf 1026940573351444524) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 1080990369439416422) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 8559982882616152113166) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1155205) (lf 3293463) (lf 999880487445446676) (lf 1155205)) (node (lf 95119098552483) (lf 1080977169327194190) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685090977) (lf 138552156782644) (lf 12685090977) (lf 12685090977)) (node (lf 827491) (lf 1022408384944848918) (lf 827491) (lf 827491))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 8560289133987883630618) (lf 81604190059559036492267526)) (node (lf 1417261) (lf 138553900974087) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 8486529196882861523002) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579048063176) (lf 1022424879364341808) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268893331) (lf 138549069389854) (lf 14496235582) (lf 10268893331)) (node (lf 11879702701) (lf 1080987066475347998) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 9371981930616901648462) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 84671790792716) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 499733) (lf 123157383012404) (lf 499733) (lf 499733)) (node (lf 135252279705766) (lf 9150666019036560490540) (lf 135252279705766) (lf 135252279705766)) (node (lf 12691900403601495359512) (lf 1144052859119059044) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040055) (lf 8191201123528620867598) (lf 2040055) (lf 2040055)))) (node (node (node (lf 204805) (lf 3522861) (lf 693636810148102166) (lf 204805)) (node (lf 10847144904496058220550) (lf 138552827101189) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8338874188302428700867) (lf 1035951071677956148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 846761398985261082) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731791) (lf 3375473) (lf 6936768495413189017636) (lf 2214731791)) (node (lf 130304007577765) (lf 1144050653250650119) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 119861130395734) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 12617277500) (lf 1941675) (lf 1941675))) (node (node (lf 3825410069) (lf 963864887183458348) (lf 118761215164496) (lf 3825410069)) (node (lf 3959840803) (lf 8412499018511429255212) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 1144037465016746070) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 103363488743436) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 52228882915351) (lf 112162668756997) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515673) (lf 8412553062806469427246) (lf 1515673) (lf 1515673)) (node (lf 1126021967331868874) (lf 1022408384273760268) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905641107641) (lf 5682272796012252938260) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1253521) (lf 3440955) (lf 114359276273686) (lf 1253521)) (node (lf 3825541157) (lf 139652607565950) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 963882482926272570) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1022418281220735008) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 3506553) (lf 127554489745446) (lf 14026940557)) (node (lf 26941189349391) (lf 981883685416894494) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 136354475901048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517101) (lf 1022439175163199568) (lf 16980517101) (lf 16980517101))) (node (node (lf 1269787) (lf 1144008872278605868) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 119860459044908) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1117018066544164964) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 6124985643284297842702) (lf 2023603) (lf 2023603))) (node (node (lf 122606352326799) (lf 113263388958798) (lf 122606352326799) (lf 122606352326799)) (node (lf 94905178124558541550665754) (lf 1080983769014206510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162959) (lf 1022405085873045518) (lf 123710025162959) (lf 123710025162959)) (node (lf 139105000128700) (lf 720657308400746516) (lf 139105000128700) (lf 139105000128700)))))) (node (node (node (node (node (lf 548869) (lf 14093884496544902529086) (lf 87970862596116) (lf 548869)) (node (lf 720663361889681550) (lf 15034056709) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 103916399583387) (lf 1080987067549089838) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862815) (lf 1130525561790906382) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1646761) (lf 3309887) (lf 6493974574551758274586) (lf 1646761)) (node (lf 11342766245) (lf 136354475212807) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 1080976073238118458) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 1022425977802244128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 3383707) (lf 103365904662576) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 981886983951826974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 1117018065604640868) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906676909) (lf 14496325720) (lf 15906676909) (lf 15906676909))) (node (node (lf 102815008776331) (lf 837765197262700590) (lf 102815008776331) (lf 102815008776331)) (node (lf 93091568025198314593337364) (lf 1117004869317623852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511405016791359471638) (lf 1117024663613931632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859763) (lf 5682272792713718054926) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335435) (lf 3293449) (lf 101165002326036) (lf 1335435)) (node (lf 1335331) (lf 16913105029) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 8486340042399976734772) (lf 12685058221) (lf 12685058221)) (node (lf 9371950412022486253726) (lf 1022435872601735188) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1155085) (lf 3359063) (lf 101165404979226) (lf 1155085)) (node (lf 3959775243) (lf 138553766739973) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 1035947773545726010) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 15235055652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516071190675) (lf 927828393717252126) (lf 12616974396) (lf 99516071190675)) (node (lf 1071952929991475342) (lf 981902377114845214) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 1026940575633145934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 7969660049559096819724) (lf 16175194343) (lf 16175194343))) (node (node (lf 221205) (lf 112162266054661) (lf 221205) (lf 221205)) (node (lf 9002857885867424759956) (lf 1026943871886327852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 138554573062256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982748852) (lf 87970459942926) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 188423) (lf 3490079) (lf 8560181044298291658772) (lf 188423)) (node (lf 125905692598437) (lf 1144027563976278094) (lf 125905692598437) (lf 125905692598437)) (node (lf 12617973920) (lf 1135020367875260468) (lf 12617973920) (lf 12617973920)) (node (lf 1859747) (lf 1022435872735952918) (lf 1859747) (lf 1859747))) (node (node (lf 96217938911371) (lf 3506533) (lf 846764695037116448) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 138554572316784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 9371981919621785370682) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 1044959919931719728) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671546515) (lf 783720902088310828) (lf 118760409858116) (lf 10671546515)) (node (lf 11879686313) (lf 9150611968144450551838) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353681) (lf 123159933796438) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 8191075021639542636556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18144022454287) (lf 1080962874132037637) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515577) (lf 6862999539014284247086) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 1144052859253276774) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023655) (lf 999877188910563342) (lf 2023655) (lf 2023655)))) (node (node (node (lf 598041) (lf 3375413) (lf 720658407912374294) (lf 598041)) (node (lf 15503532199) (lf 15034171525) (lf 15503532199) (lf 15503532199)) (node (lf 125907840344261) (lf 8855464075059188760628) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 1022425977399590938) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957261) (lf 3359091) (lf 103365099356196) (lf 5435957261)) (node (lf 130304812884133) (lf 918828892587130910) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 1117010369023246422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 2056254) (lf 1859787) (lf 1859787))) (node (node (lf 10268893333) (lf 123156846141484) (lf 127558247841886) (lf 10268893333)) (node (lf 12148170899) (lf 9150395803058917769260) (lf 12148170899) (lf 12148170899)) (node (lf 5973368901) (lf 1135039061854912598) (lf 5973368901) (lf 5973368901)) (node (lf 811059) (lf 8560181039900245147660) (lf 811059) (lf 811059))) (node (node (lf 52228882882575) (lf 1026922978548154426) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416622745) (lf 9371783754641110941742) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1022425976460066828) (lf 1826911) (lf 1826911)) (node (lf 9187586568371679461560) (lf 5903651739295679725588) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 286739) (lf 1148555360443678942) (lf 7305649324896429572116) (lf 286739)) (node (lf 999887088878010510) (lf 125358016593925) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 9224218816401005428890) (lf 8486529190285791756334) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612367) (lf 1022399588717477908) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1812062219) (lf 3260743) (lf 7969714100451206758426) (lf 1812062219)) (node (lf 11879653541) (lf 16913268743) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 981897980947316794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243913) (lf 1022439171941974048) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 3506559) (lf 114361021104176) (lf 10134659219)) (node (lf 91277957943849737030778894) (lf 1135009371282423838) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 1117019165116268646) (lf 122609573945487) (lf 122609573945487)) (node (lf 9298240007367613317292) (lf 16846143582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073868939) (lf 1026916381478387758) (lf 120409073868939) (lf 120409073868939)) (node (lf 101716973740197) (lf 1008919577772015660) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1144050659424714872) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 7305586271203111387150) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597603) (lf 3293455) (lf 8191201126827155750932) (lf 1597603)) (node (lf 11476967587) (lf 963883579015348302) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 927853685504589876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709622460577) (lf 9932922900) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 774698310208405636) (lf 3490135) (lf 10335272986) (lf 774698310208405636)) (node (lf 11611234443) (lf 1144039658738401380) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 1144034164602814522) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 1022424878693253158) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 98966046916740) (lf 119857371734046) (lf 118759872987196) (lf 98966046916740)) (node (lf 62125695688721) (lf 123159933337630) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573325) (lf 1026943874168029262) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 82472767504396) (lf 17114718439) (lf 17114718439))) (node (node (lf 4093911061) (lf 927840488210939956) (lf 4093911061) (lf 4093911061)) (node (lf 12416606375) (lf 1144037462198173740) (lf 12416606375) (lf 12416606375)) (node (lf 9076798002144061472918) (lf 139654889996414) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 91268994875406) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1237127) (lf 3227941) (lf 8191327227616722354196) (lf 1237127)) (node (lf 8412490009117514285188) (lf 123159664697430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 123159933517876) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 16845553686) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 6420178585566483398790) (lf 3424615) (lf 10737926176) (lf 6420178585566483398790)) (node (lf 103915728511147) (lf 1144046255204073479) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 1135043458022441018) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 1022425979412856888) (lf 811051) (lf 811051))) (node (node (lf 7895918115861830975622) (lf 810742499986800684) (lf 114362497499206) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 9150666011339979096094) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966672) (lf 1117012568717590614) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 90169349013516) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 34636831121431) (lf 1116991671687872519) (lf 34636831121431) (lf 34636831121431)) (node (lf 1405189058262794264) (lf 1135006073821233198) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1008925627905540248) (lf 1144052860461236344) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 7969885230639977381902) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1253511) (lf 3522869) (lf 101165136543766) (lf 1253511)) (node (lf 8486285992611741450374) (lf 136354072666232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 9150666023434607001652) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 1130525562596212762) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 82209907429036952849072140) (lf 3539315) (lf 118758262374436) (lf 82209907429036952849072140)) (node (lf 8707709976289488486564) (lf 1135001674700914718) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 125358956970084) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 15235317828) (lf 1663147) (lf 1663147))) (node (node (lf 10805780629) (lf 1035922481221517356) (lf 10805780629) (lf 10805780629)) (node (lf 12550824099) (lf 981886984891351084) (lf 12550824099) (lf 12550824099)) (node (lf 5973254165) (lf 126458871365734) (lf 5973254165) (lf 5973254165)) (node (lf 2056437) (lf 118756651761676) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572614550798350) (lf 1116994971095728186) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16711622825) (lf 981897980142010414) (lf 16711622825) (lf 16711622825)) (node (lf 69825364353055) (lf 1044959917515800588) (lf 69825364353055) (lf 69825364353055)) (node (lf 1007675) (lf 7674539170375017906196) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1204357) (lf 1148555360443678942) (lf 8560027921910960783380) (lf 1204357)) (node (lf 10805829785) (lf 126457528492134) (lf 10805829785) (lf 10805829785)) (node (lf 4094124085) (lf 1135039059170557998) (lf 4094124085) (lf 4094124085)) (node (lf 122609976598687) (lf 1022408384810631188) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 11476770955) (lf 3457359) (lf 90170288537626) (lf 11476770955)) (node (lf 15637815465) (lf 1035953265466703877) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 1135020368277913658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 16845635616) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 774706006386376734) (lf 846777889176649784) (lf 10403111059)) (node (lf 131403519221927) (lf 1026932875830525982) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439694991) (lf 138554572898416) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211023) (lf 6124958620587021942796) (lf 7584211023) (lf 7584211023))) (node (node (lf 981886983952621706) (lf 1116988373152940039) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916265447573) (lf 1008923975818592300) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1117018066946818148) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 6125012664882062114830) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 172037) (lf 3211543) (lf 891794094777942036) (lf 172037)) (node (lf 1351717) (lf 1026933973664432206) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 1026932877306921012) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709957996704) (lf 1022405086409916438) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1171471) (lf 3277151) (lf 114359544709146) (lf 1171471)) (node (lf 12550758563) (lf 1117019160485757030) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 1117015865373425722) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899561) (lf 15235072038) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10256524826167014998022) (lf 1080950781048127518) (lf 999907975236206654) (lf 10256524826167014998022)) (node (lf 11216124826914795094032) (lf 138553096126494) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573265) (lf 1144037464479875150) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718383) (lf 7969687071156861091852) (lf 17114718383) (lf 17114718383))) (node (node (lf 499745) (lf 119858848112692) (lf 499745) (lf 499745)) (node (lf 12013854871) (lf 1135032461966475308) (lf 12013854871) (lf 12013854871)) (node (lf 8120901719) (lf 9372026978707803340900) (lf 8120901719) (lf 8120901719)) (node (lf 17114800375) (lf 8560117990604973473806) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 204807) (lf 3391789) (lf 122055723565076) (lf 204807)) (node (lf 1368103) (lf 1080981567239487574) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 138553096306740) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 1022408385213284378) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7600842271574514024582) (lf 3359083) (lf 118757993938976) (lf 7600842271574514024582)) (node (lf 103915460059277) (lf 138555109081095) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 119860593524814) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 1022425979681292348) (lf 1941731) (lf 1941731))) (node (node (lf 3825410071) (lf 112161729847340) (lf 122059079008326) (lf 3825410071)) (node (lf 1466419) (lf 1144052854421438494) (lf 1466419) (lf 1466419)) (node (lf 712787) (lf 1080987070233444438) (lf 712787) (lf 712787)) (node (lf 8892402629997261095088) (lf 8560081960708442816524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 52231030448159) (lf 138550545801268) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416622745) (lf 7896044228741662457902) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454455960) (lf 1022401787203895308) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456473) (lf 118756785979406) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1253509) (lf 3309881) (lf 10066837526) (lf 1253509)) (node (lf 3825541159) (lf 16913219591) (lf 3825541159) (lf 3825541159)) (node (lf 47834057990211) (lf 9372062981116543303732) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 1022407286104293408) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940559) (lf 3424633) (lf 96768163708966) (lf 14026940559)) (node (lf 8707709976289488437388) (lf 1135002774212558878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 139652608131198) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 1044959921408114758) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563942553) (lf 1116987274648551468) (lf 14563942553) (lf 14563942553)) (node (lf 31339638579221) (lf 1135009372221947948) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 139653010899070) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 5682263785514463297550) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326811) (lf 138550948454458) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638710399003) (lf 1135024765519183918) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025195727) (lf 1130485979371716622) (lf 123710025195727) (lf 123710025195727)) (node (lf 2056379) (lf 84672327663636) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 792714902438805524) (lf 1204359)) (node (lf 15100813471) (lf 136353133035525) (lf 15100813471) (lf 15100813471)) (node (lf 12685107373) (lf 1144052855495180334) (lf 12685107373) (lf 12685107373)) (node (lf 8265145767599913156766) (lf 1022420479438716948) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 13624270987) (lf 3260753) (lf 8191147086930162090010) (lf 13624270987)) (node (lf 3959791659) (lf 1080989263955099748) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 8855401027962940342330) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 124805576114212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161240211) (lf 837756401169678366) (lf 118759604551736) (lf 14161240211)) (node (lf 1071953480082866342) (lf 1144026466142371870) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8191291231262545068174) (lf 981902380336070734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 6051198665889813790732) (lf 7449927727) (lf 7449927727))) (node (node (lf 4093911067) (lf 138550143148078) (lf 4093911067) (lf 4093911067)) (node (lf 134702859460773) (lf 1080983768879988780) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 1117019166458445926) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 84671925010446) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1220741) (lf 3326231) (lf 9932619796) (lf 1220741)) (node (lf 99517413499043) (lf 1117005966346223694) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685025441) (lf 1144026467618766900) (lf 12685025441) (lf 12685025441)) (node (lf 843875) (lf 1022413882503069718) (lf 843875) (lf 843875))) (node (node (lf 81605370651179753903570950) (lf 3375461) (lf 122056126218266) (lf 81605370651179753903570950)) (node (lf 33538393350181) (lf 138553901244518) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 1135032462905999418) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063144) (lf 1022425978875985968) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 118207768879251) (lf 138549068546055) (lf 14898937918) (lf 118207768879251)) (node (lf 132503030849709) (lf 1117015863494377502) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 9150666037728258162766) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 6936696424625011425292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 499725) (lf 1026919680013271092) (lf 499725) (lf 499725)) (node (lf 135252279705750) (lf 1135039059036340268) (lf 135252279705750) (lf 135252279705750)) (node (lf 123709622509769) (lf 1135039062928654438) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 8560136005003482988558) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335877) (lf 3440943) (lf 7305604289999667413014) (lf 335877)) (node (lf 10847144907794660253702) (lf 138552827486294) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1613893) (lf 1080987067951743028) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 1022420479841370138) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 3288473615) (lf 3408241) (lf 8560081973902582349860) (lf 3288473615)) (node (lf 103915728511117) (lf 1144050653854679160) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 123159665279062) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 16845865020) (lf 1958115) (lf 1958115))) (node (node (lf 5972893717) (lf 963864887317676076) (lf 122059750096976) (lf 5972893717)) (node (lf 3959840787) (lf 1135002775152082988) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 8486529212276024311894) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 972854491232059404) (lf 974965) (lf 974965))) (node (node (lf 34636696870927) (lf 112162669371450) (lf 34636696870927) (lf 34636696870927)) (node (lf 2039993) (lf 8486340039101441851438) (lf 2039993) (lf 2039993)) (node (lf 1126021967331868826) (lf 1022418279878557708) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136904835801273) (lf 5903633724897170210836) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384593) (lf 3473723) (lf 8560262110191096102934) (lf 1384593)) (node (lf 7046766629) (lf 126458870415365) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 119860459159610) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 846764697520144416) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 3187075) (lf 101166881374256) (lf 11879587985)) (node (lf 34637904994343) (lf 1008905283181117470) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 16913268940) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177933) (lf 1044959922079203408) (lf 16175177933) (lf 16175177933))) (node (node (lf 3959676955) (lf 1144008872412823596) (lf 3959676955) (lf 3959676955)) (node (lf 33538930286613) (lf 123158993928236) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641470535) (lf 138553767706724) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 666610814337318926) (lf 2056419) (lf 2056419))) (node (node (lf 87421577519247) (lf 113263388975182) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124558541550600218) (lf 1117012566033236014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202833862871) (lf 1130491476929937422) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105000063164) (lf 7305631310497920057364) (lf 139105000063164) (lf 139105000063164)))))) (node (node (node (node (node (lf 155659) (lf 14093884496544902398014) (lf 6125057704176870785044) (lf 155659)) (node (lf 8191075032088930599054) (lf 15034056837) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126003273486450858) (lf 1117015864568119342) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610245099727) (lf 1044959917650018318) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7379454317793767374980) (lf 3350935) (lf 6936696432321592819738) (lf 7379454317793767374980)) (node (lf 11879653543) (lf 136354475335800) (lf 11879653543) (lf 11879653543)) (node (lf 127007486173379) (lf 1117004870257147962) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 1022431475360464928) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3408255) (lf 11811668016) (lf 1543675923)) (node (lf 91277957880799342247591950) (lf 1008908581716049950) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967751) (lf 138553767592036) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484301) (lf 15235481688) (lf 16980484301) (lf 16980484301))) (node (node (lf 120407194820747) (lf 927837189810274350) (lf 120407194820747) (lf 120407194820747)) (node (lf 93091568007182266614972436) (lf 138552156717100) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038389123694614) (lf 138554573013104) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 5903633721598635327502) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597579) (lf 3326217) (lf 846758097967349780) (lf 1597579)) (node (lf 2617548835) (lf 139651668025470) (lf 2617548835) (lf 2617548835)) (node (lf 16980091061) (lf 9150422829054728552500) (lf 16980091061) (lf 16980091061)) (node (lf 123710025179345) (lf 999880487781253140) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3020038157) (lf 3408215) (lf 103364428267546) (lf 3020038157)) (node (lf 11745468587) (lf 138553767010404) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 1080983769819512890) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 1022413883576811558) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 810731505810817156) (lf 963857190602063902) (lf 107764756545596) (lf 810731505810817156)) (node (lf 1450033) (lf 1008923974879068190) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1080983771161690190) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 8191020978444014092300) (lf 17114734831) (lf 17114734831))) (node (node (lf 221197) (lf 112162266718260) (lf 221197) (lf 221197)) (node (lf 9002839869819446395028) (lf 1080987067414872108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1144046261780856944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8560027918612425900046) (lf 2023543) (lf 2023543)))) (node (node (node (lf 319495) (lf 3244321) (lf 108861583835156) (lf 319495)) (node (lf 125906229469349) (lf 1144027564110495822) (lf 125906229469349) (lf 125906229469349)) (node (lf 12617908384) (lf 981902378591240244) (lf 12617908384) (lf 12617908384)) (node (lf 1876069) (lf 1022439171270885398) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955787) (lf 3539301) (lf 8191201133424225517600) (lf 113810124955787)) (node (lf 90673421238059478307651596) (lf 138554572333168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 9150666026733141884986) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 15235153968) (lf 892971) (lf 892971))) (node (node (lf 118208171532435) (lf 783720902222528556) (lf 122058944790596) (lf 118208171532435)) (node (lf 132503030833321) (lf 1135032461026951198) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966728) (lf 1026940576170016854) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074417) (lf 87970325725196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 34636831121435) (lf 1080962875541815348) (lf 34636831121435) (lf 34636831121435)) (node (lf 66524279119897) (lf 918833291707449390) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930377) (lf 1135043461646319728) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023639) (lf 1044913185855356942) (lf 2023639) (lf 2023639)))) (node (node (node (lf 79791760605869320014184452) (lf 3424565) (lf 8191075027137100775446) (lf 79791760605869320014184452)) (node (lf 11745419427) (lf 125358956388452) (lf 11745419427) (lf 11745419427)) (node (lf 918844288368394372) (lf 9150611980239078457396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 1022431474957811738) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288604689) (lf 3391859) (lf 1044925280483262500) (lf 3288604689)) (node (lf 130303739076749) (lf 981879287370317854) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 138552828067926) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859755) (lf 1022425980218163268) (lf 1859755) (lf 1859755))) (node (node (lf 10805780631) (lf 1026915279751708677) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 1135006073687015468) (lf 1532083) (lf 1532083)) (node (lf 5570600981) (lf 1135043459901489238) (lf 5570600981) (lf 5570600981)) (node (lf 679987) (lf 108861046964236) (lf 679987) (lf 679987))) (node (node (lf 52231030431767) (lf 1080966174076698682) (lf 52231030431767) (lf 52231030431767)) (node (lf 16711622837) (lf 963882482120966190) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 1022431474018287628) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121531562716496056) (lf 6493947549655459119124) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 548883) (lf 140204511772910) (lf 7674584206371291693076) (lf 548883)) (node (lf 999886538786652302) (lf 125358016864356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1126002723126591642) (lf 1135032462100693038) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245034143) (lf 1022401787740766228) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 5033385995) (lf 3293511) (lf 8191075029336124031002) (lf 5033385995)) (node (lf 12416524453) (lf 16913268871) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 1008919578711539770) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 1130525562998865952) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403094675) (lf 3539327) (lf 118759067680816) (lf 10403094675)) (node (lf 97318524510375) (lf 963882481047224350) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 138553901809766) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 15571116136) (lf 1957999) (lf 1957999))) (node (node (lf 837756402512576650) (lf 1035923580867362862) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103915996995749) (lf 8412643133699505373228) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881991) (lf 139654889947262) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 8191029986742780477454) (lf 991349) (lf 991349)))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 8560136008302017871892) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 119860592943182) (lf 12013838499) (lf 12013838499)) (node (lf 34638576082975) (lf 963882482523619380) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709958062288) (lf 15234924564) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 918813498284261508) (lf 3178841) (lf 8191246166121964421146) (lf 918813498284261508)) (node (lf 11745452195) (lf 1080990363332509798) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 1026943872825851962) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 1022435873809694758) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 98966248267908) (lf 123155906600990) (lf 122058407919676) (lf 98966248267908)) (node (lf 62125695672361) (lf 1026940572411920414) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 1080987069696573518) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 5903651734897633214476) (lf 16040911055) (lf 16040911055))) (node (node (lf 270357) (lf 927840488345157684) (lf 270357) (lf 270357)) (node (lf 12416508055) (lf 8486529189186280128556) (lf 12416508055) (lf 12416508055)) (node (lf 9076798001593970114710) (lf 1135033565236215908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 792711603903922190) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1368199) (lf 3162407) (lf 8560262109091584475156) (lf 1368199)) (node (lf 8412526037914533249156) (lf 123159664312327) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 1026940573888315444) (lf 4765294659) (lf 4765294659)) (node (lf 107598382910851810972958756) (lf 1022405086678351898) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7600770206283894702214) (lf 3457383) (lf 8191246169420499304480) (lf 7600770206283894702214)) (node (lf 97318390292621) (lf 1144046255808168048) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 9372062984415078187066) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 1022435875017654328) (lf 614443) (lf 614443))) (node (node (lf 1253401) (lf 837764092583575557) (lf 8191327255104513048646) (lf 1253401)) (node (lf 16174686377) (lf 1135039058096816158) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906933904) (lf 138553096585302) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 747674508118507532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52229017165847) (lf 138550545121285) (lf 52229017165847) (lf 52229017165847)) (node (lf 11511308765289616048152) (lf 9371756733043346669614) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570648) (lf 1022395190134030348) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164280) (lf 108861181181966) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1384583) (lf 3178809) (lf 8191201127926667378710) (lf 1384583)) (node (lf 1384489) (lf 136354072682616) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 1135039059573211188) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798886) (lf 1044959918455324698) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731956877) (lf 3252619) (lf 8560289139485441769508) (lf 9731956877)) (node (lf 8707655931444491223180) (lf 6641611579735509680158) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784587) (lf 131956026736752) (lf 52232238784587) (lf 52232238784587)) (node (lf 9224444023323630321834) (lf 1022431477910601798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12416393365) (lf 1080958477495304236) (lf 12416393365) (lf 12416393365)) (node (lf 12550824083) (lf 1008908582655574060) (lf 12550824083) (lf 12550824083)) (node (lf 565269) (lf 131956429504624) (lf 565269) (lf 565269)) (node (lf 2007267) (lf 122055186694156) (lf 2007267) (lf 2007267))) (node (node (lf 86441664369572064459407374) (lf 1116994971229945914) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711622809) (lf 1135020367472607278) (lf 16711622809) (lf 16711622809)) (node (lf 1576312102153994270) (lf 15234859020) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 2072827) (lf 7969687075554907602964) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 90169885884436) (lf 1335429)) (node (lf 123705863954585) (lf 126457528508518) (lf 123705863954585) (lf 123705863954585)) (node (lf 4094124077) (lf 9372026949020989390894) (lf 4094124077) (lf 4094124077)) (node (lf 140202699579551) (lf 1022413882368851988) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 13624254603) (lf 3490127) (lf 747682204699901978) (lf 13624254603)) (node (lf 15637881001) (lf 1035953267547095140) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 981902378993893434) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1022408385884373028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013723795) (lf 783713205641134110) (lf 103366441533496) (lf 12013723795)) (node (lf 131403519221903) (lf 1080976071359070238) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 1144046260438679664) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584210991) (lf 639588117061419020) (lf 7584210991) (lf 7584210991))) (node (node (lf 981886983751221386) (lf 1116988374160179246) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 134702859493557) (lf 8412679162496524402732) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 138553767755876) (lf 119311441649815) (lf 119311441649815)) (node (lf 958517) (lf 693632412101591054) (lf 958517) (lf 958517)))) (node (node (node (lf 303109) (lf 3227927) (lf 936830091722735636) (lf 303109)) (node (lf 55528894341157) (lf 1035941172919189582) (lf 55528894341157) (lf 55528894341157)) (node (lf 1432179320012783646) (lf 1080976072835465268) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1013431976446263456) (lf 1130491477466808342) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 43433863553039) (lf 3318163) (lf 8191327230915257237530) (lf 43433863553039)) (node (lf 12550758539) (lf 138553900974085) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 138553499009082) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 1022418282294476848) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 84023517438318590189256710) (lf 1116979578067157022) (lf 13288128574) (lf 84023517438318590189256710)) (node (lf 11216124826914660876304) (lf 1144034162723766302) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595473) (lf 1135032464248176718) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 8191048000041778364428) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093812749) (lf 119858848129076) (lf 4093812749) (lf 4093812749)) (node (lf 16577257623) (lf 9371972904725949218860) (lf 16577257623) (lf 16577257623)) (node (lf 8120901705) (lf 1135043460841013348) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 101164599672846) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 335879) (lf 3440941) (lf 127553281785876) (lf 335879)) (node (lf 10846892702916925472774) (lf 1080981567373705302) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 1144034164200161332) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 1022413882771505178) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1187857) (lf 3457387) (lf 122056528871456) (lf 1187857)) (node (lf 103915728511141) (lf 138555109204088) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 1080977173957705806) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056429) (lf 1022431477239513148) (lf 2056429) (lf 2056429))) (node (node (lf 5972893719) (lf 112161729863724) (lf 8191327260602071187536) (lf 5972893719)) (node (lf 3959857203) (lf 918829993038299180) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 1117015867252473942) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919390896) (lf 96766418878476) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 17044242358287) (lf 1144013270325116980) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622837) (lf 981886985025568814) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 1022405085738827788) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238745) (lf 122055320911886) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1384581) (lf 3359035) (lf 7969885235038023893014) (lf 1384581)) (node (lf 7046766631) (lf 16913219719) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 1144052855897833524) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1022408385615937568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3449251) (lf 103365233573926) (lf 10805715085)) (node (lf 1433647) (lf 6862999530218191224862) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 125359359623268) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 15235334214) (lf 7315693613) (lf 7315693613))) (node (node (lf 14564139161) (lf 138550008913964) (lf 14564139161) (lf 14564139161)) (node (lf 33538661834789) (lf 927853684967718956) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232775721031) (lf 1035953273251348580) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651))) (node (node (lf 88521357582479) (lf 1144016568860000314) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064487979) (lf 123159933468718) (lf 33539064487979) (lf 33539064487979)) (node (lf 140202833862875) (lf 1022401787338113038) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105000128748) (lf 6493974571253223391252) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 8560081965106489327636) (lf 1335431)) (node (lf 15100813465) (lf 136353133142136) (lf 15100813465) (lf 15100813465)) (node (lf 16980091067) (lf 918836590645035060) (lf 16980091067) (lf 16980091067)) (node (lf 9371954918371161194654) (lf 1022425976996937748) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 11476885643) (lf 3342673) (lf 8560081968405024210970) (lf 11476885643)) (node (lf 3154468899) (lf 1117018059967332357) (lf 3154468899) (lf 3154468899)) (node (lf 7047028807) (lf 1135024766324490298) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 1022425978070679588) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7748434236364146507923) (lf 112160790323230) (lf 122058139484216) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 981897979068268574) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 1008923978100293710) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 6493920523659648335884) (lf 8523735119) (lf 8523735119))) (node (node (lf 270363) (lf 1144009971790233646) (lf 270363) (lf 270363)) (node (lf 134702322458773) (lf 1117012565899018284) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 138553901973606) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549861) (lf 6936696425724523053070) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1351813) (lf 3195163) (lf 8191237155624174780436) (lf 1351813)) (node (lf 125905692565667) (lf 138552290164741) (lf 125905692565667) (lf 125905692565667)) (node (lf 12416589985) (lf 981897980544663604) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 1022418280549646358) (lf 1876195) (lf 1876195))) (node (node (lf 81605370723245044590043142) (lf 3391845) (lf 127553684439066) (lf 81605370723245044590043142)) (node (lf 26941055082509) (lf 1144040758115811430) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 8855473085556978401338) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 1022431476434206768) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671562903) (lf 138549069406238) (lf 15570108478) (lf 10671562903)) (node (lf 11879702697) (lf 138553498779678) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 1135039061318041678) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 720652910354235404) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478020867438598586380) (lf 1026919677798285319) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 1107986675349635222) (lf 9372026947921477763116) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136904298930391) (lf 9372026979807314968678) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 103363622961166) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204817) (lf 3457327) (lf 8191048005539336503318) (lf 204817)) (node (lf 11342766243) (lf 138552827502678) (lf 11342766243) (lf 11342766243)) (node (lf 6778560579) (lf 1117015864970772532) (lf 6778560579) (lf 6778560579)) (node (lf 9003074085041039229124) (lf 1130506870898262042) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5435957263) (lf 3441009) (lf 96768029491236) (lf 5435957263)) (node (lf 130304812916909) (lf 139654889193477) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 1026938376475672662) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 118753900298302) (lf 2056431) (lf 2056431))) (node (node (lf 3825475609) (lf 119858311241772) (lf 8560289168072744091736) (lf 3825475609)) (node (lf 1482931) (lf 918833291573231660) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 1135032464785047638) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 999876089398935564) (lf 958515) (lf 958515))) (node (node (lf 52228882915343) (lf 112162669387834) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622825) (lf 8855274920576303972398) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967331803290) (lf 846753702403866636) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1121531563521933528) (lf 6936651393026784149524) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1646737) (lf 3506491) (lf 118757322850326) (lf 1646737)) (node (lf 3825606697) (lf 131956428636165) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 123158994042938) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 1022420480244023328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027071633) (lf 3219847) (lf 846773491130138672) (lf 14027071633)) (node (lf 26941189316623) (lf 9150395795362336374814) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 139653010784382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 15235416144) (lf 16175177901) (lf 16175177901))) (node (node (lf 10404224882845061103626) (lf 810743599364210734) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 31339638464533) (lf 1026932876770050092) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1144039664308437092) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 8191020979543525720078) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076311) (lf 117661435469910) (lf 122606218076311) (lf 122606218076311)) (node (lf 94905178115550791936065562) (lf 138553096257582) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025162911) (lf 1022413881966198798) (lf 123710025162911) (lf 123710025162911)) (node (lf 1139548161054703804) (lf 7674566191972782178324) (lf 1139548161054703804) (lf 1139548161054703804)))))))
set_option maxRecDepth 524288 in
private def p35157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4da95fcd231a8b179c6a252bba57e1ae495d86df25861d5c1ee92d8a5bb124429252db8a8a021a96cc7750eda1f8c3c0877525b24b6c9648086a5b703fc22452d98f021dd496bc04d009e0f0a96ac79511d323dc4748768a5a723f441452cf9a9e179c69552c3a5864b3a968c7af0e3216ac2d485e508e2202c920866ca59f1dd43b692cd87ba1f8a965c7b30b02486c33652c3a57e1f7435c92bb25961724966804f25854b36963808701f23a540d98df0a5971fcc6b952c982d60ef2963c175258b03f404352c38f021dd41dd52c1809a013c1df52bf8eda1dd495ec3dd0fc14aee3ba86df0eda1adc3a884bb0fbd212e07f8086903f212c40f52b980960c92426c8ef10994ade5558aad010d4ad607a8086a56709541df52b182ee021a0cac1f90891064e0ca802303254abe1a8834f010d4ab619e872b06414aae0aa81630b054aa62ab845909194a9e1e183bb022a05a40a652a584f208e2951d2910bc21bbc2af855d055a0aa401752a186de0db492451c98fe2472294fc7f10f7a1cb4407527ba4f6203a454c8f711514a7663987071871225e45d8896a537040404348cf91122202402c8e3119d1d8e3f588050ec60fe294cc73f064e0c7294bc7850ddd1fee20f87faa43b18f490e52958f5e1c64401529381e6033a948c6e50f061782947c2b124794a3623b866ca5170ac48c2c7f5083e4612944c6fb0ff14a1e0cf81af1fd54a16297851ea507131427051a58972021a3fdc7f50ff61ff43b991a49047208c033516b8fea1bb415a82b722d521c64778870a5031fd420f87fc90eb22dc43a527f8cee1b0293ec13f010d49ee3bd8406a4f31c4c40148d78e561d5a368c8d70da149de395831ca42f485c3fd480d8f7e203293ac47722a949363fa878706da0dbc92685e2881f1fd42ee8787081d49ce1b39224a4e31fd4158840aa4df0ac4377526d8196148292cc80324b222a2404c7eb101149ae03f92698106088a933c48b22cd499638f880890271c9c409517b8fea45ea931c115032145ce15b81852479173e3fa91728b97172c04185cea4c31fd4207525f8296082292ec7c70b5d496e3fa8189247516b63e3814b0785169e2d687790b4d496647b8908a4af1344266802ea4ab1fac3d78719100919c631e8670a4a71904397848b0f861a02928c28b050a198246ac6410c8a09b240dc81b11aa1b42927c0a103164936269802ea4970aac8c352498996131c017524780560642922c7f5083e48da921c6850cdd49064668908a47f190c322802ea47b1fd41b3840ea477155c30585e2a4731ec42f38802a46f1c1c3fe52359206236a8f0c70b23c148ce38992318fd62012917c63f0f3e1c04330522da19a40f40d58f60a457032c914c2b10641489e10e8448a44b1f1c0a583bc919b23dc466522385420c12910c29b06520c1290fc429238d487623b8670a437233c47188aaa41b202c9068304a4331b8c36f840689f70d2c17642fb8d8e1b3c3a082fb09f5485e3b885daa42b15542c052138aae1f1c305814b0b5d200e3f58802a42305ec0f883fd0822110242fc8e310bd483e3f582a108620c34405920d90be238c485520b81aa034c011807b029948263dd83dd0fc9481e1e6806710e6208e46c8822a40b0dac3c481190779480e228848ea403013c33a831504d90eae01f82850456093a1d0c3a10ee60eaa056c03b05ba02b28ffc5570bb947f608981110f1147ee1b08406a3f31f1c0a651f78e5602cc05686fd012e0acc37751f586be0ef28f9c03d0f3a04ba8b3c7c522cd141e25785070a9547c62c485910f1147be01e816f010d47b6115824d04961e8c1d251eb845609328f4c05108ae131424651e7850e0a1417645118a22115c24651e3a3c6479424984910a0a114427051e5895a12bc27051e38a221af28f0c7f505561bba093c10f024d477e13f83c8a3bb043c0b78126a3b70a9c38591d989921bba8ebc4af0a0a153a8eac0510966021a8e9d0d90e76434a8e8c2e32399473e8e680af0e160bb28e6c03b0159212e47f884aa3971fc43da91c890f314e40434843880207bc43c89011085472639a880ea38f1fbc380879f0ff147161f683ef010d470e25e8086a3831da41fc88e911ee21ea8dfc10d0259462e3f985f5231546f63f584332336460c40551bb80f617328dcc7370a4946de0c18187005d45c62ab87f322e2178c269848ea36b241443b425f86d20f6412f83baa367098419f8322a363085409f820c8a9b086408145478a8e01fc2a651af8296083a8b4d1690bc546b63fa82ab083a102a8d5c425088146a63f584310e420a84404918307f945e631d87950dee45e28d3c3670fea107c3fc91a58db6101a8d1c3610751468631f865ea33f1f1c3c4519d8fe613242f047ff8fde1c1c26487ff0ee217828cdc7eb086605f420b829d07f9466620c8237232f048c804519587ce0e928c9c4b70fbd46461b38788a31f1e648c6c7ef0ff545fe3f9917ea317133c2ed51898fe6155c30384cf0bc5461e3fa918586ce101a8c1c9072303240443c517f8aae133c30385daa2fb0d5c1fc517b86ce0ac42035179846e194a8bbc4b90d8545d641488fd113145ce1b38408a2e3133c2ab85e2a2df1fc4409516d88a212b43cd846a92072414481516b8bc245a62ae855f005d459e320873104d61a0235ec45709291aee35d80850d79) (ReplayFast.packedGroup 6 0x23f4441483191fa213a3b4c8ed0ed1209e4758768904b23943b444c39126130a076c83101d9019e4138066903b20940334819903a019a008c819002122064408889121e202a921c7110c7a490a932c7eb24c90fe63f683f888031fb420043fb8fda0fea1ffc7ed07fd202e3f5880a8c9b18ec32646518c761942327c63b0c9d194e31d865288af014422b534b80964d2a99bc643266d4c563f89314a5ef1fc497b529380964a4a975c64125d54cc62979330a64b1bf4992530f8dfa4c3a95dc7ef25754aa602892a8a55b0a9c95648138fe2204a944c7ef251120363f8880ca3f301348fc5201850e4802056c0f90159494631f9250a4070144901522b8e6e48aa91bc7ef246d48e638f9238a4771fcc91d51ff8fe647fa8fdc7f523f514460288510a3d70a148f551dd807a4772093c03d024d474604991d084db013c136449180a2124224ac0510929123e028848e891b0144246449380a2124a35ec0510d7920463f88810901f1fc440748158fe22052126c03f0499177e3f985de8bbb1fcc2ee45e38fe6178a2edc7f30bb517863f985e0816300ec05840af807602ba119c6450465116e321845a825b00f40964129807a04a2068c04b01a1035602580d48d03190434051bf807a46fa0a6c04d0299034e02580d2819b012c06640cf8096033a059c03b016504ae01e812aa6b300f409746618c7e1982332c63f0cc919fe320867e8cfb190433e467b8c8219ea125c03f0495094e01f8252849f00fc1274251807e0942234c04108d1119e020846688db0104236446b808211aa237c04108dd101e3fa840688131fd4204440b8fea102a206c7f50819198e31f86628ccf18fc33347fd8fde1ff23fcc7ef0ff11fde3f787f68a07012c28152e18df24b82980c6ff26014a463f9929091ab013c46a516d808245b2160c2c1057a3d3299ec4350bd64cf29abc0b908ee3f3a40bc81700210276066809b013a1bba9aac4910c8611643c453538dce0adc15a878926a315642ad802ea69f1c64337450381ea140c9a5445788ae123a9a6c76f0eee1f7a9a5c09d019d4d269a485e70bda2caa9a4cb23268f17ac69053458dee08dc162534386ce16b29a0c7eb1b1d4cfe02885a6a67b1c743d7880aa1f33f2417f90f8a32734cc2f38d5887c30f840a183be8cbf1e6c8c9865ea65f050c997533b8ee21f8a96ec7210e3230423f4c02709a24b723f3c7e70ed61fa299cd2d90c714cde25884b708b54b662e392d8a66b05ac0b487e2a66717142d553318e521314290532f8b8a169a996d2d70052045413683c2a6571eec96b83c307764a9c0a183df010d40de0d781b31e4d40d67be903709ea40d2994d0491efe13d48215327803600740c853258e5214bc3ab45378e5214dc3ab53238f760f8409f83bca6430f9c1d0530b9102222498552f58f764bd298fc34b05e94c760ad9206a6371dc42c687e2a63318ec45e88650c9a0e0c34183c50fc14c0e3209302a62f0d2c15582eea62b1ed497b531390d221664718858a6234394818837f222d4c3e01d80410a7a13aa986c7290a66148a8bec2a122f94c0e35187b725d54bf616686eea5f7401c12a83270609448e8028f470342424a890c7290a661d5a803c6a311871c943a9487790ee448a44ac8e3112921de324912080d3401c3518ab90d0601049708aa700d21cac98089770686472c570930325fa1c643d787eb0dee18ec3ca864d117a2304461890511ee238c43b88c910ae21a43378255063a0a6415889f306ae104c9884069a5f64bf41ee87bb133601dc03490070d46005c136930f0d0601049708aa70c761e541dd877306aa0d9c3f189f30fda0a8498689770dee104c32688bd1182230c48288f711c621dc42b886926230ffc16481a107114c3601d803f26194c3e02092e1154e00ec01f87bb07ba0eec3b9835f0fc6274411b8977261b0d2c17786e30eae18b4545530b921e495297dd2fb26130d0c979530787064c1646188e310d14c0e11b92fca60300ec01f833d054e0bba97dc99b25f64bf402092e1154e401c34183dd08921e5431d8327069625dc37b829b0c9a230447b8857058a104422252ff918223dc42b52fba5f64bf64e88e8f8f3a3a3a97dc04125c22a9c11b897725f30d2c97952ed8dc61d5a747c03d007e0d7c7475007a00e00fc9768ea4a5e309c475952ef8e5214cc3a852eda5ca1e744e8804125c24bc45535007a5de4bb455c92e50f3a274402092e1154e01a400c807902464be4803848f144a1ca42978750a5f32744978c23712ee0d2c97852f78e4e203a97ac3dd07754bce1ee8448a5e300ec01f87530dc60bba977d2ed00d2005c03b92e704d94bb6392875125da14bc51252eda5ca1dac392867b0ee601a400c8079091a0f743f3859707794bae392867ca5d31ee42df87dea5cf1cac1a18752a5cb0f743dd87e0a00f00f401f9015201a19ac80352e18c7e4b82971c3dd06ce0eea970c79b0d5a197a95dd2bb0076010437484e914494b7e47188c29d1f0f741d34e338c0618da414c04311fa20a405e4e058e3219b2410c8ef1042019a40fc067103e08e26fcc58f0b2e08326face331c0a37e42d081c31be938ce0e581c51c6616847364e37a58e4b143f14dfd9d1e39446fe85a103ae38da419c8fd10654b662e48086a58b05cc96248e79202239c3b4482d90c622dc41652c3820e)) (q (ReplayFast.packedGroup 6 0x43c09454a7876a1e22a52c65b08d5528e41588b4a943024c057549f88a24a8c34f846aa93b0dac017425d90a20972a4dc09101de033a3b1c903236a1d8a3b2c7ed0ec21b4443e890b0ec51d863b08765293348c48c183f8a92f025407d80aea92b0a341275493a4ae519aa48c28f0499523e3dd83baa34b01048d2400f9046019c41c88910272003c23c548d8aae16a247dc8b70f9d22b645688faa9171f44a44c82511e1521e04680bca90b1f143404eaf894e3bf2442cef11d5e19ac781469b903a221434d54838f1e1e5c63a5481a6a216a2a3fc7af24aa4904472547d8f0e16a2951c4ad254551ee45b8908a8f3089c11c547785b20932a3ac04100761392a39c55511cd467e3fa8367233d51c60b89358a8df05d42e6807f04454cce9998320a8db03dc059546b81e2034aa34c72f04d21a02a33c72f0ddd51960498190a8c702640c854618e42202aa2fc1d71f4151763d0842106c21fe436d840ca8b7048c1c2545986ce0ef2a2bc27d1045515620f85cea88b0d9ca229446a8a731746c98237174d51463d4880688471c2421187f8a89f1eec9fa544d84d60f0aa25c115029947de8fb826d004a0642a24c29b06114dfe1eb937ea88f1f0440754458dc64982a21c7090ff14eee2d893baa7e71eec9f9544180f604a2a1fc709287b10a43fc4c658f2e3192905c721241550ee11a864ca8731cbc3e1848b0cf550de25f86c4a86b08dc3ca864c98cb1e4c6325433886a201aa18c4350e4220229bfc35f26fd50be1e8942d88361112a15c41d27a550a61ee8444a84f1e843fc52198d061932482c41f243224143fc5425878a0ef2a11c7c1239150861ee87990fc5507e3d588e8a83b1e84a0dc4270ff150661b4826ca82f0a9c19054158f461e22a09c2a70ddd50461b0935323f5503e92b86eea7f716fc9fd540d8f861e22a05c52d098a4f1e39793c6a8131c0ca03c7a3234150163da8810a807024401754018f6e1a029ffc7b727e94ff619d8446a7f71ee49fa53f98f6a4fd29fbc5b50b054fd63ce93f387ce1f8a9f8c2490cc14fbe15b840aa7db1a0c33e53eb85624f12184c0b90e460c229f4c085010217528cac79d23294f9e637841519914f964368768a7c701f40408222920b1b4c36d8904a4331dac3b99219101d4f86637841917794f7e03d8550a7bb05f41fd53a18aaa4e829edc24927b31c1433353d78e0611aa9eac29d07f94f4e1558406a7a30d843c453cf813603529e6c2ab27894f2e04a91cca79313242ed53c78916146a9e2c41b23f54f0e22a8466a7831ef49dfc72d10294ef68c18806a7771a0c3ef53b98d0611c433d53b781723f229dac683276716c43e653b1845e092a9d7c45109194eb639687bd09624eae25f867aa7531cb43de93a78d0219ec14586c4a74b070c83a53a3822a47e29d0c5b50b014e7e380879f0fed4e7604e851ea73745c49ccc7cd272f2294478465f8d66197a9cac70308ca46829c9c09901994e463cc935b097e1f8a9c7c5350c6d4e3614b86bea7171e3434387cea0ef41dc0f1913290c7218c40e538982de04aa9c3c2b1080d485e11b9216a70b026406a5383a3fa04aa19ac81d10c60cd29c0c52d0c694a969529164a6ff1e741d248199066206298dc7b9010217143f3931b0fc54df604c9292a6f7026406753798db21fda9bbc52d098a146a9bac7b510294dce1a0833f010d4dc62d887e6a6df1cd48b7536d8e0e1fda9b5c41f238d4da607a80d2a6cf1c1c3fc53658e6620329b1c0ff04454d86399860110294d7e7d281cd1f214d761468252a6b71e643f0534f852a1afa99ec349068a021a19bc81d10c60cda999c0f1010d4cb62f9931f8aae176a98dc79b0d7d4c661508400a62f072c86b52d18f6a4b2e3998814a58b22a42c052c381e6034a953c6e10a394a9688f87cb22c14a8e2288490a51b1a1c3e6527b902e2062910c5b50f99485e3ca9318a4231fb4908520f8fd64b42906c7f325450bee39182faa4171fac90648438fda210a04ec04b01391fa600d87e8a3ef0dac9964dfd8c7a4b2a6facdf51bf947b696b92a6a3c700ec8fb51698fe645a28e7c03f23d945f601d91ce8cbf18fc32f51718f664a32702c7f3242d24163f8927a92031c8490748ff80a2478a47ec05122e123de3f5933c91eb18f49a743e18f720f82477c779263523b63f6917c91d7011496148e58c7a3812471c6ff263d238637f931691b30a4c96248d38f724cca464c0372549230638b9220917f0134905412f807604ba1fec7ed07f9192e31d864a8cdb18f43364239806e08e209cc045027104de0228136826b011409a40bb808602ea05ec043017902fe02180be84b3011c12c425b808e096a12bc04704ad0976023825c88f7012423d447d809211f223cc04908f111fe024847e900f1fac403466f8c7a19ba42ac90110a9210648088409177240445f4825920a2092452c9051191227648288a490c32364430482b91b220aa446c8d91139222e46c888c906f23bc41b488991de222a436c88910d9216e444885a81db22ec07648ad917622b2422c8bb10891b4647186d09173238c47048b791ee23d2433c8f710cd228e47b88a2913f23dc4604887910e22e2449c887113d22464438890910b22dc4694883916e2212431c8b710c5214645b8850802323fc008483f91fe20fa261c8fd0985205e47e8816909f) (q (ReplayFast.packedGroup 6 0x43c096559981b2208a705c63f0c8a382aacbd5971b221a446cd55978d0e1a2c6c95595a36a2192ac9c023015d3a0e3248e82ab23054c09b558f80920114720558d815e008c095558b8eee1e0c32086430b5616a4282848eab133c3c78387cb1da5561e31f86450522093aac2ceed0ada3c1aac1c63f0c8611aaa53c6410c86163c24853f3896a11a2960c7770f0a4b024e6c03d13994fc60b79358a6ab241c8c083faa4ff10c498588ec9f973a440cf81af104239bc715806d024d293e0d781b31ba120860cf8a4e84272084109486390c60cca590c5e7164138ce0c38183247d347e2f68d1e9c170a3c1274adb8f2a19241c14aa39de63c042bd8e46950b0cf43a94a4f9cde06bc0d98e2b1bda27360878093247d26fe31f8641132b020c04086be90e304042a748478e6618648b746798e261ea4918465d8f464fc22d1c4b30b45014e02280531f21167640e887523bd0e7e36986db0641015e20d85ce80a7011c7d680491f9e014c1d78fb700ae1e743d1865d1faa167425984ad1fb20e7c7e5459d8f461e740238fad00923f3c22c8fcb0b463f641cfc59d1f5215b41cf8f828cbb05ac2cb83b58962174202bc0471f5a0ebc7db805300923f3c8df8f83076a3f540b58597096217448b6879b0fae3f2c1d580571fb10ed68df8f8300923f3c2b68fcb095a46fc7c1805300923f3c8b6845108b2195c1da8fd88b470a2c93f459d8f961924551445988a211aa1dac053008e3eb41d78fb70f9627342b6837f1f963ea432e846a80af3ea41bf8649137d014e0238fad00923f3c705805302d6165c25885d1009a0edc1da83af0fc219dc9aa4053808e3eb402983af1f6d0156267852080a70f140298fa502ce011c7d680491f9e382c70483b7076a481402a814d00a63e9410e8a4e80ab16742d1878880a7011c7d680491f9e382c70480530b3a168ca5340539faa08440238fad00923f3c029805500ae293c22c86770cf23f641d7826b1f924a7c7db87cb079a265456d8871086a084e423821288b3011c7d680491f9e382c7048a85009a0edc1da83af240a1e249aa814d08b212bc7198494950b020c2488459076e529a527cfd5008e3eb40248fcf149e16d4542867925463f2c2b68f8327e646fa33cc6770cf21f7aac0cf8306fe3edaabfc22b049555f607c91cc9cfb0d9c3e283bc9cb70db415a84069bbf396c6ef81a10336386c73e816d025555ee3338291234155e60b88126a9f31e34a7c55778f6a203aabac6fd0a8255ce07b84e6aae31bf4297851f29b6139aab7c0f1272555b63a687490ddd55ae026804b041d55a60c4924d2ac9559e26485deaacb0624ab19260a49b1e1c92655638dda0ad415b9168aac31d6421f87e6aabf471404386b90fcd53b6a7688f0a8231f0ca0844238f32108a90cc759046a4862a13c6fb0842509aaaec7bb0779556e37d87fcaab355643f385c70b921d6e95787598eb61b4c3ac55598a8a189c2a191c50fcd555e37e853d0ea145c631e9170a5031bec94055558e4e511aaa9c167029955463c385d722d64982aa7c7bf102155363cc936ca7371c5431e868b2735552e399916ea49b178c26a924caa93155c2d2554789161f0c2d2554584d20efaaa1c7bb2321496e92d81890dda4982aa0c6910f9954fe0c48408aa7b1174325553b8d464b928c8c7f5232154e6264923aaa6f0aac20e918684931e8c1249535884a0e8aa99c5f323fd54c613683baaa5f133c28d54f7a9ee1932a96c5f3279154aea7b87ccaa531f349cb866caa4f48c436583f8aa4b1f3c45b88deaa471bec3fb55218d3a1c943a8551f846e209c96f864caa3b1b44413551b8c024b429c7c21b271d546621f87e286eb0dd441255178bee2052a8ac29104a5544e25c846eaa231a7c3f2550f8fe21f04a56550d853a0fe2a85c707283954263e28788a9cf1c4c3d4869129ce48c2a83c2ed05e60d2405752838a5a4a0aa79d4f3121554162f985a4aa030d84a805503908a07aaa80d1a3074605bc09454ff87ce1f9aa7ec8bb11b923ee47d8908a9f71a4432694f70f9d53e6348864aa9ef22ec479543ba5be50eaa7ac68324110ab617a82f1047a0ab401754f391721cfaa78c7790fc953be3dd83d723e953b64818802a9d748d440154e982e217329f8c70527e150463fa9410a9cf48d439e54e58d7201a404354e3822e0464a70c7d70faa1e2209ec029004604f4a4054dfa3fa5342a33c491091a47a4a3354dd8232045c3c454db812203bc8e680af29360334a6cc4c50e6e4592a6bc731063953560b585970299534e36986e109c9500635f94010d8913ae27586d909c553460b6812884b319ac12c54cf8e0a1982a66c833106204d412b81c105ee0332a65c6db0dda139aa64c4bd0aa21d2c3a286ee8cab12e437e8654a98f1f7418586f90d814a9e3d186669123224441e4523a54e148aa62c1010aa1530e07d854ea98312cc249527b8da61b8427351658e16504a414c73b22c90c2e3ee86c285470234414429f89521cec182830b053e0a8c06f927aa97f0d7ca4754bd8f822042a5dc7c50e6209ac33e54b98db21bb417654b78e12509a26cc4d909be1bba1e0c27b006e01140aa882287730f043bd83b8a96b046c0498403032d52ce40288268cab195423454b182361e22a57c72f0f8a19f2a56c35f0f1152ae148802923fa0e7c32c824ea953) (ReplayFast.packedGroup 6 0x3ebc604568582e61f8a271d26b27c6088cae180ff09c559e60b39679029a5a0e2af85daa73714bc9cd423f847e08ca271c4e327af4f5c2735681ad0201fc07b91f0ad03088c041848f0c8247c404991cd031e1c2ca58916d09c147c627184e70e061162807c70b2c65403691f916d08a21e241b6802e9ef335cc2648cfc8b1f05d4111807f0baa03dc07f80f128de4f8c6b98cfd0fe6155cab884e709c6176c36a87030e16181c2c78d9708d62eac699802d2aca09348f88c61024608dc807900d09ea3de2b3fc3671fa559beb3781eca73755d437e939b04461384b3ec6430c7e020c235567b81e24deab3cc1672cef5764af185e0aceb155c30485daacdf2114486566d8ef20ef2b34c3d123e955c60b681292952044c2f05565804e00ac2ae818f0bc13ebe05c843506523eba9dfc77307794e6e37e87290a5e55c4270845123ca1244a908458a0ef02e421a8fc29f9b027c23b80cf20ee3f329cac0f724d3024c8e6515f81fe49a42a74f5f9ebe06e481d451d843a14746b951578f6616d49cd514f8f0e5544ab2507d8dfa0a543a791a509c13f4e1ee83bc8a3b1fcc10e821515162a3c67e84c92cce59b46ac87710aa61e1c3bc878329be14742f281f90c22183caa88dad1a6632dc38f8fd30b621734b3484b1097e1b4c37e87030cf636946cb966f1b3d3f4e1de843b07ba0f446d48c610b6a1054091902a8a3b1fcc10e8cfd099259b43c187790ee2537c2ae855f2cce2a3c54582150432177c0f981f1030e00bcb3a851d04be021a7b5d1931b5914763b8821d1ab233f428e84bd0a7612bcb3893951b4a36a46cb86910b6a41f48af857f22a114760428779043a356467e8a8f042a08647b591e509c2147423291a51a66365cb3887931b5216d43d68fd3232636b49df92f71b3e4e6c6d24fd39fa6455c27a914e9ed733f4369870b102a14848e68dad1a6613ac8c984ad265206e42b58f6aaceb1734b3484bb096e59ce38591cd09d559c63bc87710fbd59be23b86851bf959b62f081f50bb559ae23b86871bf959a62e684bb096e1382b33c60b263d59963088810acc7208c45885baacc3148c951963123d21cbc290565f88ce58c4229851aacbb1be4330425d84ba223aa58c11d2961596e3818660acb30b4c377562f889e58bab2bc839027159561138256894300e42508822aca7007400a81710976021ab28c4b1010d593e04695f2ac9b145c0fd949aac971374057474b8e961b12b24c1750ba90bd625f963e85d70bac36d82f4ac8f04e4b22c89108f9590e01594a4ac831f14360563f82ea570aa84c02904da0daca84563d83e6536ab1dc023239958e625c846aac6f05dc3ee84bf0ba158d607b80aeac6703dc8e643b38ed60ecc1d2541586be5052226c02b089a05342b98478ac6311442568466a94712dc2e645f181be13dc05e94a30be158be24d8478ac5b0a5c043562b90ea20eab14c1f12895589ea6e814cac4b12c424656238402536ab10c09101de02bab0fc44f0afe11e2b0ec29123a9250e050818e9283250c4a08086ac3712ec31685d2ac33024c8be55d3821e574a8f8c79d06c247c2b0bc015003a021ab0ac0130036021ab03d6070251584e8fe8128ac23126c279852aabf307fcafc560f80f601fc2ea560da9ba5772b05c45308d158260959607a3e647f2b02c7b90f6e12421c6c38d049d580e29a92d8ac031cbc33e55ff872a4e22afec39523b957ee04a80970ddd57e62c995eaabef196c23455f589ee074c05e54a589725292abfc2852afd57ce27a80bc8177075c17f80baabe3009c23355ef83ae521aaf6c44f0cd611eaaf5c16b289557a607791ccab8700ec07b8086a96f148c262851b24f61cdcae145858f5a15543c787d111e222742c253658c264d92215c42b296d579e37c92eeabcb183c2ed431186220c5c37755e383fe512aaf0c57b026d577e04080830cee1b0a32cc659075557760b585930299207640e88750791096e428825aabb701fc03e846b005a093aa2bc03702ae01142559456abb3166c08c814cabaf14549a555d58926125403f802701a1574e0b88128a37701fc8dd55d184da009406640059116208c00284788427039c10955cf8a9e152437e84e8ab9b026c18880d0a38704048e155c18072128c41141b1811a02ea0ced5c1036206746ea55cb8af6392245dc8bb1195572604c923eab5f036c700543d8e121dbca1e4eeb8eee1e140fb83c29a1b1a146864ee99dd23bac2508efca5e356bc9788ea282b305840ac8e24ab8f1b9cadf87830f0a18fc3b7804f075648fc1d283af023d571607795c381220332ae0ce5d033637826eececb03623772adfc03f00760bcaadbc6e70f0a18fc322876f05e20bb44e695b6ab7b008c09455b190461f2cad854958c7e1914a4a55bb82520e92adcc4b708d556d6ada83a4ab6f0e9412755b5877a56ce0b2810d025156c643983caab5f09f413b8e969dd312a42528ee8903f089c40f4e1d9c3a06b40ce8e0e9c3b38740cc8e5c9bcf03840748de69d673acc6f081ab1c393ace0d68eb2ab5b006c03580aeab570e6470555a981220342759c1b11ba13a9e7538ec504e63aca753c28104ee3a9aa53c4b1294d569e0bb95a589621752ad1c839026d568670f857b1c19539e37994e69c8f1b7437285270a361e0c2ed8e471c8213ccacfc5771a3956760b69358ab37)))) (q (q (ReplayFast.packedGroup 6 0x549439f56a188265a82b53c0250552541ab52d47b0cf14b6e2a192daa7bb0d5c20a93dcad470874223550d86ae104ca8656a186ae0a741fc887d10f621644338795046e4d141c18327078a110ab43c2952d0d539635b94e4a9271904a49520f8c7a483a002c49d000956de36a95b6ab8f1b54ae353538fea4d4a007c163001d4f4625393d08be302342f8550991aa542205dc08d017516162da8584827b01d409e47618d921d8298dc0832635473e14291ce909701344254f7987a23de2b27c0df2c9d57ce06f95f2abeb037cafa55ed894a57b2a0ac63f282957860ab95e0aacb134cab2425984ee0962a63c4bf298d0c2e14b830aa71f180c9c7549f8972527ab4fc5f527014ff620e93fca7171eac9c5569d896e1742b25c4b32c954fe614893f88b1f10842c7561b82ea586a1c6c28f071957de25c95f6abcb133caf2547984e251e2a7cc6f329f152fe1eb94bea2e31c6c8b855218df25482a34c7c528d151de146947691eb1ebc47a48eb82a223aa472c7af11c94b8e3dd92e2825f05b4097568581de5a12af4c0912bd15a6e0b694a8ab9b03ccae640538086014a22cc4ad08b156a607795a8ad3312dcac153db8f464f6a9d7c4ad275d4aee36b92baa40712b490151eb807e47aab4bc73701960c92807c365201d09261af83d104915a5635686cf8f364b9227fc0b90e4610d42f6880b1216217c44a830d0d9e13fab49c4bf0ba95a462649666a5630a4c958568f851a092ab2dc4672cb611aab46c0fb01655a2e25d85d0ad1312bc2828492ad0f4abc36156858122526cb40c737019959d60fe96572ce31cdc9c9565783fa4dea007c7cb07990016024857b001e00140009656a80f092ca03824caca71e6c330564b8cee123aabac0f50a1a54d6100937aa81b1b6429053f98cb6093a9e8c4f70a554ea637f8754a73704a49ac80232c2e090c8e6537f81f249a299dc0f327254a5e8ba852aa41b1b8c3768524a38705c4b298128a2cb1b4c37182ec88a7114c233515f8f7216ba83bc4dd2c61413614a91c2a087028404f86eea07f040414a874f06a540d607d964aa01f0d8c017500d8e52131437e86eea01745a40c5802e9097059c4254fe18fea4f427e9c6fd098a4cc47e6c3111f5f03cc04e4f7986be54d27aec7710ef21f8a716c5a70f7223bc2d24323895e123a18dc3230dc60c6a3a2c69f2975163e8fd87a10db61fe22b1c3670f763f4a271c90f1011028e2ef85e10aae188a04ac51d1ef22cfc6b980950bb61de42ab8d59014617ac2f48dad259634ca051c51d1ef2163c59f8d732ae202542ef85db0ee21e1c3bc8a8f19fa1574271807b02e6028c2ab96791ab249ac8268fe10ad216d42bd903f1b52410ca4f9670814706e42b5812318c20e941d3841b23a2204465b8f5d086636b204acf791ae655c43f98cfd0a3a163c2f280a31b521e3c04a8dad0f52158c303939b1ab236942da871320a2200c0dc856f12123db48a288b709ba1d122b1cda91b5a1ea42f287f319fa2cfc69986230e3e155c2f085632aea4dec716856b0246318483b8c09255a4fac7e64e2daaea4dec11181671a6636a43d48b3f24d638b4ac58fae9f9b4cec5d54faf8e3e3ebc604872b068645941908bab05624cea7d7c43501723df2716c6fd2aea2cfc93584e109ce526c04991cd069634cc3ab87250e56480c60484352069158e6d68d330e3e36a43d487eb0f1e49ac9f18da522be200c48488b70e8a15ac2b485631c5e38b4825904111d20d547d790570d861b1432b940c9f5f1cec3e59021087e40923a2d15b20a21f340dd873b225a10f488740959b522a3c545926b27c659d43068d590b6a1d148af8faf012a4ebc24691f109c2009c80740958e5a1ef432087f30d024ea433d870309c2139c37784630cae03dc04a91cd04624834a58802e9f5f36946998d591b52367c24986c308ee1a2c8a847458c1a34ccb3a96791ab21fcc59f95750dfa1c9c97b87790eee1ef42f086ef1b3e124c7e640a39ef235ccab88cfd151e147459f858f0146472c9fc87b50c1a30246308d330172048c3a292f71b491d163da926b27c61ce48af874502e6570c93d880e8e8b1ed48e587e30ee217849c28f82814735cc67e851d1ef23ebc0b381730f76028ca2c956481473de428e8b3f1ae617946d6858f15162a3c67e8faf0e8a35643f986232736369438987bb02e6059c03d957124d64f8c806850d0a16028c235879b0fc5028e10887bb0f621fcc67e8a8f1516028c80584e9014a4734906817b26fe3184091968105aa4a5c1de56819006241c42081bf082a492c65b56058676110a9bfc42526fd402e67e870b175646f465b900b06c2106c8ca500b99fa1c2c5d587031b2e31841298123046e40442b4900a8147137c27486db0e16028c5d5818d267746f465b44df8fe6137c04992912bf540365458a8f1f5e1d14311817300f649ac806933b2ce6138427580910da6147a99dd26b1f5e11ac3cd87bb2d094036b0291f1201a59cc8b6949f0fc94036049933b0bc11d160b9816700f61fcc93585570c0e1ee446985e10e8a123c8f0915f2d02062c0c6900d2ce5478635187e68e8b05cc03d926b004e190cab284512ce6457cae791cd0fce1d148f05673ace613827d7cdad151e2cfc93593e30446570c27180f101fe03f4aba84e723e2559493d8da50e16147c5d58d332452) (ReplayFast.packedGroup 6 0x3c406757db81fa5f661438352afaf048c57e57d597b20a9cba457d38f8e155c0a5860b0b5152761b4949cafa35a34b8b8756af9f06248ff57cd899e183c2ef51ff8c1647fab64cdad167e17b4699438f871e1e221aec7f30aae1f1c1ae4817807e00f41d4435d8f4252b21adc5570c161f1c0a592252426569c2d4416582ca5b22120c247048209b211cc35d06b6205c4248238af970624b6a57c98e3e46f2b72c7290a5e1d523b0c7eb0ec151d6383836709925dd40c482b7056a177c2f0860f0ef215742af94752dc95f1e45b96caaf8b1c84918578b8e423022975c7c525d5347e297978b20392c9e142826c96432c9c2f58b20964f347c59355278d2253e42b487cc9a471fcc39591da8ec31d843b488e9119e2424a9347618d9a1d82596cb2d1aea17b469157c3841a082404c80d0a4df1cac93757c1a25a449c2b69030ad671cacb5957bf8ee216babdec5a90b4e156424757bb822a0efabdcc18d031648fabdbc7bf0c122042965c60d259559963e09664af6b185c40857b391da3022406c60910195ec68978fbf03ca41c2959c13125655ebe308916eab9f1014377547580f2010401d80732b9e51d280ec6fd0a5e4072bd6c47108ee459c6cf57ab8a5e131427257a982625ea2237c4b508dd5ea61e291f4ada75b4cba157a78d061a2ca5d8d90ae7f5a4c25f973eaf4b1bd416257a38f5a522491054138e1250f4a0957a1896e11babcfc041007e199abcec0f101395e6e11a8388af3315548635797adde099c927579584560bbabc9c53d0dfa5e4626484e6af1f05242ad811ea83f18f4a0f578d8eee0d9c91e818525ae060491f53538f8e4d4abc5d5e90a3d426e273909b09d15e263728788aea70624ba957878e5e19eabc2d00f0f115e0e2aa9738af03133c2ef548d8b7e1ee4a46577fa3d60e9abbec14d07795dee3cd96daa9e31dc4a7857798ee21782bbbc12313ad5dd60c4923ca3431a0c22e91a0aee71edc33d57718ee61dec3f2576f8e06594abb6c7cd0aca53e2bb5c68329751a0602780510d015da637682eeae531c44b945767845609b2bb2c7110d161eac33757638d161eac3e757618e06198ab9cc63d2e715d7e8fe812cad8f0da4b63575d899e17d42ef54b1a962063abadc4cf24d95d6637b864aa4fb082c10480c124f95d5e12a866ea39f473c1d057558aae1e22ba9c5f92acd5d462ff925eae9f05ec1ff52218f1e4882ba6d57f06d216b2ba5c7c50cfd5c1e3c79706ae931cdc26786eeae8f024c0cb574588d613aaba1c26b07755d06b1b8630ada752ecb699166a4431eb4910573f81021b12b9ed5650bf25b02b9dc5f92ace5b048db54fda9fa1cf2b9cc7b311d15cde42f88b9060a1cfc9f6c25527d95cd612a83c507755cce3458daeae6312dc233572f8db21bb41795727898a5c9ab96c4eb095a47c2953c03f00760baa837d2a720de19829fbc0270056063a8ecc45520dd431e3d693f6a13714e4235506f8972119a831c6f31a0d407626284e69f771bf48ec4f51a03a426c0d08f509f3f3e7c83181e5218d3e267dd906f03a63e227ddc1cf03963eea795cf451e260794795572b82de52a2b94c68b0e7d5c9e2968520ae4b371cb91cdb30d0e36f2b90c6911b815c7e3bc85e2a9f71bcca7d571dabf602bab8dd52d0321541ea83809305e55c6641288bcae2f03e405957158da65c4e37084e0a10b1c1c9414fe79fce06bc84257118e2e1cfab87d6db2ac6119a923c027248d5c36015812cae1757ecabe570980ce224c29550859fce06948424fe79fce067c7fb57078f5a16d43e8448980a21224017570586ce48949a19703851209b29d5c5d1076a4eaab80c0fb24d15bfe18e831b0e6e4dea9cec6e30dce1bb49ce56fd82d60532b7dc26b29ad51363e2944c9b631a2c6d856f9a9620642b7bc04d00960832abdd631234212ccabd56f5831217e4207c40f0dda177ab79c523096e07cc31856f1abd24dec07a927aaddf0c749498324addb0db4b579260add71b0c33056e9aafa0c6ab73c4672af755ec36191a0aac75b6c04284b92ac55b9696b802eadc7494413656e184da0ee2ab1c24b0cc14e5e3d587110d1619bc9cb87cea2ef19848bb8666a2af1e3c8ab524d831217e4ab1924d24c15b7e30196dd8196082ab6dc6672af6092ab6cc367251e155c0c6855d23da099c01756d78dfa1ca426293310a3657a422c84e4a4db1cdc93656d585624982addc093016150ee348878d0de653cc33c8327121650ec176549186c256ec08791a329220e92addc3612a020934040828f2b755b4e14b84b30d895b461a596cf8dfe1d5a15ed2df1172193415e873ead9b09acb5883c3077600ac0b4c16902995b2e13587c529760eec34183c50f9d47ee15891faad9304340a656c7855e099c1194511a55214442f056c58bba177c2af96c389aa00bab60c55d09a6176a43cc53f10f15afea79867906560cb448596bf10be011c021830cad7f19e448592df29f2242445b94f30d221ea4b5c87cd02c6570443991dead7b1ca42fa8520ad770aac17656b98d225ade47d8678a9e71c4c37986790d2253cab5ac29b26894a6639894bb04d61a0c94c52fba5f64c0ab59c2a70dfe1bbab58d167297612cc246566f8e4217b405c966f101554b62ab952cad5f00940148190ad5b1ff48c696ab8da65aa63b5880e9c0b1ff436c8e04aa4b)) (q (ReplayFast.packedGroup 6 0x45fcb338b8d15d21c7c219888127b9316e1ab829d046e0ffcaca8388988322b437d87f70ee213242ed85e50bc21dcc3b7876b283a0fc43d487ef16c2388c62485550b6a402457e95e5030e07fc62083c30e3e59ac62d8725289a09a415c8fbaa013179440081c1237a188c390932506862f22711d17f2cce3104be48afc9b2710cca864d6d8e4a1f149dc48698ed2191c4568d6f0df65074626812310d232848c294552a6e107c15a959b173235561288cff846e10648044869915a35bc37d941d189a048c3b4878f082a21a45cc84291ade556c456486986ae0a7437b8237071221a496f88590c9a5b349a286831ada0c9c4614c0b8ed222b4bef8c0b19fe369c4828cb299ff55543fd8cb8981722b43c78cff1816369a67fd5550df650746318123082a0d5caad8429175a0a7411b8cff071213249b688650ee246d4ba785e08ed322b4a0a8411083e10a421397e92fd61da46598d93174e3174091835719f20a74380879f0f5213247118d552f5a468459d887b12120ffc91c817b2f9a34ba711d17f2cce34bc59d8d2d8e3e17b48de4769915a107c3b4939f195d235e1a188d68ed322b42138429082222b437d939f0fee2e943b88769099233da3b4cc5906ae048c14e87a90fd61e3c3e485db0bc217940bd959b07fe233c69685cb1aa215542da8e230ed134b68bf96671a5a5f2459c57eb915a4e7c6b557e9915a505420f97df2fd2369c6058cb2afd322b4aaa939f1b315f7e6ba95551add46862da85550f1e228c45b91a10ae152662188721054252628d0d1a124415eb6219919b0bd64ef2bc5c557233d5056a0a88acaeeb410c0c7576d82fa10cc9aa9230abab1a4437987131216547c45c8b6117920ca439f551f8d221bcc3d4878f1216242434b92df116e19341b987cea82b471caad8d92904f104c1e346978d2218ec3d487eb0f1e242c48492df116e5db447446958f521fac31d86912a3d0f1e1ab829d0f521fac31d86f7046e209c3b492df10b221b44679435268a0b241c183f90d2e1a5407183c708620cd29dbd1eb07714b161ff91c1a36a22f2899c35f07a20eea6d0c25504d65d946d050c7920e4604a864fc38d3a1d4a76fcedf2381302e3e487c12cca508cbdb92cb25ee4a7c60590c70b9635546978d9b085e16d423b80b9226657547e151938f82203c40887330c39431e5a092f71675302e60592f7180922b65478a8b282a2cfc6b988ad276e32da456cd73258a31840919415167e431c4568dad0f522a3c54587c907e210c420a97eb1812172c6ac85550b6a464c30787370196133cbad91b9236212bc9ac93732056505c21656dd8c1e5b72bb1c34306355b26065820ca82b431c9628c61115a36b43c787c9086610d465b8c09251e566c0918d73282a172c6ac85b520a15056547928f03162a2c0c6923f05620d9c0e087a90f921f1c2ab919f0f4a45fc69997af1216242440288b72d96367ca0a96ef07761cac1e297631b495056547928f03162a2c0c6923f0fea09541339765249e369437c926ea18f2a3c54596c9196e431c59f8d73276f5dd40c4916aa18f5b2465b8367258a31844568dad0f521f24a0a8909024635cc9db85cb1ab216d42f590c720721de467e959b23394edebd6978b1812070491e91891a664f3c9db57ada51e5e2eacd903cad934b1463088ad1b5a1ea43e496c91ae65fac59f941523064f72b64d2c518c20d5c4568dad0f521fac3c787c90b9635642aa85b50ec23b7c20988e91756242491892550e425f7c6cf54159b5a48c4b64978aa58b0f441af88ad1b5a1ea45478a8b292232dca0a843308622cfc60492251ab215542da8d732fd2464e8c98d3324725eb49628908afd3133cbf8541587a20d7c3e49415167e48942e58d590b6a44eaa0ad491196e0f441b888ad1b5a1ea43c7817d282a302439082a12462241c8c0919b07fa2eac20882491b2e5afc6d2834b012a1102a0ac8ad1b5a524465b8d7307a20d7c3d4878f2d92242c4848907100a22dc8c096cb2336367c5d59415049235646cb8687244150563f9835f0aae1f1ca0a83bb2fd2365ab64c1c11b5a201c92a96c90bd6367c9338d58afe3183cbf85605884a5812bf8d6c10bbe176c0c381830ef200bc13383baa9234f341b3977d08360f449f593c50ed61f1472d840929221b6c1d296e32b660ee2bf7c46308b55fb6385833b05dd5b0eb6096c30bb55fae909860b2fa6052c1ad80510962175403a82150412061cb60949cafd30954b7557af8e3e17b440156eb8d0e23d29dad439276a551a863c555115222dc86393ed2e0d5b3634394348ce31c6433853c186761102854c4312f8922b63e088ad06ce54dc97b8bab1b4a1bd46b992cb1a661c54bdb8d592dd61cb49e097af0bca2cfcb6693b91812217446f8329053602e4854873eafcf45ec72d826caefb54dc1b3841b239f0f44b3483bb2b66473aa12c08107b25df29f6c131284942a69f68306915b1f043e48d73259632dc69992f72f6e172c6ac96eb0b6a1cb49e097af0bca2cfc456817d181210bc05c90a9270a3f0abf2c5a92b4e16babf1c2a107fd5f863488d9084831e8c12083a68b3b09fc2ce53b98f5a16d42aa88a9116e16049dc9220915b1eb42da855529765eb434188ad0b015f7e60497dd854e0cecb7d48ad915a4882b75cda51a6635648ab8d9eaac7092cab196ea819f) (q (ReplayFast.packedGroup 6 0x226c44c8889106e2134427843706520be417e88c90da2490c1ac837906ee0dcc261847b0b0a022c047813502a606fa5acc647193231248c294552a6e107c09182b52b3635545ca4afd95e60f1c4dd87130fd6209c5b788ad15fa1a44379863b24422ba447c835725be22e4a7c873d186611742938707160f13242704afd904e0f1c348835b13762bcc3d486f30c8e1ce4456878f0f9231241ab8123082a52645408bf3172a1c242148c0495e70f1c4dd87a906b6209c34886f3115a1e3c1af87a107a2109c1d283a32b6608d432688bd25be56d41dc88a511f21f1412a92212486354a4ddc35b104e2dbc45689bb15fa2c1c48287c1193215542da92cb10224a7c4078c8f0bca2bcc6584b07997254dc5cc4afd86be1e841e8842729220e9465c95b30f820ef2579c70f2cd526ee4dd87ed06b60f1c41386910de6191c31d8739115a1e3c3e48af3024610541ab8a8115d2356c5ca8429174d2ba63c78ae895e71f242e58c4918c616d48b1929f0d752ba62aa97a293770f1c41386910de622b43c7835f0f420f4421383a5074656cc11a864d117a22941e8966907721f043e2822b050a3684136435b878e209c348864716de22b43e48bad0f520d6c62689bb0246547c33c8af317ee191c58394552a6e107c72d959b1aaa2ba2579c7ef2f5e10d45798709287a54dc6054af382462bcca2a959b083e191c8bd8e5b1aaa2d62579d17f191d26ee45683c716de209c323835b189a2eb461191852a6e0d9c158925b1792575457e84350cf10d6e5d688270c8e2dbc4568c4d15e6048c4dd835b2fad26ee1e38827115a1e3c2198caf19422d821adc8ad16de209c3238c4d15e6048c4dd89b90aae1f24305835b06d60da4b614af3915a2dbc4138bad078e1e3c5794ca18e1210a467c4af38c8e313438987a90d221ce43e48ca10e1210a468f841506ae5264bb68c0517ee2bca68fc647189a328421487090f9233e4218843317922bf419d82a72fa6484c0a582ed2b4e0eac1dc4cf98e2650ec14c82a72d7e2f22650c7130f521a4437986470f9232845b08bf715fa32be219919b230619e2650c647082a0d5c540976d17ee2ba262cc6410d763c3a5d6c8270c8e2dbc4568c59189a5edc65c8c63230a5154a9b841f02460ad4acd8d55175931664568b6f104e191c62697b718c6048c20a878f078e1bcc348835715022eb421487c917ee2d040be8c5898bb164c1de4c59a062566c8534c4d8f8e0d7c3d083d1084e0d741d283a3287a56cc8f583be98071bcc194943516734bfc9a24827915a1f244139537085231346578b390b9635442da87ad2d5a366462e8c59024610541ab902b29324fc4ace93c11805317621588ac9673209ca9b8c4d195e22b4a1e8b6f078e1f241ae8c59024610541ab97b71b321ea438994992eda300c59c97a717ed3136413921f115931063e2978698175f546474869812658d2413cb6f115a209c4348ba5195e2414a2a8367083e4e1ca488d990312566c6018c591672048c20c8435204d2e663e485cb115a318c65c8bad1ab6048c20c9455083e16d4acd902a904f2dbc1e3878f0f921fb44138869174a316420b829d02460d5c5cc8d990f521c4ca4c976d18062ce4bd38bf70b9635442aa85b5244223cc78288e697ef1f1c2ab860b2fa6484c0a597e528e20ee42d1905697331fb43c787c90f824724b32929f2f6e300c59c8d910b96354421787ab0aaa16d476f4b8d864e0f142244827915a0d7c3d083d1084e0e941d195b3104e4eda5b7c8ad10d235ac5b78ca1230a5154a9b9491083e0ad4acd8b99189a09448cc4b6f878e21a46b586910e7222b43e48b6f0e1210a45c68c4d024610541ab8ba71aea1ea4a4c8bf7180b5f7419d82a70d760bb481783ab27e246fc1dc4ba7a53e1aec81793f12b3a11125c6c8ad08562dbe1e388691ad61a4437988ad0f1e2e6420b8a09189a048c1ab8a81846e50d453fd305071128261af87a107a2109c1d283a32b664eda453d3510b5521a69cf88ac904f22b43b4c7010f3e506a1e3c8ad0ed2302c43483c7104e54dc214955b1965220621a9230904f0f1c456882719f2220420f8c7e91031beca0e8647114e048c63f918528aa0ad4acd825119fe2df2413c3c70c8e22b44138cb3174e4614a48841f28ea0ac415a8c5d28a62cec6028251083210d48714827915a132438387a90c8e1fbc3e4955b283a4db4208841f18461dac3b787710ee62dbc09182370bc2176c37b959b0bca209cb3381ff1932172c1e185b507564042413c17b16de13244138c8f160e55944408bd9053610d4a19966f121621640d982c891030d0c39592e70eae58e42a091e309d1209e394852f1a3e116427043c7915a0f1c3848429104e10ac62e812319f231741ab84150f52191c3e487ff0ff2566c3b5877329323014b698d9b0d761a1c8174827915a10a4aad43c7915a1e3c1e38a8114fe2e9c20b888118ba048c4138c5b0aa633e40bd919c91031e84213936719f10f1e45686fb2ab61fdc208877111022e341e38b7c940b1c7c0be84330bda4d5440543c782461e3c62d8a09140a05ec0be83c70bba2c4c2aa860b19b92e3645688a78df650746194881915a1bec3fb87730ee21dacaad84110f521fac31d878f099217842ed817b0bca3104091835718b622045ca85550b6a239c41288a710ca160c9f683849103) (ReplayFast.packedGroup 6 0x2d1c3ce8db71906524465e8dbb0ee61dc43b583d1226659a491282550262357c6be823d0bce579469b423daf3222ac454885f12120be46d99227064e0d0c60787210862488a04fc7a10f4635f43868771194a17d426785e303821e8c3ce94910ee61dac1e8809f0a661ca4b5e851b267602643ac818f0b465eea04fc7a30f421e746db8c83292232f41e8870d181e0a846dd87210ee232942fa93c9099e178c219817d03821ea45548aa70ee61db43b58db30cf2418c657890b1212241c5da885f100a22a48c084010ece027c1df8255061a5d9405a8daf0e5e45fc2928d5f08e216d42f58580813f10949fb95b3022a0e840c7823d0486027c04c809305b60ab436985210a62212c22542db8cf2242c45c832705b61cfca49943a8e1b1dc465285f52792133c2f181c10f461e84a48876f0eda1dac39b9669022a063c04f809920865af4190833b0e1932963d087a31a6e3294607879d1b6e320c6dd87a9292232f438f85ed237a2ed41e89604994b1e8c3ce87a11b6e320c6dd87a9292232f4219871f0bda202c486884502fa1dcc3b58c9b817224040f7825502620f441df4c918c0a2042641c7a10f461dac40885f71af93016485890925be22dc6024c25a922333247dc7a911f60be25eec0eb0b392dce34586851b6d2c26661939f198632941c68c2519621bec65d8c9b198a3244bff8b090ffa10442148b73046e1bdc6418d9b2da62f7405294310536242c42c82c8997f547c17c4c058f523012652cca5197d33062df9420994b326c6628c911986320caa68cc10f520be4485890925be22dc602939f1975326e65898131985324666197ff161232c4c0a8cc50bd617b464d8c912f923292c0accb130275c7c65258118c0252f2c07c51b301b12c4248580b8bee52f2c04c099031d601e369880eb00b13d483d58038a7a13aab16c4bd2c5960067eb81cb21015ffe6588cc319065a8c65257fd899e549a968c61925a15fee30294bcaff31e6cbfbc3dd0f761f8abfac24107755fce09f83db07795fc62fc93c8afd71ea440157e98f121f6c2ea57df82ea021c25884bb0a455e6e091979aafaf156c0cb57d5804a00a40cb57c98aae462a40fc271103d5ed616e937eaf571e643fb57a782da049abd1c02300f604aa230c72b054e0cf4230831eac6b1bf4b1a56cd8dee5b3262cc63f18b149be3fa926eaddb0ad4b7657498fe65d227ddc7f31f755af629996bca7a3037c9e8400f8506003a2f8c1df0be102ee06e80ba827b01b409e4fc38f623f0a338c7af0ce152362f9948caf1b1bf4bd557878dce5e32badc60f2eb550d637b9434861712fc18554218f7650821c6c6fb283908be117838c853f1c5c14f53078dee50d411b9306aedb1bf43a9574f97ea304423b8beeae9b5f0c079820ca2df18448b75733882a105c5b45037a06e40040dc8f44ae3f17dcb8f87f7104e1dac3709516ae3f17dc36986d92a2e1de42ed47bd8f7a4722b89cb7b085630c21f2c44b0eae0f8c1f256df8686110a8b7c81122de1dac36987f8adb71c9cb54d6a926d95b5e0bd8c5aada714f427384eb24f6131cb1c9556ad4717e4b45c4c90e0e209ab1ac53d0ead41f637e875120fa1d5aaeac52f0a35569e2fb93c8ab2b312468d554181065402380c7012f3d54f634e8662aa5715a48205527819646e2a80c07b0a95531e5a5868b169d525e3df97b4a91318eca449412a8eb0a841fc502b8f8640aa9d4c33d27512a1637f872b150950eeb91943b2e65476e3f986410e62476aa31c4e10d0654f2a07c729281d514e8908d38a893133c2fa85e2a8371b84274541582fa2cc2a09c78d2a81302e3f78c0aa81714cc9f6c6030c694f062e886fd0a7a12fc25b97132aad4ede14b94c687cb0f9496d53798bf618ba9aac6ff06960bac8b282ed292e5b42982c5f91c094bfe065833b243f1cdca0b51ef8bd6353a8f1c21d2dbd46d61a19226a3330a9c395833d0639366e29e8d9aa18f1a2c8b8502b891616ba808c6fb25cd40262ee85df0ee24de27e1c71f0bce202a7dcc5f50c693c16b6887530d4e4b6a6c8c7211b213b7e6cc81770c65388e36c86e10ea5368620a8bcc8cfb1f0c398867c9b371bf446b4d998c665a2c31a42cb85960b6c3774d918e3e2fba6b5c33b2d45355629e87589aa31a943e18725090619ea68fc53d0c6933e61a196a2997317eca054ca18652512264cc6eb064131363819249189a00ba647c7c30b51130e03d84c298c702e42f68fc4989b118c2704c49884e308e3d0918c98171cdca094827904e1fda602c78f2a4d2fde30684cf2e3e4b2a5f9c6ff0ea50f1e39283c697931c243fe4bad8db2178215ec69105792e9e39293b884030804a314b99852647ba5cac07b06a52dbe1b083a9021e54025b0c07d2dfd2d66389871f1a5d2bf60b9822295e702e47dc49bb808200ec27448ad8baa16aa427d0c70cf121062649367104f1dc42ed46d18d2e19e22c2c6870dee2a02261c141042a5f0a23dc029031d1186b1082ee878f1be47e14377897a15221adc6912a5653e21acd351091216acb49867a85f31ea493c42298f3e199cba696da837f0d2c992408f8a5e5b5a045c8ad078e209c1ad89bb15e62bf45ac87130f521fac34886f30c761e3c9108ae911f223cc47892df100a22e4420890329f2193439f873d0cf2200c91c845f08c208a4075852b0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x5f4b3781ed17422e4405a83f7899e5af20f5c08f0d2e0844084808b057a023c37f9121013e160c3d487d32866243442282f703d616d43d083f302fa59bc0f68cd907ee34823e9c08f021207ac2da85b1057a160c3d0809f01160fcc20887a90ee21dac34b8211043e10044ce8bf5082e05f45ae88610fa64b74343880b241e243409895028d2f10441e8844a83d707ac047c417057a0d0c1a583270b061e8404f810901160fcc3d48b5d054250cc485885f06122e1c0478b9083d7042404582bd0b061e8404f83f308221ea43c587730ed62f740478d9b2c6a3644392880b0fa6242c4868697100a21141e296eb0896095410883bf026205f40f54bdd8212022c15e85830f42027c1f984110f522f741e2844b0422105c0be8401170e1bfc8908d911016243442281ed17d602e466c4bdd8212022c15e85830f42027c1f984110f161dac34b87d30e4a1a041e8844b043e218420b8b8690c31c9437f92a71e091f4e20881090f521e841e8840108963044108841702fa2ee4b3786ff28a51a5e3d486870e321f4ca3d880a87ef1e84047952d1a5602e45ff42bd813e042415e85b91a6e042415e85830f42027c04583f317ba24241fb88a91aca04ccbcc42bd8b061e8404f810901160fcc3d487a30f3a0dc43c587730ed61a5c43082bd07a22f7448488a92566303c1fb8c151aca5e642aa8581026211c41df8255120202d405c8d3f0e5e4e9c298851f098a3452959cbdd121222dc08487a90f461e843c597230f9921862c187a1013e04241f9876b29e62f74485880510c236f416d96ea90c31e8404f810901160fcc2c194f317ba242445483d10f521dcc3b58c0f07ee30546b282a124164accbcc46978f42027c084808b07e616d443094f30d2d2f7608487a90f42202ca198719182a303c6de486182121e843c58371013e022c1f982bd10c10fde3d083f690c316d434bcd6507ef3454a968d86857b1ea417c86f30e261b44b5c94e712160fdc13f91df01d60af4b5f887310c20cca2c1c7a1013e04241f987a906e21e2c49c893d0b062f745a745838f42042404f808b07e610443d4878b08022bd4390880b1212228c2c1876716361bf429e8b35099254b42708b2b08ba16d40dd85708b0704243d487eb013e18ec3d0878b11d2155459a8b2b2a5a2c6a200c7a30f3a303c39584010b050fce208843107e610cc57a8697169e0f44b6f52198542482a5eecd3729e65ae4a7385b70b722f7211ec1090b6a155411e46978d2e0be2821c70b09c134de3d482f928f6504a662d6eb2e6a4e2a64dc7211005309621783fc811f06fc04743198e520d0c3aa91330b460c6428f408f9b3614f437e87a30ede1db4394900d011e4c943018351273a1164b85978c903f0d2c90c8cc48b67122c81593c728d2052492b43e58dfe0d2c21283e482131e743d085b31b9a555408445b38f3a1e843b5881f183216cc21890428b671e843ce8c250f421e7440f8c190ee61dac2d98b531a6e359c3d885eb28662434422817d2592326c6a052c98f421e743b88d8b231636a269bc7a10f3a34dc6c5952d1b51473e3608758998b1bfc8b2875690ef21dc8714b498ee21dac2ff85ae8b671e843ce881f183216cc3b987710ed60f4412183bb1ace09545a485e71b1657946a04b498f62482c19392271b51207e3ce87a10ee234dc40f8b531b165fc46d4481f8f3a1e8440f8d410bda4fac6668433021234dc3b78d8b1a462f048cd88cf121e499240fc79d0f42362c3ce87a10eda1dbc69b94d91782042429793eb199a5d6c5a9919b0f3a1e840848d370a5e5d6c5a9809f0eda1dbca6c8bc10dee131437e93eb199a1e2c43e92df28c6233c4878433297649546e046938a665d6a2d9c7a10f3a362c3d0879d0ed6410c3d0879d02120a8460c829d17821dbc6918d188b071dcc3b591ce89ff1a145a44475883654fa084c1090bca1e743d087711b164f2468c41098f3a04243d08da882131e843ce81091b150a7e3b982428213331496493990e26027c379879d0f420dc43c5877115a22b54a188dc12876359c3d892390aaa242c48492df10be22544548d192fe213249e4919d16a604242c38581026616cc2b4864b0ca61a0ca5d8c1909fe10d405c8ca1103e14a427e410982f61e743d08b532472242c42f84ed08e2042422e856922ce30649c28435017232845e0870b09c2189c7ea410988ea11c491c890d108a242445488a3121622e444a885f25be1e2c04f863b0f621fac2aa88e90f3a1e8456a8ad10e261bcc3b5864b0d061a4c33d867f276a1cc412a85710b0630640848151086a02e414f82fb061950ee3ce87a12a5a3462a18c685252a242c40291711a3254b46b353b58f6219ec33f873104aa306427f8435017215ec0f753998ee2462c3ce87a11a814b263ce87a11b8d46663898808a0c71a148b84cc59a6e33143ce87a10ee2362cad38da8a0875df46664d378f421e7468c4cc58f3a1e846e64cbbacca35c2658c72b1f7532be3c587712769329626785e299071dacbbe4c0f87a222ae3b9876b2e851f463ce87730ed64eac1ea92c88e1b01240238670890b12142d74401a3321bfc19e82610ea61d5c25e86c0872f33e41cb91b485b7095489942ad8f564e6447a424387a2489204fc7a30f3a1e846db809f011508f63c5876b115222dc2c197a90fa1027e3d087a3013e) (ReplayFast.packedGroup 6 0x2bcca488c5f0496438c11b82bf1b2a43fc23180fd2f1a0d4a6c8d537175233ec6878cc3272a24147ac8d499986107c04a4cc399f62414a9b8ba919864314687c4191b523316a858c5e9987241420d8c5f2b36048c7fd4af3980e2cf4698938515e532e683881cb1f7d20260478c5e900f49944048807252a34c439087b11b3a301c9338d56995f1c6c90e4c9ba2fe355a482c9051b51320e14583b8920b107c4828dab2516301c21a8b3d06ce54fc6b8435986ce052c3e397052fe60d62607c797180b048c1c44bdd812600ba5e4c7f32ea92e9e18e937302860f6c1dc489d88522f22440c4330bda202a3d0c42f0d2f508c603445f84120264106439d811e00fc01e83a683d7023c1b08817282104261af8242813f0d7c04783d12cd244ccada95b3084a5fd4bbf408f813e0424047877103d6569c22f41eb811e1e843b592cb19b1042622f809f011e1e843b593611a55027e3c5809f02121a5c2da839d011e1e843b8808b03d6569c94f8d8283d71e840f58d0e8f3b1c6cb35473d898a575234bc76b011e042404592f726c2027c3d1879d2846204494f86050bfa17dc35d8b251a3a2fc46a480b90d0e3f6489f9385085e511464b45838d0e45c21cec7ad08ee1c6c2c1435b89922c1c274853f24d1023e04787a11b1e04240458881013e1e841ce808f1b961bcc34b81090f161dc4a9693c9231635a42f28d430b6a1eb48ab92210e2a0d6c6e288f911e2117445c889d0e7e1cf49d0852708e22c1c8b3870b183a0ca45e148818f42023c68d439d811e1e8468d810911020e7422e8861011529d60be83fe91f71bf4270439d8212022c440839d0dda1b8c37e8697011e042404f87a10f1614f4a9684e71ad258d491082cf11f22f0c96f97589103023c3d08d8e873b1e840478d8f0ede1db480681091f761c3c392808b011e042404f87a10ee254b49e485e51a8637141ce8d6890c31bf429e8b06903f106c0c947d38dda13823e8d1090c92437a386c7ad27411a5e084808b0f42042404f8691011e372c34186871b8a1c94aab9594853f07ccb3d41eb811e4a7c3d08d1a811f023c2f281eb0ee20a7c9e485ed0bd61e8466c917f19cd0e5e3d48696853f0e5c0f5808f0bca1e843b8829f0e1a179c3e8470d8e1a07ac04785e50f421dc49e48cd88fa34f24673470d8ee257940f5452f88622bd21cbc1eb011e17943d0877127922c6a0f5c3970a5e1e8459a8bff27d6303c6558d83086607aa1cbc3970a5e023c2f281090f521e8459a85eb0bda10046a78d2b121222dc65743978a5e023c2f281090f52027c3d0878b0ee21dac59a8d830bd610d42008687072e353a34bd6a52825192e10e940a8b071a1ca94452f8212023c3d087730a5e090c6a7876b07a20eec12a85b5259e027c3c585831b0622ac3978bff0fa210c489d45838d0e0ab2297d4910f4232aa200c72111010e5e1cb947e83d707ac92a439788e224242d288b727650c6621894f2858f0b2407182c4854b03ac07282c6847b10441e8821d0889050626491b72475023e1cb808f02121ea43d1879d0f421dbc3b6876b02821bf415284011a561314297900d053e353c18c823d17fe242464d440182121dc404783972fe2022a152c1410212022c1cb808f0f421dcc3b897f1054a090c6a742a58ee2023c1cb97f10f4229dc539871f0212027c3b9876b0b6a1554b358d830e4a0a9435296352fe64aba0a0c397011e0704084809f0f421e2c3b8876b08021c7c22f97f1043a29d45388d8705f21bcc3488d3711f6242c2d885b70b7216d496f88b91a9e53e4326873f0bfe16a42b6827b042605040a3812920011006084808b072e023c084809f0f461e743d087710ed65fc46c38d2b05f21a4469b8603121616c42da92df1a9e53e465c85a90ada1aecad99052872f1004047845f072e04243d487a10ee61dac12183d1190644cc9138255064e2fac3258583193d192e3d081090802117c04783970ed659a40988beb0e421ea492c97988b0710c490c44018802117e0458108880310043d08cf28803023c2fc821d0ee2100431a85f9097657942ee854b00f603eca5490368803023c10e85f90c650fce1e88444873b16d42aa966a811f023c084809f0f421dac15e839d2efa33221ced491011e1e846448cab011e1e84586810901161ea404f87710ed6462ca968c95193e1c7cbd785b50aaa59ac4848ba719850af660282f8854b1c94aab41eb83d62422138cc852a5a327211cc7710ed654120f5c8b7119a042404f87730ed63312047c10901161ea404f87a10ed607ac0478af5181e44cc5a582550d0e1c6433788cd12120be458d8d9b169d023e219808f28a20422047c10903d610cc0be808f07e2022c485890725be20148c083fd23360fec14c86c7054a08e404f81090d0e1a443d0878b057a0e741388b5d17d6305429e881e84e3042404f86910f461e8460784012e4508e608483f1013e0dc43c5864b0c9a00e422f8235057a1c34b75827104710af63d0877107a20af45ff8b5d17d61c2c21282f3233a02a41d0810f031d0af63d08c0f1772343c19d870b03db109417641eb811e04243d48721054210c4405890723020ff40be8109011e1ea421887211016241c150918107fa05ec3d08771166a467458d408f8b0604243d487d3011e0af43d0809f01160fcc34b821103d6105ca19890d108a)) (q (ReplayFast.packedGroup 6 0x31b63df85571615317e39984c50a493096038806d0b99304e39480510096131494247ab8f564a32603c71f2fd52eee03680710ba12ea625884bb0a352e9e93681ef2a4d2c5eb6091b72d892b1e351977288eb00fcb0e436186c211d247ec14b0c2a48f466182b72e0a4d44815427191fa09c458b8ba7175235945628ac70bd636949268b4e9753179459d4ba78bca372c59dc41f1c092c5e58b8da72a5a345a58bd17f162e5f3c59d85ed1a5d2cf6098948d0d2d2c5e59e952d2f9e2c5a59ec5ed2a5a155c59e4b4d82463ca259ed18b19ad2c2e02680510b5d28ee51d8a39005d2a1e29684ea84e309c46644a838e164a0a138c8fd1996179465996c104e232742f585e71616324cbe6939f150611b422c846b0a5a5bca541d085190909c6659857304e123f62f294bc912f10cca1991832631211621a966e8a0f15dc2bd90808a0312bc283854b0a021bba420c0512ca1203637686db137520260919054900f57642f04383882e4f52163c90910ce242c42c92df0dee0a741ab84130f2a08dca1a82c507060b1c1c48653094a0a0498e469782821a5c6c24723885248da34bd80b1b921c8c2fc8b4d1b8e1a5c21a843318264a2c66346978e4617e45a68dc7301637242f285f31ac61ec42fa8d3d0e3e3f0c48391810d2e1fec6634697a37a4f7434b47ff9b321e863bc87872fe51d8631a8d9909765402391cdc72d16344a34bcbbb085631b227ec5fd29791186066939327dd0d760e28fc4828335c40a0831f1b561e8427e431f9b5233ec9b68da91ae233eca858c5f02461e5c6878cb5063e2ea420b87710f3e4674b6b8d94863f343c65a81410862301c2198b3d1b521c2421492ff2fba34c467d8d711b5236746878cb52a165a4442087ff18be566c6ab88ff082a048c23b9028828336a467d81410f2e33120a0cda919f633146b88da919f60c7c9b38411028236ac6878cb506ae1d846ab9691167a4f748c1835c863f35c467d84c9028236ac6878cb50ee2023c8ce85db18be05ec2f28357082a0fec467890f100d05066d4831f08c2508c60381411b461a5c5d483291b52343c65a82a11ae223b443e8cfb10be23f4b454697913a36a2230cda91a1e32d420b841508c22ea20f7c4af0921050634b81411b521bec0f78d711a1e32d415083fd02fa13f6b328b3c8283343c65a887d2846301c150814083df36a46878cb50822105440487f88283217c6b88da90e4e20346ab86fb0b96050444b88451a1e32d417b8a83064e1d5c2938cbb10262cf42f2860d02fa34c49b4872301723f540f7857b09f92a0e40988fd9ae218443068b3d061234c2472c7b10bd6202a468c7b3195d231604787f30dca1354bc2487f8fe65e242f147618aaa1ec43b0486b8f5e202a3d0cd0f196a10cc3d08daa909709a4a42467daa1a460c7e1467389a2031c29243f9854230921e3c6410c7e1b021aecd0f196a10cc40385ed0bd6326c6984141828236a2121d29f04d906fe9b684c92ef105066878cb50486317c20a83f91b560d742198b3d0862301c0a08da30e260f1c486887f1ae219cc0df817b08520ffc14e8ba8837f343c65a824318be10541fc8dab06ba10cc59e8431180e05046d18713078e2434435887f0ce605ec1ff8299053a2ea4384833b037e0bb2339ca871506212c6ab97d32426182c91d84b111fa09ac33e86730dda2e9a425ca830f6248e44018d310bca133c39b926d0196549cb6e91b3041e12bc425424387f236ac6878cb506ba10cc59e8431180e05046d18713121a023c213835f07a20e941218d570f6248e44018d310bca032c8d895b32952083a1aec3f91b5605046d1890d246649543d88d9d1aae19044628c5f06ba35c2462c3c710fe343c65a84152a1a51d45d497dd180d0fe61e3887f1a1e32d44688c5f08562ea414e8417118a0fe2468c87f1a1e32d4462950d27ba2ea46b88b3d085245ba462cd0f196a52f43d08b3d0c2235c23dec42b0f82023c21383d122660e8c8e391ea88c310ac62f43c79b52343c65a8357063f317ca858cfa837f1e5cbcd41419ae2364446281bf175233ec37e92e70d0605046ca94351e0905066c88cfb0dfa4b9c34184c9063e34c423083430e5624344688d0f196a2a1c541863f078e3eec6ce82af22e2355c40685571b561ebc472888108e22cf4bf7814088c31c7c38d8dab0f7a367218fcd9106864c9467d41bf9b221cac37f82a7150a5b4425e831f2e9206fc320863f0d820a441458460863f364439596d1150a12f434182a70dfe0d0c4688a87150634c467d8d2323b6190c322863f1b3a1b048b882910516355c177831f0282526a6c8cc071ae2343c65a95551b5610c443f8d9117525434782cc5f071a36a26c8cd0f196a0d2c6c8835718be0f4421284429b23343c65a95551b5610c443f931928ea05ec2088cfb0ffe36a2687c4631a1e173a6a4c2910499330e1b682b524c12416afd80ac88c72414a9b8ba908c62bcc62f8419198647746878123204d330e6618d0f883e36a2661cd712a6e2ea42318af318be10640c5890521c644541bf812d204d2bce1b3808f07a2106c1d14463a92254dc23183d9049608b48c28da888c754dcabf846304220d9c6b88189031624141dd83b9237e47e403d92692459118e6a48d912a6e2ea46b88cfb1a1e330c9ca818927c6062c0c68905150e2a0c72d917b005e) (q (ReplayFast.packedGroup 6 0x38126c8c7770ede36443f04f058d0e1a1434b4df39e0a070c0e28df2959f1ddc31f86410ede2b3c3f04ec59d8a013c36e86e725723b163c28ec49e9b0e744eb4f059c6a075c6fd4ee7807a19143218099021e00ba59bc17d166d3b8e63b8ecb882a334270cce3b1c9219ac7204ddd9d9639ec0d68ddd139a3862768c63f0c861dbc9b6846c9d233a447424eaf9d5e12ac2548ef89d5f3abc7814e919cee19ac7484eb59d6a3c3a74fcee70c923a7a75aceb50cd63bda762c1852da93aee1ca93f09d5b3c3c77686491d492b265648e90830b06040c2923e9b4f369c7604ea3882e334219acd3b0669216e42d82c89c1750d48e0950c9b7303e46d8d615239934f625f84fb852a0f1a19acdb91a7a0a5c19a83dd198e13ec36e86d508721d5a27dcdb907a231dc70583350dce18fc27d91871b6134f66dc83351a7a36ae36e86d508721d4a69ecdb91a7a0cd431f8ead1c163a8c27d8dab18ed13ee37386d509f53ab61e88db89c5f56147174df79c6237dc0e58e4e9d330a2c1364e05a5823a626dcc3351b7238126d8cdb119a1381670292c1066a3a663bb8785077a0eec0b386dd0c7e1b5432087570ea612f407f828b29ca1b02741c27b04fe3a626e4c6410c8a3722702c641066a1ddc3c286451c0a0eea1acc34306b138162248dc9869e0d0c1364dc7868611226e1c4dd08d136fe74b86491d5936e63bb8785069e0d0c46a83ba9b6b0eac1dd4d3d8ede1a0c31f8dbb0c82371434392e51b992b267418e74866b1dbc19a8ac90d064b9469e4db19b562f0c2098e9a9a771b543b787f6959336c469d8ac89b631dbc9728c589b5736ec11b8bc29a770cd41ee8d3d18b11c4638887151a7536a63bb87850779369e70b856d1d75368e14588d49b3b18fc3208d9580fe01f435f4d3d8c8234f434886851b8534f631f86411b6236e2665c73b1d8d0b5e31f864505ae31c6146824c982f1b9431f86d50c8612d45dfc4e708d92b3e3f184bf269d0cd6320863f066a1aec1ee8ac98eee1e146c883ba866b0cd431f8db5159619046df8ac907ba0f4434b86871f952b3608a95c8959318fc6da86411b7e1ddc3b787e10d2e1a1c78743358c7e36d45678acb0c8236fc3bb86e70f0a1dbc1088bbf18e210f41de83bb02ce36443f086970d0e56247688ee3066a2b2403e8261182e34f40fb939316a249842178cca95931b74373933311a90cd621e86411b7e18fc6da86871d8a09fc5648acd0dba1b9c04284970976235477e82f7064203ac19a81f702b638ac0b285bd24d536463bb863f0c821dbc35d828b1b0b1f8c6b1c4bf0d7d31c636a876f0ff2372a5dfc63f1b6a19046df86e70daa0f741e886bb0d2e382c63886871d463a4411b843b087e0bb45df4d3d9c0e3b8c1808ec49a5f583c691c4bb0a9d343e045814098070a6c6014cc7897a0f1a47ec12318ed156636d86e30ea5118e2fe881086b31cac91440c3a2e64d0c08480c308c60d9c0a5944d00625e1c93987c725ae1fd41ac840911fa10ecba8820501a201fc2ac93592f1d229e4538b49a126069c7a348a7833e06cc79d455984d24d443e397e9114d0d66061818106b11226244900503663ca2244c1af1a5d0d660189787268609a43e3836725ae4d448cf814b09122d2401788a708c6513466383590baa1b8499b446380621f1c1b392d724e64d0c0a581771a7a06140c088a681874d0c93982892fce107ca4b846301860d9c92d8d8e88c7331c3c781090f2e31ca061c367268649cc1e2825524b6358c0618463272e361a231ccc706ce496c6c540c39ac6348c231927326860a24bf383671a1e57f466380310f8e4b5c0a5953702125fcc21c843b2afe030c6c287592d2617fc31a40c384aa07042b99051221e3644876907f21aa00d40a888eb04f2039c3b88559008a20e4061882322c6125c252965b2289118e1b387c72fe649cc9a182892fce00c43e3814b04aa16c46c884390876156423180c384aa1a0c47a88cd12124a542f285a7041a4754061964a88c749cc9a1828906ce343c66380310f8e4b5c3ac92db08c536462d485ab0bca11c43384d239ac60d9c9a1927305125f9c01883c50f8e4b5c69197f308721ebc3e786830eb24b6c0454d239ac60d9c9a1927305125f9c663803104aa1f1c96b814b11f223c4402890311ea348c34181771b0a10e43ac4d8589764b6c2ea4d7189764ad26b1c36724b6360a6abd0f122220afc7b74671a52a49043384d3da4e605bc0bb803126860a243e3836725ae052c9308d0f2f1e0adc4534d31a1823d1c15f90c2863f022c18f4d2f83723d1a453c7c704d212244534d238ce24a5423885e50b4d344e0918237202d343eb6a8cc304d933ee0168269091d335e369940c998f0f74939403186ce496c0188a72998b1b4ca0d4819807a00ec01f90171e9a06ac8604031a51600c4a9b836724b6257a018c10906ce496c0188419136908a620c89d080633314084927307ba54dc00b9343051209b4020814b03821f1c2b9841f230a1b6c11491a7198e168c2458073007a00ec0188013007e010406880531f7e40c483890e5224e3d6c89880d902a223ac13e84a51031331e3b8807500f216ac5a485d4998b0d9c92d8a7299771adc35c8086996b1dac3b88b0a9967548c2a54caf8a5a148a27ccfd109f2453264ed15d22aa13d47eb4c9b8aae4f22649c55724b9) (ReplayFast.packedGroup 6 0x2efc7ea84370c8a18fca3b810504b24a4c12e8851028a1b943c18e391c3217846af48518c82190c191425d977e0244082803b086e097212cc105007602445df843704b209767248e6f0eaa066471542598c8a2efc31f9477086e13b42868509199609640e4825c84b33f5400487770dba1b9c3c286411caa394c73295ed044e19ac447881524c239845848851066a10c412c425d8c8a2efc31f9477012213b428685090f0a1dbc3bb878310fe3f5403080d7001211746b080cd05ee370c6df8e9f2bda19ac12e4dc38c7e2cba6b0c091009600ec91f850d042205141044d5f801218fc32086491aed332e3c2876f0eee1e0c43f8bbf1faa002431f86411d623a847798f090c9219ac6bb4437897a1082082c1050382070c0e7949b0a1a39aa082c091009600ec91f80d7086e0344276850d0a120412441cccb026d0416082805f026a018c41c888b033e0024735961f1cc910de3228bbf0c7e51dc048804b007648fc7ea806105ee220c41d843710a23954b2a8e529107041402f8134886f2efc17b8091015a3f54322863f28ee018441d888310a2357c21b8e9d2caa3aaa6afcea92caa3a6a21bc3f5086d332e41c888b08f12efe0738ec68d1306bc0cf8e17139a395a176c49f10450026776969900110a8e31f86451d4e51dc97840099dda45bc0044159852e4692004ceed0c7e190c36a80090dca2efa004c0091dda370c0ac80e901ce226c75f8091015a06d476b41599dda0bb4ac1807f00e218fc22c82a31b860024020882102b2067c0d78e0e82b3332c0ac87831d5e1ddc31f8641236649a42d5958f287a38946af8d6114b61a2434396629c4b332c0d795a0999706bc71242ed999652a41764a998c7e1904348868b15310bb6665935905da00241ca8d21833e34823aac04d20510bb671882a31dda370c36e87850c7e1b54322876f05da1d54a3b8e4507450bb6004819f00121ddc151876f0fca3bb46e18e6f1cce0bb40da86971cba1cec72b8e45815a008c87f4e3199964d62690c1b51cb9332eb3e8eec982f1e5454048c982be3b3a44dc0e92b5d226678195cb1de90bb673482ed1cdd224e7ea8eea85db1f2c72c42a3a22a3bb2033cfd50eee1e141e1400980123a4c77688932d32019c151862f03f63822151d1151131019e31f8643054649ac033889b08d10a8eb4c8e090c5e59f436e86e50f0a012c07882a32c424454048949b2bd241f406685f505da064c20e938685db0cec9a686dd0dce1b547ac88c90d2e562421d831d05da56acae348c999963c3a44dc6e50daa03fcab948998daa1b743a8934d1e1e414c0a04893a2de3bb2426cefd09ea3bd2417c6dd0daa331c21f8752884318fc320842088ff18b476844218e9e4d3a151c6e50daa139c7224009816a3bb436e86e50f0634840048e4f08fe370c74380df0bc206a40d28e7f1c225a6474484a70546147c74284f50a562264969964f02fa37cc64691bf084234aa151c0df016a1b74372864124064a8c27685210a56168444c8df3054511fe72781a71bad00267768009182d0486ac4869701133c3c6658efe801302d477686dd0dca190407b8dc30012480c95185210bf61854033d67d044500267768d211b8600247668eee801334840048eed2d321e0c37285e11daa3d6406f849b00ce07040fc852b1136226441b92d32c9e57cc7348e31000e5782033c49b01be1b946e186dd016a147c3bb86e70daa1904322876f222a560c042852b0fee4d3444d8d411112562421f880f0642189413685731d6a11fa004ceed1b863b5478080092d32019c3c187770b4a1e143b7887f0dca1b7405a851f01123bbc7788e4722ea4f42044c0892b3e3be2044c1df01be593c41788932c21019e3c187770b4a1e143b7887f0dca1b7405a851f1cd2567c73240099dda3c046e18ed501ee010c8e08e651cce383c06f849b037614ac72e889b1132224c42692d3001257cc0f48e60801300d40448009239a02b415d82e31cae394c13c88c90242019a8e0c1df034a388470f80df09364a5cb274f019cd63c040d28e289e0339ac7798dc31df6126c06f87770f063b54b4c85a51e024a5c723c0df290e57bc0e081651c8d3b566e18ed51dfd3d666e18efe9dab1904276920309ea3b3673281a9034a3b5470f816d1d9a560a27dc6dd0c7e1b5432086bb09f61d5a766d6991de2370c3bb86dd0daa1dbc25c8ef502523aec01187e51d9a02b43e58f591d79391631f864308d9370e31f8643096a370a720c4310669305e60b958295472a8c72285770af23902722cef10afe39128dbc1672c5146ce026811517b934867768d2122df12d4ac14ef79c2206e46eb4ed182ea088a690ceed0c7e1164690958300e2305c5ee81151c95348637286dd016a147c3bb878302625a642d58ed11dee3bfc27a8f070af634828a6c0f70445445631f86432c7143feac180830251438e0f88222a1ab1ddc3c190c5809a01442d550c18096500a842c4bb0b990f2e13a83caa0a718fc3209596a053043491f5027ab7a4732806c02329a13b9e0258ee683df190432181ee8b77022c2dd4bdd8c8a190c01d8bdc9fab0a1c18988d49eb31d5439d869691e723cc3e64cc7852e1f746634e058f0a1dbc16b83a52929372604880ac9b471b7436a8dc91c0a368c3a94e059c0a1b5497388d70516331a702c3430daa1dbc1ee84490fee)))) (q (q (ReplayFast.packedGroup 6 0x179c42887312d621d14065831f2e4e2892428c019007e010444988510f36199c36c8703174e27ea428c03f00820c7c36188510cc61c0c4fd489380821be4970979f063e1dc44288a2f279227ea441c5e526de289c381979f0ee24f2453c48518196006401f804109222e9c98686d9105f5e7c331879b0d85205e1fa80870bca4dbc40b882f128221444978883123d214649185e7124e24bca96891e905f205c1fa80870bca4dbc4178851112654b44fd85ed144d224e44985ed0bd22982449ca450bd628aa447c7c7011e0d7c5e4485187ea021c40b882f110617949b78a270bd621444ff4883807601045434851a2fe205a417c5e526de20bc42885eb22fe2932428c5e526de2a42424c33b254d20be54885ed1465205e1fa80872c2a585c40b47018f3e1c0240bc5e526de29e449585eb0bda29245178a73102e24ac219840d073a20bc4da439d86be0f441ce482f92be499c535930b2a191036214840c902f278c0c8928e8eab023c1af8816881b0a9c38495be87eb17949b7804b00a210341fa8a472372133c53d43f58bca4dbc206804f009601341fa875512812086027804d0f0e1de41e144df809e012c37686e106491036027804b009a179420684df0a1a1d5618d83b9087e0832286c50d1252179c492450d8bd617b451644df80a2013c02685e50f8e16bc3c383c2884324b42f68a30881b0144027804b0bca1cdc906832487eb014402685e50bd229ec6498a6285af03ccbec425b851612cc33b86be84b306041b796d4844f00cc0219598840751c4047961283db0a1c1dc40db86fe40ba030c9052c69003672586e50f061b543b7806101b600341fa862b0fee18b42ed8aa30f061ddc2d58d4e801b003406d81ed2d1a035c8e686dd09be1b543b787f71ae507b6a1e809500c1036e030800d01ae002422e86e50f061b54270946d294250f4033c5e119e5018e004845d1c5d018606280611d0e037c0758dfb00ce39e2030c00d01ae0184934943d018a0024031810f0ade3842031c0c50c822f740318071009e014455e8dfb1d2203742108e7880c30034062800908ba18fc36a86450ede01840f680631bf6037473c9477086e2b243fb80da83df141442841ed80c20314727800d01ae002422e86e50f061b9c3c286d50046047c8e6943d0bc2080c1139471097607bc564842103d9089e00485691d11080e062802301ae473417181a91cfd07be31f8d7c80c30314727810b001a1e0c3c2863f0c8a3a1c06f80eb1bf639e404880632bd251dc08f82bb03de031473a8fd51cee089c02f806101ae0dc4a3c94cd109107be9f88da881b7393c6f9863f040a2d1a031c03b0c8a190c860400d9bde038c206825901b603940f7800d1d7a38f40718ec10af6002422780d91bfe031473c80d70eee1b743c187850ede018c773816d1cae088c08581c103f620841018ec280c7038c004845d1b4d00366d48def01b203140068fd5087e37ea006cda901b610dc12c80e503de031402f806300c2002416b843f1d1239dc7488e85089e15ec23e9647111e003412d42d79b52031421f8e3481cb1ddc3c182d70b55036e6f780e301ca031474380db1d7d09666f780e51dfe103406b84bb0eaa09642a7882f1b5109664418def01c603646ff82590eaa05d425d840d0eee1e0c28685af0b99220e06d8755818a3a4a206cdef01c6036407280c50012117437286d50c8210343aa88830c5a07bc3138e351bf639e47428e8d086e3f542bf8e9109d23382441c0e51dfd1d5677f87770f0618b43138dfb04b216ba206cdef01ca1ddc3c1840d0b5616a42fd88511dfd10366f780e301b20314004840d0eaa220c2b486411d12380c760862b086e3f54551888519c1220e004845d0dca1b5427447559bde039477c8569001110366f780e301b20394062800908ba1b9436a86410c8607bc24a84e51d0e390c7008ebf1df2145c77d8893081a399c773856d1c410fd631683f4881b15e40ed8b0e87eb07bc16bc4af2b1509760b682228407205443f8d45066904160ba908481b710fc6d440c580c6002407080db177e04146f38dcf086e3f546f68ddb04b23794227866b018a374c1fa8dd50216070c101825d08fa2244ac8425d84b237942b9857f0af637ac6f48627097653a2101c10501c203146e980631bce036c6e78bbf1faa376c21b8ded04b2379433583f51baa070c1018009089e012c06b8dd105ae15ec6f484bb04b90fd600482591bca113c77395751ba237ac0e7857f05af591447540c581c204145df8de7086e37b406d8dcf1faa376c12c8de50cd6080c0258acd0189080e004863f0c8200fc1018a96818b04140708bbf01b6373c7ea8ddb1bce10dc6f682591bca19ac37387850c8237540628de1081a2c241fa8de2840719246ec40c5910600f43aa810501c22efc06d8dcf1faa376c6f384371bda09646f2866b00120b5c6ec86491baa1ddc36e86e70f0a18fc3208de324c2071c5848b430406031440a8e411819220e07081051baa06646e84105977e041444d8dc90122220c0828bbf00ce226a441c03b23661d5470e482180be018c441410581b60414704425da56236a2082c10504b314244284105977e0414004804b139a1e0caba91b300763f5421b86450c7e51dc3bb86410b5e20840d78e0d1c52384c70a8e1f0c9219ac2bf8d5c820b012c01d8091247e) (q (ReplayFast.packedGroup 6 0xf401f80410e020ae44a292891db6439481891270f160c1411b8a2c860b1fac4de8aa106fe0de43d4856d0ace522a15cc3750e4201a414d839d0e02107c15c89bd102e10c4a86835710fa526442f87a90f5e0c145508a33152d0ae6034839d083e214c0188017002601a415d87eb06ea1c8414d839d0df6107c15c87ef145e26d437b803b007e010411b83f521be3a94260956d09c9214e1ba829b0e42269c4ee934508621d8c429406980d2556c01d803f11c625da4a2c6fb11c31e643fc4069928a25dc37f88e100d22b4a470c03b007e25b447089f292db1ea4208837529320d5c21289d0928b10a41c686fb08220dd4390894b083e254421882a106ae23b4a4c887d0f521ebc42f897325f625b21bac3750062266c213875506eb00c44cd897f06ea264437d8993006210644c18944932700c44bf803d1326048c8184993806225fc4cd8993128a00c45324993806210a44cd49838062104420a95bf0556260a4c6c429254d0dd6018897f0062266c380898d0de61c4c39c8795007a00ec01f807700f229ac4a2842905d60c9c54089930d8a0dd43d486912a4a036e1bd80da95031e64a1f4a6b8062266c532c701145626321bac03113361c044c686f30e721e5431d87eb007a00fc020807700f2264c36287a90d2253ec326901521d622f42b38374949b1c945634a35855656fa424c6f9007e0104a9e458587ba1f9a206c123134d00c620688490b0a25dc9f589d1006228ac55340318b0a28d40184585a516103620689f3006255344ee440d806200ec01f840d1d1e2744091858513a200f401f82bb085a33fc51ccaa7146b1e6c5268a2492f7052c1dc440d881a1ce401887990e0201d400a8013003201dc03c942125ca1afc8b38a3510a21e1c2cb94d52d6217348f1918b032d1036018897b0f321c045328411081a28e44e38a9b18ca0d5c37b92e502461a0c5404a39946e00c2206c40d147225ba532c0310f321fe494487071435298604783e70fc129764bb870112d1293601f80410e06199a522c7130e7d28e6018930112ee28de37d97aa913700fc020889a92f700f401f897a946b52ec13587dd291d28ce12a930293ff010455392e1158900c64ff8031081a25542068a2f12bd27fe018803b007e16165128977054e5fb2018c9ff15a628942c2807500e601dc03c8a35121200c45194a3593fe2b4c512839d13a216143d4878f00ee01e444f88b7146a0d54b658ab92d9a2a9c4178d9b151528d64ff8ad3073a27445128a3513e622dc51b81230822219c15885850f521e3c03b8079071208dc1b38aa72d9618fc417872b1f7629ca51bc9ff15a6289451a917b13e528d61ce89d10b0a1ea43c782bb0fd601d4039803d0076005403b807907e20a742098357006228cc484890723020ffca86817b086624ec2168ddf024623a48168a730aaa182c52e4a338076010417c8c07158a5e345204a2f8e0e00ec0208a2e93ff1c0401d804113fe283c3838a67145f13242744a2da46e269a4ffc9ff145a48dc3aa89a6945b27fc503c03d007600fc11b8cff083206e47a449ff93fe109c503858500ea01cc03b8079046e269c018808b1b360af44e349ff93fe06e401e803f202d28ae01e803f1a25281e01e803b007e1e4c50389cb046e28ac208841f13da048c62d81a71e3928ae50389cb083200f401f9196940f109c3aa49ff807a00ec01f80411e3a15bc7a549f785624a3c1b3926704d61f14b4b91ec93cb2b6c8bc49e38d162a5a4bdc427264124be31d92d490931074424492b83be075c83349279f46076c7c3480da112517c83245858b0a472c4064923aa9a289a44dc79b27b12036406897b054e00ec01f833b05de1c2c513480d901a161415d89d700ea01cc01e8017007e010403b80791a264adcbbd8703144d20367478585a84616141b883d112451616406942313ee275c1ab889b15b22b844eb84110f1e1c042148aab2eee25ec37b858515025dac55f489ba84620343aa89f7113600f4bbb90309247275c1af8f4c913710443aa884913ae104c4bd488388ee485240dc2c31295205e4f2870113e52036a1182b1230a2b82349c39f11ad0fd631d881b10a64d12018c81707ea021c00c85e52c2a585c349814b1106203401885d510a2123c9098a64806317940a5880d0062087410481970b7e052c00c803f0082484c247944d0ee6599ca5d86d90dda199cb7d83430d89220e34985e5102e032c8d783f5010e00c4b0a96171106599c0cb4883899e065a417c03f00821c0c4174851a97609ac3ee83b8901b1f1c0a585a92f7a1e1ca264693902e0fd404380410bca4dbc441880d0d26214453c88611521214601d80412f1a179c517886114651a4e51385e7140e280c34989fa901b0fd4043881710a2220c00c85e526de20345138a0f0bce280c4fd97fd01961244a5d826b0d061b14b4b831b1d1e0a6415382b1064e269c4aa889313b920361fa808710a2220c00c85e526de2034b58848d0d7e226c49189270bce28dc3428a38924f2b2c3428abe924700f40208923148a2afc23b90450ade4502491c03b0082179c51784c909d21c1c520489ba56e179c51a480d902e0fd404380190bca13145d3826b101a5a5a441c88313fd224ea1a84131671220e01d804114921324274870714b921461fa80870e0229741fa80870e02205c00c85e51106) (ReplayFast.packedGroup 6 0x20ba2b6c04100760df42758a1a89df1ed4c03977a898300fc020807700f2226c38286c30cc5118e19496b480d301d40348ae1108e552c300860d0c26464a206c9b9098201a44eb84630819130603487c113ad10364d8803112fe01a44eb80730026006403c9361192203444d6929f091a24649ab89c286fb55541bcc06900ea2b8215cc37513c501d603a82b90f321c0403b8079262a4a7c35f92e480eb0de403a808a86f71a44601437994da28bc50f407580d20de4491807486f301d4b8f954d14050b06047950e80eb0b04380806900ee01d40398079256e5c7c53342c180d200c4160899f2e3e2622160c2c100d22b64b8f8a6c85830b0415cc2b900d228bc53c42c18e0200c4039803d007601dc03c82c10856542c1c686c506a6286c34889550652109c80f8f55036e440a1bac6910d0e2aba160c2c106ea01dc03c87010d8a00c4039803d00261efc9b285fd01a220541bc8a1b081a27eca4b86911f0202e448f43798dc21b4c4dd4375ae3e292403c80750ba201dc38082c10d8a16d41ba8707008200ec27486e12d510dd601e8a1b081a1a4482742c1ae3e4c3c50142b980d2289a114c7290a6617d4a9740db886223b2034c22905722a0406d839d139610a438495bf055627b420a837504520ae454080db08521c24adf82ab13da10c43808aa100d21a5c37986e305324a9c193839d13961c841fa88ed0f4e1ebc43e973715650ae606d839d045201a41ba837d09820b044b982b906f2107c4a883f50f62256c660896286f31e643fc870712a90ae61bc80db058225cc1ba8069073a0df4260837b05710de61ba8069073a0df41bc84c085830dd4034839d06fa13041148a2b058113064e3832912950df60348073006201dc1a9803d00764084182c1b91ead0b06039803100ee0d4c380803d007600fc54d8969137a0ca486f90211eae13bc1bf910521fa10ec0d590c281b708a406d841f05821c2451a42c1858208a406d841f00ee01a403c87010f921b143d4839d06ea1c840188073007e0d4c1be84c112d226f4182841921b50c1606d822906ea1c841ce87a900ee01a403c87010f921b1420f82c100e600c41a9837d098226f43c88969007a0104277901b1d720c1488044ef807a00ec16183811e3d130601d803f0f1a1bcc34890dd2a4a3d54881837b10350df60348229083e0e741be42c18452036c20f8069073a0c9c4c682c106fb271c4b782290e0201a45038a9a858308a4193898d01b6107c03b806900f21c043e486c5073a0dd41948a5d129651541608435122606244af42c18d221e343d4803f00825ae443b837b21cd036e03b806900f208a438087c90d8a1ea41ce8375007a00fc16080db064e0ca44c68a5d12a2252c3c6869108620fd4b5b837b06fa4052160c7a900d20dd44f38319138d036e11487010f520e741ba82c10852036c40b89bd063310541fa40db80ee01a403c82290e021f2436287a906ea1c8401e878d0de61a44a79873f2a4a10c446f89a3113e036c32642c180d20dd4018807300ee0d4c1608a5d06322542160c07700d201e411487010f921b141ba82c1102e26f4218884e858300fc34894f321ba10c411b89a284530e744e882c1045201a40188073007e01dc260835321bd13062608ad3058201a456283750e4200ec01f80410eaa206433c8aa712161c1445c86630d061d0c2939537144a27cc272896d2e5d1306114803d007e13042b6901689830dd40398069006201dc26083530eaa2b1444d8aa70de60b0439087bb2a6e27cc15083f511da1d943b187af10fa233c46d8ab92e6e243c3a0872f233213bc520456d86fa0ae61ee82b889830b04114803f21bd0b061148069158a0dd43908327065225dc9538411083a27cc21882a106ae0fd43b1875d10ca3012114c069158a0dd401e8229064e0ca44bb92a7083a10944f989d10862048c81e422985820dd4260897704520a842b6422980d22b1411484c112ee226c55386f3007a010433387d111b62914324904107020dfc893843922351f461ba872107ba54dc4f984310ec60dec15c466780d22b1411484c112ee226c55386f306ea1c8401e803f0082408495387d10702107439f89f311b610c43b144c1845208dc51c4229807a00ec569866720423d5c1148977058644141ce89d106fe130487e422995a64a9c4b682288ccf01a45628375006201cc03b83530cce2064553466780e601a4018807706a61ea45628375007e010438293db0cce198c4e8878b0d0654dc4f9843107ea0decb5b4819a9e61d56218856daa6e27ca2b3c08f23450b061ce89d0845310744f94069807a00ec034822905820e744e88567057e2d322b3c2c1073a0de44e842c1845201a41ba803b071a0b042b382bf1eb6107c3aa82370ada205a3aac3750076268c2b6c4311ec1159e034822905820e341ba803f21ca107c1bc89a3086243a21bcc03f007a048c80b42c1807600fc16042b9807a00fc8708381204908a615c84112ab60ae420882290eaa2742114c2b900d20dc411442b986ea1ce40188017007e010403b839d057227441bc89ff154e2b4c37c88490cc61ea43c8866704da1a0c3b5877307ea27cc1dd83c509821f3c4788903080224eca9f8a72898300f4091843920410fd61ab949886f30ae41ce89d100d200fc11b837921be10f440c4379807e439215cc39d00d2))) (q (ReplayFast.packedGroup 6 0x1c0c3a54013a872494c145826909161f1439786810b661694815814902d625bc00985248ce7052c33989a30b5d23deace946d1e49231e10c8215010d21be194971090b702c40598023288120c63da87e28e3703ec2a546b59e5a3db42bd8f668ca7024c0c7421b896a152a10bc2170436021a02dd171248248e2001c9310ca6000c42d8aa50f36016c56f951b0f6a238c51f8939259a1c6c2d885bf14b6155423b85e900ba37f202dc85b1262194c0018aa500b6296c41886cf0d061ad42d88555118e21bc51f48c78e3211dc2f38dfc90df24444c88221139618d42fa8a7090db03e41a948319262194c42d80032ff22a92327d3710ae10e1e35695e684af1eec1ee87e30ee61f9c10e92f32fe6270c31b405d8d064b9202dc5bf0f721e6c96640039262194c42d8a2311ee0bdc8e58d9b15be2b0c3d786f30c9e22f446388a510da490c12a800300b6017401b803507ba52fc12b948f139e20c41aa879510de0f341c348f7933229c4a968a5b12922b7c47b89392ea608742fc89f12d3e253c2188fc3147d23de4a48adf2a5a296c48888f7121620144a785f5147e418c8b88ac30d060f744d8494f9212228c48592df006e00e401a93c90ee2154c3bc87930ae24eec32849498bee501242dc93115a2194e01980370072194c9cf8a9f143a542c91b889d1392104420f897122f227ac37b88c7053a216a329ca812a9a1e6401a939f189228dcbd5918d0de2104420f865313b62694506896b1431194e01b80351292259c4a7879506ae29fc329496b8d0a0d5c48f464f806e00e4342864e92632adc5099237113a25ac5348ab714fa00d4a85841f13822c249cf96a3152a24c40be87d08ca700dc01c87950ca50e261c482c9a6260b22513c1d902aa248cb1591de8027004c6b84a2580263b120c2c0130309287e0098cba918b004c46248418026210250dc013162d16ce00985b28eb7004c3ad4a1580265f7a1f2c01307c9283e009940e9417004c6264a07802655a2501c013293927fe00996c293f7004c9a949f380265b624f6c0132e75279e009927c90f3004c43c49e380264b6a4eec013201d275e009900a93a3004cb4349cb8026580a4e3c013229d270e009904c937b004c7e549bb8026557a4dcc0131c6526d600995509363004caac49ad8026524a4d3c0132901268e0099350933f004c9b9499b80264cf24c9c0132671264600992d8931b004c71b498980264b1a46cc01311b1260e009932a92ff004c9504977802645aa4b9c013255d25be009925692db004c9274969802649224b1c013247d257e009916892b7004c8ea402f802600ba043c013010d255600991c492a31fd43f98192929715742ab84948e6b1cd4396826c8487508c1214945802612ec94d493ba6be078c0e890689247055409a46958dee1a52424c08f10911d560878754923f1bdc60b49198efe080a449c29d1125244e0b390e291031c7c44047d188261f4216bc31305ad238e3da8c9091b71f04b3447bd86be1ef2461c36b2f1d22b60478fe09137023c7bc43a3811e0e8a1d4c08f07510e9604783a48f4b023c3d2488b808a420243bc1f32add214e3048c6c909f0cfc130831a8d2b1e4434a484986be56d2417c6fd2da5206e3948fd290331e549834817811e2dba40ac43518c51fa63cb945a8fa31e5462d47a38f625eb23b2c7a320dd00160ab80048ec7004c25f8295258d1d7613f82128eab05b409393eb031d1d0e22a96388cb3023c32c470585b24dfa380c1e502a2041c2bf800b2b451b1636290cd21ae07a47d246c58d8a44f40e88fd68d8b07540e98fc88ccf4644a5846138026063437084cf2f2d183600997b925210fe60be83f88adb1e640368051009a01c43b58771115913be2778a928a771dac3b885aa8a2b014402685570f7216aa277c31f151e553450544c180a201342ab915e88f307440e68f8e881b012c0268fd7262e42021efd3c92ace1324a9693af255212bc25891e509d618c4385939485cb14b49bb85232d0a49ea168c2d105ca0e9e28c85150ddd0e7604783a687034b0c28c8fae86fb1a9c46140bd802658b2005c82b111602f40058478848f04a4015807d010a091c9cd974486f30f7ca474375ad1a02bc17095fa85e701fc03e86c2858b0ee4a0c83bc8573179c2f68b24840705c410140798bce34da03bc0990fd101d637a829b06520b12039d03103563d6a034c0270056065a020c0932e36528201fc157026d00f6158831c8077004c04392b1052a1f82018c6f90d5a594a00cc6fd0e4a14ec00bc6a50ea1004e1ce8012802b1b4c37182f280270de403a80310076005c00a80131335005e01f80410cca5aac33140138076005c03b803106f24a7c1368019002500ee1bc929f06fa005c020807700f21afc36184c109dd006689f830321f500561bc929f002a0df415c803b00322acc3428aa0803300641bc403b942a1a145074013802601cc018806901a23f1c00b807700620de494f826d002601cc03480d1081a00f401f8fab1f4e3e0417e838106fe3ec47de84391f6900561be80150c1a2a6c1bc929f06ea1a5c50d8019807601046629576802b0df4306801700260054034801914760de403b80790ada4a7c24786bf155e184c27e8a548c2700f401d84771eca06e4822456d86fa01a403980790a9e15b2306c37d14360de403b8079253e) (q (ReplayFast.packedGroup 6 0x29b4324892694db3e4c82c81e5211d1c0624d84f30e0129ae64e84f709e63f3a520cf8309ea411a4d5d1c9297a07e4162495783fa267c18d492b8b8e2b2a465c1bd1e8d22860d2900490cb023c32087c5295902f60b980ff01790e3e047838e862f4b0c3118317101d0b4e169822d0495215e37286dd0a3d214626e80fb096a05b481a968d2b5a021c013824527e50b2e1159201009e12e432d91eb059625a4b054169822a05a2412d4dd2aa5193e0ba85cc8c930714495448d81022e52164c85f1941017602e95770da65eaa02ed18f083e0174aa68c8b2a9a0b242aa805d13561e5c56383dd14da463c20f841115021e643f787eb0f6212343fb939f0daa193c42b8b6b13be3204324863b08c622f45e8882506aa50843dd85c70b9248141de8acb0299193e9cf889f0c932dac5698c80891b553402e8a72859355348c7841f00ba29b463d405d9356048c5638a6d231e10443cc835726da123437a829d273e017466f82370fa2303c0d382c880bb4e7c3cc918f08222b1c4d5936d153e123437a87970aaa1ec402e8ced0f762b0a02ecac7153e1c4c2468ac90f6215543cc87f70db24e7c37a885126da26ac1ab81230f2e0f748c78411150201742fc85db0ef24d6c5618aa514222902246c79926da29b45408b7915022b3454f87b10aaa1e64428936d13560d5c3f681230f2e0f748c78411150218ec323892f104a239c48488651142232c607823516f6123434186490c9d12368c7841f2e7a1e643fb86db0da62a049b689570f620f745368a3715b61f8c9ad93910b9229ac355899104422b845bb848d0bce50044e0826b16ad2b862fa8adf952218d2535c95714d61afc8c585f52eba0a2c3c3855f00ee08cc0174adb8ef21edc8c58a6a953f1e649b68a8117121e649b689ab158e0f748c7841115be2a7c9cf879926da342254fc55506ae048c3cb891f15b61a0c54f8d1095bf1e649b68a6d19d12b6e31d83570fda1eccb8c87cc95870d5c3f68ac29357463c213879913564db461e49ab958e1c4c3cc83dd0f7629b48c78427083e2a043fb939f0e0e2a949728c311866307c5af8c2f13562b245208af890a350841ee87bb272229b42e6816b02ea1e649728a37010246ec54092f306a64e7c4284ad9a7ba460c4724ad3a86a1f343418a9f16112b369cf8194959717244cf922695931ec42f591bc948308742fc8a1b0892290431a4ac7a31e109c51b8ac72a9a30da563ca370f322b1c3fb939f0e0e340a563cac706ae463c2088a3715021e6497286830246247caa68b82958f1e6451b918f083e4db46424ac38c762b0a562cfeb211206ac7994ac3904a485a55fc1a103363fea55cc21502f12ade32d951495672acc79381a51e6d2ace0d381b91fe12abe07880f308912aae026804f07712a9eab5820f041203c40434aa5a31e109c54082532a2a0fb49ad405d80ba2c52536d54d231e107c5368cc118fd29b6660918f084e29b4aa68c3294db553467581232a9a29b43cc97b722fe1fdc9cf8cf70db21f44b33817b0145017602e891e9547013c145808694db3304aa68a6c95434f946074a9f8f6e4d6a3aec15f0eb92a6e09187d0952f03cc2234a9583e6111a548c5350a62021a545c6d90da6012c028852493cb104c4f24a8780fe02141a94a7fa14242d439d90be94fb079c8304a79a73e3202539c799234e31fa538d39f1a1129b65408b7c93cb0d5c705950d0d0621f443d87e725be219c1e289e494d72ddc5c0917116f129a60b582c494cf5854b0b819694cb417c0e58f9894bb021404085cc94b74afc6ba44a58c92129434d4a55978a10d457b4a49885e2f3a428c3b910a20a2c35f4a41ad8e40fa51ac2150432287a304d5b30eb506565da8ba5032a2edc3048b7118922d8c5cd8123146a2bacb518b7e946b05f4219903d2b3642b2471c21d10bb109c1f9475ba97e47ac51c436386c60932387c221043e1c3c50f85c70c5a1d6a387c221043e26ec50f85432ac106560ca8b710c131fec5da4195a53e2ebcaaa8bb1284652f40ca8bb30d761a2c3048605174918265ad8aeb085e44fa0cac7c1101e1b74a5e87f107ba182412a83bb07721dcc3f192e5146a583414a81948c131f044078733171e1c3c94f8baf28462d6c3048aeb11c62e92304c2a1297a10bc05c830d10ba23344688b970c122e6a1fec2a108620ff251fc47701723f0251dc60f140d28e61af83d707391f3634294348aeb1eb446688b7283e19b42ba87cc86df0dbc0c08408864b1cc4158826b251e27dcb778099064928d63da92f7253e36143f04a3381064f7a517c291052e0e72133cba70dda25bc1339696945b1a0455a4a2b86ae24ba3c9c5b325e50ace13582b285531e4c3cb8c66847f0aa411f4a238bc2044c0954a1d8066038c4114a198aae181c0094a138b6a01e2309c2b1251e137c3094a0d8c7e1e6c3c449f186be0e8a4f5c1712945276e0fc8164939313dc05f42b38e5e521424380cb064a0acc1578a03005e0514a2649c1886251824ccc7b70d3e25c63cd87e08b031edc52686a308e21f7c2d8858090d71c64435496b88b20b924b3c1631039253e142976692930ca44494911afe646c40638a028e97117c501467384ca1a9c97545b3afe625ca268c7c50e5e1a04929848b287209a4145867300261dfc4d184d1278e149425e80f50136021c04e94c9265e) (ReplayFast.packedGroup 6 0x7a488346c3958630ca22ad12314da31b47fa438f87ae28e41c784552b7252944b8461da376348a211cb7d20c1022621195d30111184665c90c888471ce42118611253e1b0a308c0890c3a18442118bb524d1184630886270c5217dc64180890c3a024c0c9819102363304bda93d2998330cc65dc1af062d2b8657090d89907108c30285ca95872e5c0d583168c3b2b0c308c5cb0847022430885f70c0a064c044861d0126184431386050bee1ed43f88c830fb6108c60296f899070224afc87b528b131960da903096b706ec8644423811218442fb861d2b76108c679461d8c22189cabb86d32f5649ec30e49bf8ede26fc3f04a33946611124b1d29f1906258a519d7b50891184652e929f011257e4519460196b6434a044c6110c0a31940b886270c5218040448cbb1982526cb4e84ea998305944068739253e1b0c0b885d126b212dca0484ff217e067c86c4cbb8fe21ed4abb86dd040532460dd8c17034a421a632c61117ef18a4450cc911142067c7fa44c789d61c1c9cf84e7098e11aa561c6290911184630887392376348c5fb85cb25a2464a308c5cb07ba184230cc70b05aa1bba0adc15102b641b2308c6190b9629743088a5d18fd18662e587b50112472463286190b961ed44078cbb15865c5265dc5cb0f6a203c102816b0b9a12dcb8a4c658112172c3da8a5d253e203ca6984b718ca1732650cdf31bed1a263448e7899273a4c0cf8e70992306bc450c8a12125047e02594db0122047a642c1a103463d6a63fd29f12c50bc638582f098db06ac79d4c6582d605dc4b14c63a10641ac39d907a98b71cec89f4b4995460ee2539d04b034a42d2519c3dd12c518463da95dd0052045c1ee8a7281130224b56861d0b96184404494288c2318a42e5946f00ba18446794665ab5a266cb8b45d381f200ea044c089146605c42e985cb0ba218043028629275a12fc25b81650e5a4d64094808f0736008c3329293101a13fc5a4819f03663ce25dbcb63212641a40ec90cc972f3d5c7b8873b1ed1258ea11896296c72d8c85681cd20c12d8e0e393a494e7090c1dd4317862e4082519c0890ba6172c314872d0911174e04485cb0bee33cc044939f0e72174c5d9943714fe172c314819f1865174e25d86271466174a18bd0570e76412a0e2c1c51f91022618b80890e721ed43f8820308722b3a044c3170f6a1fc4044862714e65eac36a820294e71ce42a38bf71ae5022618b80890bee1ed43f881712c0e1b54bd58cf281130c5c3da87f114ba0224101431780ba0c5a4d5d0210ade4422403c99b08591cb616e9716862f0c5c30ec5f719e50c5e3968c5b062d0e8625d855081131ce4320863f1ac6022218bc72d0c3a1ed44d583a1062e1874589880f101a1b840b5880687431cb430e89ab25220e8439c8547176d0e861d08a730fae2e5a539cb130912526c53981af16c50e8639c8547074126ae3da864f097e10ec3f0880f0ee21b842f0472d8f6a1ce48e486110c0a29748dd872d06a610a46b9472da5e618143da880f0e5a297421d89aa98b72fdc8c94bb798b62edc7ff4c5b835e067c7f64c4d8d56021a5dbc1af176d30ce8e990c2982f06bc0da819f1fd1303618983b8968706444b78b42980f13ac25b8c02980b5a645bb4c0389d6009c26593d696e706d45b94bdd835206f47974b778daa1b94270436386c60e921d0cfe70e762dda1b1c36307412f3e1af83a4978b55fc9d883ba977f12dc5838192823f1e143c1811e976f06948454043808a010a5d9c08517652ed603f807b0ba11b0e25f86c3176702042e8473584561cd25d8c2df25f92e5e0b58b9696e706cc0cf8f30848b09145b9419d833a2ebe73f81a91c9d2e9ea538856974b009412742cf859e0b843774b9b8daa1b9c1784b978fe205343e094dc91e759cc057407380e62e5c0dd81bd1e35239e3c888e711e501ce0da8072972f3cf40dc8ff8972b1a443458d0096ef2ddc0d7819f1fe52dde5bb81a521212e3e2588492971b0d7c1ce4b838de61e34a7b94128e231c4c3884b8185ce59625b9c6d92ed123565b997211b5d0eb61d687890dce2352021c04900852d164b7851a806f00d401b80331e392d0e04c852089ff13fc5a2868b1685235619088d48c33571430c95a8901b20345b144ff8d2213fa3e9c6db0fa5258e3e082c4823f047c4b14b7f83a63e125bbcb771ffd2df60e681cf21552dde7fb873b20052dc60278287010d2bde7d990a103ae41aa0e5d0c31f66072c835493b92763f2486681cb20e929ce5398af695a70a0c5694b4d969a05021c0d1c91022203c369838094e729cc0e281c31ee529ce7ee81d71eed20364068a7303a207347c24b6f851a0a4c1d04b63a1263e940eb906894c31eec5304b5b9fa2072c83d4b57809603bc0434b4d8d165f8259cc6d70dd2139a58bc1551fc52bde7ba8fe503963f6a575c49b22a1010e0218f8c8273041c09c4ae1a106072c7ec4adb83ea4832176c04905d92b4e25595b0959b0bf41808f7a944f042c513439fa5ce0d0c1cf4ac78f021dd41de4ac382ea528a552c5af07b2210254fc7f10fe6187a540c6d50dca13921c9c08f07261e224fdc36713f5224e2148d6a90330d5c2098893171a2062539d05b2112072c7cb480d901a07740e381d91f0d203640681c503863e2a536c19b03323ca2324c9270c92070c0e48f8e924f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16463eb859088f74d8c979438f8eae1ee4101838f2e290bbe012847a81571bfc3568a1f0a8202acb6894d30dc6576c17745918f7259fc2c6919e8a4b01741d0c03b1b490cce02e8dac84772a3c50f403b847600ec39c8439159e18fc3208739169a3162080c6f32a49028eadc9714807700ec11d843d084e51c424497b5114100ee660823b087a10e401d872d02022abc19983a126fa4d2c0518d728743149424481712b6652a41044101847600ec396843d02020e842c887bf0c421fcc10184888f7f5edc6b943a18d8a2cfa080c525047610f46ea403b847610e401d8101155e0ccc43884b70f7e54d429283a08f7f1efca4d84ea8f7f08ec21c843d0f7d21c611d803b020221c4949949b180521c6292823b087210f408087bf955e1efc0fe8c0d2f851efea9c8d728b3356cc450450f838e44f2199c7f10f7e525c1c04101847610f401d81010b220ccc3f8880f0a1e080c450450f8dc21b4cbda84e6866708ec21e850f2f6a0cca287c1010a1e37cc310450f8b2608ec21e82052ba608ec21e97b509110c46a77842c8203326c6b9403b8e7208ec25d8871298a10f4188803b0a1e017420f85d50102040430a8607032504063f784c52d1604040c9450f84761ce425d8cc110e10406080820d0a1e032c5d88352807708ec0b584bb020217540b58b71009a166421c803b09ff1dcc1dd43118e7208ec25d8871087a531426281011c2e38543f7939f2a9a37dca858707113a50e42ea9471091a1cdc18885471b7e203427f4e1784761ce425d94c502d63854aa685d49c2b08ec25d873910e246246b94e0f83be3e82706d0f905fa0c047d64b7f83ce07a47c84a65a07a3d840d090ac924f249c53281d903ba3e42532cf9d03c64182493cfc920ea075c856447d889e126423e46498c92249c53281cf16fd3786262934a9023164c40844ff89fe378486c4e09834229fa701d4c716a537867b881ab20ad29b66d68cb718c249fc6cf423b9bc208ec53684bf2c9137ee7b481b9209529b611d8de11bf65a4a3edc7db14d9380607b8ed09bff39cc0f08ee4997756cc2444a6b9e763cb40ec8f608fb729acc00423b9bc208ecb078ed11bfe38046f08c330fb605c465d47db9866583c3ed8cba9c0337fc6f0960f04763b445cb81b3186537fe6f084bb0baa05d46fdc177089137e608a94649bef4e7cb9f4df38aae46726f6d50b28e137a602e80949bcf280c1de4ddf9f123e7a4dfc777137d19260bd86489393037c4e4486f8dea21ba0f6c3d903d932e607b8cb8974f2e9c6ef413982a204e26f2c16d22991cf6394873c92331de448c4735850a1cd2659d36d1965378e3c694889a5f441c85081e12221316e62d8e94998345fc6b94c5b98b607240ea8e6298b73b840e38e6c8fb751c421290268c3301746b9458998b644e22a3d5fb0c310e862c4919d0c4108ee11d8ebb047610ec11d817707425a4c2ea84bb19810e8611d83a10096170c3ee895501de03d436143a1847610ec1d085470fb608ec0bb85d5096e583c6df8093294249a447984c91a5d1f6e1d0823b0fba33022a3c3a1047605dc2a396931ae9151e1d0823b0fba35d21d0c739047605dc25d85d507423754292c60b1ae50e863ed87f72a9a1b4c36c85470c2a37e4292423b9bc634ec3f7823b00ba583c22481750baa10a425d84b727964734a36971509961c1c377423b847647fc6b983a1084e51c21d0c3a11bc708ec8ff8d7287430e8439c939f00ba5cfc6ba43a18e72112407f83a1097605d42ea954d0a3936fe1028593041508ee11d81f3089123163b597be905b2a8c18e454da0aa36fc88f423b905a182c64d823b10d2112211dc82d22fe1ce43058c9b0a8e599c36c85570306574c11d854d0fee0ccc3b581f102ea56942d7454d8a3a122211dd6670dda1b6430596c12f9e155c2e185c509821ee4bd589ff118a10b4177823b0a9a021a416cde12c1e20b49348d2f913a35ca416cde12c1e20b430a833302ea17540388085142920b639c8de11ae64e7cb9f95d31a5e35d2199d5d3091102fe06e80bf105a0cca6f0c05d012a4bca6efc6e50dba14826edc773244906163fa8403030a1e226eccf1303723dda6eac14b0419374e17f8f4e9ba352842444dcfa1ae06cc7b74dc9aeba4d2c2ef4dc3897e1f542e84dbf86fe43c230cc619239936be26296729053457441491109b4f1e043c282029b0b40f40d290ac898f4e7c25b84c72f4135d618b81b9172d35c682a81b91edd3436a7e864c998b06bc6864b95972a3312605d49b2b8a5884af484c5181535ae91992351489358632186410dca1b74c074a83ac422a0caf44c919922067c0d98f369923423c0d38f44982f35846488c1703523f926b0cc91182e3fe26afcd5f211e06948004d5f833e06bc7f84d5d96ee080c36b86e909c135168d693cb24c1348e0da819f1cbd34469bf80729a1b06cc7914d098f620fd23a0d4eb0e8133fe37986f5032933de012823122f933ae8d693cb081533867cd82ff2131108e211909320d2076c86b4ccb81ea4e4a211c423038607248404cc59a1a341265cd59329a132765cb81a714fd320e1f3844a94d7074c0e78f9089f329ac27c8c9c98cb1dcc1df4b5b96b631948024b5b835e2d6a636ccb7082a31825bec0df01d63eca561c317034a29fa536d06921ae07947d24089811252f24b8cfb32222) (ReplayFast.packedGroup 6 0x46c442789e70d6626d24f3cd950d7e256c25e8522936b267c0438219088d23b63dd87e5018e23b4a7f913306be59a474c822b2b660e72476c38f0fcb0f7455587e511da374ca5d9167027e1aa4355895b0432279a476cd5907ba1edc47689578822397a476c0c707ba26d452d8ac50fca031c1ee94f10bba35ca3f2c3dd0fca52ec35488ec8fcb35645408e31018e0f744da89570fca2b163418da5181232dc67f8dad17561ec421883291ad51f963db80c7188253fc3f2842d2b365f024abce3102f630244ab8cb695030f743db89eb18da296e3db83dd13d6302465b8dad1a1231824f5c425109126d63db879b2a21255e6d68f6b235123b65558dd304d604fc4ab4871812e138230ec8710ead031e06385ca89cb4334892819f035e06cc856903d1ec257f45194187868e287cbb640c7830e017406343119c3a39fa063d1bb184a031c188808f25ca0d7c9918a1e86230c4472c842d28510cf6395833d2d9d11063d887af1aa50c4652d80c6830f061c72c805728e22282063c05d1ae6110418884c9018e30940c389b4888301742208311018e183c30e87f32376061c72c84e5158a27ac0b88129204e2a040898e4289cb51c42168c16847710c411d88ec88830c4438584c9018e183c30e8e59158a27ac0b89471025213949ed83e7084a00a41b283a328ee1102562c1871cb2228255fc0b314d351c42444311830e39648dd88a102e204a401180af114d098e13194d6830f1864ae991bb184a031cafc8e590c1e06240c385d914d228dc55f834b0622344255fc4490b222552534c05d2ba646ec5349269062201ca534c61d2376309467e870b2ce65e4425b895514650ff61fe8fc294b7396497c49b99382460c71040c7a80a031a488ce8d1c5206ac6f54199958a2afc79f81991e411f56be283fda3060ff21b6ca5b225d0c0607c82d91b61031e72c96f71cde031c3ea84bf0fba0a5418083430d4629a44b94301818e1f7473787d5060239640b5820900f6111414a96f706da5b241a9841d12221e84af2806886db39641048c0d04190c0606382b5897e1732119c2b506da08ca063ce5906020f743dd8e6b210a0c0472c89b90416031c7378209028a0f743dd8e6b02521114056848893730c0472c83dd0f7639ac4dc8e6d0ac539aeb7b80811cd526e63dd83dd060239644dc80690a8239b68dd8a5d03fa210429149b986020f74bad84cf2376297473685cc86030f744dc8e6f1cb2082cae6923d041205ac3dd805d088a1f8472e8a6123e610b42ee82dd14b60c024dcc05d137235ca606c099181926e63dd8e592dee1fcc4dc82031ceb28cc2444c0d81e607f460680d09cdf0f7473746e98dbe1ba428d4e6f9cb211222a0d6f70a8139ae0b596c91cd539b64208ba90a463104b3a8dd49cd705ac48882c5090e3102734c4b7099259ca733c57f2251399613296009cc71b6437087509cc31dec3f04e5f909231b272cce590a3939763b887790fc116262c491069c130c5c7048b969cb301742e542fd85fa3d4272bc7f30db21b84264971c9cab2aac6f344b38966577c55147e5a2da527c3f249b5936a1782725ce4b1c9207647c746b18d621abc043450f8a1e435a729c4b508a5392e0ee8e489a6b34d45804e499f8a42ac0eb90729c8f1a8c74c4e458a3659c42914e438f7636fa632c7bb18ca1f8a720c4b915450d7672081c706b9390685581d11f3138f68498fa503ba43326add13d039a420269acaed08262c325a0cb211ab62d042f48d349c6f01746874b5996b2200a719c35f2b660e92718cbab082e32da717cf3d034e421a515c6831455232e4658f5b03664322715cbab08323182712c56f20a138862189318919706d44654e198e0e5e4270bc76b277d385620a8c949bef03eca504df38f7628326eac7bb0589374e13583b8893f127c8a44dbf811e52b2569c16315a536ae1e888489b430d2c6414cc1896a12bc22d4c5dab3601ca297c52f161a10d45f1452f886614ba515c7a929da1f3a252cda117c50fae3f68a2a86670fac199427d84fa1292601c28110452d3623b8d82959b3e8c0f1906694db30642188ccc92c71b643708756912f57a4058968d012e1482073c7a9241503061a580c101cd0c0644b90011e8a068484742fd92c629b417e83011e2929b66e98f1692c7258c0d08a6d05fa0c047ca4a6d9f2e0bfc84b4963959a406417f8f7c912f225c7f8819b1e4d225e0d581991e6d21c6392882d8b22473a27dc6dd0daa13ec3a84811af6631823dfc7272d9d039e1538a850e5620b2070c0e701c23d4a2c8c4bf09761d62292c3d908910e866648c6f07ea3052055c05d0a4a1ee405583a11b461b943c28d73077e164c98f43a18fba36aa055c05d0b86171405585910741138e46784e28e97012c02885228e5b09a4017459188720d365558972868f0d1c1a680868a831d2c1de40c18e560304a0b447b8dfa5b92199c3e9010d02ae05587b906660f74972954f0ee63172199c7b90fba20444b140ab8a4a02ac2e283330eb2030c23d43338b2202ae055805d19f908ee8c189c08157149437e900706661ee402e85c50b8608ec2128a8f01561d647118a850a8225543f087711ae6176cb338df318c232dc59f8c091b3e17940bd83570f5e225a1c7ca6d181108ee29287b900ba10b404783e70fc21bf495d838f0b8a08ea1c7c541071d)) (q (ReplayFast.packedGroup 6 0x22a44858805011e10c4a3a876714c2160434191711b05090610e84e48427087416383dd25e617242e3834c813f084c04f40e188ee1c3204fc09f0482346a04fc37d192a327c2f3821d0bf2027c0708b090faa49d21bec24119ce08742fc809f01c21f541be85e707ea44d41ef8477082210541f98c6a87eb10c4ba7915487bf179c86591352e9e067c076437d99b209062fc821d1a3d08fe1ed89e284271cac2fc821d19f20d0c8da96f7027f087429283d107b610b44f196d081db10c41fe40e1843a038403d813f2f85038639287c50d0219cc9d589e30c6d035e043897306f9027e1a4809e814f47942494003818e5fec00180d7018e353c04f8a5f19ce27b401297f10ef217e410e87a104be21e43188bb51cd21742001c0d7000637146a18dcb1b1e23048ab8dcc80b71824ad982408007035c00180c71b0e34fc6de84770bce2042001c0d7018e1b3c0018c9516120fd46664003818e035c36780031a56360c02d868b1b15000e06380d70e221b3c2bb80a7043a11dc2f385f90f62070491c805b0ce2242c484868311aa1a2c347868d008e095442c88a900062b5c68c97f113da0f7c38187710f0e08fc8678661242a2f040da8161042608d414e97a4814f1c442bb85e71b820be448488b7115224344988abb0bf21ec410e857d06e20f442aa870d2f324884b8384730262235414192ab041a0824124881d016a57a46068bb90a52038419880a701d915f610e85e705f2242445485f90f621fac63583570f221554bcc812311d204c4713959b041115de6a08d390d1619b42bb82f9121222dc91045778c7a1a2c3d887eb0afa15dc4738c450f1e0ab412a91330ef25fc466c48e786ae239a336c68b0f6219b440288f924411b3e388809f0d9d23b610e94288d9f4b3c3d88803121620146958d8300b6418c34186cf1af9230606b809f018d20462fc821d0faa45521a0c7bb043a0f74a1492f315560cfc1a0833b13224fd421647d5971e125435e84931296330431b409f8f7617e410e83dd28524bccb7b82570b92171c565809f100d035e06380d71a9e1f1452f85f9043a339cbf889ed07be1e1c3d0825f04d20eec43c97410cfd035e06b80c68d9b05ec4dc46c7a59e31541d08bfe8d33179c11d40d78692035c34c8ae30f8a44cc13486cd1b1d1a6634c8c95199233342f387c52cd20be4098890911525e6234cc7b1043a1a643639239121222a42f387c52cd21c5609897988d9b17e450d46c79a7e1f1489983d10e2609541358bef086248c4485885f2446230419391ab17211a663d8821d0d2e350438985e724721f14b34913307a2242c483825504d6217c8c08c1914da0a8448092231b1602d419385f92422082a06bc34901ae350c66888fd18ee372c6e694831d961eb46c785b50aaa1c541ab87ed1bc636ec34c887b11be1b34bf183ff183a0a6436392988d9b17e40bd95671a351a662da85551146219c45b8571181e488422e82350d065d8468d40d78692035c64a8cc9185233342f387c5197e0be40918cbd121222a445b93b92f325c1c3698131078a4efc8d043a1882a08ea06bc7b106921f143ea85e724722424408869901ae4f9c1d0873127711a663d88c5506324ee43988bfe81af48e448488b71152179c3e2821d0bf21b344e789d327725e64386970724421cc4098815508e61a64be180d710391b362fc878f2472241c8c085e70f621fac10e841506ae51cc3668e8b033e0ffa408c7b10fd631cc6c58555082a0d5c3cb83190bf223a460c8ed92fba10b23eac7b10fd631146a08123082a0d5c3ea96b129765f740158683085a04b470d8ae88fab350ca4c8bee86931edc10e83dd28524bcc55589990c1210b41a4834513221f8c3f387730d520eecbf98b708c130f74a7789eb0c11031e71b80c689bf1cd41ce40c7818e59946b9444188621f52159c77b0fc5031e15987fb018e36b218fca2504b249bc66184de818f110406382c7063d1fa606f9297290d183eb8183c28883110430747938d2250d226fc4d509a6137a3a2c821138d137e26f802e8c1f0acc30783611ae5183e6ac8da5018e0acc3078e2b1ae631842aa831f0f2e2a3c3d887eb0d6628ec2f28b591216242442c88b910ce1d14be583550fd224bcb9c83c51b2e367c34f97708e8b2eac6048cfd00ea21bc23182350d065dbc6cb46b3831255ac5034685a25a41c42bc912e8c1f54dc159444180ba0c7a159ce3705650fd6345805a858f1eec1ee87e30fce2aac3b986b7146a1e4a159ccb70566031c6ac8dad063e0b1c18f87bb0f62302421897c5120e46049fa8c6d10210e3e3e2826b22650b1e1ee9309155628d43f342b39a1e36b46d282b308821acc2f280c70e26200c48588051b3e0b1c0479209297e1a0cbab42c785661acc6cf8d59088217943898803121622e440292df018e31b4630838f058e365c3cd94f500b634cc3078d72858f1a1483186f30f9a1cfc6998bab064e032c90f42b3996e369435980c7289e1c4c2f287c918da35645448a8d151e31843d883f5100630243a282b31b2e186c1638cfd23b62eaa337c7190cde1f962aa94b28d670f743dd89570f761acc06393f48d6723b43f28da51556031c6ac8dad196e31846cf87eb08820d5c31e86b324125dc43c5879b25ea365c12a85550d0a23d6a5988f48d67367c6d6868300b634cc97f80cb085a) (q (ReplayFast.packedGroup 6 0x220a0d0c1a1217109663b5877325ad006600c82578ff6000a11fc5e505f1032e0658b5a842f085c1998c28842f106420a8b748427229c0c1d59b091104fe3798d0c819702c4bd180b2803301d4423801880eb000ca488074814b1ca4af49331112d01d600c8003018e032c06380190006192ca9b96f5268204fc0c180a525ba01d2052c64b0306029203acd4f1b0e362c62a8bff1b062e843c8868b083221bc03a88df0ece15d2052d5372dea353c6c38d8b18aa2ffc5d087b10f220292065c9f7019504feb7a8d8e80eb0ca438b86f50f221eb4a92873f11be2374b9c885506e601d2052c3670c060874b7b87c504265fcc47c80a5117204fa0c1d5370c060874b7b818304ae4bcc10b92e30b8e0a1c16b826d1396148c01684908197180c10e96f704b2032c915873704ce0cfc8d884cd1522148210bc72f0f6e1a043018367042e4c8c11e8ade8427180c10e96f70e5e0d9c3e297f3014a1a0c3e783c507760ef413282690cee05140c0ca91168902963e2917318825804052848104ca06040a28aa6814b1f146209601090e1cb200cc0c72ff6000c06382bd003101863cb841907b5006610e801927fa5bd453b818319e6366c0524019adea353c6798d8f1a561c7c9678a7706ce45cca9b855500c2084c29e86fd1b1616d400c8d8308ee37f434187591cc655f427340198f8a006439285b32c6901862aa8c552a6e2e8420c8cf31b1e1ec4695871f26820184a9b8ba11b0e1bd462a879702462ffc14d917306ce087453b932325ea0f742b192f326b255fc16b957d050e21e411f90231c4e404c7bf904906e613c4a8e43898a7a1bf427342bd843a50ba11fc1ff08a9060e947856303fe0f744958256827f1a0c43740a5814a2e8420c8c54814b353c030cd871b1e1c4c69592391216242442c88051172228c5d08d8b18aa1bd48638d8300c22ffc158929880c31e4403a886f08c608d43418d7d0e06198c2aa845d0b6a048c2b8400380c2000c06388e300ba0294301821d2702227455f8632814b2ed49c74061818e5fec0528003018e018465685f92d16322a030c0c70006029409f805d00c2325c2fc968b18f5018611f87ef0bce155415e86fb03065a8c91b939f1a7632a44178ca30b6a1e74584872500c1060e2f38c7d0bf24024a918183011e04b44048c1e857b179c4f48ca70d2e17e4b608a1b004a280c91c8909115222dcbcc870d2e0e04c423b83c516121f14aa2423f991a17e4b458c78827f029400180c7027e0fcc656413f814a031c001813f0e720af411f83f3195216d403c834da73e328a15ec3df192d08fe39c83df191904feaa68c8b027e553463d954d0bce31f4bd587090db234ecaa687990fde17e480485db2b761de46b894df1b9d04feaa68c78814b031cbfd8003018e238c05240db8d222e0a052c0a501b604fc15e8c51136e08fa15ec0a501b604fc20a83570f2e048c449939f057a40446cd868319da247c5bd42bd86ae10545ce8d79053a1bdc11b87d1034e0e2211fc6fb202246d446b8297047d04fe052805d027d090682a856f228d04fe2fc821d07be3b7c8da40db814a04fc1f9805d043a224c9cf80da827f02941f9805d027e08744498241188e35345c9939f069a351a120d39f0aaa179c3d887ed048248dc9b684110ee61e2c292835707fa455c17c82bd12125f1c6bb452598a6284c62743fd973e35ec1edc63b046e2a82120c55518620d5c6788b7b0d2a33b209fc0a507e6017468e8893273e30fc2aa83571a522e2c34a8d2481b736346bf8c57069a2e8a052c0db0482029402e821d17f62fa49b6853d0ed61dcc31c97f32781029612080db027e33d4aa6950b246e4e7ca418411113a0a846c48c571afe2e8c4178357024608dc37b80a5071104fe12080db0afa5534218889d2a1604fc1fe87a90a4a48dc208950b043a10c407683db033e069429e86391bda3fea292c3190aed04fe68e813f0a4915f61208431113a312466a8c3119b619f45bd45779a960e3462345259a4e0e3461f44e5ab360fd6add8488848301742fc821d07be3664a91876b0ee65fca06dc3f301b60904600954d17fa2fc45f685e70b6a34dc9cf8bf884830904aa687071b1a2274a0e9733113a50749cf8ba318ae0dec6bf424187ea10c412043fd9a9a34a45cf867d18a50fd6208923681b70fcc67a80db082a105cb8940db843a336c42e80da87e71ce41efc5f9043a017431996a30ec10f6e6938bfb0d3231421a6c6911031036e66a9239120e46045f480db1861039e04780e680b756cc22a40038006031c1a6852d19e6031c10e805a86fb3d840dc903c80b7031c001805b0c061ffcaf2434d818e087406393ed00050d2646a9724868307c4aae4333882a105c5b342178e5e1edc340823d042e12043548c40847b1edc3558e64827f1ec418c40e786661f8a060c4251336320a04fc7a90631016e00180c706820d2430187bb043a0f7447692f32dee095c2e485c7100e0d7ca5f805b29dd000e00195550006031c04f91b5068633e4395813f07a20f6c03880c10859027e0638003013e32ac0638003013e363c00192cf018e353c6958bff0f621b1c1a6823d1b161ec44e08907230224244548431054251d43b387b107a2489c19380e704aa0ee489981310f8a2d342c3434d9a560d342088417174208746d0434d8f62270448391811212) (ReplayFast.packedGroup 6 0x4af23efc7770dba18fc320876f0fbe18e43f184bd086e37dcb1a938c9127019c0cd806710b9220e2ff800290bb1b1c42ac7770ede574cb9587e280cf002422e86e50f0618ac69d8b7710aa21a403348558c524d343b787770fc62174004845d0c562ddc69d843b10aa10fc3c2969b1a76002422e863f0c8a2e6c6a483a9042e5f0242ec6e70f0a10ec20348558dca1e0c033455180e201ac2a84821822a194a408c01d00da04a2404cd231ca206a47404807a3ea27c41dc87c5164d1ffe1e889f08fab1b1cbda872c878f01c403783c682bf057c73d81551c69057e0a9815f1c7d1f3e0fa895083433db40d090508b371f1c6df859b23e91e867b090e9057e441a3ccd0b920fe44ec88e8a27221d1d9e21380948ec35a3445346558df21bf432a93f30eb11d4e2f387528e7f18fc320834918b11cf6004845d2b765c045bb472da52235ca0e8ce3d03a2071c7ce47098ef6369a0cdcdef1d26066c73846f781fa0d4a367ceb31bae39fc0db8e108c1f183c1de40a1814217640c846c7949e3bda34cc0ff23ad1a561dc8e7d04d90dbe1b78dd88d1f5de43fb468da50e433233ec52f1dc519de21d82048cdb059c107464b8ed61de45d687f680930124022905c8c6f049c244461b8932128c77845b38e4a1b022d6ccc51ffa06e47a045958952129c575458b901a2c6a2c0c07d010256322bbc10f0ca5150601d80888a2703f412e45098f8e0efa22fc45f1e6a06cc846445f833e069c7a1445581ee2bf2107c14d0052045ca984147ac1e3b42034c7872cd90066289814700d210ec00c93f1040900660a380f700d2142400c843b043a10fc0a587c701865f943c385570ab620842d6974707be083c04889a2841b50f438491652bf5051e00c80690a12051c22a81770526052c3e380c30412083422f80f31082484cbeb85ae88ab00640a5814714d211540258069028e05dc28480192bd203bcb1080911936150454a94b528565f544d187c715491506284820888ab142410641478032142422a81470132150222ac4550a1200642bb80930a83052c3e380c32fa615022bbc50924be00620a3c0190a12051a2a0d7d50aed07fe0ff915a828f030c2d997d3028d142628985088a3b09dc1764509803217fc68741bb83760dca22ac50908a9144e1ee80688a134fc4034415b82b62c5a261c27b050643ca1f9c035007241021edc7b90f32238405587e284331f1c6f3421599f618da102c205037706f40dd8f28825b04b40d481bb1fe908167ad8185837240c2096d0a7034a40c2088ce2d12b61f9a034c11100d200640c28215087a10a40a5922507720dac16b812d1cea081210ac185003248943b9918c830b0064088814b0f8e030c6d49225158e1dcc0c2843d085a0b74baf8488830b147422241118032112410e82150432061402e83db0886112410e80690032182c088803b1add044622481f903ea00643058185088610a402e81110432087403487c7244a0ee43c385ab23ae12cc1f9946d1c1235ba1f9c111030a110c214844903f20ee4abf805d00d212cc9178459043a08648eb8019244a07d4461836915561c1c4b484e083ff1cec8b141858a3a1122088c01908920854088812a81a340840d790c280d300640a581ff0032061430d834f06a201a410a843d2512150442088c480d3186c1a1834f03fe03440348018830b07fc068801907e619b402885950b1612c4325834f06860d2c1a88973131212042618445041a1ca42848513085a13ec2c081850df21e92325c3f30cda12c400c80510892489c22188c70c964fa2336c61b01a20d441a183f32af207fc33681f32e9a1cf46e8466d83fe1474106461b80320fcc22492270886164410a864b0ba90c0e706910721ea0c0c7d943f383fe0ff400c41ff81a207d451981ff2af212220ffc0d103fe00640fa8449069e0d441f9959b0c16111420f83431572186c53343f381a207d4224834b07e611121bbc7b91eba16aa068c01906ee0d2c1a8866d2bd219f421e81fb03ee0344ace955b0ced19f61bb866d069657a4453466d86ee0d441a1834f003219b410a867d02962dc430dcd510c3519f64bd80188cef085c1b9466d8b6600621bbc01906ee376ca9143778032112410c821d06ee35ca330c6db25d9192e10e87b901563d742d587e700a228d2268c72919ae1d5a1bbd539247646244b183771c45102e24e84a322850b16214840a80d3052c3e380c309a20b14ba68a1900d108c611897948c6f19dc74c440ba6b204b403d963a86df06cc0d78f1081a310243bd840b056e49c4ab5820f06de03422f3c7f50bce5aea30dc7c70589179eac38b808b67052c10245818fea573a2bec6e51cad121670a8c4485d30b5417486ee86df396c1b7802f134612122bbc5a700a2269a1edc14b07b515c6275971515065c9a2a0c76b0ee216a2292cb7317ba38ba088c111244914860da81af1fbd13c627a8d2a89a3052c3e38540828f5bdc0a587c7028d133633a82f2896712cc33b82f2828f117c0a343fd8f8e0ff21edc7c7244a0ff43c383da828f5f544d38147032d121e32084d0890317142e1808688c71aa462643fd829651f4912422f845e50aa1f9c019018610b21efc22b19ed08be11796ba827b4d64096947102790f6e2d793e910810dce853836d990a40c2199c1770b990c7e30d836c857b062418f42678f66)))) (q (q (ReplayFast.packedGroup 6 0x2422e8b77001a0f1c703884d13f9011e69d80c1008e039429e80fa820b00340828c5881f7189c07d4105801a190431f8b951a063c1468540c181821b7436a875101cb003439f40c1801a011c36e863f0daa190469e812080c7041400440478c721ddc36e80c10a7a011ca8b8cf2808f18e4060853d0c66011c2fc8cf2808f18e402380c100c656cc07285430a6618cc006800908ba1b743c2863f0daa1904322862525225caca54959b01020e8c36083e5280d030602386e50c7e1b54321806302be426c4e680c082bf33cc0b0972b2521011e3bb86dd101e18cc02380678bfe01d2023c6330c7207bc033800d0c7e19040318ebb2b660394ac7815f02c21ce429985430c4a4a44a54959b01020e6c360804682c3003431f86410d76562468c415f80121174372863f0daa190c84d9283139a4a443124139a65a33ca062d0d5001a0f1c028804d0c7e190452b8a9d15623c1444c4047ab12011c004803908ba3a4c7698f0f1d5a0314261869a82431d5c35d411f887610f400686dd0c7e1b5432087570d760482082c5691e0d03ee372878301df176c67940ab8b7e02aa033c61b0011011e0b088c91d110036033819b001a05d4023936300320f9c3bb876f01f61f849608a34808f011c00680670eee1b743c2863f0c8a1dbc07781050a2610fc00c87e1159e0e8cb688d48820b1b5436e8757020a0f5c07dc04703361ddc3c2863f0c821dbc27487e081df011c0cd800d02ea019c3c280fb01fa03ba07dc78500ce066c006804701f6002422e86d50c8a2e6c08283a507521f741f49406820b1b7436a8757001a066c033863f0c821dbc00c93e31ac64b9207dc17501ee03be11191950031011e0cd800d00ce02ac08286d5001a10f436e87850eae011c6c892f4808f1b7400686d5087a1d5c126800d0336019c3bb863f0c821dbc9f1843b1ac61f82006c047001a066cae980c19a422eba023c19b001a05c402384bb00ce02ac2e6400d80ce1b943c186d5018223846b985db0182019c36a88e11ae6066ca53811f0b8a0304367804706225c0407d94a1012612ec03386dd0f0a45fc30594c3030e00740c7800d07520e943828cc717e5003636e804701821b3c07d831129425c040cd811f0b8a12ec0c3804f00de1ce407791b32b1e04e42b987c90dca18fc36a8645049e1d4c21b89bd0546003209cc6cf062246cc09c8e1102a238d209cc1530a410036006800900720bb413e88391c7204e4709411f81821b3c02383112e02066c25d80670eee1dbc6128a5d066656dc21b87e0818334ec0cd8067008e12ec05583330d8e03ec39691d10e7a0aec61287d50d1200243208643301a03bc24c85cd02d6563c006814f001200e44df87391b46030419b40ef9d0a06bc70f4047808e058c53082b8808f011c00c816314c1011e004845d02c63ba40cd80670f9200e43bb87830dce1b543208643023e06740558b0b0b8617143678311236600342d7848f174e571407795e916ae0ce413791e72c32011c147815f240e37720cec11f0336019c36e9375033a0cd208fc19b00ce047c0558b5a823f1b1c3bb876f02c61f840cd806700121174372811f012646ec479411f862210e408f8ba704e5047e36e86e70efa571408f83af063909ce3bb86dd101e188a0b1c19b00ce1f7425f816304e605c42e680670eee1e0c3c286d50ede0f6c42a887f1ae509ce0cd87dd0dba1e1431f86d50c8209cc0cd86dd02c64dd419a80670ba61b3c48880ab1ac22c822e9c19b0dba058c9ba8335097e1f7403387770f061e143b7819d01562c2c2e28311074a174c0499587114506766b08b211e15058e0b1819b00ce179c30680ab10aa0672306c19b02c605c425f80670b99179e0cd8171097e1f7403387770dba1e1431f86d50c821dbc15c88110b9a174c055875709d30e8c1488d62857351c40cd416383361f7436e87850c7e1b54320816304e70064517839d1ac638143ab41638d8e066c3ee87850c7e19140b1819b294e1e0c139859311a630140cd84bf00ce1ddc36e86d50ede56b4b1085d30eae3674a5080af00462c4caee8ca084e7561c0cd80670012117436e86e70c7e1b543208a5d1ac61d5cbd58b770e5a1f54a8395ba849b0f5c00c40c184e603020b1ca2f073a0e94171824c82c3058c0b08e7a81833a0c75b40678182002422e86e50daa13a43c180670bb61dbc3fb8cf28183002422e86e50336172415c81290046030407b862d11e503060cd85c90572019cae9881128e2171c2f38c0501f6030481345e78f0a1dbc3c1877710fe56ccb10885b040e1924a1e8b348573066c30682b90e7a50f42df86e50f06019c2ed85c70b921ddc36e876f26ea18d403a80fb1bee4c9c43c85d30bce25543f045e783261cf436e86e50f0a1b5451785e68c1b1b943c180670bb6066c004845d0daa18b4bd58b7719e50ae60338d5f0dca1e0c03385db0b7e002422e86dd0daa4dd4bd5833500ea33cc15c92831a55179e20e85e6808f011c0228e3a83371ddc3b792cc80cf019c306885d03351836449800908ba1b543ef86272f562ddcad6860d19e51f7e44b80670fbd228e36e86e70daa1d5c6ce917c86230c4470e8e4f03463842139c27904e63a5a449c893112f019c64948939126220c39e8653003a002422e809300ce1ddc36e86e50ede1f7c2e485c70c4e174c47996cf1b3a) (ReplayFast.packedGroup 6 0x10ec87e8923107620e443a882b02fe18ac314910d221e2df4af984a7001e0f04885911308ea437a0bfd06b220e428408590fd124620e44158835107e20ec43a808d222205fc1df910d0c5a443c0079113097a2d221dfc5f1086227221bbc29712b50a4e110821f010d05e62df87b902f24ba43b890c50fce0ddc2df81790fce0a4c3dc92e90ee243141f789e310490dde3ac85430a8a2552180c95502860dda0bcc5bf077e0c0435b86b90d461c3c9fd86390a8a278c4aa814302f10efe299937882f30ddc0bc970d091d0c0601885bf0a2a28dc6794031860200c4356882e86031f6418087d9009e0074010804d0fae1eec01886ad257616fcb1b82032b720efc43083672e8e14f437e9715182e1834b1a47d9806214f43eb86b9132603e497947d78e1e1f5cb1a80310d5a14f401096392e290c061ee83008faf1eec01886b70d721f5c4c687d90b7e58dc55547d98f7654643ebc0310fae1f643878301809a013c63240318a7a1bf46aa8e63071213840188071004211ac180879b2cb500c63878030868f009cb19430180da01bc03883008063355429e8e6307121bf427086390b92171c1a3806f004256e41808030868f355429e86390b92171c1a38e6307121bf427080f913220a34b29846b004e55f2412c7e7087e18e240dc0890c65203e99a8666900f023c4fd93c48fc3013499f47df8156513a3eac71900191b468e39443032910063b7807487d7339c1f58c49185d0fae1f5881b19c90fae2008c7b07d6201c5f343eb880231ec3ea8ce919ce0fac8e38cdf06ae1fbc3ef8b0f08661b44b508ce3067a2de23efccdd19ce0fac9828cda87d71f5467487a906e20fac669880f08220d5c3ea8a0519d11006673840125162f9a200c37119ce1f7c200955b19c51f7e20f8ce687d71f7c1f582b1230a339a1f5cc7b0faa33a466e8003161e10cc40d8ce50f52339c9cf8cdf0fc230bc9ee887b07d6154c8c58cda9037017467347df97ce1f7c67187e1080330bc3ea8ce919ce017467287a9100e31ec9b58cdf2a3e1004407c019161d201e3ea809f19d11f866248ce68fbf2f9c67387df071a30ba3efccdd0a661ca467387df18f65b445bc87d519d210c437d92ef0d06382c9cf8cde8fbf1fec67347d599ce3374b8f8cda89bf236c3e0944722660d7c1e8816509bd1e261ab829d14e90ad61af944f14c24c8c15a4785a6da14f4b1a879f105e5c543ac87252c7212e401386c100fa47323c1c6fb0fde4db491b96350f3e1834417475793c625cc3ab477d87a2201a3b2c02b0ec91dde00c86051106509c03346ef9c1a441a373c6ef0dce2d423b7c01928ba000a0dec1bd036a3caa3a9cc91024e40da005c0df09ea002a3a8c5bd0b8225ca287c50f21791cfe02a85230e5e603239eccaf2d024dda396d2691a8916a62d484228dcf1b9c6c446ef8dce1bbc594472b933e1122133d21b04cd1bbe2f58b308dcf17ac6a546e5a27a43340e790748d5f10dc916469d8df2579c34e91210d5e274219ec33d0a0715c428192ac8dbb1cbc9e395470916212c2ad896e8213042400145a9a7261f6a1d2c5570a66150c3e395490b52123c0a183a48dab03d49bd459b8836111a004c0090b351b3e004979c85d3002417446c780124e0a1c9c00907251af60048cb0859f0024167469b801236fa344c0092ee9151e00485468ccf0024b13464580122ec21c0c0090701190e00488248597002416542d180120b421bac00906e91906004963c874f00241d3463f8012199a311c0091231186e004888e84070024101460d80122412305c0091f99140600485008bcf00245e445d38012283a2e2c00924dd170e00497488b5f00247dd457180125aca290c0091035144e00488ac89f70024afd44e98012588a26cc0092c11135e0049612898700248c844378012536a1f4c00928cd0b0600482c087cf0024a7143e5801253821edc00929550f2e00484d8813b002404e43c7801247f21d7c00924090eb600486ee875300243c440e78f72039a1d2c67313c50d76a4880188673042400c43378e261c646de43359b8211dc6b342b380120aca199c72b27510c46013802d09a6257a15cd1ef1b1d0ace11c978a854710cc21a8be085135abc5a1427d86be0efa139c8bb2d99093697183dd251e1f9c6618e468403043c1004231846209b2123cc1b085e333a10cc6db280d07be2f69346833b06740f781e103aa07a47c941ef833a0d7484781dd1f4506760ce81ef1c1e42220f7c1c903a63e5a0cec35d2195066e1e88bce830f0024bc541638012550a0b0c7730565057e555821882b714b42b840a78d7a029a090c17b1c95018e3bc8062823f0f140ad410582aa0f2a07dc4d71ca5039614483ac818b020412340c1897632ca031c55f13e5011e6888c16801b10cc56c400981820034023800908ba2ddc3168062801b011c36e86d5018a18b400687510209031669d80470dca1e0c67992910bb655c4434862b023e0812006c00d0c8218fc35d80470c5a12fc27d4047808e03060068d0e808f00343bb8783008e0304062862716162eea062c0c50a7a0392062c00d078e014402780090eee1b7406280fb153215a44428a2c81f700242b48f028183011c004845d16ee0304006863f0c82288450b868714210396028800d078e4354500804f0c82288450b85b511090306025805110ae)) (q (ReplayFast.packedGroup 6 0x427a04fcad7013e2b8a2adc021061225e4248801f009a0064212877c86130084184855387a22aaa184c06b00360aec8e689f5082e01b400e812b085a00640c783728043124400e801b071a00640c7889d2aaa11442ad8021123a26144f789f9053610d43d4855313c217b4a19890b1a1e217c18489df064e1e122a9cc1313bd008600c84170042265c4c089171342263c1ab87a90e3228144c591bd130e1794299874a8043006401089d9123603b439087a9237a2b242f689b3136e46244d74021882e00641ab802115ba24dc55a87210f5e2b245028a5914de462451e4021803201b4035806f00e2008404f89408043105c1fc8d0f10fa4b7c43d879106ae105c3f680190df6007c01085791582507cb668553155a29ec8ce879f2e1d15e6028804b0f5208ec2f2930d201210822adc019009624544a98975129a25f420a83570f5228144b0895907ee2592283c7130e81126e028804d22c2141c8aa40c18c6601ac2ad849b0fee2a2c060449b80da01c4313849a8ab701ac0388a372f565534545854a8a5717ec3a545158bea1d2a164c2c9121513ce02581ab00a20134c02907889b744e427a9136893732d42e84491809e012cbb1448f8e065e4213ec04f009a1eec1eb827c890f007400d804b009a063c4064475809601340d5908103ae42f222bc06d00d617ec30a822288a301440278725290911361b387c125ad10ae2f68d8e8393433485681c922790e763c3877f07a2080c1ce418196622ccc3488b2e802750e4929828b0f861cbc3409469002606bc2ad85c10301050ea1c925305161f840a18a910db9100604789dd07510f0602580510e96317c2a843bf8f2e5e0a1ccc72111c90c1627680d5102903b6629929d18e61fdc3b887fd08220c14613801915fe05f41cc8c672aca0504b8f918b18ea310c219871f077e17cc62588e501da2b244858bcb16ca2014b588c6922e21a0c5428f04877f31ccb458c3887334e7c6394393899e0fdc394860b22410c163fd8c7285db1cdc91442eb8e4a1e0a0e2d0cd038a42b2161c7ef0df6174a144cd0f00ba2cfa131ca3927ea4aec10141afa4ce121a0d6c65b0e860e4a0d5c1af1f7e06ac7d281ad10223e0a0d5c1af1f7e01b4038806f00d606ac6d882631f6e013c21f800b063638341e89537130210544c241af84c63edc21d8fa504c63edc00e95ff035e3e0a0d5c2891f4a3c64036801d058604ac0d58f828587098c1e88fb685133c641318fb7009e00741448f8327120e641ca8fa91f7e0b0c21f800b06360bac70689468513098c7db843b036e3efa131c04d009e0f141dc423d818e3792068d60f015646ea005c0d12186002c108ce37012906a6aae8d0e81f7210433d40c982e2059408691bf23f2163434d405f8156193a005c21100be41ac00581f12b660efc850400b8352443c316862900be41ac06485970b1a15cc07d90a1001608f414f8970847b04540268523231603c4b3a8288801718b488686292222442c279849b00be41ac0b585ef116622d4444800b2c5e11347d9910901e2595ca5b973081f706a4887862d221a18a4888805f20d603242cb910b09e6126c2de857302d605eca99823d0bde2c7c45982e5111258bc07d423d82f606a488786291a5d032602f906b236e428406483be8353017c0d4906a838f12f4551417f85060bb207dc44d08ce4422064c48f00bf017c10840658006064c9fb873f2c49017e064830500be443c31783c1204201942b491092142071c1f5851502da03dc097902709b610acab88d4e80cb443485085150af6442c85081312c9a3ecc57b857b221615cc25387e909da4ebc07d405f878240840b683052142032488686292222069c7ab80f708a2442c258884100ca017c2b9817f047a58820bfd0a102623ecc2f88801080205fa11ec4b123d22104048823d11e5019607b910d09da13dc7d980912c4257a4ad482a704c6480c22b967280bf076c08585ef116622d441b888d026e019402f445183b6042c24d84f30afe17bc45988b5106e223409b805f80be14aa11ec451096e0ed4248823d275d0f0618281a521410c16182910901923b24b4d90210ad6443c31484b7078207cc3208877053e1cdcb2f84c523e20b921e0d69b204215ac8878629222203248868fb316fa1c04885830522125a6c810856b221e12dc31480c908a20f042b996612c490f06b4d90210ad6443c31491111f660794064910d09ee23ac41e88870bdd0c1622e969b13550326316910f019203ee2b491088193032481081a5214203ec18240c98782032207dc4dd10d10326316910f0ad64084b4d862b222218b4887856b2042032409885a70af203ec2ef8b250ede353a064c1c103ca076c7d990a110ee0a7c0648754838f443c2b491092b66071c319862f0b4e0f06b4d90770a2a42820e3d5b320d6071c88785730bf617fc1e0910d0c72129c23a969b22164284085803f1072002c7d9949b0a2b069c7ab41c7838e123ead9906a838f071c861969b2142070409881db15ee44442fd900d019d11d62b590211d9205b4ace859f011e135a1e0c62b0423430c068c21101a206d40cf9105214257f422441c784223b240e081c7039610dc0d98f56838f071c88781a9ab6606a21dfc1a52041071e88381c703aa4284afc9110835315ac810417f9f6641ac11190a115ee06a4085808d220a) (q (ReplayFast.packedGroup 6 0x15822a7c3dd088a1124126844d097e158c3fa83e7015605341b383e50e8a4b8c14395371b7201743a1854789d633ca226c3dd08924b8ca9b824d089a0a1c02e86390a8e39041a9928f24d213ac67e454787ba11242b1942f237e03e4244444d86a21132126d2e307ba112414384450ac61eec02e83672a6e020c03d97f302d64cd43f386390f36151c1268dc723c21d1c20291f70b5e33f22a3c28706a609ac35f453b82d6121a295c58507ba12ec035844488035bf4af5855f289108fe2938903047e18ba0adc96b02b5006e00d84008603006c180429380360a4a161c01b0585145600d88068a27006c34e450d80361caa285c01b0ea10e9600d83a489e7006c3ab431180360c42073c01b01cd02f600d80bc88c7006c231448180361202278c01b118d035e00d80d689df006c35844c580362e62260c01b1521126e00d870e8923006c51a415980360562243c01b128911d600d963e88af006c3b1444d8036287a0f5c01b03d5108600d8a14881b006c83e43c18036282a1d6c01b13fd018e00d806285eb006c43c42578036278a125c01b13ad081e00d95c2837f006c4e541ab80360bd20cbc01b1385064600d89ba8183006c4d8409f80364692043c01b135901c600d899e80df006c4cd406d80362642035c01b1311014600d88d8809f006c4bf404d803625da025c01b12e500ee00d896c805f006c017401f8036021a00ec9550037012c028803b0036148c00f804d003a2492026c01b00760eb200ec5530031006e00e801f003609f200ec01f004224fc00e8629003606aa00ec01d00430064033858f1105007600f893f003a4c9c01d8515003e006c1258928803b007c036806b00de01c400e8021128217dc496401d803a008600c806728ba220a00ec01f003a249400f803b0a2a24b200ec01f003624a4010893510021794028804f09da1894026893705f2242c4848805116e431c499801d2442467434187790cfd013600f801d2a9a24fa00ec01f1241006e00f8051009a006c19c801d0b4e17cc496401d803e0ce400e8925003600ec028804b013e4c9c2f984f8813f007c19c801b10220074492803b00a2012c5fb84f8803b006c01d852a8037006c22684ee803713bc04f801d0036012c0268853032e030430b82068183007c144409f80da01ac19c822280770084036806b00de01c40df80c10a9e154401d822308ae5a44ab583c114cd00ee04f80210182154438381bf00d601c42a784c50fde007400d803b0a16181c30a81911022305c2a384888077027c01080c10aa21c1c0df856d003e5bdc3f0893500761fe2060c09f04ae03040df809f004201ac028804d00e2189c2fd853b26da152a12bc1bf0c5618b43f041bf84ae027c00e801b084206fc3fd818e837f103404f802100d601c4bae81bf0a95108600f82571259103600f827c84af095c04fc09f151e019c10e96f680cf181403343c180da01ac028804b044600649e28adb00ad027e49f801f87821034036806b0382007c111809f003a006c025804d0842473440693270bae122409585130f6a343a210c3c100da01ac0e0801f044600749e6841d02562d6a206c01f09dd0f06036806b0382007c1118486835701b403888110ba21224aa695ac803f007c025804d1275007e0e0801d0036007c0c8804b009a249a00fc09f0c5618a4028804b0be617d400f824b0356290c27981e309b5092e408806b003622748e68e1900a2012c02686b51bf627f40dc8a40803f204400f806f14be31249cf889d1366092c5298d1312b9027e0e0806b00a2006c04f842107821cf423a8051009a12421e0c3c1038201b40358223081911d624d83c188420f04c08801b00d601440e0842107821cf4026809f0b4e2804028801b0382108403583c10e7a17ac51443c188420144026809f0b4e00841e08a510bd62a4a210c42108ea126a210c42100a2013404f84918b4e280223ac051009a027c2d394bd09211086028804d013e169c2108475149617a451844758382006c00e8421032211d2210c051009a027c2d381c1003a006cab3818f1676297cab3801d0382006c0c784210937027c24d442180a2013404f85a7089a124204fc421013e01b403885d509821732248c1c10921027e286807100da1084a9685d1003a070400d9567013e063a210d4bd00a2006c0e0850d00d601b4026804b003a064432482230e7a18b4278842114f513c6408806b038201b4025801b003a0644028806f00e22acc2ad8db1215e42cc7cc889d09e1156e028804b034a4ca4518450d8382013402587db00da01ac028804b044618b429184f913f912462868a470bd2298a228c1e320bd0eb6028804b09f10c260e78fa084fb031c14442598e4e0eb2010c02104fa107c12c928884fb0084a9b9555009600841ac801f009a09f400c841b0ef909f613e8ad715c6012c0108359133a1c844bc804f003e0134037893f086a11441b383c315562af43b587c7078a0f4452f89d5049617ac472879112164b7cb668aa91456597213ec021013f013c97140218922008402e899d00a2293455e871d2aaa2b8c3d7809f127e09f400c409f95c626744fa827d13aa105411d800d0bca297c2608a7680431244027801d0036012c0378071004227d456b899d061225e41a5855b031e24fc0be955508a22af404f89d504922aa4360868719c2) (ReplayFast.packedGroup 6 0x45ad817501fe007c111801916de0f8c22140018002039c0209071000e07648924007808241c40858001000e44ac07f800f002212ec0a7813480230004003912b01fe019c0b6804120e244b401f95e10d0a44a431584af2d12141434c85490dfa035a007c83b10ea003c8968001000e44ac07f816d0976007c137804120e2053c033961b0f9200741e69116801f003c7df8117000e44ac2a88144801f0104838810b0002001c89580ff02da023401c805901b203747ad9105032e003c89384b509ba40d400f946d0b02009c32e8468801f001c895800102da065c898883b10ea20d40209071002243dc0539129095e01440079116814f19ac17840118002001c89580ff02da010483880451dba2dc414384af2252113c17880110cd208941368315061e0f2c1ba4039811a01048388157107220ac41a810b0002001c89580ff02da01140d882f7014e44140cb913128ae4394146801f096a12bc89391290072113c178851d002219a487b822504d9029e020907102ae20ac0008007225603fc0b68045017643dc0e3913109560a04a2b95c1044e439489388511eb5001e000800701ee044a003c0e9014e04bc003912e825f03a4853812f028b069c7ad412f80ce029c00086290479001e31185dd00ce00040b6804120e23b74a68959d040600ac61180071cce353a053c0a702273d6c07481a7214d029e07490a700ce00040b6804120e23b7411e812f1972409ca68808f18461c2c089919d014e10dc7df81d71669029e074800129a2044c8ce85270c5e019c76e860303f634ac7df84f522520dac05340e9ad360002073d69b214d019e0008edd29a2044c226959c800303a48968001219201048388045028a043cacd972b222e039c31c88cb184655d46fb809300ce184426e818f224e205c01c84a30e0a1d7400540e7828a52a403d80832b3603a400080411dba232c274808b0c220504073827c828b43240cf90a680030004074c1710aa64322003c4b108ea6032000c63300821a1483890c9225e073c14480c70b4e4324896804120e2073c0a980451196067c8538093028a40d4256912b01d2129c2dd88af11624b4c419803f0002001c41195f504de09d47df816f16ad051689681178ad2449a086c56f224d03262b59030808356cc5ad8041225a15ac1414041821a087402081672aa605940158117023240c476e856f224e12dcadc8df30ba1010602081f1059501060a48edd019208140b3804102590436086814b1c023d6cad98184821b04340fc91b702ce05340fb814529a240c20a2c14501ee06ac52e8420835703dca5e831f0afa178c52e85cb0ee206ac9724145990a429a086d1b7214e0514086836c828b051470041f983f20b2a141d5b3206107e6141969b022a46dc0b381f9040a010607b804122990b2ead9812c84eb445c13d827521c90a0ead98b5a829f053c0aa801f07b2445a13ad1171dba09d413f828321ee441489896430595154e0cf94a9214d0e8e314864e86cb0d941d1406b851a01aa10dc7390435154626e962088fb12d426e95f1206911d63db87c30ba10bc6af088910af611f204fc295013d06b625c89f1035a0a4432d87bb2c8108b6143806a805b12dc22b93f9156e0a44016822d08ea0bc4afb43918ef60e44363454f9c92151e2a381df03b63e2a2a3cf9703ca416a1d4cd0f2f6e1862126d3eb08360934579819b129e0f9a1b5c7c506d60ea2017c55f005d14eea38959d0c7114ae44e8b8889c74e8c1dd44df9b2610cc27142eb97b201e629d85e517ae17dc2fa8be517a62f8c26f852b17aa16d42aa939f17b601e43ce8bdf16120bac5e8453b97c62f5cb458bd08a572f645e8952d17ad13ce226801889bf2f8402e8be284970634125448b86de07a481b446385aa532a1d9c35f011e05941d98666889b1f1c34d43e787a244cc1dc87c702c9005e00b872501ae01f427940178e4a150c00b406d89361d6431c8351069e01b21f2c4fd2ff6137a1a0c661017a156212dd3eb0031093620d851507a2066c0b28e7c84731f04899414387e20704219817d032642b2009c48b0bf6004c0a185a6802717ec245801281f7129c255914a81f31b8c36d80f50139017e2b192e307ba1eec1b395370fea03e407d805f08920a1c29d87e71eba40fc0cb874f141a09ac4ca405f81fe059c0e38585097618b402f40fb81f24b8c1ee953722f6110c81f82870a5503e607c80fb044237a207dc24d0ac603e40b392e307ba1eec02e83672a6e1fd407d928f04c24e5448991b700da23bc3f387e3141a096c72082390a8d03eea9b92e307ba158c12680f902ce01741b397db088603ec042828b0b0a02ac8db85cd24c2351410e86ed2cf2113207dc24d0ac603e40b392e307ba1eec1b387f50682498466186e304da118c07d85848683059c3dd8341122646dc03688ef0fce1f8c506825b08c608e48fb424d81f2062624d8de881f3158c97183dd0f7601742228449050e09341f28585015603e46e3835100da2104526826d041e330c0c48d7281f30f941ee84450b0a02ac126856325c61124143805d07ce01b407c83670c6a578c930804d089b532c67943e787ba11141f2858501564b8c22482870ac654dc8dd8353251e031caf543e5849a4b8c1ee8449050e11142b183670fea113405584bf07ca0f9c0a680710e8a153c34f826d005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1314222834f002a02fc1098d0f0c72095c1a587770e9a14f4b468749044e0894092841b0226229a113c0150911089600a80bf1a1e18e41a5853d2d1a566c4534213817e00543198d0e841f574c29241f9a6761b120fbc0bf089107c615c8b3483db42f40d2905483bf064c20e9394800f073c0ef800b18925674102805d083e0df41028c4903da15bc79481a71fea343c0c980072e3e405c15f8ae516d610cc5c441eda08206e47b141dfae2e00540ebcc490425068671b959d0032068444e87fb02f218b40e181cf09d62be460f837d085e10cc5e394231879073ea3696330e0e21c20e1d39f098e0d1cadc41798ff6227431781b7035a4e7c23784dd2d16064c0bc41b7a0a206e40d28f6d272a42e20d0c05d0032343c315889d2b3a06849ca8205083e064cb8f85f31c3230f45af8af9183e1e8c1f541a180ba343cace889d273e18a43158015001600640968a73083e10ec0758179181651b4b1980530e0e1e14013809709c21a3cb1c8ac3005a271485c90bf15a642920bcc1a10ad63ca40d38ff481474db43b892450e0e4e7c8ce835b2aca054c051846a80db126c0bc83ef07da01b412b96370c7106c6961933b2eb906b62b5952a80db0fbc12b806c8357136c7e4419781d6038c7b4419186560cb44114189843e088400a84ef0eb1061637f91210f7e18920b7c3b107b64e22051c7070fde01fc29c91cd004e028c27d415383264fdc264909a81474e7c05181518c72343a065cc490196317429240cb9892032a040d39f146e1bec0404145989251c431c40b3ab7602cca998bb4818318ac687409580d2176a040d68d2e2e02ccbe8875900fe01f42d94031aa2611bc3ac4011818202fc02f83dd00ba0044216844b09360252008c0810062004402e8c088103126c04040c18062023ca9d80c080634aecb4a805f07ba1eec02e803101ce10b4a2782030eb503be20591450932454a05dc42d017503061af8145129e4bd2018d2bb150a4c24248833c802305441ee80bf05ee1bfc80380310102126c00882c70b2213c2008cdd502ce1eec1078223002203dc11880d6810302fc979403187ba02fc02e808500fa020435c81911c46397405585cd00620304077415187ba02fc0c4844a829f0f7407341458f76098a09bc55d08b504d63b98e60825f06b45e741178fe60e4a089c9510d1104463b98390821b1e343d5403b8076092a083c4130f1104161c3851281f7127407d40f98dd603e2074c78f0551039e2218015088903961d880e481bf107411740dd8902044206cc7f1070103264a8863e817f1eecb4a860907ba0054222805f06960174216406f941a1b5c32f4015887e10f400a806f1c2e463404a40a7814e2c0c5248c2a814f023452a843115dd0236219843505d501be07e801502ce088c00c843d087e38ca033c457032e18ba028d11922761f2c89f401580ce029c21e801500a20d2c05f946c80a310fc21e821d043e014403380a700de005406480dd011a03f41a982e126b2000406f80d91c2d037ea218ee301be14bc77280e7075e194a073d0ad034640f206fd4432b8a1dd43bc87c5076e542413686532d4e249c8ce8b3481bb4d641dc80d9904204b2046c7c10119035e3b584fe8193029c033821f087a02141a28665017f48dc05d40a780a2087c10e843d087e492c1b38409014e1bdcbed84e303d9029e21e91870db60d9c2048e5b00a2087c10e843f069e005c05397e70775005600a834b00ce10f4aad80bb842e0002053d3a30f8a5b8200ac06f00ce014421e843f002a463444e876b0ee65f6c1dd40738546091a00ac21f26b208740539447297a00542fb821703260dca037c21f00ce4d64028821d087a10fc146806f178a0b64a9b8073011a029e000867d1ec206dc81e408d89fa4a7c1078c7e80e750fc8e387731b6901be0338051043e087421e843f0f8e1f144a783b92746554c014968f05b206ea035c1df1f91019e028821d087a10fc3ff884903360f9c3e2894e80b32ccc0be8ca880a310f4000833b043e01c402c833f087e10f4028806723f608741f2806f00d6105c644406f8a721c0c23284e109d6025cb19406b80d62bb45ba8b870a721c0c2328b07028501ae7518bc280cf016419d833f043e10f421f91c700a1016610f843d00b24d6419d923728da081202cc33b087a01648bd821680b310f4000405186c604a40148c7106c9011621382c48083109400c403f86264b0a01cc1712d3900b6a0a8ca6803b2db40be8ae680231ee405587e2801f12fc551400785de09449cf842c8003001c89680010191001e0078007008241c40008edd0c5244bc00897b103b6429c32082048023001c314912f0c5a44ac0ba804120e200048188151006a011476e812d040a03dc32093951f7e0aec06f870109ee44a4258884100de09bc0059709017e12a417f9131051643da003c04120e2001c00890c9039e44bc0e190a70c22000476e84e900e5004600381c11bd2051a003c0012062001c25b810c800f001c895804120e20004818810702a2003c0ba864f0baa15cc3e48137107620e443a801d222e004408290f7045a002c13f83ce803b010483880012062054401a804500a21f74005913101d612a4601401186e2010483880012062054401a8045222e4c44035800b01d609fc41184a10952449c0169130801f00045ad40078976) (ReplayFast.packedGroup 6 0x18e03186130bb5040600e87fb069a1c4c02c87a90ff61bcc348878d020229141e288df01ce227c21384290c9a308411b8b6c84472cd42158d2a842f01645a94213a0c622ec3e6420f886a0b241cc404d809a48f2106d6890c71082e1e880e6834710bc51f419ba36e183a08dc78706d2046c1d6417182e2356c86b417183ce0754834413f8be65b048bf8557191e169c191862e82431f1c2f341078242153c2288f9881d305940cd40a3a8e2567431940798b1a1132030c04f01cd00b634887130f221e4c11b88bd047e04fa00ec7fb003a00b40308079014638dcb8f834c81474e7c91b84290822006402e80e9032a38dc14e936d2e3e064c0d18c4f06ae048c1ff887b10ce0e141e28e172b663fd203cca7900c24e7c03c84290fda006461a8b15032a0d5c0838e37253e13f443d8d01077e0faa03cd1c7186a10540004061811e109c3b4950b0da205c4640402d805a0074538402d803a1fec9b6879f014635fa00ec7fb003a00b4645820f195900b60168e372e3e31f2016ce372a165b6c02c923726da1c8cb8f84110ed6472403c8ca718420dec5b6401d8ff6016402e820b2aaa0184a8580191c6e4db4391971f0ed6472400e802d18a22a6c5ce401d8032064c3238691253e1aec85f817d003a2bc44a48afa80c31ef471b80612e3e30c2030ce372e3e016410694bd0bfa0fac3d683570fda15540308b7a841b10a4b56420b80ba082c1068d0f00ba1c8c01c8784841b082c1c68c3d00322c740be81230fa214aa105c059041a345c6248c3d00322c740be820b0a55083610686470ff63624051c72301450836106820f8c8e1c8c3fd80a38992542c383805d00321a3c0518d0e841b016432387231746282400c8c57166e082e1ab8793053a104c962405984161c1c3fe842904161fec107950b0032017402c80ed273e048c107805d0416542c076820d1af61f445cf420f84161fec02e950b0e0e48dc9b684290ee21e7c8ce8d0f0032028e0a993950145082e02e820b0ff6321a106c05d0ff632a2105c20b00ba22745c2420b80ba105c9cf8d05041a082c076420d86e2048c00c87d102fa2c62105c4270001071618d81c5073d081e8998018838f438487687cb21e507160e3869283771b7c64c41b180320f4400c8e33003208743b341ab804658ca0d1cca302fa2cba0b9c015001505c620b800082df0f4c1ea801e82031a440804159886e2032095c1d10389013e0b9804e824b54b42fa84cf0fe61c0cab393c925060b9429684e72d82024c08e846507d20f04b3082af2b8903960d381a51e51037e2a381e703d207847c240bd894e5c22048c7c728fa0ef2027c3dd0032005421d8025017a4e5443483d9040e453407b812b009e119438580df05de093c8b281590326175c91b809112a21e9407281b10249013e3858b0720861f4c0c9804f080d05663859537177e18ba095c025003202f48a6886907b20bd205ec0252f4e19da048c025003210ec43b80f1044645ec0894025803205c407b8025017a056409580912c423784479412b82e203dc0128159017a10ec00a812b02de511c8b2971528d905be00c801502de0c6c0b880f7037610ec67581a3024905be095817101ee00941bb83d9017a06ec21d8ceb002a0f7c12181250032085c8b294b9282e147c33e81ab090904ae0b8802507b2081c21d801505a604acabf83ab0456196417386a12dc60c8436f816f025904ae0b880f7037610ec67580150256000418d8019034719f437784a4825700640b8845501ee00940ac80bd037652f4a2385f72e2a33ca012c1bb02e200941ec843b0032115400a812b087603dc67581a2837b0c6cb42831c83770f6421d91c70375068e00093f127ce0c5c0d18a7e825703dc17a80af004604ac0964025803205c422a843b002a00943ac8d5504ae51b41479354804b05c400a80f708760a5c05e84ef02b2258c01241bb82e203dc21d923703762e94057402581ee23cc023802528da093c9aa41bb887600543f78171246e51b410680ae836300644a88015272a21a4b0c8641246e0aac1538303094905c69f8843b0375049621d80008227064c14f8099231604740c740bfa54a20a434b40a584e21b9a04dc1bd1bbd015e07f847e8097082c0ce8288808f5c542064039817e00540898057014a011c68786270a16012c1078171007205140b294a93006162a025c113002a02fc0238d0f0c4e029402b8343258606c4244901d028a33ca023c0a506860d4409280472676033496180250046026cbc082c31ae5011e0928813014a015c0238113069e0d4400a820f02e2188c0258841090e12fc2918e630bb62cb4648881f0ea5083e02b8226824b015c089834f06a2005431a91c30911029600a80570912044cae98015017e00640238439285a04941c6805702260d3c24481710c46012c24384bf1cc6178431a8d7280af0d2c05f801526fe57a4052801900ae082c092c8831a1d02961a8834b27965c5c8e684cb0dfa083c089812526fe005410985df014a357c68f8b2c84270d441a59717239a132c37e8047069e044c0118025004e10e41a180bf1a1e189caee84e12b725484b70420f8fe20962092c171204d011e089834b069e005402381710096121c25b84bf1cc6049447d9716824b044c00a834b041e011a089c34b06a202fc00a8d0f0c7214f42a1968d044e)) (q (ReplayFast.packedGroup 6 0x188c2ee805702da5344ace82eb004610946f080cf204e5cb417240afab3a188c05780b3089902be057959d0e12023ca68802b02da16f400f953305d656cc04b90270e160974adc92510a110976a9982eb0c5a1f1c6ae40af8672097204fc09f1c820c6a04bc395009d009e06588a101ee02bc04b8027025a51b417182eb0bbe178419f80170c520caa19fc77108da4764a67433dab66032a184c1e5061106be15893ce8027004c0d74223897e05dc00f402f8fe600bc00d4007800e088a0f8c00703e104e60038138866f001c9a440bb800e02ea0f7c00703dd0cd600383368663001c19a4075800e01d2197c00706910cb60038d348657001c67e4323800e14ba18fc00727cd0c560038e02861f001c69542ff800e36b217cc00727c10bc60038d7285d7001c67942e7800e24f2170c00712710b660038ad085a7001c56a42cb800e2ffa164c00716550b1e0038bf4858b001c59142c3800e2bd215fc0071b6d0ae60038bc0855f001c68c42ab800e3502154c0071acd0a9e0038ccc8547001c6d2428f800e362a146c00718dd0a0e0038d9e8503001c5aa427d800e2c3213ac007169509c60038dc084df001c60c426d800e3732133c0071a65098e0038c0884b3001c5a74251800e3072127c0071ad1092e0038d64848f001c6d94243800e34fa11fc007182908f60038d428473001c68d4231800e372a117c007178508b60038cc88457001c6c74227800e361a112c0071b790806003842c83bf001c58041d7800e2d9a0e8c00719b1073e0038d148393001c5f541c3800e2c6a0dcc007187506de0038c88836b001c5c341ad800e2d720d2c007172106560038aec8303001c5d54179800e2ef20aec007168d054e0038d0682a3001c3d24145895212ac24f41438392143c0ea81e1212504460ba800e801b001c3898bf515ea2f343d885eb001a0bac02f81111832200c48488b72e0d0446003811100be3062088c0070286006457a85eb078a0be448488a9116e04420a1c007049a0d845ff4111800e4884bcc868b026239f46084109a97a001c2fb8b348203001c99696c10242019c71187a5074a15142e084ee81d70f5c02740d38fea526c0699385279e1494244807b02224982072d36928d618e206dd575053e18e2051ce172fed02060728cbb0912080449d4035814600d42fd85ff0be6020406d80e5197629a449d95750c710396a4d8df91275036e00385f3010217f46c780a30bfe00d42fd862b053e013c0738007002a5e9c0c9840503be0df421a8bff064249ec6794081800e17fc2f98035032617ec69585fd1b1e028c0bd93fb08364fac6c5800117fe1ea40da8844806b001c01a8080817b14eca68808f078d00d601a85fb0bfe02f406d80e5034e29aa072c8a7019605b47ce95bd019d036e05a8926817b526c49340358bf617fc2cc862b014656cc2cc8015001616842c98a73025a10ec6c280cb293600d40d281dd1f0500d602980eb21723fd485290b11f3a00d40ae827f09ea02f2065c0e51fea06e479d40b39ce6069c6f840a3800e02062ff85f31669017659a8007800e38da02cc26711a101460b580a2808b511c3dd82c127ea08e439a839c805b1eec3f9808f0c36203ca77402592764e145db401d86ae10cc1fd4017835a38948a24007802e001c02e8059113a0204084939f0ff600740c987a9004a2c146518b6d008a18e465385b10202036c69b802d03a20c9c11a81d5181634c2022c7fb00721e1463e4025802e016400e87a9113a04249cf8025032a2cbc8cd8433119e243c33c88811af2349437d80392241009600e801700ba001c44e8109273e0094219843115ce2bc46248afb162220646cd8180804b001c012402d844a0e5a012c01702121fec0c98081028a1a32003c89d0102042401281c3039e13ac0034025913a005c08487fb003a31240128b6d02862b9a012c0170212005400e805900ba2274040939f004a01140288afb005a2cba028c017273e050c651802d184101160228b110f0a2cc2022c01d011a10cc65386fb11ad009610f8193004a039c02c80512a2a00543d080451b09028e3dd866681030204315801702121fec44e8193014648dc4508045114d028e0c987608103005c08487fb0326312405188a10c5a05e200bc1090166005c44e81530102402437d882700ce18b4624959b02f1019e31a862f12c6398c0ba8066802f02cc51b86fb021200749cf85f3036e005c31c8bb30072187200bc153113a17cc0db80cb2a461dcc3b586fb00b24a0401c88d7043e05441778963002e59dc30741b7913a054c31580818102075a059c01d021202ca0d0c08500fa152a059d39f02a622740658c490fde0164059822102a2566c0d097a10c5a001a0d0c1b70b6a0fac2ab85f3265a1f1c2d2862f0db21bb42804151989254cc804959d07d618a409185b51fde069c47b40b380b2017462487ef09ca54cc32583eb0b6a02cc244820308bd02ce059968d02a1032e44e8153273e089c62489a515f230d44d48b5f186e08ac60f841f0342032a115c71300b21ea421991bd072e53cca7385ed0b6e16e4198832f2e11089e02c87a918924a0437d811715f22d7c60f8d2d1859054e3fd889d0e0e1324347952d2a9a4e7c0a9970124d24e545da863882131fec0848018825304a41cd8764844b16c431c4121aa6617cc08dc11b0241) (q (ReplayFast.packedGroup 6 0xfc687404b80b6031a01fc05b018e10e40b08f5d0fce00fc21c81610fce00540fb807b0106017c4c197f72aba1db43cd8115132a22ac33a848d1286191201fc289002a10e40fb804b0846316c3dd83bb0276283416b803f132a0b7c1668269010d016e00a805b012e050c144409788720ff40558d0e80b7016c00a80a5012e0a2410686c4814b00540b883390511016e02d8557087202942f1831109aa057a052c05b0872385c08d405b8872016c3e3814b0aae005414486c5013203cc06b80c880b7155c00a85e309aa02b402d4097a97a0512044c0650672003c055814680cf07648404065801e172c03281b129de0062032c00f28dd015e89e8fd703c64202007c21d0c5218b400a8175001e126c033859103121744080813907124c9447d949b061e116427c400f801e0874314862d012e015c0449565014a044c39f8065015e13e40e840afa79204740c78653180d02a619b8238814b559c01340898326089c04481f103d9025e007821d044218a431680150b7e16f414980a5015e064c175805d044e025c561812d019607b40888463015206f46c280cd03c202ee0f48f9c812f03ac04b40afaa5a54cc090932d294209140a840a5801e029430d80ba814b16f4149800f043a088431680eb03260bac11380a5012f02bc04b40a5801e02ec2de8293044218b400a816f06be28ba007c0a50b7a0a4c00a95370fea0884314862d01d605d41b387c70406097c1dd83bd018a003c2c683ad0eb2089c0b7c16f1ae90296a9b822106ce1cb40758057002a04241f8821d044218a43168175019646dc1dc800f1ae21d646ba80a483770a44119416fa4d22b0a075c0eb0c52088410e843b009e0f8c0b782230b7a12dc02b81bb2a6e4f1472d82190acd06ee09682050ca621a40c9811d2791068e0f7823c81ff079c41440eb82ea0f742ea926b067203ac2e540fd81fe03f209ac2770501024ea5080932ce503f607e80f109a103862cc8bb681bb184c2e240718aae0fdc08b91890f8e026437c8151019101be10b805184ee0a040e1805d0dfa14f4264952d2f222c1c3f9811705921174162833724722424454805102ba5484070827480a309dc14092391216201496f878d0b0609d439295572c6a0b3c3419759032900ae073804f088d006e02f827d01ba09dc14083dd01ce104405582c90f62006c3b9878106aa083c09a805107720a2c0159499058500ae06e83dd051217240d1401b81ba0f7407380ab0f76523caae816b2dfa04640b2802b0052008c03781df011e298400d81a90eb612fc00786d70dbe1bac4cc96e300e22abc190406f84ee0a0406e83dd01ce02acaae95eb2dfa046410a816b291e095416487b108221eec008835704760b0c1358261051e05740378a0d0a1a01c400f80f103750a3e13a827705021ec412c87eb0c761e543f29242842b17940f88ca5066d037613b8281042a09d43d7828f054a1ee41ee87e702c21f8c3cd815d00be0c8c008948f04b24c6c6ca825504c2490c06e88cd0bca242493c42a585920f74a2781df0fce1a0c0b082770502085413a87af0c7a1fac02f97f7291e09f43c5825506ae19ba147c585051e12e4341808304ee0a0410a82750f5e18f43f5805f07ba513cbfb87bb04fa077c3b6878b06ae136409190332072035c2b2825511e90a3e10a801107ba5fdc2c281610f361afc1458378842b161402f869f02ba4ffc0ef8277050209f41ee97f7042a06544f288ab064508560e197dd04fa4ffc0ef83570d521aac10a8289052614b431c421585860f740b08f5d04ee0a0414482930c6618e42f282f50a7e085431282c9233a1ec4366421587c20854180428780ba070ca96828881cb1ed41ee80e5089109de084828884df5dac13a425d85b60ab2107c161097e04d20b8c1710dc9083604c92628367006430d80748187030c03a40f3807e03cc1898287002657420d7c8a70b3257a440641a9884a082a0d1c2930a19067e3e2808f0fe6135a0cdc80511725d94b948255064e00f20b6d5370103020415c41338366067c7b097b521590206040826d010204cc1578141028a085c3d182a92a5a0a3a099c133054d051619c807482670504137949102660aa4147952d055d04ce00c8217086a03b420c829b0e2e0ca437a820f0bd61ec447285071ad6482c485890905b20b4c15584a90d06095413b8859115252bc15282712e1219ac09985550b0d02060408d0e8213508c040d7fb2aaa0204084980b16610426040929f09fa60440b6980b1a962fec6c084770172511ca5e819b28d60514084419b83362e3c106419b9f9e434445f938516c505b604098113016349a084c6d3021223fc6774109994e352c5988bfb1a4e068c6c040e587ba1614bfb81612aba035c145866c81035fec08484fd011260440e080e5301652f404081c109fa0224c058145297a18ac3e0981101ca4a7c3f88193002a249cad986432aa61dcc014812d08760eec74c8ac2828b1f0494f84fd2dda0d9c0cd944481f716540a280fb22b1052688c8fb703c641b207bc1af270a4982040c0810255031601580230292395202bc05701ee03fc03f816d237617441d186230f765a6c2ee80bd16720baa04bd4d12b3a03141b2405780ae039c1e8804e80af015c10e809700ae06c438481a880af5a6c768862902ca188c2ee8057124e017202bced10c52) (ReplayFast.packedGroup 6 0x6c10b82c9121222dc45497072f320f140988e7c80e304d400d82170f5201c413e81fb252a200c13a8721064a0b0a0fdc135059248e416282770bca07c40f6c289003a070a038c1f703da07dc09a801b042e1ea485482c307e20b2403881fb2fba0cb20fdc38f00e107de1ab81df03ee04d400d82170f5242a41619295071e09d20fbc2c904ee07c4144813524720b1400d82170b6a0d5c0ef875f0f5242a4161838f04ea01bc0a3825d03e71de48c541ed83da04d400d82170f5242a416182c910f60ffc14e81952fba01c20f6c2c9026a006c10b87a929320b0c45b801b042e04d43f5878f0aaa4884a0f826e80e3006c10b81350fd609d431e8ae9028e01bc144400380e2000a028c051000502be057800281fb03f4001406f80de000a080c10100050746199800283431ce40d041cf8682000a036c06d0005011e0238002838b071400140318062000a008c011000506160c280028313062400141c9af26000a04ec09d0005045e08b8002836335b400141a98e7255020ccd277000504160828002807300e4001417d8a06000a0bcc655000505be39c84cc82cb1ce4259416186b2000a0afc6bd0005056e4b18002829f20b4001414b88f6000a0a3c7390629050e39c871a8277126c00141398452000a09bc673000504ce39c82f2825b1ce416b41239b36000a090d5550005047639c96e682371ce4abd411387ee000a088c571000503ce12b800281d7148400140e98e720c2a072c53700050376353800281b31a9400140d78df2000a064c7390d75031e2998002818b1d6400140bf817e179416585572792072205fc04504a20b0c2f582c68173524400640b583e6044a057c2bd01b902960f3830880c71acc031409d8072355204dc29704450236269813680b307042d4403daff601d200ec12502b5000e1138003007a096400e82a309fa08c42f6917f0485007600e80030be60a8a00ec08d04860164118803d04b2007411f809b045a103c0c68304813700f412c808d0486007411f80b90006186c146805904620d5c151817d054210d44dc88430f522cf200ec0030aae00742f184c9039d0076001861b051a0164118808d04861c7c01e8259003a05e404d84df0459026e01e8062803b54dc01e825900b208c4116843302f6000c30d828d2fba0894435890723020c7c00e408da2fe000a02cd7b7000500f600185570fe613ca001c24b000608fc01e825500b208c43d88721011a096421a85eb1016242c42f809b013a090c05c8901061a08b414c923c813b026c151975d044d026e001823f00b208c4390824b011a09642f587b1086a202c485885f054600f412a809b045a54dc126817905360c3405c8243051a17acacd8123044e17d481d409b800608fc02c82310e42092c04682590bd61ec421a880b120e4604151803d04aa0fc41d0890107f2064c14680b5017210441e88243179e03a42fa85772d36026a046c05900e901f61b0824c80b30424151403d807a08c4022c109008a343a01ec24b100200f42f582270366096201ec24b0f62000c11f80590cd2023400c828d04b20e84a198435045a242c484953725c600f496f8867115205e434b876b2d9a091c001823f00fa54dc9718697013a0ee41e283d923ba013c052870307e9029614686970f220be48bb823502460e2a04ec715049501f697183672a6e1fd400c8cc3247a1b6c371956300fa0f646a2809d077205940cc801505f9023602c8669000608fc390824b0f62200403a8259049a50cc116890b02fa46f44dc92df100a05e43af889b049252fc11a8247065e1a5c32685830ca21bc40e782a3048611749414059844a1f1410382250f8a44cc11287c5007a08b4001823f04961ec41d0828c807b000c11f8259086a0d9c8f683bb0786173c21d81650d19000e125800304b202341469423046217ac3d8803d045a10cc02c82252fba05e49de8d9280b309643ea828c807b089c125800304b2508c11885eb011a0c94a9b928f0562089402f8697014a00f412a85b500b2090c2e18703039d00f6113928f031a54dc8bd8003007a005421c957d07720594244403d80064a3c125808d044e0c94158818d044a00f418d96ff037a1cdc067807f00f6090c249812708ee16b2052c17904b217ac14680a507564d745b08252814b091c11b82250d2e0cbc35d96cd21de0a8c45e85f5114a160c121408d811a508c118408d871e0cd4125800304b217ac11287b3049a08b4219880b120e4604126822d04b2466c0d481788007096c0014045808a0234084806507ba039c0168448808b029404687b523924a7c02280e4815b07eca3540a5821200b40a74045808a0062046c1090751021e2f4824e80b7567409640418eb21f9c05f403f83fa0832016c05b010e005404b802d04020cec0468133219900b6687808703820104016803e812f017c68740879a1e0a2400c87df0569016e02082fe805b1f7c016861e8083022c020404b927657e4095404180824a7c3f888010872005409a814103ee55dc8e587b505461ccc13180d90a82099c41893f50fce02e43cd82951b2a26541a984d905ba0dba020c039292e10e4687804123962a1c246804b052a4a7c35f879b106221b43da87f1002a080c244404b8b9a1f9a01fc05b018e00fc02d8015051205c4144944b028500fe00a803f02d6012c0b88288807f)))) (q (q (ReplayFast.packedGroup 6 0x40c7838f00ed02a642381b28007044c09c80c702425d7401d85f50366045c36d80d7000618c443b80fd002a03142d196fe800700ec09081b3000604e406385f5076a05d431a403b8bea546c01d81b3000900ee052808f00764b92052c05f000100ee05585c70b9217d40598001014a02a4b60803a814b02947dc40b38bea02acae980a50c6a02ac0df918b0f0e28ba055c0a50bea18ca054c53509822a8c0dd40a580be0004a8d861b036617d400291b729dd028e0c980a8810f07042cc8159114d01ae0c9800480cf037406c801e8083498436d86e305621b3a002c041003600140f081db0156019c21b90752b662992033c041003600140f0806a800b019c05595b3000a10dc55940058082001400d40678082006c033913c80a7068c0f78086808302ac05480a50036003c10f8221002a02cc051843700a600041b883d1077202dc84e905f216e222c79b90a302ae00cc0718ad30b3a010485d40b794fa42b2059c0b3003642b405d90bc816702ac21b833c81573c346ff801a8153006c62d801b033a02a4ad98423003502a621b8488814b029417840538fea006c91e928f0db61b8c02986cf0145029600d8211084602942f1855f0aae1de4b7e840f00024fd468740a58422006c21180a5081e0002052c0a9023256cc4618029099e135437086ed0622006c01782c1076e2d04b7780d5014a0672054d5b3081e000430d814d2aa601ec2be8488814f017ca278000814b006c00291b7217901e6ae2816b2726512c9c28115199621dc99d8597014a60240b5944b0b2e1ba403c858d2746461c8df80d1230e02ac261801302a2041409986c2814b1b8c37693cf01f2146a006c00d014a3e2c0e990648147037c083409f85fe10d41314095a3ba5e9c22440598bea006c3198401176a0162039c60103961cec5704061884a0182038c4791599018620e800080a7108c104801a8083125c551402398c601040f380b28003008c108802300c20224100801500025e9c027801905de064c11080b500a601c409f8073282e1b8404a40738212064c03984c90afa08e426780a906463d7a049c21b01520902039c0950325014e0008023016a0424110821f00c2022410080152f4e013c00c819312a2006c2ec862b006a46dc05183b900a6024c0628317016635d4053807305c605241bf81c68127064c2ec8e412086024c11c832306f9014e01a91b70c56088410f82bb0112005417b8111109e0a4c00580530292125c13f811f016e027c1f98093032e218a05bc00b062e15ac0ff40b38b120312051c035236e02240514071a36e04542ab83ac80c3018401140698d8a006a011c0230912566c000405d891648b202dc099270a03940664023803200044a884370036208449d400d814a07540f48f8680030004011800d0032006c02d84370c9246fc450405b98b6006a011c0010032008c084805b0fe601bc02e853b114101763f9852d05d5016e0068019086e000400c801b00ba2282011c00d00e2000400c801b004646fc02d87f102b1016e00d81591a1e179400d87750efe1fcc54f806f015616ac28b8df480470004450400d8002229a002d13d03ba3f5a000c21100020014007862f01e200640028dc900365674175852d28d6526c1878ab30bda4dbc115400180b600340448000801b008c00682108047006400d91bf124d0036002862f019611f400b4005842200d400c8071040201a400d80150c5600144939553004646fc5618109016e01bc90f821f0442009c6d78e41060600346004005803208440388109016e01bc1008069043e088400a862b0c52013c00d95d70a3200148df833d15860b54ae28a831c820c72002c51902e600141748e731dca076472640058a2e13b40598a6b032e0b440d390612162425485290b904f6001205bc0190422087c110801b0bea02dc49395d72936288c06540b78032084410f91bf2bb246740134069802a00d4315804f02b606142f0967900d101c602d800080df188401a862480b7006400d805b0822149460b880900dd016e208805a80df10dc02ed1bf10190146117832904a1006e143813500ba1c6413a8721058652ec341805102f64a3c13e86c90592006c10b87eb24422ba4478890303ed017602882c9026a006c10b87a905ce0b8402e82c5066e48e4485890910be225445c88a9116e01bc13a87c50aaa5e643869707244206c49dc810b08e211cc95589230d061cc4ba58839058609540c8817f016e14a417d830680df0a2409a82c900ba0b1491c890b100a006c10b90c700dd01760e1805d00e2057416481350036085c3d487f301d6242440185e5003a0a22075c01b042e16d409a87a9116e488408694130d0609d40a581b10bca03aa038c05d024a0a22028c05d00a209f403889072302242416481350036085c3d487eb0fe6048c3c88357082a0c641ff82c30d960a740ca97dd04ea15d4341814702fa0742091c071121222dc164801b042e077c91082c900e2242445b8051026209d413e89072302006c10b81350d06051c343815d0cba06541c183230386048c144413184fa04d400d82170f521f14910868329760b0c22084111b550146a9b80710262242c164801b042e06540cd80510511066e13a88b9100a006c10b90c7028e1bd4162886f05861cdc0cd4131826a09dc09885e503e207b419b413180e2) (q (ReplayFast.packedGroup 6 0xc6009800d003a106c21d801900360014362801b087600fc0b8402780ba006a009c0130072112410f822100ce031409b80f28027039c006841b0032001400d8007002e21dc01780e700c2003420d8019000a001c00b939510ee087c00a8403003a46dc9d183bb00260994abf81730526120c01181a516f60bd427c40238652014a00bc01b03f21122006c00d000e01143fa942f0186006c04380310c72012cae28a68801b54dc006804d272a005c0e48022802f001c10e803b0035003601a821d0c565bb4a9b821d0036088400a80070fea0d9c126804f001a35140208011867a249a006d7a7272a46dc34a83b9051635d40624007a7d60114a9b928f003200440068015009e5e9c9ca8017007e059c9d1884f05da2f1403780071aae15340eb401785e201149f582b100320d9c947804f077a1f1c0f89537077245ec02f8089272a5e9c00a92470fea087c1108d71018201bc17683a7004e35d47208016804f00540bc8016801b4fac947959b2a6e4a3c008805109124fac00c801b2bd237e4006802680a34dfc2444027a7d6006400d804505da01bc0384011a7d6006400d8027008a0ac49f59537251e0064192818d0022017c00c826d057203b41388141003a000c02b80310bca0aac154821306620afc33882552dde0abcb7896e9091d0046158815f00220aba01dc0272a6e017c04040278f92343c3e4803b004e015402881c100b20134018804a80a354dc02281c1002a343c02b800b00a210d405c405980b202b40018d0e80b3343c00180d280ab009c01d9537008a070400e80050316015499d95c510ee002c2cd8051012a10d405f903680ab070400280450d8a00bc00a93e3272a46dc0b391f900161454028804f086a2f140d68053817e355a013c027003a022a013d3eb0f9207043f98d0f000601340c68027086e033c9bd807b0c6d009e3e48d0f009a00c40e0818b014206342f982b1007654dc0138053239a55f40de807b245259dc0b7807280a71f249f58d0f2a6e009c0c1804c804f0134018822100aa009a01dc04500a600ec158815f047100ee02987c9008a070401d801d05fd014e3e481c1086a016401d801d04c500ee1b380392a6e343c2f98003009a03dc0c68031007658cc0298a328077343c0e480270075016601c82b103321f24a9b93eb04aa07040b082b102be4a3c19280af04c2035c03181810372054c02c828280c700e400e80030062053c06d405984e65baa025c04b0c71015e2f9801c80ab49a493d80152451014e31c9637018900c6315805316b618acaba80210061014e01095750c560184b80803b891200c600d95b3127500964108cba804700940118039003a17e400d85f30006112401d806d0062036a012c161007200742fc85f30006009c0128448807b00e4224403b8fe6021a018cbb526f5009600d802502d204aa00fc01d004e17e400d80030c7206a40d084bd003e050c07a812b29521222013c01d0be617dc2f2862b0046009cb4d8869006200546ba868304721c4c1f587b11006242445b9221055d00c601388692d36008c00e86290c5600c43f3843f1ae900c600e8629004e5a6c00b80310bae544c32b81628063009c434969b00460074314862b0bf2005c00a93f708ce12e46ba4027807600c4001801d0be6144404680230c5218ac00a821f014e00f40268001004e023cab8819f0db2047201dc003003a17dc2fc862b0046020c01d8053002a006c2f287f3009a000401383d1197202f4ab8819f193a1e9c36c8711047204a409793db036e46f40da4053802a00f601e804d000100f60138cb9033e032464e403b803a18a40534031a786114c2f040238046007431580272ae200540ad4023803a18a4315969b007206240188016803b008c01c801d0276040400e821d000a46dc001829f006f006c017c05716fe3f240f290748047008c0008371003a00bc01e800527ee46dc001829f003600dc434966907a21f141dc849500865a6c5c68173050a0524149827f023e125c1e48873143a3d8478c81e31e5900de00093c90ef259a2011c01d005e00f400291b706ce008c9e4877900fa013c1de4023805e00f4126802f007a0014084801d00065e9c1108093003a00bc01e8005236e000c14f9537002a0194084804f1cfa00ec02193952f4e0ee4abf80370442087c00d800b0292065c13f811f00463904077881d00a6153201dc01d005e00148db801b00065304011402f803a186c2ab87c72a5a00040c38367005e54dc0a8800f009e0acc1dd96312afe059433186d90bb500be30d80a4803b007430d80010d6600140c6952d2a6e02c400d87c7027a000c03180d300b90076084803d005e0074001800526f61b543188011176900be0d98003003a001436a863126f601ec04c937d293600ec17793f730120004017810f1b861b0a01dc1b3000a000c00e80632709007601d881b003900ee090801d8366006c3ed803d000a57ac3194003800607cc03f40038152000c8bf807700760164110975d236e005443b85f5003a006c267805519ae39143978085023603240554085811e013c70b407fa2fe02a403b803b00b2087c2fa84cf2d0613048c58787284901de39b917f0152006c001975d099e17d403b807f010602142988ba91c8a256ca258631002a02ae63180ff0b1101de39b80a92eba17d48c580630abe) (ReplayFast.packedGroup 4 0x4601692f31a1d00360008019000f006c002c005247a0adc1b3953701c207043fa80412c660042002c00703820934006804f23ba070400287f50d5e24ea006c0072a6e0ee4006803d001f24ec0968448801b070412697a72a6e4e54002837c800f07041269537000a001c9ca97a706f9001e0e080972a6e001c9348df900f6015ca254007ab6648b4002c35d003600140038045013d00160038045001a0074009835d0036009c00b8015043e003c00296ed10ee54dc9ca802b0836100c21d8127005e04548fc805f0776253c74c817302da008c95281c703d202fcac0843516d100be00b800d06ba001c0028877006d00ae00a94910055005e0068633001a0d7400280270026001c01780e9002d00be00d86c50036332c03c933b18660734631402786ba004c00680070072001401880610836025401784490c6600ec06297011996009a01dc177000a006c00e829701364edc079805b0fb637e4081402f86ba0034002801b000e087c43b803b289600ba01dc00700620d7410f800d000a00ec08a91f90836013c20183bb00260074b768e99013a0baa01dc0310836013c006800f012100c601c80e7088e00ac0e793c4802701140188013003207ac03a40138062004c0068007007611841108a96807701a400d87f5043e013c0f583b3005d))) (q (ReplayFast.packedGroup 3 0x8843158021006a029c00d800500020dc4004800b00260ee449387992bd2032c64e8a6b032e0e6c0b28aa30066069c84a84970092429413c89668027554c0d5833c8013008400d80050002003c01a862b0442087c001843b002a0184062815b031200244ed9553171a00a46a44009877247d47208779008e17841754003801e10ec044801500c21f3c0fa939500360014000819327ee0bbc1b8944f0012175c68791b710ca087c110862b016a000c1dc8495002603140e28e988027010c0a480131c8213ac00f40138016065c6318b9701f60554019859c801f018400880210036001400083d1007a06bc012800f0771) (q (ReplayFast.packedGroup 1 0x6c00280a280070004001841b000e007410e806a800f1d9c001c0610032001c1004001801e022400080a71a1d0006001800f0876022400a8061043e) (ReplayFast.packedGroup 0 0x1a082c001801100060004a5e801d028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35157 : (runProg 6 (evenMask 217) (s35157,get4 s35157 0) p35157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h42 h46 h64 h78 h91 h95 h96 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u46 (R u42 (R u14 Z2355 14) 42) 46)
  have u48 := (R u46 (R u42 (R u14 Z2361 14) 42) 46)
  have u38 := (R u46 (R u42 (R u14 Z2366 14) 42) 46)
  have u62 := (R u46 (R u42 (R u14 Z2367 14) 42) 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35157 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,Z7079,(R u1 Z5 1)⟩,⟨Z746,(R Z4480 u38 38),Z746,Z746⟩,⟨Z1473,(R Z5291 u45 45),Z1473,Z1473⟩,⟨Z2435,Z6078,Z2435,Z2435⟩⟩,⟨⟨(R u68 Z171 68),Z3596,(R (R Z7291 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z989 4),(R Z4659 u48 48),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1797,(R Z5526 u38 38),Z1797,Z1797⟩,⟨Z2665,Z6312,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z379 68),Z3875,Z7644,(R u68 Z379 68)⟩,⟨Z1137,(R Z4950 u62 62),Z1137,Z1137⟩,⟨Z2004,(R Z5693 u38 38),Z2004,Z2004⟩,⟨(R u117 Z2784 117),Z6678,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z637,Z4192,Z637,Z637⟩,⟨Z1305,(R Z5133 u38 38),Z1305,Z1305⟩,⟨Z2210,(R Z5828 u45 45),Z2210,Z2210⟩,⟨(R u121 Z2941 121),Z6899,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R (R Z7117 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u96 Z804 96),(R Z4504 u38 38),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1533,(R Z5332 u45 45),Z1533,Z1533⟩,⟨Z2451,Z6146,Z2451,Z2451⟩⟩,⟨⟨(R u65 Z219 65),Z3707,(R (R Z7342 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u53 Z1038 53),Z4682,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),(R (R Z5559 u45 45) u48 48),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2695,Z6390,Z2695,Z2695⟩⟩,⟨⟨(R u14 Z452 14),(R Z4076 u38 38),(R Z7733 u95 95),(R u14 Z452 14)⟩,⟨(R Z1179 u95 95),(R Z5005 u48 48),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2027,(R Z5723 u62 62),Z2027,Z2027⟩,⟨(R u53 Z2821 53),(R Z6739 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z657 14),Z4252,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1335,(R (R Z5170 u45 45) u62 62),Z1335,Z1335⟩,⟨Z2233,(R Z5846 u48 48),Z2233,Z2233⟩,⟨(R u121 Z2979 121),(R Z6937 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3452,(R (R Z7151 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z899,(R Z4546 u62 62),Z899,Z899⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5366 u48 48),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6206,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z315,Z3778,(R (R Z7410 u64 64) u128 128),Z315⟩,⟨Z1090,Z4708,Z1090,Z1090⟩,⟨Z1871,Z5578,Z1871,Z1871⟩,⟨Z2716,Z6474,Z2716,Z2716⟩⟩,⟨⟨Z526,Z4118,Z7801,Z526⟩,⟨(R u96 Z1216 96),(R Z5041 u48 48),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2072,(R Z5750 u62 62),Z2072,Z2072⟩,⟨(R Z2883 u64 64),Z6786,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z705,Z4293,Z705,Z705⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5190 u62 62),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2275,(R Z5866 u62 62),Z2275,Z2275⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7002 u95 95),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3548,(R (R Z7187 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u91 Z948 91),Z4618,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u42 Z1726 42),(R (R Z5401 u48 48) u62 62),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2608,(R Z6258 u95 95),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z345 4),Z3829,(R (R Z7521 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1118,(R Z4730 u62 62),Z1118,Z1118⟩,⟨(R Z1971 u110 110),(R Z5675 u38 38),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2744 117),(R Z6592 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4160 u45 45),(R (R Z7847 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u121 Z1268 121),(R Z5081 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),(R Z5809 u62 62),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2920 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z721,Z4380,Z721,Z721⟩,⟨(R u91 Z1430 91),Z5232,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2346 u110 110),Z5990,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3100 u128 128),Z7050,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3235 u64 64),Z7085,(R u1 Z13 1)⟩,⟨(R Z754 u95 95),(R (R Z4487 u38 38) u48 48),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1496 u95 95),(R (R Z5296 u48 48) u62 62),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2439,(R (R Z6098 u64 64) u128 128),Z2439,Z2439⟩⟩,⟨⟨Z175,Z3620,(R Z7298 u95 95),Z175⟩,⟨(R u68 Z1004 68),(R (R Z4665 u48 48) u62 62),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,(R (R Z5530 u38 38) u62 62),Z1805,Z1805⟩,⟨Z2670,Z6330,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z395 1),Z3883,(R (R Z7666 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1153,Z4974,Z1153,Z1153⟩,⟨Z2010,(R Z5697 u38 38),Z2010,Z2010⟩,⟨(R u117 Z2788 117),Z6702,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z641,(R Z4222 u45 45),Z641,Z641⟩,⟨Z1313,(R Z5137 u38 38),Z1313,Z1313⟩,⟨Z2216,(R Z5834 u45 45),Z2216,Z2216⟩,⟨(R u121 Z2945 121),Z6907,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,Z7130,(R u65 Z31 65)⟩,⟨(R u1 Z819 1),(R Z4512 u38 38),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 Z1541 96),(R Z5338 u62 62),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2487,Z6158,Z2487,Z2487⟩⟩,⟨⟨Z264,Z3719,(R Z7365 u95 95),Z264⟩,⟨(R u117 Z1056 117),(R Z4688 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),(R Z5563 u45 45),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,Z6410,Z2700,Z2700⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4088,(R (R Z7753 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1186,Z5025,Z1186,Z1186⟩,⟨Z2040,(R Z5729 u45 45),Z2040,Z2040⟩,⟨(R u117 Z2835 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4267 u38 38),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1339,(R Z5175 u48 48),Z1339,Z1339⟩,⟨Z2238,(R (R Z5850 u48 48) u62 62),Z2238,Z2238⟩,⟨(R u57 Z3000 57),(R (R Z6958 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,Z7160,(R u4 (R u1 Z92 1) 4)⟩,⟨Z908,(R Z4590 u45 45),Z908,Z908⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5383 u48 48),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2576,Z6226,Z2576,Z2576⟩⟩,⟨⟨Z323,Z3784,(R (R Z7452 u64 64) u128 128),Z323⟩,⟨Z1101,Z4717,Z1101,Z1101⟩,⟨(R u117 Z1905 117),(R Z5582 u62 62),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4125,Z7818,(R u91 Z535 91)⟩,⟨(R u96 Z1222 96),Z5048,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2078,(R Z5791 u45 45),Z2078,Z2078⟩,⟨Z2895,Z6796,Z2895,Z2895⟩⟩,⟨⟨Z709,Z4301,Z709,Z709⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5201 u48 48),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2287,Z5870,Z2287,Z2287⟩,⟨Z3052,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3568,(R (R Z7201 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u91 Z958 91),(R Z4629 u45 45),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1761,Z5409,Z1761,Z1761⟩,⟨Z2613,Z6274,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z352 4),Z3837,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u4 Z352 4)⟩,⟨Z1122,(R Z4914 u48 48),Z1122,Z1122⟩,⟨(R Z1975 u110 110),(R Z5679 u38 38),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2749 117),Z6606,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4166,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5087,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5816 u62 62),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 Z2929 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z725,Z4408,Z725,Z725⟩,⟨Z1435,(R (R Z5250 u38 38) u45 45),Z1435,Z1435⟩,⟨Z2419,Z6010,Z2419,Z2419⟩,⟨(R Z3104 u128 128),Z7058,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3260 u95 95) u128 128),Z7090,(R u1 Z18 1)⟩,⟨Z758,(R Z4492 u38 38),Z758,Z758⟩,⟨Z1500,(R Z5305 u62 62),Z1500,Z1500⟩,⟨Z2443,Z6110,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z202 65),Z3651,Z7305,(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),(R Z4670 u48 48),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨Z2677,Z6342,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z421 65),(R Z3966 u62 62),(R (R Z7686 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1158,(R (R Z4994 u38 38) u45 45),Z1158,Z1158⟩,⟨Z2014,(R Z5701 u38 38),Z2014,Z2014⟩,⟨(R u53 Z2807 53),Z6713,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z647 u78 78),Z4238,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1320,(R Z5146 u62 62),Z1320,Z1320⟩,⟨Z2221,(R Z5838 u48 48),Z2221,Z2221⟩,⟨(R u57 Z2950 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R (R Z7136 u64 64) u128 128),Z35⟩,⟨(R u65 Z849 65),(R Z4524 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,(R (R Z5355 u38 38) u45 45),Z1568,Z1568⟩,⟨(R Z2502 u110 110),Z6170,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R Z279 u78 78),Z3729,(R (R Z7382 u64 64) u128 128),(R Z279 u78 78)⟩,⟨(R u117 Z1064 117),Z4696,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R Z5567 u48 48),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,Z6438,Z2705,Z2705⟩⟩,⟨⟨Z493,Z4101,(R (R Z7768 u64 64) u128 128),Z493⟩,⟨Z1198,(R Z5032 u45 45),Z1198,Z1198⟩,⟨Z2061,(R Z5735 u48 48),Z2061,Z2061⟩,⟨(R u117 Z2845 117),Z6769,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z666 14),Z4278,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u91 Z1376 91),Z5179,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2242,Z5856,Z2242,Z2242⟩,⟨(R u57 Z3011 57),Z6980,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,(R (R Z7166 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z915,(R Z4596 u48 48),Z915,Z915⟩,⟨(R u65 Z1689 65),(R Z5393 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2584,Z6236,Z2584,Z2584⟩⟩,⟨⟨Z330,Z3791,(R (R Z7473 u64 64) u128 128),Z330⟩,⟨Z1107,(R Z4721 u62 62),Z1107,Z1107⟩,⟨(R u117 Z1913 117),(R Z5586 u62 62),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z6526,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,Z7825,(R u4 Z548 4)⟩,⟨(R u96 Z1228 96),Z5053,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2082,(R Z5796 u48 48),Z2082,Z2082⟩,⟨(R Z2906 u128 128),(R Z6820 u95 95),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z713,(R Z4306 u62 62),Z713,Z713⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5223 u38 38),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2292 u106 106),Z5958,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3583,(R (R Z7256 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u4 Z973 4),(R (R Z4641 u45 45) u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨Z2639,(R (R Z6290 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3858,(R (R Z7565 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1126,(R Z4929 u45 45),Z1126,Z1126⟩,⟨Z1981,(R (R Z5684 u38 38) u45 45),Z1981,Z1981⟩,⟨Z2753,Z6634,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z587 68),Z4177,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1288,Z5109,Z1288,Z1288⟩,⟨(R u42 Z2160 42),(R (R Z5820 u45 45) u48 48),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2933 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z732,(R Z4413 u62 62),Z732,Z732⟩,⟨Z1447,(R Z5277 u45 45),Z1447,Z1447⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z6028 u64 64) u128 128),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7065,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R Z7098 u95 95),(R u65 Z23 65)⟩,⟨(R u96 Z792 96),(R Z4497 u38 38),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u14 Z1517 14),(R Z5310 u62 62),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2447,Z6126,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z212 65),Z3689,Z7330,(R u65 Z212 65)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z5552 u48 48),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,Z6354,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z428 65),Z4058,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u65 Z428 65)⟩,⟨Z1167,(R Z4999 u38 38),Z1167,Z1167⟩,⟨Z2023,(R (R Z5705 u38 38) u62 62),Z2023,Z2023⟩,⟨(R u53 Z2817 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4245 u62 62),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1328,(R (R Z5165 u45 45) u48 48),Z1328,Z1328⟩,⟨Z2225,(R Z5842 u48 48),Z2225,Z2225⟩,⟨(R u121 Z2973 121),Z6929,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,(R Z7140 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z885,Z4538,Z885,Z885⟩,⟨(R u96 Z1643 96),(R Z5360 u38 38),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6178,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z301,Z3757,(R (R Z7391 u64 64) u128 128),Z301⟩,⟨Z1070,(R Z4702 u62 62),Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R Z5571 u48 48),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2710,Z6453,Z2710,Z2710⟩⟩,⟨⟨(R Z517 u27 27),(R Z4113 u62 62),(R (R (R Z7786 u64 64) u95 95) u128 128),(R Z517 u27 27)⟩,⟨Z1209,(R Z5036 u48 48),Z1209,Z1209⟩,⟨Z2067,(R Z5745 u62 62),Z2067,Z2067⟩,⟨Z2859,Z6777,Z2859,Z2859⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4286 u48 48),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5185 u62 62),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u42 Z2258 42),Z5861,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z3028 121),(R Z6992 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3531,Z7173,(R u4 Z148 4)⟩,⟨Z940,Z4612,Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z5397 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,Z6250,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z335 4),Z3823,(R (R Z7488 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1114,Z4726,Z1114,Z1114⟩,⟨Z1954,(R (R Z5661 u38 38) u62 62),Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z6557,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4148,Z7835,(R u4 Z557 4)⟩,⟨(R u57 Z1245 57),(R Z5066 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),(R (R Z5800 u48 48) u62 62),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2910 u128 128),(R Z6839 u95 95),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z717,Z4312,Z717,Z717⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5228 u48 48),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2336,Z5974,Z2336,Z2336⟩,⟨Z3093,(R (R Z7036 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3591,(R (R Z7277 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u4 Z982 4),(R Z4646 u45 45),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,(R Z5521 u38 38),Z1787,Z1787⟩,⟨Z2659,Z6302,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z372 68),Z3862,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 Z372 68)⟩,⟨Z1131,(R Z4940 u38 38),Z1131,Z1131⟩,⟨Z1995,(R (R Z5689 u38 38) u48 48),Z1995,Z1995⟩,⟨(R u117 Z2780 117),Z6654,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z595,(R Z4184 u62 62),Z595,Z595⟩,⟨Z1296,(R Z5129 u38 38),Z1296,Z1296⟩,⟨Z2196,(R Z5824 u45 45),Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z6887,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z738,Z4420,Z738,Z738⟩,⟨Z1469,(R Z5286 u45 45),Z1469,Z1469⟩,⟨Z2431,Z6040,Z2431,Z2431⟩,⟨(R Z3206 u128 128),Z7072,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3232 u64 64),Z7080,(R u1 Z6 1)⟩,⟨Z749,(R (R Z4482 u38 38) u45 45),Z749,Z749⟩,⟨Z1479,(R Z5292 u48 48),Z1479,Z1479⟩,⟨Z2436,Z6082,Z2436,Z2436⟩⟩,⟨⟨(R u68 Z172 68),Z3606,(R (R Z7292 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u4 Z990 4),(R Z4662 u48 48),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1799,(R Z5527 u38 38),Z1799,Z1799⟩,⟨Z2666,Z6318,Z2666,Z2666⟩⟩,⟨⟨Z384,Z3880,Z7650,Z384⟩,⟨Z1146,Z4951,Z1146,Z1146⟩,⟨Z2007,(R Z5694 u38 38),Z2007,Z2007⟩,⟨(R u117 Z2785 117),Z6682,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z638,Z4198,Z638,Z638⟩,⟨Z1310,(R Z5134 u38 38),Z1310,Z1310⟩,⟨Z2212,(R (R Z5830 u45 45) u62 62),Z2212,Z2212⟩,⟨(R u121 Z2942 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z7125,(R u65 Z28 65)⟩,⟨(R Z806 u78 78),(R (R Z4505 u38 38) u62 62),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1535,(R Z5333 u48 48),Z1535,Z1535⟩,⟨Z2452,Z6149,Z2452,Z2452⟩⟩,⟨⟨Z225,Z3710,Z7350,Z225⟩,⟨(R u53 Z1039 53),Z4683,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1833 4),(R Z5560 u45 45),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2697,Z6394,Z2697,Z2697⟩⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z4078,(R Z7739 u95 95),(R u42 (R u14 Z459 14) 42)⟩,⟨(R Z1180 u95 95),(R Z5010 u62 62),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2028,(R (R Z5725 u45 45) u48 48),Z2028,Z2028⟩,⟨(R u53 Z2822 53),Z6741,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z658 14),Z4258,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1336,(R Z5171 u45 45),Z1336,Z1336⟩,⟨Z2235,(R Z5847 u48 48),Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z6943,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3462,Z7155,(R u4 (R u1 Z89 1) 4)⟩,⟨Z901,(R Z4548 u62 62),Z901,Z901⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5370,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6210,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z316,Z3780,(R (R Z7433 u64 64) u128 128),Z316⟩,⟨Z1093,(R Z4713 u62 62),Z1093,Z1093⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5579 u62 62),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2717,Z6482,Z2717,Z2717⟩⟩,⟨⟨(R u91 Z529 91),Z4120,(R (R Z7802 u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R u96 Z1217 96),Z5042,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2073,(R Z5752 u62 62),Z2073,Z2073⟩,⟨(R Z2884 u64 64),Z6788,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z706,Z4294,Z706,Z706⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5192 u62 62),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2276,Z5867,Z2276,Z2276⟩,⟨(R u121 Z3039 121),(R Z7004 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3550,Z7192,(R u4 Z154 4)⟩,⟨Z950,Z4620,Z950,Z950⟩,⟨Z1744,(R Z5402 u48 48),Z1744,Z1744⟩,⟨Z2609,(R Z6260 u95 95),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z346 4),Z3830,(R Z7522 u95 95),(R u4 Z346 4)⟩,⟨Z1119,(R Z4732 u62 62),Z1119,Z1119⟩,⟨(R Z1972 u110 110),(R Z5676 u38 38),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2745 117),(R Z6594 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4162 u48 48),(R (R Z7848 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u121 Z1270 121),Z5082,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5811,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u57 Z2922 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z722,(R Z4390 u45 45),Z722,Z722⟩,⟨(R u96 Z1431 96),(R Z5233 u62 62),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2347,(R Z5994 u95 95),Z2347,Z2347⟩,⟨(R Z3101 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3237,Z7087,(R u1 Z14 1)⟩,⟨(R Z755 u95 95),(R (R Z4488 u38 38) u48 48),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R Z1497 u95 95),(R Z5297 u48 48),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2440,(R (R Z6100 u64 64) u128 128),Z2440,Z2440⟩⟩,⟨⟨(R u1 Z182 1),Z3645,Z7301,(R u1 Z182 1)⟩,⟨(R u68 Z1006 68),(R (R Z4666 u48 48) u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,(R Z5531 u38 38),Z1808,Z1808⟩,⟨Z2671,Z6337,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R (R Z7672 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1154,Z4975,Z1154,Z1154⟩,⟨Z2011,(R Z5698 u38 38),Z2011,Z2011⟩,⟨(R u117 Z2789 117),(R (R Z6706 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z644,(R Z4228 u48 48),Z644,Z644⟩,⟨Z1314,(R Z5140 u45 45),Z1314,Z1314⟩,⟨Z2217,(R (R Z5835 u45 45) u62 62),Z2217,Z2217⟩,⟨Z2946,(R Z6908 u95 95),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,Z7132,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4518,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,Z5339,Z1544,Z1544⟩,⟨Z2489,Z6162,Z2489,Z2489⟩⟩,⟨⟨Z270,Z3721,(R Z7367 u95 95),Z270⟩,⟨(R u117 Z1058 117),Z4690,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),(R (R Z5564 u45 45) u62 62),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,(R Z6414 u95 95),Z2701,Z2701⟩⟩,⟨⟨(R Z490 u106 106),(R Z4090 u45 45),(R (R Z7758 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1189,(R Z5027 u62 62),Z1189,Z1189⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5730 u45 45) u62 62),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u117 Z2836 117),Z6749,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4268 u38 38),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1340,(R (R Z5176 u48 48) u62 62),Z1340,Z1340⟩,⟨Z2239,(R Z5851 u48 48),Z2239,Z2239⟩,⟨(R u57 Z3001 57),Z6969,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,(R (R Z7162 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z911,(R Z4592 u45 45),Z911,Z911⟩,⟨(R (R u96 Z1658 96) u128 128),Z5387,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2581,(R (R Z6230 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z327,Z3786,(R Z7458 u95 95),Z327⟩,⟨Z1103,Z4718,Z1103,Z1103⟩,⟨(R u117 Z1907 117),Z5583,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z6494,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u91 Z538 91),Z4126,Z7821,(R u91 Z538 91)⟩,⟨(R u96 Z1223 96),(R Z5049 u62 62),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2079,(R Z5792 u45 45),Z2079,Z2079⟩,⟨Z2897,Z6798,Z2897,Z2897⟩⟩,⟨⟨Z710,Z4302,Z710,Z710⟩,⟨(R Z1418 u27 27),Z5205,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2289 u106 106),(R Z5871 u62 62),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3072,(R (R Z7015 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3569,(R (R Z7237 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u91 Z961 91),(R Z4630 u45 45),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1762 u106 106),(R Z5410 u62 62),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,Z6282,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z353 4),Z3839,Z7544,(R u4 Z353 4)⟩,⟨Z1123,Z4915,Z1123,Z1123⟩,⟨(R Z1976 u110 110),(R (R (R Z5680 u38 38) u45 45) u48 48),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2750 117),Z6622,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4169,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5103 u38 38),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5817 u45 45) u48 48),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z2930 121),Z6875,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z728,Z4409,Z728,Z728⟩,⟨Z1436,(R (R Z5256 u38 38) u62 62),Z1436,Z1436⟩,⟨Z2420,Z6018,Z2420,Z2420⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7059 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3261 u95 95) u128 128),Z7092,(R u65 Z20 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z4493 u38 38),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1505,Z5307,Z1505,Z1505⟩,⟨Z2444,Z6114,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z206 65),Z3661,(R (R Z7306 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),(R Z4672 u48 48),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,Z5538,Z1816,Z1816⟩,⟨Z2679,(R (R Z6346 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z422 65),Z4050,(R (R Z7687 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1161,(R (R Z4995 u38 38) u48 48),Z1161,Z1161⟩,⟨Z2016,(R Z5702 u38 38),Z2016,Z2016⟩,⟨(R u53 Z2808 53),Z6716,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z648 u78 78),Z4242,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1322,(R Z5157 u45 45),Z1322,Z1322⟩,⟨Z2222,(R Z5839 u48 48),Z2222,Z2222⟩,⟨(R u57 (R u42 Z2954 42) 57),Z6917,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,(R Z7137 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z859,(R Z4526 u48 48),Z859,Z859⟩,⟨Z1569,(R (R Z5356 u38 38) u48 48),Z1569,Z1569⟩,⟨(R (R Z2503 u110 110) u128 128),Z6172,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3753,Z7385,(R Z280 u78 78)⟩,⟨(R u117 Z1065 117),Z4698,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R Z5568 u48 48),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,Z6442,Z2706,Z2706⟩⟩,⟨⟨Z500,Z4104,(R Z7777 u95 95),Z500⟩,⟨(R Z1203 u32 32),(R Z5033 u45 45),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2064,(R (R Z5736 u48 48) u62 62),Z2064,Z2064⟩,⟨(R u117 Z2846 117),(R Z6770 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4280,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u91 Z1377 91),Z5180,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u42 Z2244 42),(R Z5858 u62 62),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u57 Z3013 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3527,Z7170,(R u4 Z144 4)⟩,⟨Z916,Z4600,Z916,Z916⟩,⟨(R u65 Z1692 65),(R Z5394 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6238,Z2585,Z2585⟩⟩,⟨⟨Z332,Z3799,(R (R Z7478 u64 64) u128 128),Z332⟩,⟨Z1108,(R Z4722 u62 62),Z1108,Z1108⟩,⟨(R u117 Z1914 117),(R Z5654 u38 38),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4136,(R (R Z7826 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1231,(R Z5054 u62 62),Z1231,Z1231⟩,⟨Z2083,(R Z5797 u48 48),Z2083,Z2083⟩,⟨(R Z2907 u128 128),Z6826,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z714,(R Z4307 u62 62),Z714,Z714⟩,⟨(R u91 Z1422 91),Z5224,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2293,Z5962,Z2293,Z2293⟩,⟨Z3076,Z7028,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3585,(R Z7262 u95 95),(R u68 Z164 68)⟩,⟨(R u4 Z976 4),(R (R Z4642 u45 45) u62 62),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,(R Z5415 u62 62),Z1770,Z1770⟩,⟨Z2645,(R (R Z6292 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z366 68),Z3859,(R (R Z7566 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1127,(R Z4930 u48 48),Z1127,Z1127⟩,⟨Z1982,(R (R (R Z5685 u38 38) u45 45) u62 62),Z1982,Z1982⟩,⟨(R u53 Z2754 53),Z6642,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4178,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1290,Z5110,Z1290,Z1290⟩,⟨Z2189,(R (R (R Z5821 u45 45) u48 48) u62 62),Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z6884,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z733,(R Z4414 u62 62),Z733,Z733⟩,⟨Z1448,(R Z5278 u48 48),Z1448,Z1448⟩,⟨Z2428,Z6034,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7066,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,Z7108,(R u65 Z24 65)⟩,⟨Z793,(R Z4498 u38 38),Z793,Z793⟩,⟨(R u96 Z1527 96),Z5311,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2448,Z6129,Z2448,Z2448⟩⟩,⟨⟨(R u65 Z213 65),Z3691,(R Z7334 u95 95),(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),Z4678,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),Z5554,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z6362,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z430 65),Z4060,(R (R Z7711 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R Z1176 u95 95),(R (R Z5000 u38 38) u62 62),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2024,(R (R Z5707 u38 38) u62 62),Z2024,Z2024⟩,⟨(R u53 Z2818 53),Z6733,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4246 u62 62),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1331,(R Z5166 u45 45),Z1331,Z1331⟩,⟨Z2228,(R Z5843 u48 48),Z2228,Z2228⟩,⟨(R u121 Z2974 121),Z6930,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,(R Z7142 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z891,Z4540,Z891,Z891⟩,⟨(R u96 Z1644 96),(R (R Z5361 u38 38) u62 62),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6182,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z302,Z3763,Z7395,Z302⟩,⟨Z1076,(R Z4703 u62 62),Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z5572,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2713,Z6462,Z2713,Z2713⟩⟩,⟨⟨(R u91 Z522 91),(R Z4114 u62 62),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u91 Z522 91)⟩,⟨(R u96 Z1210 96),(R Z5038 u48 48),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2068,Z5746,Z2068,Z2068⟩,⟨Z2878,(R (R Z6778 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4288 u48 48),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5187,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R Z2267 u48 48),(R Z5862 u62 62),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6998,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3534,(R Z7179 u95 95),(R u4 Z149 4)⟩,⟨(R Z941 u27 27),(R Z4613 u62 62),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1706,(R Z5398 u48 48),Z1706,Z1706⟩,⟨Z2602,Z6253,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z339 4),Z3826,Z7502,(R u4 Z339 4)⟩,⟨Z1115,Z4727,Z1115,Z1115⟩,⟨Z1957,(R (R Z5672 u38 38) u45 45),Z1957,Z1957⟩,⟨(R u117 Z2741 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4154,(R (R Z7836 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u57 Z1253 57),Z5067,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R Z5801 u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2911 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z718,(R Z4373 u38 38),Z718,Z718⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5229,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2342 u110 110),Z5978,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3094,Z7037,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3593,(R (R Z7282 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u4 Z984 4),(R Z4648 u45 45),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R Z5523 u38 38),Z1788,Z1788⟩,⟨Z2660,Z6306,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z373 68),Z3863,(R (R Z7632 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1132,(R Z4944 u45 45),Z1132,Z1132⟩,⟨Z2001,(R (R Z5690 u38 38) u48 48),Z2001,Z2001⟩,⟨(R u117 Z2781 117),Z6662,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z599,Z4186,Z599,Z599⟩,⟨Z1299,(R (R Z5130 u38 38) u45 45),Z1299,Z1299⟩,⟨Z2198,(R Z5825 u45 45),Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z6888,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z740,(R Z4470 u38 38),Z740,Z740⟩,⟨Z1470,(R Z5288 u45 45),Z1470,Z1470⟩,⟨Z2432,Z6042,Z2432,Z2432⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7073 u95 95),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3233 u64 64),(R (R Z7081 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z752 u95 95),(R (R Z4485 u38 38) u48 48),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1481,(R Z5294 u48 48),Z1481,Z1481⟩,⟨Z2437,Z6092,Z2437,Z2437⟩⟩,⟨⟨(R u68 Z173 68),Z3611,Z7295,(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R Z4663 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,(R Z5528 u38 38),Z1802,Z1802⟩,⟨Z2667,Z6322,Z2667,Z2667⟩⟩,⟨⟨Z387,Z3881,(R (R Z7651 u64 64) u128 128),Z387⟩,⟨Z1151,(R Z4971 u45 45),Z1151,Z1151⟩,⟨Z2008,(R Z5695 u38 38),Z2008,Z2008⟩,⟨(R u117 Z2786 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z639,Z4200,Z639,Z639⟩,⟨Z1311,(R Z5135 u38 38),Z1311,Z1311⟩,⟨Z2213,(R Z5832 u45 45),Z2213,Z2213⟩,⟨(R u121 Z2943 121),Z6901,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R (R Z7127 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z811,(R (R Z4506 u38 38) u62 62),Z811,Z811⟩,⟨(R u96 Z1537 96),Z5335,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2453,Z6150,Z2453,Z2453⟩⟩,⟨⟨Z228,Z3716,(R (R Z7352 u64 64) u128 128),Z228⟩,⟨(R u53 Z1043 53),(R Z4685 u62 62),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),(R Z5561 u45 45),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,(R (R Z6398 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨Z469,Z4080,(R (R (R Z7740 u64 64) u95 95) u128 128),Z469⟩,⟨(R Z1181 u95 95),(R Z5021 u45 45),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2029,(R Z5726 u45 45),Z2029,Z2029⟩,⟨(R u117 Z2833 117),Z6743,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4265 u38 38),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1337,(R Z5172 u48 48),Z1337,Z1337⟩,⟨Z2236,(R (R Z5848 u48 48) u62 62),Z2236,Z2236⟩,⟨(R Z2998 u106 106),(R (R Z6945 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3465,Z7156,(R u4 (R u1 Z90 1) 4)⟩,⟨Z903,Z4550,Z903,Z903⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5371 u62 62),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6214,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z321,Z3782,(R Z7444 u95 95),Z321⟩,⟨Z1098,(R Z4714 u62 62),Z1098,Z1098⟩,⟨(R u117 Z1900 117),Z5580,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2718,Z6486,Z2718,Z2718⟩⟩,⟨⟨(R u91 Z531 91),Z4122,(R (R Z7811 u64 64) u128 128),(R u91 Z531 91)⟩,⟨(R u96 Z1219 96),Z5044,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2076,(R (R Z5789 u45 45) u48 48),Z2076,Z2076⟩,⟨Z2891,Z6790,Z2891,Z2891⟩⟩,⟨⟨Z707,Z4297,Z707,Z707⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨Z2278,(R Z5868 u62 62),Z2278,Z2278⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7006 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3563,(R Z7193 u95 95),(R u4 Z156 4)⟩,⟨(R u91 Z952 91),(R (R Z4622 u45 45) u48 48),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1750,Z5404,Z1750,Z1750⟩,⟨Z2610,Z6266,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z347 4),Z3833,(R (R Z7530 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1120,(R Z4909 u38 38),Z1120,Z1120⟩,⟨Z1973,(R Z5677 u38 38),Z1973,Z1973⟩,⟨(R u117 Z2747 117),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4164 u48 48),(R (R Z7852 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u121 Z1271 121),Z5085,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2138 42),(R Z5812 u62 62),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2927 57),Z6867,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z723,Z4398,Z723,Z723⟩,⟨(R u96 Z1432 96),Z5234,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,Z6002,Z2401,Z2401⟩,⟨Z3102,Z7053,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u128 128),Z7088,(R u1 Z15 1)⟩,⟨(R Z756 u95 95),(R Z4489 u38 38),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1498,Z5298,Z1498,Z1498⟩,⟨Z2441,Z6102,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z186 1),Z3647,Z7302,(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),(R (R Z4667 u48 48) u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,(R Z5534 u45 45),Z1813,Z1813⟩,⟨Z2672,Z6338,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R (R Z7677 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1155,(R Z4977 u62 62),Z1155,Z1155⟩,⟨Z2012,(R Z5699 u38 38),Z2012,Z2012⟩,⟨Z2805,(R (R Z6708 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z645,Z4230,Z645,Z645⟩,⟨Z1316,(R Z5141 u48 48),Z1316,Z1316⟩,⟨Z2219,(R Z5836 u45 45),Z2219,Z2219⟩,⟨(R u57 Z2948 57),Z6910,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,Z7134,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4520,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1551 u78 78),(R Z5352 u38 38),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2498,(R (R Z6165 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨(R Z275 u78 78),Z3722,(R (R (R Z7369 u64 64) u95 95) u128 128),(R Z275 u78 78)⟩,⟨(R u117 Z1059 117),Z4692,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R Z5565 u45 45),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2703,Z6418,Z2703,Z2703⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4092 u45 45),(R (R Z7762 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1192,(R (R Z5029 u45 45) u48 48),Z1192,Z1192⟩,⟨Z2058,(R Z5732 u48 48),Z2058,Z2058⟩,⟨(R u117 Z2843 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z664 14),Z4270,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u91 Z1369 91),(R Z5177 u48 48),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2240,(R (R Z5852 u48 48) u62 62),Z2240,Z2240⟩,⟨(R u57 Z3002 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3491,Z7164,(R u68 (R u65 Z116 65) 68)⟩,⟨Z913,(R Z4594 u48 48),Z913,Z913⟩,⟨Z1659,(R (R Z5390 u45 45) u48 48),Z1659,Z1659⟩,⟨Z2582,(R (R Z6232 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨Z328,Z3787,(R (R (R Z7460 u64 64) u95 95) u128 128),Z328⟩,⟨Z1104,Z4719,Z1104,Z1104⟩,⟨(R u117 Z1909 117),(R Z5584 u62 62),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z6506,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z541,Z4128,(R (R Z7822 u64 64) u128 128),Z541⟩,⟨Z1224,Z5051,Z1224,Z1224⟩,⟨Z2080,(R Z5793 u45 45),Z2080,Z2080⟩,⟨Z2901,(R (R Z6805 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z711,Z4303,Z711,Z711⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5206 u62 62),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2290 u106 106),(R Z5872 u62 62),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3073 u64 64),Z7017,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3570,(R (R Z7247 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z966,(R Z4638 u45 45),Z966,Z966⟩,⟨(R Z1763 u106 106),Z5412,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2634,Z6284,Z2634,Z2634⟩⟩,⟨⟨Z358,Z3841,(R (R Z7560 u64 64) u128 128),Z358⟩,⟨Z1124,(R Z4919 u62 62),Z1124,Z1124⟩,⟨Z1977,(R (R Z5681 u38 38) u45 45),Z1977,Z1977⟩,⟨(R u117 Z2751 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4170,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1279 121),(R Z5107 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2151 42),(R (R Z5818 u45 45) u48 48),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2931 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z729,Z4410,Z729,Z729⟩,⟨(R u96 Z1438 96),(R Z5260 u45 45),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2421,Z6022,Z2421,Z2421⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7062,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3263 u95 95),Z7093,(R u65 Z21 65)⟩,⟨(R u96 Z790 96),(R Z4494 u38 38),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u14 Z1506 14),(R Z5308 u62 62),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2445,Z6118,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R (R Z7319 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),Z4673,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1817,(R Z5540 u62 62),Z1817,Z1817⟩,⟨Z2680,(R (R Z6348 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z424 65),Z4052,(R Z7688 u95 95),(R u65 Z424 65)⟩,⟨Z1162,(R Z4996 u38 38),Z1162,Z1162⟩,⟨Z2018,(R (R Z5703 u38 38) u62 62),Z2018,Z2018⟩,⟨(R u53 Z2809 53),Z6718,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z649 u78 78),Z4243,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1326,(R Z5158 u48 48),Z1326,Z1326⟩,⟨Z2223,(R Z5840 u48 48),Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z6919,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,(R Z7138 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z864,Z4530,Z864,Z864⟩,⟨Z1573,(R Z5357 u38 38),Z1573,Z1573⟩,⟨(R (R Z2504 u110 110) u128 128),Z6174,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z281,Z3754,(R (R Z7387 u64 64) u128 128),Z281⟩,⟨(R u117 Z1067 117),Z4700,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),(R Z5569 u48 48),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2707,(R (R Z6446 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R Z514 u27 27),Z4108,(R Z7779 u95 95),(R Z514 u27 27)⟩,⟨(R Z1207 u32 32),(R (R Z5034 u45 45) u62 62),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2065,(R Z5737 u48 48),Z2065,Z2065⟩,⟨(R u117 Z2847 117),Z6774,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4282 u45 45),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u91 Z1381 91),(R Z5181 u62 62),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u42 Z2245 42),Z5859,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3026 121),Z6990,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3528,(R (R Z7171 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z917,Z4606,Z917,Z917⟩,⟨(R u65 Z1694 65),(R (R Z5395 u45 45) u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z6242,Z2598,Z2598⟩⟩,⟨⟨Z333,Z3801,(R (R Z7482 u64 64) u128 128),Z333⟩,⟨Z1110,(R Z4723 u62 62),Z1110,Z1110⟩,⟨(R u117 Z1917 117),(R (R Z5655 u38 38) u45 45),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),Z6542,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4142 u38 38),(R (R Z7831 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1235,(R Z5056 u62 62),Z1235,Z1235⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5798 u48 48),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2908,Z6827,Z2908,Z2908⟩⟩,⟨⟨Z715,(R Z4308 u62 62),Z715,Z715⟩,⟨(R u91 Z1423 91),Z5226,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2294 u106 106),Z5966,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3086,(R (R Z7030 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3586,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R (R Z4643 u45 45) u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1776,Z5416,Z1776,Z1776⟩,⟨Z2646,Z6294,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z367 68),Z3860,(R (R Z7577 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1128,(R Z4935 u62 62),Z1128,Z1128⟩,⟨Z1984,(R (R Z5686 u38 38) u45 45),Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z6646,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4180,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1291,(R Z5113 u62 62),Z1291,Z1291⟩,⟨Z2191,(R (R Z5822 u45 45) u48 48),Z2191,Z2191⟩,⟨(R u121 Z2935 121),Z6885,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z735,(R Z4416 u62 62),Z735,Z735⟩,⟨Z1450,(R Z5283 u62 62),Z1450,Z1450⟩,⟨Z2429,Z6036,Z2429,Z2429⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7109 u95 95),(R u65 Z25 65)⟩,⟨(R u96 Z794 96),(R Z4501 u38 38),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1528 96),(R Z5312 u62 62),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2449,Z6130,Z2449,Z2449⟩⟩,⟨⟨(R u65 Z214 65),Z3692,Z7340,(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),Z4680,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),Z5555,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z6366 u95 95),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z431 65),Z4068,(R (R Z7726 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R Z1177 u95 95),(R Z5001 u38 38),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2025,(R Z5717 u45 45),Z2025,Z2025⟩,⟨(R u53 Z2819 53),Z6734,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4248 u62 62),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1332,(R Z5168 u45 45),Z1332,Z1332⟩,⟨Z2230,(R Z5844 u48 48),Z2230,Z2230⟩,⟨(R u121 Z2976 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z895,Z4544,Z895,Z895⟩,⟨(R u96 Z1646 96),(R Z5362 u38 38),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z303,Z3775,(R (R Z7396 u64 64) u128 128),Z303⟩,⟨Z1087,(R Z4704 u62 62),Z1087,Z1087⟩,⟨(R u68 Z1863 68),(R Z5575 u62 62),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2714,Z6466,Z2714,Z2714⟩⟩,⟨⟨Z523,(R Z4115 u62 62),(R (R (R Z7795 u64 64) u95 95) u128 128),Z523⟩,⟨Z1212,(R Z5039 u48 48),Z1212,Z1212⟩,⟨Z2070,Z5747,Z2070,Z2070⟩,⟨(R Z2880 u64 64),Z6783,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4290,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5188 u62 62),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2273,(R Z5864 u62 62),Z2273,Z2273⟩,⟨(R u121 Z3036 121),Z6999,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3539,Z7181,(R u4 Z150 4)⟩,⟨(R Z942 u27 27),(R Z4614 u62 62),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1712,(R Z5399 u48 48),Z1712,Z1712⟩,⟨Z2606,Z6254,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z340 4),Z3827,Z7510,(R u4 Z340 4)⟩,⟨Z1116,Z4728,Z1116,Z1116⟩,⟨Z1963,(R (R Z5673 u38 38) u48 48),Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4156,(R (R Z7841 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u57 Z1254 57),(R Z5071 u62 62),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z5802,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),(R Z6851 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z719,(R Z4374 u38 38),Z719,Z719⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5230,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2344 u110 110),Z5986,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3098,Z7038,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3594,Z7285,(R u68 Z169 68)⟩,⟨(R u4 Z986 4),(R Z4653 u48 48),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R (R Z5524 u38 38) u45 45),Z1789,Z1789⟩,⟨Z2661,Z6309,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z377 68),Z3866,(R (R Z7642 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1134,(R Z4945 u48 48),Z1134,Z1134⟩,⟨Z2002,(R (R (R Z5691 u38 38) u48 48) u62 62),Z2002,Z2002⟩,⟨(R u117 Z2782 117),Z6666,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z602 14),Z4188,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1300,(R (R Z5131 u38 38) u48 48),Z1300,Z1300⟩,⟨Z2200,(R (R Z5826 u45 45) u62 62),Z2200,Z2200⟩,⟨(R u121 Z2939 121),(R Z6892 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z742,(R Z4472 u38 38),Z742,Z742⟩,⟨Z1471,(R Z5289 u45 45),Z1471,Z1471⟩,⟨Z2433,Z6044,Z2433,Z2433⟩,⟨(R (R Z3208 u110 110) u128 128),Z7075,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3234 u64 64),Z7082,(R u1 Z12 1)⟩,⟨Z753,(R (R Z4486 u38 38) u48 48),Z753,Z753⟩,⟨(R Z1495 u95 95),(R Z5295 u48 48),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2438,Z6094,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z174 68),Z3613,Z7297,(R u68 Z174 68)⟩,⟨(R u68 Z1002 68),(R Z4664 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1803,(R Z5529 u38 38),Z1803,Z1803⟩,⟨Z2668,Z6326,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u1 Z389 1)⟩,⟨Z1152,(R Z4972 u48 48),Z1152,Z1152⟩,⟨Z2009,(R (R Z5696 u38 38) u62 62),Z2009,Z2009⟩,⟨(R u117 Z2787 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z640,Z4212,Z640,Z640⟩,⟨Z1312,(R (R Z5136 u38 38) u62 62),Z1312,Z1312⟩,⟨Z2215,(R (R Z5833 u45 45) u62 62),Z2215,Z2215⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7128 u95 95),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4510 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1539 96),Z5337,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2485,Z6157,Z2485,Z2485⟩⟩,⟨⟨(R u14 Z242 14),Z3718,(R (R Z7361 u64 64) u128 128),(R u14 Z242 14)⟩,⟨(R u117 Z1053 117),(R Z4686 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),(R Z5562 u45 45),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,Z6402,Z2699,Z2699⟩⟩,⟨⟨(R Z487 u78 78),Z4086,(R (R Z7747 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1182,(R Z5022 u48 48),Z1182,Z1182⟩,⟨Z2030,(R Z5728 u45 45),Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z6745,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4266 u38 38),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1338,(R Z5174 u48 48),Z1338,Z1338⟩,⟨Z2237,(R Z5849 u48 48),Z2237,Z2237⟩,⟨Z2999,Z6957,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3471,(R (R Z7157 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z905,Z4552,Z905,Z905⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5382 u45 45),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2560,Z6222,Z2560,Z2560⟩⟩,⟨⟨Z322,Z3783,Z7450,Z322⟩,⟨Z1100,(R Z4716 u62 62),Z1100,Z1100⟩,⟨(R u117 Z1903 117),Z5581,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z532,Z4124,(R (R Z7816 u64 64) u128 128),Z532⟩,⟨Z1221,(R Z5045 u62 62),Z1221,Z1221⟩,⟨Z2077,(R Z5790 u45 45),Z2077,Z2077⟩,⟨Z2892,(R (R Z6792 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z708,Z4298,Z708,Z708⟩,⟨Z1410,(R Z5196 u38 38),Z1410,Z1410⟩,⟨Z2285,(R Z5869 u62 62),Z2285,Z2285⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7007 u95 95),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3566,Z7199,(R u4 Z158 4)⟩,⟨(R u91 Z954 91),(R Z4626 u45 45),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1760 u106 106),Z5405,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,Z6270,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z351 4),Z3835,(R Z7537 u95 95),(R u4 Z351 4)⟩,⟨Z1121,(R Z4913 u45 45),Z1121,Z1121⟩,⟨(R Z1974 u110 110),(R (R Z5678 u38 38) u62 62),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2748 117),Z6602,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4165,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5086 u62 62),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u42 Z2145 42),(R Z5814 u62 62),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2928 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z724,Z4406,Z724,Z724⟩,⟨(R u96 Z1433 96),(R Z5249 u38 38),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2418,Z6006,Z2418,Z2418⟩,⟨(R Z3103 u128 128),Z7056,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u95 95) u128 128),Z7089,(R u1 Z16 1)⟩,⟨(R Z757 u95 95),(R Z4490 u38 38),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R Z1499 u95 95),(R Z5301 u62 62),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2442,Z6106,Z2442,Z2442⟩⟩,⟨⟨(R u1 Z193 1),Z3649,Z7304,(R u1 Z193 1)⟩,⟨(R u68 Z1010 68),(R (R Z4668 u48 48) u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,(R Z5535 u48 48),Z1814,Z1814⟩,⟨Z2673,Z6340,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R (R Z7681 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1156,(R Z4993 u38 38),Z1156,Z1156⟩,⟨Z2013,(R (R Z5700 u38 38) u62 62),Z2013,Z2013⟩,⟨Z2806,(R (R Z6710 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z646 u78 78),Z4236,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1319,Z5142,Z1319,Z1319⟩,⟨Z2220,(R (R Z5837 u45 45) u62 62),Z2220,Z2220⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6914,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,Z7135,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4522 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1567,(R Z5354 u38 38),Z1567,Z1567⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6166 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3725,Z7380,(R Z276 u78 78)⟩,⟨(R u117 Z1062 117),Z4694,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),(R Z5566 u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,Z6430,Z2704,Z2704⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4094 u48 48),(R (R Z7767 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1195,(R Z5030 u45 45),Z1195,Z1195⟩,⟨Z2059,(R Z5734 u48 48),Z2059,Z2059⟩,⟨(R u117 Z2844 117),Z6764,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4272,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u91 Z1375 91),Z5178,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2241,(R Z5855 u62 62),Z2241,Z2241⟩,⟨(R u57 Z3010 57),(R Z6973 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3498,Z7165,(R u68 (R u65 Z117 65) 68)⟩,⟨Z914,(R Z4595 u48 48),Z914,Z914⟩,⟨(R u1 Z1663 1),(R Z5391 u45 45),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2583,Z6234,Z2583,Z2583⟩⟩,⟨⟨Z329,Z3789,Z7471,Z329⟩,⟨Z1105,Z4720,Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z5585,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),Z6514,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z546,Z4133,Z7824,Z546⟩,⟨(R u96 Z1226 96),(R Z5052 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2081,(R (R Z5794 u45 45) u62 62),Z2081,Z2081⟩,⟨Z2904,(R Z6809 u95 95),Z2904,Z2904⟩⟩,⟨⟨Z712,(R Z4305 u62 62),Z712,Z712⟩,⟨(R Z1420 u32 32),Z5207,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2291 u106 106),Z5954,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3581,Z7254,(R u68 Z162 68)⟩,⟨Z970,(R Z4640 u45 45),Z970,Z970⟩,⟨(R Z1764 u106 106),(R Z5413 u62 62),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2635,Z6286,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z361 68),Z3854,Z7564,(R u68 Z361 68)⟩,⟨Z1125,Z4921,Z1125,Z1125⟩,⟨Z1979,(R (R Z5683 u38 38) u45 45),Z1979,Z1979⟩,⟨(R u117 Z2752 117),Z6630,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4174,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1280 121),(R Z5108 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z5819 u45 45) u48 48),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z2932 121),(R (R Z6882 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z731,Z4412,Z731,Z731⟩,⟨(R u96 Z1439 96),(R Z5266 u62 62),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6026 u64 64) u128 128),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7063,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R (R Z7094 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z791,(R Z4496 u38 38),Z791,Z791⟩,⟨(R u14 Z1508 14),Z5309,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2446,Z6122,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z208 65),Z3686,(R Z7323 u95 95),(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),Z4674,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,(R Z5551 u45 45),Z1818,Z1818⟩,⟨Z2681,Z6350,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z427 65),Z4056,(R (R Z7696 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1165,(R Z4998 u38 38),Z1165,Z1165⟩,⟨Z2021,(R Z5704 u38 38),Z2021,Z2021⟩,⟨(R u53 Z2810 53),(R Z6722 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4244,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1327,Z5159,Z1327,Z1327⟩,⟨Z2224,(R (R Z5841 u48 48) u62 62),Z2224,Z2224⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z6923 u95 95),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,(R Z7139 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z882,Z4534,Z882,Z882⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5359 u38 38),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2505 u128 128),Z6176,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z291,Z3756,Z7389,Z291⟩,⟨(R u117 Z1069 117),(R Z4701 u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R (R Z5570 u48 48) u62 62),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2709,Z6450,Z2709,Z2709⟩⟩,⟨⟨Z515,Z4112,(R (R (R Z7781 u64 64) u95 95) u128 128),Z515⟩,⟨(R Z1208 u32 32),(R Z5035 u45 45),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2066,(R Z5741 u62 62),Z2066,Z2066⟩,⟨(R u117 Z2848 117),Z6776,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4284 u45 45),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u91 Z1387 91),Z5182,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u42 Z2256 42),(R Z5860 u62 62),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z3027 121),(R (R Z6991 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3530,(R (R Z7172 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R Z938 u27 27),Z4608,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),(R Z5396 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,Z6246,Z2600,Z2600⟩⟩,⟨⟨Z334,Z3806,(R (R Z7487 u64 64) u128 128),Z334⟩,⟨Z1113,(R Z4724 u62 62),Z1113,Z1113⟩,⟨Z1951,(R Z5659 u38 38),Z1951,Z1951⟩,⟨(R u117 Z2739 117),Z6546,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4144 u38 38),Z7834,(R u4 Z555 4)⟩,⟨(R u57 Z1242 57),(R Z5061 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),(R Z5799 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2909 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z716,Z4310,Z716,Z716⟩,⟨(R u91 Z1424 91),(R Z5227 u45 45),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2334,Z5970,Z2334,Z2334⟩,⟨Z3092,(R (R Z7035 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3589,Z7273,(R u68 Z166 68)⟩,⟨(R u4 Z980 4),(R (R Z4644 u45 45) u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,(R Z5417 u62 62),Z1782,Z1782⟩,⟨Z2649,Z6298,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R (R Z7596 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1129,Z4938,Z1129,Z1129⟩,⟨Z1986,(R (R Z5687 u38 38) u48 48),Z1986,Z1986⟩,⟨(R u53 Z2760 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4182 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1293,(R Z5127 u38 38),Z1293,Z1293⟩,⟨Z2194,(R Z5823 u45 45),Z2194,Z2194⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z736,Z4418,Z736,Z736⟩,⟨Z1452,(R (R Z5285 u45 45) u48 48),Z1452,Z1452⟩,⟨Z2430,Z6038,Z2430,Z2430⟩,⟨(R (R Z3205 u110 110) u128 128),Z7070,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,Z7116,(R u65 Z26 65)⟩,⟨(R u96 Z803 96),(R Z4502 u38 38),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1530 96),(R Z5328 u38 38),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2450,Z6142,Z2450,Z2450⟩⟩,⟨⟨(R u65 Z218 65),Z3696,Z7341,(R u65 Z218 65)⟩,⟨(R u53 Z1036 53),Z4681,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1828 4),(R Z5557 u62 62),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,Z6374,Z2694,Z2694⟩⟩,⟨⟨Z436,(R Z4074 u38 38),(R (R Z7731 u64 64) u128 128),Z436⟩,⟨Z1178,(R Z5004 u45 45),Z1178,Z1178⟩,⟨Z2026,(R Z5718 u48 48),Z2026,Z2026⟩,⟨(R u53 Z2820 53),Z6736,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4250,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1334,(R Z5169 u45 45),Z1334,Z1334⟩,⟨Z2232,(R (R Z5845 u48 48) u62 62),Z2232,Z2232⟩,⟨(R u121 Z2977 121),Z6936,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3443,Z7149,(R u68 (R u65 Z64 65) 68)⟩,⟨Z897,(R Z4545 u62 62),Z897,Z897⟩,⟨(R u96 Z1649 96),(R Z5365 u45 45),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6190,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z306,Z3776,(R (R Z7397 u64 64) u128 128),Z306⟩,⟨Z1088,Z4706,Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z5577,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,Z6470,Z2715,Z2715⟩⟩,⟨⟨(R u91 Z525 91),(R Z4116 u62 62),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u91 Z525 91)⟩,⟨(R u96 Z1213 96),(R (R Z5040 u48 48) u62 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2071,(R Z5748 u62 62),Z2071,Z2071⟩,⟨(R Z2881 u64 64),(R Z6784 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z673 14),Z4291,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u91 Z1391 91),Z5189,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2274,Z5865,Z2274,Z2274⟩,⟨(R u121 Z3037 121),(R (R Z7000 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3540,Z7185,(R u4 Z152 4)⟩,⟨(R u91 Z945 91),(R Z4616 u62 62),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u42 Z1720 42),(R Z5400 u48 48),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2607,Z6256,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z341 4),Z3828,(R (R Z7511 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1117,(R Z4729 u62 62),Z1117,Z1117⟩,⟨Z1966,(R Z5674 u38 38),Z1966,Z1966⟩,⟨(R u117 Z2743 117),(R Z6581 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4158 u45 45),Z7846,(R u4 Z563 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5076 u38 38),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2128 121),(R Z5805 u62 62),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),(R Z6853 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z720,(R Z4376 u38 38),Z720,Z720⟩,⟨(R u91 Z1429 91),Z5231,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2345 u110 110),Z5989,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3099 u128 128),Z7043,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3595,(R (R Z7286 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u4 Z987 4),(R Z4657 u48 48),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,(R (R Z5525 u38 38) u48 48),Z1790,Z1790⟩,⟨Z2663,Z6310,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z378 68),Z3868,(R Z7643 u95 95),(R u68 Z378 68)⟩,⟨Z1135,Z4949,Z1135,Z1135⟩,⟨Z2003,(R (R Z5692 u38 38) u48 48),Z2003,Z2003⟩,⟨(R u117 Z2783 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z625 u45 45),Z4190,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1302,(R Z5132 u38 38),Z1302,Z1302⟩,⟨Z2207,(R Z5827 u45 45),Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z6898,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z744,(R Z4478 u38 38),Z744,Z744⟩,⟨Z1472,(R (R Z5290 u45 45) u62 62),Z1472,Z1472⟩,⟨Z2434,Z6054,Z2434,Z2434⟩,⟨(R Z3209 u110 110),Z7076,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35157 ok35157)
