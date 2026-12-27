import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s33618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 139649654702126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248428193) (lf 7010438369321756573716) (lf 17248428193) (lf 17248428193)) (node (lf 12986944728738600517712) (lf 140752387293276) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767374980) (lf 3391803) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 1008908577555300382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 1153022669743390742) (lf 5302231115) (lf 5302231115)) (lf 9150666052579047833768)) (node (node (lf 11879587985) (lf 3408241) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 846753702403866636) (lf 1466515) (lf 1466515)) (node (lf 8781587041621250719886) (lf 8191201133424225517600) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141303419363537)) (node (node (lf 34636831121431) (lf 17046683655) (lf 34636831121431) (lf 34636831121431)) (node (lf 1531963) (lf 140746884349964) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 1153035865627951152) (lf 53332287348809) (lf 53332287348809)) (lf 1153058410315186360))) (node (node (node (lf 1335431) (lf 3178773) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 131953878499386) (lf 11879653541) (lf 11879653541)) (node (lf 1459205866317692932) (lf 8560027921910960783380) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1153045214564843680)) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 6862972516317008347180) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132727140421) (lf 1153035863883120662) (lf 51132727140421) (lf 51132727140421)) (lf 130857723052202)) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 936845486160740400) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461164236816) (lf 8191291205416773091360) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9445818464107209818288)) (node (node (lf 86441664369572614550765582) (lf 918833289090400308) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 1153003977508569102) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 1153043562746331192) (lf 15101272265) (lf 15101272265)) (lf 140754468831420))) (node (node (node (lf 1613957) (lf 3490079) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 136353267253326) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1153024868632461332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108203214782563847118798918)) (node (node (lf 43432789811215) (lf 3424599) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450033) (lf 7600869301964008489006) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 8191147086930162090010) (lf 936861435992506508) (lf 936861435992506508)) (lf 16980484269)) (node (node (lf 1677910037) (lf 1105950) (lf 1677910037) (lf 1677910037)) (node (lf 12819259543) (lf 114355853819984) (lf 12819259543) (lf 12819259543)) (node (lf 8855446076609906966672) (lf 7674674287159932289060) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8389566517)) (node (node (lf 11476967587) (lf 12482723870) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 1153011674090078222) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 8191291221909447508030) (lf 69825498701911) (lf 69825498701911)) (lf 1153061708849987774))) (node (node (node (lf 335889) (lf 3326247) (lf 335889) (lf 335889)) (node (lf 103915460059301) (lf 138553901154406) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286981) (lf 7010483406417541988374) (lf 5973286981) (lf 5973286981)) (lf 13282196222757367775272)) (node (node (lf 2214731791) (lf 3408225) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 9371954898024021098554) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 6493992592248802672672) (lf 114912858300615) (lf 114912858300615)) (lf 16175194287)) (node (node (lf 14563877013) (lf 13825064967) (lf 14563877013) (lf 14563877013)) (node (lf 1405189058262892568) (lf 6493974566855176880140) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 52232641372183) (lf 1153029267886997542) (lf 52232641372183) (lf 52232641372183)) (lf 2023655)) (node (node (lf 12148088997) (lf 123156845821996) (lf 12148088997) (lf 12148088997)) (node (lf 17248542909) (lf 1153025967741452302) (lf 17248542909) (lf 17248542909)) (node (lf 14967038159) (lf 1153040265150922822) (lf 14967038159) (lf 14967038159)) (lf 17249050865)))) (node (node (node (node (lf 155655) (lf 3178765) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 117659824472116) (lf 3825541159) (lf 3825541159)) (node (lf 1153025970829394080) (lf 7674539170375017906196) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 123710025179345)) (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349391) (lf 1008918473160097822) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980291) (lf 7674701301061115166742) (lf 13758980291) (lf 13758980291)) (lf 909387)) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 33538930286643) (lf 936826794463068174) (lf 33538930286643) (lf 33538930286643)) (node (lf 1712209) (lf 855771896305139744) (lf 1712209) (lf 1712209)) (lf 132507057856721)) (node (node (lf 52231030448159) (lf 98965106622494) (lf 52231030448159) (lf 52231030448159)) (node (lf 94905178115550791936065562) (lf 6493920524759159963662) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882073) (lf 1153043562209460272) (lf 66526426882073) (lf 66526426882073)) (lf 1024123))) (node (node (node (lf 1597579) (lf 3293461) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 113263388508236) (lf 15637815465) (lf 15637815465)) (node (lf 13758931139) (lf 6936768486617095995412) (lf 13758931139) (lf 13758931139)) (lf 811075)) (node (node (lf 9887797105876965343236) (lf 3391821) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221903) (lf 8264952087519248678956) (lf 131403519221903) (lf 131403519221903)) (node (lf 59929625468941) (lf 1153043560464629782) (lf 59929625468941) (lf 59929625468941)) (lf 7584194605)) (node (node (lf 810731505810817156) (lf 3539325) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846776247694688404) (lf 936849884207251512) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 132505178595529) (lf 8191327234213792120864) (lf 132505178595529) (lf 132505178595529)) (lf 958563)) (node (node (lf 1297054836638023696) (lf 927843786880041018) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 68723570810925) (lf 8191048001141289992206) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711884953) (lf 7969930291925018607676) (lf 16711884953) (lf 16711884953)) (lf 2089087))) (node (node (node (lf 581639) (lf 3277089) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 127008023044291) (lf 1153043560330412052) (lf 127008023044291) (lf 127008023044291)) (lf 131407277777063)) (node (node (lf 81605370651179753903570950) (lf 3227993) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688721) (lf 8855446057362144362542) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062963875027648652) (lf 1153024869035114522) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523751535)) (node (node (lf 2214797333) (lf 11678031918) (lf 2214797333) (lf 2214797333)) (node (lf 16577454231) (lf 5903597691702104670220) (lf 16577454231) (lf 16577454231)) (node (lf 1769668) (lf 7674692301558441803812) (lf 1769668) (lf 1769668)) (lf 8121147479)) (node (node (lf 1351717) (lf 15033171998) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 6936768483318561112078) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701855) (lf 1153040264614051902) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002353))) (node (node (node (lf 598057) (lf 3260721) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 139654083887216) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047159881) (lf 8191075027137100775446) (lf 7047159881) (lf 7047159881)) (lf 15638257833)) (node (node (lf 3288473613) (lf 3359079) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 8855401038958056620110) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967751) (lf 6789194540624220913696) (lf 131405666967751) (lf 131405666967751)) (lf 17114718415)) (node (node (lf 7969822190145161576596) (lf 14362402902) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515701) (lf 1153011673955860492) (lf 1515701) (lf 1515701)) (node (lf 135804653084887) (lf 7010591507102250238000) (lf 135804653084887) (lf 135804653084887)) (lf 13872496543863466164312)) (node (node (lf 56628003282983) (lf 138550008840236) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819243169) (lf 936826793993306126) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465621446862) (lf 1153049061244076102) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 17249018081)))) (node (node (node (node (lf 548875) (lf 3293453) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 136351522422836) (lf 7046766629) (lf 7046766629)) (node (lf 4765294659) (lf 7674566191972782178324) (lf 4765294659) (lf 4765294659)) (lf 123710025113761)) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 1008923970718318622) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695947) (lf 8560145016600784257046) (lf 1695947) (lf 1695947)) (lf 614443)) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 936831192509579286) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192783) (lf 1153029267484344352) (lf 62128917192783) (lf 62128917192783)) (lf 132507057660081)) (node (node (lf 34636696870927) (lf 123154362794014) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399648923) (lf 5903633721598635327502) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601495359512) (lf 846777891189915704) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 68727329235005))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 131955086458956) (lf 3959791659) (lf 3959791659)) (node (lf 1646789) (lf 7010591491709087449108) (lf 1646789) (lf 1646789)) (lf 15637979301)) (node (node (lf 112711552835723) (lf 3440975) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105872015) (lf 9371783753541599313964) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 7674566195271317061658) (lf 114912724082885) (lf 114912724082885)) (lf 1974509)) (node (node (lf 10256524826167014998022) (lf 3441023) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416606359) (lf 936852083230507068) (lf 12416606359) (lf 12416606359)) (node (lf 132506252353741) (lf 1153043561135718432) (lf 132506252353741) (lf 132506252353741)) (lf 974899)) (node (node (lf 10625756950164884619280) (lf 1035941173053407310) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 7010483402019495477262) (lf 103916399665325) (lf 103916399665325)) (node (lf 1818778) (lf 1153040264479834172) (lf 1818778) (lf 1818778)) (lf 14093884496544365527102))) (node (node (node (lf 1630343) (lf 3260709) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 7010456384819777716246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1108016365787996326)) (node (node (lf 113811198697611) (lf 3178845) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914795094032) (lf 8855446060660679245876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523106831) (lf 1153025968546758682) (lf 44535523106831) (lf 44535523106831)) (lf 7449927759)) (node (node (lf 5972959257) (lf 12080021511) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270038) (lf 6051198665889813790732) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1605780) (lf 1153035864822644772) (lf 1605780) (lf 1605780)) (lf 17114800375)) (node (node (lf 10773132748219717271556) (lf 16912449566) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325167) (lf 1153022669206519822) (lf 17114325167) (lf 17114325167)) (node (lf 69825364353055) (lf 1153049060707205182) (lf 69825364353055) (lf 69825364353055)) (lf 17249067257))) (node (node (node (lf 1384583) (lf 3473717) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 810742494416699422) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012103) (lf 1153011674626949142) (lf 15638012103) (lf 15638012103)) (lf 136904835915945)) (node (node (lf 5436219409) (lf 3309929) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 9372026966613175435342) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967695) (lf 8560081971703559094304) (lf 131405666967695) (lf 131405666967695)) (lf 1974385)) (node (node (lf 12550627475) (lf 16107233392) (lf 12550627475) (lf 12550627475)) (node (lf 1515673) (lf 1153022669072302092) (lf 1515673) (lf 1515673)) (node (lf 135804250415255) (lf 7674701315354766327856) (lf 135804250415255) (lf 135804250415255)) (lf 141303956299993)) (node (node (lf 10847144907794660253702) (lf 112161863598126) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12685090977) (lf 8191327224318187470862) (lf 12685090977) (lf 12685090977)) (node (lf 53332690051105) (lf 999913472794525776) (lf 53332690051105) (lf 53332690051105)) (lf 3195139)))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 113262180548666) (lf 11342766245) (lf 11342766245)) (node (lf 13624729795) (lf 6789140490831622602772) (lf 13624729795) (lf 13624729795)) (lf 141302345441441)) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1080987063388209182) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 1153030366324899862) (lf 1679437) (lf 1679437)) (lf 1941675)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 846766896543399972) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 8560181050895361425440) (lf 62128917192777) (lf 62128917192777)) (lf 141303419117745)) (node (node (lf 52228882882575) (lf 138547525812254) (lf 52228882882575) (lf 52228882882575)) (node (lf 855787295844221082) (lf 7674521152677973508110) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384969) (lf 8191291218610912624696) (lf 14564384969) (lf 14564384969)) (lf 14020088513050138345532))) (node (node (node (lf 565253) (lf 3162395) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 117661569302606) (lf 12550774955) (lf 12550774955)) (node (lf 56630687899719) (lf 7010609506107596963860) (lf 56630687899719) (lf 56630687899719)) (lf 15570862244)) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 9371954890327439704108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 1153011674895384602) (lf 114912724033677) (lf 114912724033677)) (lf 2072813)) (node (node (lf 14429659287) (lf 1105925) (lf 14429659287) (lf 14429659287)) (node (lf 12416508055) (lf 1044938474623098940) (lf 12416508055) (lf 12416508055)) (node (lf 132506252353681) (lf 7010555471708161441828) (lf 132506252353681) (lf 132506252353681)) (lf 2023603)) (node (node (lf 123156108083344) (lf 1135043454599921784) (lf 123156108083344) (lf 123156108083344)) (node (lf 16980091053) (lf 8191075022739054264334) (lf 16980091053) (lf 16980091053)) (node (lf 68725987057741) (lf 891817185998585918) (lf 68725987057741) (lf 68725987057741)) (lf 141304358756543))) (node (node (node (lf 204805) (lf 3211559) (lf 204805) (lf 204805)) (node (lf 90673421238059478307651596) (lf 138553498501216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416071) (lf 1153006177068728342) (lf 5436416071) (lf 5436416071)) (lf 66528037642343)) (node (node (lf 927837190414786694) (lf 3244383) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849705) (lf 9298077849736501100602) (lf 132503030849705) (lf 132503030849705)) (node (lf 100949364644900102929465414) (lf 972862188082102298) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449731119)) (node (node (lf 12416393367) (lf 12483354682) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 7674521151578461880332) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 1153018272770555942) (lf 52232775721031) (lf 52232775721031)) (lf 17114783975)) (node (node (lf 11611185315) (lf 102266124582956) (lf 11611185315) (lf 11611185315)) (node (lf 17114325167) (lf 7969849201842958352398) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 936857580318883910) (lf 17114603743) (lf 17114603743)) (lf 141304224751857))) (node (node (node (lf 1646737) (lf 3227961) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 1135001672419213342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564335817) (lf 8191147084731138834454) (lf 14564335817) (lf 14564335817)) (lf 16712016073)) (node (node (lf 14026940559) (lf 3457387) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 9372026971011221946454) (lf 12148170915) (lf 12148170915)) (node (lf 122609439662223) (lf 1153022670414479392) (lf 122609439662223) (lf 122609439662223)) (lf 13577312605488510795824)) (node (node (lf 18144022454287) (lf 16912449541) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622745) (lf 1153029266142167052) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101206) (lf 1153030368069730352) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 141303956185273)) (node (node (lf 11745419427) (lf 126455514972206) (lf 11745419427) (lf 11745419427)) (node (lf 17248526497) (lf 1153043559927758862) (lf 17248526497) (lf 17248526497)) (node (lf 53332555800657) (lf 1153049061915164752) (lf 53332555800657) (lf 53332555800657)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (node (lf 855787295642878112) (lf 7674521155976508391444) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 12986944728738600517664) (lf 140753058463836) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1138699) (lf 3440955) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1080966172666970142) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996995) (lf 846759199492243478) (lf 5167996995) (lf 5167996995)) (lf 909421)) (node (node (lf 14027071633) (lf 3441009) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 936825694951440396) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297806) (lf 1153024869437767712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419363505)) (node (node (lf 52229017165847) (lf 17046757502) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550665770) (lf 1153043559793541132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 972874282710007856) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315055288))) (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 136351925076026) (lf 12416524453) (lf 12416524453)) (node (lf 1459208065340948484) (lf 1153011674492731412) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 9445746397715736690848)) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 7527055302971760164908) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 1153040261929697302) (lf 44535388872717) (lf 44535388872717)) (lf 1941613)) (node (node (lf 1243022086067363844) (lf 3441021) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101716973625493) (lf 140749300326448) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858317001) (lf 8560226086891635212320) (lf 114912858317001) (lf 114912858317001)) (lf 9445818464106941382832)) (node (node (lf 1318945) (lf 927840488345157684) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 5903651735997144842254) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711950553) (lf 1153025970828460092) (lf 16711950553) (lf 16711950553)) (lf 17181941948))) (node (node (node (lf 122887) (lf 3178785) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 138552290541646) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768159698950) (lf 7674701299961603538964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 108203214782563847118798886)) (node (node (lf 43432789794827) (lf 3473751) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941189365801) (lf 9297996778346138517550) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707800064226900869260) (lf 1153018271965249562) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906480301)) (node (node (lf 2214797335) (lf 11543085061) (lf 2214797335) (lf 2214797335)) (node (lf 12013854871) (lf 999913473130086480) (lf 12013854871) (lf 12013854871)) (node (lf 8855446076609906933904) (lf 828752497564123172) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023543)) (node (node (lf 12013838499) (lf 13690830878) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705567) (lf 6936723447322287325198) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001951) (lf 1153035866567475262) (lf 53332690001951) (lf 53332690001951)) (lf 1153061708313116862))) (node (node (node (lf 598033) (lf 3457325) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 139653412798566) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 7674566193072293806102) (lf 7047028805) (lf 7047028805)) (lf 108807751488355205487591464)) (node (node (lf 3288473615) (lf 3473761) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 9372026955618059157562) (lf 11879686289) (lf 11879686289)) (node (lf 122609573945547) (lf 7674584212968361459744) (lf 122609573945547) (lf 122609573945547)) (lf 17114718439)) (node (node (lf 12416458905) (lf 13825531982) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 7674566187574735667212) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038939215151174) (lf 1153035864956862502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023639)) (node (node (lf 12148121765) (lf 126455380754476) (lf 12148121765) (lf 12148121765)) (node (lf 12819308721) (lf 1153029266276384782) (lf 12819308721) (lf 12819308721)) (node (lf 17114587351) (lf 999907975236386886) (lf 17114587351) (lf 17114587351)) (lf 17249050849)))) (node (node (node (node (lf 548871) (lf 3195149) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 123157382692916) (lf 7046766631) (lf 7046766631)) (node (lf 1153025970560958624) (lf 1153006176934510612) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 141302345490649)) (node (node (lf 5033271307) (lf 3547567) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994343) (lf 963883575726948382) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679563) (lf 7969849206241004863510) (lf 1679563) (lf 1679563)) (lf 909355)) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1044913185855660046) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412365) (lf 8191210140623480274976) (lf 53331750412365) (lf 53331750412365)) (lf 132507057856689)) (node (node (lf 17044242358287) (lf 112159246352414) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124557991190806554) (lf 7010429358823966933006) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769417) (lf 1153049059767681072) (lf 66526963769417) (lf 66526963769417)) (lf 1040507))) (node (node (node (lf 1335443) (lf 3326229) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 117661435084876) (lf 15637881001) (lf 15637881001)) (node (lf 1614019) (lf 7010555462912068419604) (lf 1614019) (lf 1614019)) (lf 811043)) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105904807) (lf 9371756731943835041836) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947140) (lf 1153049058022850582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389501005)) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 855787289937690684) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 132506252353743) (lf 1153040262600785952) (lf 132506252353743) (lf 132506252353743)) (lf 958547)) (node (node (lf 10625756950164884619280) (lf 1116994971229945914) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685107381) (lf 1153006176531857422) (lf 12685107381) (lf 12685107381)) (node (lf 9150593986187843141784) (lf 936852082760745020) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14093884496544902529118))) (node (node (node (lf 1171591) (lf 3326241) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 131955757547606) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023109831) (lf 1153049057888632852) (lf 127008023109831) (lf 127008023109831)) (lf 135805324288199)) (node (node (lf 81605370723237347941498886) (lf 3277145) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695672361) (lf 9298167915131978907694) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 7674701303260138422298) (lf 1695823) (lf 1695823)) (lf 7584211023)) (node (node (lf 3825410069) (lf 11678048302) (lf 3825410069) (lf 3825410069)) (node (lf 16577257623) (lf 7674485122781442850828) (lf 16577257623) (lf 16577257623)) (node (lf 14497120404) (lf 846766896073637924) (lf 14497120404) (lf 14497120404)) (lf 8523800679)) (node (node (lf 29140078370853) (lf 15435874334) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 7010555459613533536270) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418639) (lf 999903577189875774) (lf 69825364418639) (lf 69825364418639)) (lf 17249067261))) (node (node (node (lf 79791760605869320014184452) (lf 3309873) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 138555109113976) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 8560009908611962896406) (lf 13490512069) (lf 13490512069)) (lf 136905372803303)) (node (node (lf 5435957261) (lf 3424615) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 8855446074954330406990) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858267791) (lf 7010555469509138186272) (lf 114912858267791) (lf 114912858267791)) (lf 17114718383)) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 1153012773467504652) (lf 12416622761) (lf 12416622761)) (node (lf 122610110881943) (lf 8191183127821809025072) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466164280)) (node (node (lf 10846892702916925472774) (lf 139649520484396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17248542897) (lf 8191291195521168441358) (lf 17248542897) (lf 17248542897)) (node (lf 1843297) (lf 972891874896052304) (lf 1843297) (lf 1843297)) (lf 17248952545)))) (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 138550545711156) (lf 3825606697) (lf 3825606697)) (node (lf 5570617411) (lf 8560009907512451268628) (lf 5570617411) (lf 5570617411)) (lf 141302345490593)) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743823) (lf 1080981565829988382) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893197963) (lf 1153025968278323222) (lf 13893197963) (lf 13893197963)) (lf 109412288176133264657432618)) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299797) (lf 846761398985261082) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750395977) (lf 7674737335355692335136) (lf 53331750395977) (lf 53331750395977)) (lf 141303419314385)) (node (node (lf 52228882915343) (lf 126452897726494) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399583387) (lf 6493929531958414721038) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048137830297584074776) (lf 1153024871048380472) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14020088513050675347548))) (node (node (node (lf 106501) (lf 3277079) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 136353133035596) (lf 3959808043) (lf 3959808043)) (node (lf 1679557) (lf 7674674278363839266836) (lf 1679557) (lf 1679557)) (lf 15906414757)) (node (node (lf 112711552868493) (lf 3457359) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458745999) (lf 8855355984270085161004) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082829) (lf 7969714100451206758426) (lf 114912724082829) (lf 114912724082829)) (lf 16980517101)) (node (node (lf 84023517438318590189256710) (lf 3473791) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308711) (lf 972880880249536572) (lf 12819308711) (lf 12819308711)) (node (lf 123709085556881) (lf 1153049058693939232) (lf 123709085556881) (lf 123709085556881)) (lf 811059)) (node (node (lf 1297089471455625232) (lf 1117005966346223694) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100906021045) (lf 7674566188674247294990) (lf 139100906021045) (lf 139100906021045)) (node (lf 14899822746) (lf 140750105575484) (lf 14899822746) (lf 14899822746)) (lf 115457101795695841518534718))) (node (node (node (lf 204807) (lf 3309861) (lf 204807) (lf 204807)) (node (lf 33538393350157) (lf 126458870415456) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489772093574) (lf 7674539171474529533974) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1108013067185733798)) (node (node (lf 783705509597364358) (lf 3195229) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702701) (lf 9298167918430513791028) (lf 11879702701) (lf 11879702701)) (node (lf 52232238784527) (lf 7969930273233320935450) (lf 52232238784527) (lf 52232238784527)) (lf 7449927727)) (node (node (lf 5973155865) (lf 12080701492) (lf 5973155865) (lf 5973155865)) (node (lf 1107986675349635222) (lf 7674512144379207122956) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1761367) (lf 972867685640241188) (lf 1761367) (lf 1761367)) (lf 16712130791)) (node (node (lf 99517145063587) (lf 17046683678) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 8191201123528620867598) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393488019486) (lf 1153035866970128452) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 141304358904033))) (node (node (node (lf 1646727) (lf 3522869) (lf 1646727) (lf 1646727)) (node (lf 130304812884133) (lf 837764092583575582) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 1153012774138593302) (lf 14027399365) (lf 14027399365)) (lf 16712081641)) (node (node (lf 9731956877) (lf 3342697) (lf 9731956877) (lf 9731956877)) (node (lf 3959840787) (lf 8855446079352376918102) (lf 3959840787) (lf 3959840787)) (node (lf 122609439695047) (lf 1153018272367902752) (lf 122609439695047) (lf 122609439695047)) (lf 62129454063665)) (node (node (lf 12550627467) (lf 16643981317) (lf 12550627467) (lf 12550627467)) (node (lf 2039993) (lf 1153024868095590412) (lf 2039993) (lf 2039993)) (node (lf 122609976533143) (lf 8191210149419573297200) (lf 122609976533143) (lf 122609976533143)) (lf 141303956299961)) (node (node (lf 11342766243) (lf 113261375242286) (lf 11342766243) (lf 11342766243)) (node (lf 17248526521) (lf 1153040261392826382) (lf 17248526521) (lf 17248526521)) (node (lf 53332690018385) (lf 1044949469739319376) (lf 53332690018385) (lf 53332690018385)) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 117660227125306) (lf 11879653543) (lf 11879653543)) (node (lf 111063963566275) (lf 7010501419716539875348) (lf 111063963566275) (lf 111063963566275)) (lf 1153045214564909264)) (node (node (lf 13624270987) (lf 3162439) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 1135030259721961502) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140427) (lf 7969930271034297679894) (lf 51132727140427) (lf 51132727140427)) (lf 1958091)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 936838889090973732) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553310987325458780586000) (lf 1153030366995988512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445818464107210014928)) (node (node (lf 52231030431767) (lf 810743599498428462) (lf 52231030431767) (lf 52231030431767)) (node (lf 855787295844155546) (lf 675618015605342222) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885015) (lf 1153040264211398712) (lf 16711885015) (lf 16711885015)) (lf 114852565098911132447113276))) (node (node (node (lf 1155205) (lf 3244315) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 123159127523406) (lf 11611234443) (lf 11611234443)) (node (lf 56630687948871) (lf 7674692292762348781588) (lf 56630687948871) (lf 56630687948871)) (lf 15839297700)) (node (node (lf 918828891447050372) (lf 3244369) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 9372080991117006307372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 1153012774407028762) (lf 130306155323533) (lf 130306155323533)) (lf 1941709)) (node (node (lf 14429642899) (lf 98965106622469) (lf 14429642899) (lf 14429642899)) (node (lf 16577405095) (lf 140750105632828) (lf 16577405095) (lf 16577405095)) (node (lf 8855446076609906966728) (lf 1153018272636338212) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2015410)) (node (node (lf 2617548835) (lf 11543085086) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 8560009904213916385294) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 191321466445900) (lf 1153030369009254462) (lf 191321466445900) (lf 191321466445900)) (lf 140204310388959))) (node (node (node (lf 335877) (lf 3227943) (lf 335877) (lf 335877)) (node (lf 90673421238057828838834188) (lf 139653010145376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286983) (lf 6493974572352735019030) (lf 5973286983) (lf 5973286983)) (lf 66527500754985)) (node (node (lf 927837190347636870) (lf 3277151) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11879702673) (lf 8855364999165921312826) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465358) (lf 1153040262198132762) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194343)) (node (node (lf 14563877015) (lf 13690830855) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 8191029985643268849676) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232775720983) (lf 1153022670817132582) (lf 52232775720983) (lf 52232775720983)) (lf 17114783959)) (node (node (lf 12148056227) (lf 112161729380396) (lf 12148056227) (lf 12148056227)) (node (lf 12819341497) (lf 855762000700489742) (lf 12819341497) (lf 12819341497)) (node (lf 123710025162959) (lf 8191291226307494019142) (lf 123710025162959) (lf 123710025162959)) (lf 141304224751841))) (node (node (node (lf 1384601) (lf 3277113) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 1135002771930857502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638077641) (lf 1153018271696814102) (lf 15638077641) (lf 15638077641)) (lf 16712016041)) (node (node (lf 10805715085) (lf 3506539) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 9372026976508780085344) (lf 12148170899) (lf 12148170899)) (node (lf 131406606491791) (lf 7674692299359418548256) (lf 131406606491791) (lf 131406606491791)) (lf 141303419363561)) (node (node (lf 34636831121435) (lf 16912449543) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622837) (lf 1153030365653811212) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270018969750) (lf 7969930285327948841008) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141303956054201)) (node (node (lf 127005338427555) (lf 131953073193006) (lf 127005338427555) (lf 127005338427555)) (node (lf 12416589985) (lf 1153049057485979662) (lf 12416589985) (lf 12416589985)) (node (lf 53332555800609) (lf 999917870841036888) (lf 53332555800609) (lf 53332555800609)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 112162266251316) (lf 2751782949) (lf 2751782949)) (node (lf 1153025970829459632) (lf 1153003977911222292) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 12986944728738600452128) (lf 1153049062854688862) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1006739467) (lf 3473723) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1135009369000722462) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 8191201127926667378710) (lf 5167996939) (lf 5167996939)) (lf 892971)) (node (node (lf 14027202705) (lf 3457393) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 792711606386950158) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 7674701306558673305632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507191877809)) (node (node (lf 34636831121423) (lf 94567060045854) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 1153049057351761932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348761) (lf 1153040263674527792) (lf 53332287348761) (lf 53332287348761)) (lf 1121531562716496056))) (node (node (node (lf 1204363) (lf 3227925) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 138550948364346) (lf 15637749925) (lf 15637749925)) (node (lf 1459208065542299652) (lf 7010510426915794632724) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1153045214162190496)) (node (node (lf 42334217674763) (lf 3342663) (lf 42334217674763) (lf 42334217674763)) (node (lf 131403519221927) (lf 9297942734051098345516) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132727140365) (lf 999881586957320214) (lf 51132727140365) (lf 51132727140365)) (lf 8389533805)) (node (node (lf 12147925139) (lf 3473789) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163571364) (lf 140749300523056) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709085573325) (lf 1153035864554209312) (lf 123709085573325) (lf 123709085573325)) (lf 9445818463007429755056)) (node (node (lf 53328528793625) (lf 1116991672695062580) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860085) (lf 7010456380421731205134) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272217) (lf 1153029269363392572) (lf 15101272217) (lf 15101272217)) (lf 140754468831420))) (node (node (node (lf 188423) (lf 3211553) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 139651802185806) (lf 12550758539) (lf 12550758539)) (node (lf 118211393151171) (lf 1153025968144105492) (lf 118211393151171) (lf 118211393151171)) (lf 108203214782563297027211302)) (node (node (lf 43433863667727) (lf 3178841) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688749) (lf 7896134300734210031662) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062963875027697804) (lf 1153022670011826202) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1957999)) (node (node (lf 3825410071) (lf 11543085063) (lf 3825410071) (lf 3825410071)) (node (lf 12819161239) (lf 140751447810128) (lf 12819161239) (lf 12819161239)) (node (lf 8855446076609772716176) (lf 1153022670682914852) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523817079)) (node (node (lf 11476983971) (lf 13825064990) (lf 11476983971) (lf 11476983971)) (node (lf 69823216607263) (lf 1153012773601722382) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825498701903) (lf 972881979291402302) (lf 69825498701903) (lf 69825498701903)) (lf 1148553160883421374))) (node (node (node (lf 335897) (lf 3522861) (lf 335897) (lf 335897)) (node (lf 103915460059277) (lf 136355548954736) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973352521) (lf 7969714098252183502870) (lf 5973352521) (lf 5973352521)) (lf 16175145191)) (node (node (lf 5435957263) (lf 3490145) (lf 5435957263) (lf 5435957263)) (node (lf 16174686381) (lf 9372080998813587701818) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300559) (lf 1153011675298037792) (lf 114912858300559) (lf 114912858300559)) (lf 16040911055)) (node (node (lf 14563942553) (lf 14362001413) (lf 14563942553) (lf 14563942553)) (node (lf 1405189058262794264) (lf 8191075021639542636556) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103367511432038939215151126) (lf 1153049059096592422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929)) (node (node (lf 6641602578041397330052) (lf 131952938975276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819308705) (lf 1153030365788028942) (lf 12819308705) (lf 12819308705)) (node (lf 17114587343) (lf 140750776664134) (lf 17114587343) (lf 17114587343)) (lf 141303956250849)))) (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 126455917625396) (lf 3288670245) (lf 3288670245)) (node (lf 1153024871049330848) (lf 6493974571253223391252) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 123710025179297)) (node (node (lf 1812062219) (lf 3457347) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 1008919572671741982) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 855766398747000854) (lf 13758980235) (lf 13758980235)) (lf 811083)) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 846758100450377748) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434573) (lf 8560145022098342395936) (lf 62127843434573) (lf 62127843434573)) (lf 141303419347153)) (node (node (lf 34636696870935) (lf 113258757996574) (lf 34636696870935) (lf 34636696870935)) (node (lf 105016045559963) (lf 1153002877996924942) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 7010609525898806263864) (lf 66526963769369) (lf 66526963769369)) (lf 1007675))) (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 13758963909) (lf 7674638249566820237332) (lf 13758963909) (lf 13758963909)) (lf 15906709701)) (node (node (lf 9887797121270329483268) (lf 3359055) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 7527109346167288709164) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 6493974574551758274586) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389500973)) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819308723) (lf 882808887701962812) (lf 12819308723) (lf 12819308723)) (node (lf 132505178595473) (lf 999887084515459104) (lf 132505178595473) (lf 132505178595473)) (lf 958515)) (node (node (lf 1297089471455674392) (lf 927853682484691020) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12685107373) (lf 6493974567954688507918) (lf 12685107373) (lf 12685107373)) (node (lf 14966939803) (lf 1153035866433257532) (lf 14966939803) (lf 14966939803)) (lf 14093884496544902529086))) (node (node (node (lf 1237127) (lf 3178789) (lf 1237127) (lf 1237127)) (node (lf 33538124898317) (lf 136353804124246) (lf 33538124898317) (lf 33538124898317)) (node (lf 7896134315035445444742) (lf 5903651740395191353366) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 128108608413863)) (node (node (lf 81605370723245044522893318) (lf 3293529) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695672337) (lf 8264979113515059462196) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523139655) (lf 7969849208440028119066) (lf 44535523139655) (lf 44535523139655)) (lf 7584210991)) (node (node (lf 5972893717) (lf 12080021509) (lf 5972893717) (lf 5972893717)) (node (lf 855785096216887446) (lf 8190993956846249820172) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1769620) (lf 1153024869706203172) (lf 1769620) (lf 1769620)) (lf 8523800663)) (node (node (lf 88253503491431971867082756) (lf 16107044894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 8191147080333092323342) (lf 1564847) (lf 1564847)) (node (lf 52232641437727) (lf 140750239793214) (lf 52232641437727) (lf 52232641437727)) (lf 141304358969585))) (node (node (node (lf 1187975) (lf 3375413) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 139654620758136) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 1153009475603660822) (lf 14027399367) (lf 14027399367)) (lf 132506789404873)) (node (node (lf 3288604689) (lf 3457383) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9371954909019137376334) (lf 1466419) (lf 1466419)) (node (lf 131406606508239) (lf 7674638256163890004000) (lf 131406606508239) (lf 131406606508239)) (lf 16040714415)) (node (node (lf 32437673615379) (lf 15435874309) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711622837) (lf 7674638245168773726220) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 1153022671488221232) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466033208)) (node (node (lf 88859811084653856798556166) (lf 98967723868206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248542881) (lf 1153035863346249742) (lf 17248542881) (lf 17248542881)) (node (lf 53332690051161) (lf 8191327260602071187536) (lf 53332690051161) (lf 53332690051161)) (lf 9482770506747171700960)))) (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 139650057355316) (lf 7046832169) (lf 7046832169)) (node (lf 97322144410151951708749891) (lf 1153009475469443092) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 141302345441489)) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 1135024762163740702) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663171) (lf 1153029266813255702) (lf 1663171) (lf 1663171)) (lf 1958125)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 846764697520144416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 891800693324169248) (lf 62128917192781) (lf 62128917192781)) (lf 141303419314353)) (node (node (lf 52231030431771) (lf 131950455947294) (lf 52231030431771) (lf 52231030431771)) (node (lf 105015911211163) (lf 6936651389728249266190) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987383320) (lf 1153025970560024632) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 14020088513050675347516))) (node (node (node (lf 172037) (lf 3293463) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 828743701471100948) (lf 1630279) (lf 1630279)) (lf 15839592644)) (node (node (lf 774698310208405636) (lf 3490127) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 9298077842039919706156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 8191075029336124031002) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933)) (node (node (lf 10256777027746147745798) (lf 3506559) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 103360737542204) (lf 12819308695) (lf 12819308695)) (node (lf 132505178579089) (lf 6789194542823244169252) (lf 132505178579089) (lf 132505178579089)) (lf 679987)) (node (node (lf 15100813465) (lf 1135020364855738446) (lf 15100813465) (lf 15100813465)) (node (lf 12685058221) (lf 7969714093854136991758) (lf 12685058221) (lf 12685058221)) (node (lf 1654938) (lf 1153043563014766652) (lf 1654938) (lf 1654938)) (lf 141304358953183))) (node (node (node (lf 335879) (lf 3326245) (lf 335879) (lf 335879)) (node (lf 33538124849165) (lf 131956428636256) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 7969687076654419230742) (lf 1646665) (lf 1646665)) (lf 1108016365720617126)) (node (node (lf 927820697673220230) (lf 3244381) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030849709) (lf 9371954894725486215220) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232104534087) (lf 8191291202118238208026) (lf 52232104534087) (lf 52232104534087)) (lf 8523735119)) (node (node (lf 10268893333) (lf 12482723845) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287171734) (lf 1153002877862707212) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106587207) (lf 1153043561404153892) (lf 48934106587207) (lf 48934106587207)) (lf 16712130775)) (node (node (lf 11342749859) (lf 95669054717996) (lf 11342749859) (lf 11342749859)) (node (lf 17114325179) (lf 1153024868229808142) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 140750642446404) (lf 15101321431) (lf 15101321431)) (lf 17249067249))) (node (node (node (lf 1253521) (lf 3178809) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 918828887084204062) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270277) (lf 6789194535126662774806) (lf 14564270277) (lf 14564270277)) (lf 16175145161)) (node (node (lf 10805715087) (lf 3359083) (lf 10805715087) (lf 10805715087)) (node (lf 1482931) (lf 9298167937122211463254) (lf 1482931) (lf 1482931)) (node (lf 122609439694991) (lf 7674674284960909033504) (lf 122609439694991) (lf 122609439694991)) (lf 13577312605488510992464)) (node (node (lf 102264984453258) (lf 16643981319) (lf 102264984453258) (lf 102264984453258)) (node (lf 16711622825) (lf 7231979437793722482700) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 1153025970023153712) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 136905775456473)) (node (node (lf 11745435815) (lf 117659421818926) (lf 11745435815) (lf 11745435815)) (node (lf 12685025441) (lf 999877188910809102) (lf 12685025441) (lf 12685025441)) (node (lf 53332690018337) (lf 140751447752784) (lf 53332690018337) (lf 53332690018337)) (lf 3293443)))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 123157785346106) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 7674584206371291693076) (lf 1613893) (lf 1613893)) (lf 1013431976446263456)) (node (node (lf 11476885643) (lf 3211591) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 1144037459110920222) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921869) (lf 936831192039817238) (lf 44535388921869) (lf 44535388921869)) (lf 1958059)) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 846767996055027750) (lf 103915996995733) (lf 103915996995733)) (node (lf 101553901283135817486237712) (lf 7969930276531855818784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9445818464107210014896)) (node (node (lf 52231030431759) (lf 927837189810274350) (lf 52231030431759) (lf 52231030431759)) (node (lf 846779546229620890) (lf 8191029986742780477454) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564384921) (lf 140749837140024) (lf 14564384921) (lf 14564384921)) (lf 141304224653501))) (node (node (node (lf 1220741) (lf 3277083) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 126457662455886) (lf 11745452195) (lf 11745452195)) (node (lf 98530627489893313900199942) (lf 7969840197942238478356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1892455)) (node (node (lf 918828891648401540) (lf 3260753) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 6862999539014284247086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 7010555466210603302938) (lf 130305886822541) (lf 130305886822541)) (lf 1941677)) (node (node (lf 963853893275631750) (lf 245765) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577405079) (lf 140750105829436) (lf 16577405079) (lf 16577405079)) (node (lf 8265082710607389065360) (lf 6936804524210208047140) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8389599349)) (node (node (lf 2886000675) (lf 11677319198) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 1153009475066789902) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7969930293024530235454) (lf 1826911) (lf 1826911)) (lf 1153061708850118878))) (node (node (node (lf 598021) (lf 3260711) (lf 598021) (lf 598021)) (node (lf 97318390292645) (lf 131956831289446) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 6789122477532624715798) (lf 7047028807) (lf 7047028807)) (lf 66528037642313)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 8855446063959214129210) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644900102929432590) (lf 1153043560733065242) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114734831)) (node (node (lf 10805780629) (lf 13691314252) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 1153003977374351372) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106488855) (lf 1153024869840420902) (lf 48934106488855) (lf 48934106488855)) (lf 2089207)) (node (node (lf 99517413531813) (lf 113261241024556) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341489) (lf 8191210130727875624974) (lf 12819341489) (lf 12819341489)) (node (lf 140202833862871) (lf 1153035867104346182) (lf 140202833862871) (lf 140202833862871)) (lf 17249050873))) (node (node (node (lf 1646745) (lf 3309881) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 837768490630152222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638143177) (lf 7674674279463350894614) (lf 15638143177) (lf 15638143177)) (lf 136905372803273)) (node (node (lf 11879456909) (lf 3285391) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 9372081019704308629600) (lf 1532083) (lf 1532083)) (node (lf 8781650092566125297862) (lf 7969840204539308245024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074449)) (node (node (lf 52229017165851) (lf 16912539772) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 1153035863212032012) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553853078) (lf 936845485690978352) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136904835801273)) (node (node (lf 15503515811) (lf 136351119769646) (lf 15503515811) (lf 15503515811)) (node (lf 17248493745) (lf 5903633724897170210836) (lf 17248493745) (lf 17248493745)) (node (lf 53332555735073) (lf 140751984623704) (lf 53332555735073) (lf 53332555735073)) (lf 3178761))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 113261777895476) (lf 3288670247) (lf 3288670247)) (node (lf 1153025970829459616) (lf 7305604288900155785236) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 12986944728738332016672)) (node (node (lf 1812045835) (lf 3522875) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349415) (lf 927853678659469342) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893214411) (lf 1153024868766679062) (lf 13893214411) (lf 13893214411)) (lf 909411)) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 846754801915494414) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 7969849211738563002400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419347177)) (node (node (lf 52229017165839) (lf 95666571690014) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550600218) (lf 6124985643284297842702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882121) (lf 140749300269104) (lf 66526426882121) (lf 66526426882121)) (lf 1153058409375531192))) (node (node (node (lf 1335435) (lf 3277077) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 139650460008506) (lf 12416589993) (lf 12416589993)) (node (lf 13758931139) (lf 6789194534027151147028) (lf 13758931139) (lf 13758931139)) (lf 843875)) (node (node (lf 9887652990688889487364) (lf 3375437) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 7527082324569524437036) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132458639373) (lf 140747555438614) (lf 51132458639373) (lf 51132458639373)) (lf 7584194637)) (node (node (lf 12147957909) (lf 3506557) (lf 12147957909) (lf 12147957909)) (node (lf 846777897163571348) (lf 846777891659677752) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 132505178595533) (lf 972865486616985632) (lf 132505178595533) (lf 132505178595533)) (lf 974965)) (node (node (lf 53328528793617) (lf 1135006071204577332) (lf 53328528793617) (lf 53328528793617)) (node (lf 68723570860077) (lf 7969687072256372719630) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885001) (lf 1153030368875036732) (lf 16711885001) (lf 16711885001)) (lf 16980476092))) (node (node (node (lf 319495) (lf 3244321) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 123159664394326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127007486173379) (lf 1153035863748902932) (lf 127007486173379) (lf 127007486173379)) (lf 131407277777095)) (node (node (lf 81604190059559036492267526) (lf 3211609) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688745) (lf 8855364992568851546158) (lf 62125695688745) (lf 62125695688745)) (node (lf 1062962225558880396) (lf 846761398515499034) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584211047)) (node (node (lf 5972893719) (lf 11543830572) (lf 5972893719) (lf 5972893719)) (node (lf 16577454247) (lf 5534662810227242549260) (lf 16577454247) (lf 16577454247)) (node (lf 14564237461) (lf 7010609514903689986084) (lf 14564237461) (lf 14564237461)) (lf 8121147495)) (node (node (lf 801734203301724323) (lf 14362001438) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1564859) (lf 6789194530728616263694) (lf 1564859) (lf 1564859)) (node (lf 53332689936415) (lf 8191327250706466537534) (lf 53332689936415) (lf 53332689936415)) (lf 141304359002361))) (node (node (node (lf 598041) (lf 3457327) (lf 598041) (lf 598041)) (node (lf 103915728511141) (lf 138554572243056) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047094345) (lf 720658409925640214) (lf 7047094345) (lf 7047094345)) (lf 16712016103)) (node (node (lf 2214731789) (lf 3514795) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 8265105228598277226574) (lf 16174686377) (lf 16174686377)) (node (lf 122609573945543) (lf 1153012774809681952) (lf 122609573945543) (lf 122609573945543)) (lf 16040911023)) (node (node (lf 14564139161) (lf 14362001415) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 1153009474932572172) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881991) (lf 6936804530807277813808) (lf 122610110881991) (lf 122610110881991)) (lf 66527500640313)) (node (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 17248542905) (lf 7969930266636251168782) (lf 17248542905) (lf 17248542905)) (node (lf 140202699579599) (lf 1153043563685855302) (lf 140202699579599) (lf 140202699579599)) (lf 17249018097)))) (node (node (node (node (lf 286731) (lf 3260685) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 131953475846196) (lf 3825541157) (lf 3825541157)) (node (lf 1597507) (lf 6789122476433113088020) (lf 1597507) (lf 1597507)) (lf 141302345490641)) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1080977167783411742) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198019) (lf 8191210135125922136086) (lf 13893198019) (lf 13893198019)) (lf 811051)) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 846759199962005526) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523155985) (lf 1153025968949411872) (lf 44535523155985) (lf 44535523155985)) (lf 141303419347121)) (node (node (lf 52228882915351) (lf 117656804573214) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399648939) (lf 5682272792713718054926) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691792317210438467608) (lf 7674692312553558081592) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2072701))) (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 126457528238156) (lf 3154485291) (lf 3154485291)) (node (lf 13758963909) (lf 1153018271562596372) (lf 13758963909) (lf 13758963909)) (lf 15906709669)) (node (node (lf 95117487743115) (lf 3408207) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105904783) (lf 8264979109117012951084) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 7010483408616565243930) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315497005)) (node (node (lf 47830836371475) (lf 3408255) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416606375) (lf 891816086956720188) (lf 12416606375) (lf 12416606375)) (node (lf 123709085556937) (lf 140748226527264) (lf 123709085556937) (lf 123709085556937)) (lf 974947)) (node (node (lf 1297089471455674384) (lf 1135019265344110668) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 16980091067) (lf 6936696425724523053070) (lf 16980091067) (lf 16980091067)) (node (lf 1818826) (lf 972880879779774524) (lf 1818826) (lf 1818826)) (lf 14093884496544902398014))) (node (node (node (lf 1368199) (lf 3195173) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 138552827412566) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 6493947550754970746902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1108016365787996358)) (node (node (lf 113811198713999) (lf 3342681) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215841098488869093392) (lf 9371783757939645825076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232238784583) (lf 8191210137324945391642) (lf 52232238784583) (lf 52232238784583)) (lf 8523735143)) (node (node (lf 3825475609) (lf 12080685108) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270054) (lf 1152999579327774732) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14497120404) (lf 1153025969217847332) (lf 14497120404) (lf 14497120404)) (lf 7986798679)) (node (node (lf 10773096719422698307588) (lf 16643981342) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 2089151) (lf 1153018271159943182) (lf 2089151) (lf 2089151)) (node (lf 69825364418591) (lf 1153043563148984382) (lf 69825364418591) (lf 69825364418591)) (lf 141304358969569))) (node (node (node (lf 1253511) (lf 3424565) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 139654889193596) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270279) (lf 7674584207470803320854) (lf 14564270279) (lf 14564270279)) (lf 132506789404841)) (node (node (lf 5436088337) (lf 3211625) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 8855473096552094679118) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945487) (lf 8191147090228696973344) (lf 122609573945487) (lf 122609573945487)) (lf 9372026984762097385646)) (node (node (lf 1270031589404983306) (lf 15436144742) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1515689) (lf 1153018271025725452) (lf 1515689) (lf 1515689)) (node (lf 119311441649815) (lf 1153024870511509552) (lf 119311441649815) (lf 119311441649815)) (lf 141303956300009)) (node (node (lf 10847144904496058220550) (lf 102266258800686) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12685090993) (lf 972855591012335630) (lf 12685090993) (lf 12685090993)) (node (lf 53332690051153) (lf 1153040265822011472) (lf 53332690051153) (lf 53332690051153)) (lf 3162371)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 112162668904506) (lf 7046897705) (lf 7046897705)) (node (lf 13356277955) (lf 6493992585651732906004) (lf 13356277955) (lf 13356277955)) (lf 123709622460577)) (node (node (lf 10403045515) (lf 3293509) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 1144031961552699422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 891795195766030358) (lf 1663115) (lf 1663115)) (lf 1941707)) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 936836690067718176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418129) (lf 8191246169420499304480) (lf 62127843418129) (lf 62127843418129)) (lf 132506789224625)) (node (node (lf 34636696838159) (lf 136348502523934) (lf 34636696838159) (lf 34636696838159)) (node (lf 855787295844221098) (lf 7010438366023221690382) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101272279) (lf 7969930289725995352120) (lf 15101272279) (lf 15101272279)) (lf 14020088513050675216444))) (node (node (node (lf 303109) (lf 3326231) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 139651667968076) (lf 11611234467) (lf 11611234467)) (node (lf 47834058006599) (lf 1153022669609173012) (lf 47834058006599) (lf 47834058006599)) (lf 15839592612)) (node (node (lf 918813498284261508) (lf 3178833) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 9298167914032467279916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 1153009475872096282) (lf 130306155323589) (lf 130306155323589)) (lf 16175177901)) (node (node (lf 10256777031044749778950) (lf 3539327) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16577454265) (lf 999902478013808700) (lf 16577454265) (lf 16577454265)) (node (lf 132506252353737) (lf 6936768495413189017636) (lf 132506252353737) (lf 132506252353737)) (lf 111830139851395718072385586)) (node (node (lf 15100813457) (lf 1135024762902249558) (lf 15100813457) (lf 15100813457)) (node (lf 16980091061) (lf 720654011879129102) (lf 16980091061) (lf 16980091061)) (node (lf 14899822746) (lf 1153049060572987452) (lf 14899822746) (lf 14899822746)) (lf 141304358887647))) (node (node (node (lf 139269) (lf 3162407) (lf 139269) (lf 139269)) (node (lf 90673421238059478307651620) (lf 136354475212896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528773) (lf 8191048005539336503318) (lf 4899528773) (lf 4899528773)) (lf 1908841)) (node (node (lf 7600842263877932630150) (lf 3342685) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 9372080995515052818484) (lf 11879702697) (lf 11879702697)) (node (lf 52232104501263) (lf 1153035864151556122) (lf 52232104501263) (lf 52232104501263)) (lf 8523735087)) (node (node (lf 10805780631) (lf 12482723847) (lf 10805780631) (lf 10805780631)) (node (lf 1107989973884518550) (lf 5903633720499123699724) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 48934106587159) (lf 6936768496512700645414) (lf 48934106587159) (lf 48934106587159)) (lf 2040055)) (node (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866543) (lf 7674701296663068655630) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321423) (lf 1153043563551637572) (lf 15101321423) (lf 15101321423)) (lf 17249067233))) (node (node (node (lf 1384593) (lf 3211577) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 1008900880973791262) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012101) (lf 7010555464011580047382) (lf 15638012101) (lf 15638012101)) (lf 16175145129)) (node (node (lf 11879456911) (lf 3391851) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 9371954913417183887446) (lf 12550840499) (lf 12550840499)) (node (lf 131406606491847) (lf 8560118000500578123808) (lf 131406606491847) (lf 131406606491847)) (lf 13577312605488510992432)) (node (node (lf 18144022454295) (lf 16644104312) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622761) (lf 1153025967607234572) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962077846) (lf 1153029268558086192) (lf 999917878962077846) (lf 999917878962077846)) (lf 141303956185305)) (node (node (lf 15503532199) (lf 123156980039726) (lf 15503532199) (lf 15503532199)) (node (lf 17248526513) (lf 140747018567694) (lf 17248526513) (lf 17248526513)) (node (lf 53332689952801) (lf 1153043564356943952) (lf 53332689952801) (lf 53332689952801)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 126456320278586) (lf 15637749927) (lf 15637749927)) (node (lf 11953832472922519257092) (lf 738671708923527188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1153045214564909216)) (node (node (lf 13624369291) (lf 3227975) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 1144046255204073502) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458688525) (lf 8191291199919214952470) (lf 51132458688525) (lf 51132458688525)) (lf 1663147)) (node (node (lf 1243006692703223812) (lf 3391869) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 99517816152213) (lf 846773493613166640) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298454544) (lf 936836689597956128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8892402629997261095088)) (node (node (lf 86441664369572614550798350) (lf 1135002772669693998) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 855786745484361882) (lf 8559964868217642598414) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930391) (lf 8560289150480558047288) (lf 136904298930391) (lf 136904298930391)) (lf 17181941996))) (node (node (node (lf 1351813) (lf 3408159) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 131955220676686) (lf 12550791339) (lf 12550791339)) (node (lf 98531217785703672605851654) (lf 846758099980615700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273252903)) (node (node (lf 1171471) (lf 3342673) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7527082325669036064814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697860) (lf 7674638252865355120666) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16980484301)) (node (node (lf 1253401) (lf 245767) (lf 1253401) (lf 1253401)) (node (lf 12819259559) (lf 140750239850558) (lf 12819259559) (lf 12819259559)) (node (lf 8855378520966094717072) (lf 7010591500505180471332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8121131061)) (node (node (lf 11208532131) (lf 12080021534) (lf 11208532131) (lf 11208532131)) (node (lf 34638576082975) (lf 6493992582353198022670) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690001999) (lf 936853182272372798) (lf 53332690001999) (lf 53332690001999)) (lf 1153061708850118846))) (node (node (node (lf 204817) (lf 3309863) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 136354877866086) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 6936696430122569564182) (lf 5436416069) (lf 5436416069)) (lf 66528037642281)) (node (node (lf 1140973581) (lf 3375457) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849681) (lf 9298167921729048674362) (lf 132503030849681) (lf 132503030849681)) (node (lf 100949364644899552838074382) (lf 1153049058291286042) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194319)) (node (node (lf 12416393365) (lf 13825064965) (lf 12416393365) (lf 12416393365)) (node (lf 1405154423310975000) (lf 1153006176397639692) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 47834326425623) (lf 1153025969352065062) (lf 47834326425623) (lf 47834326425623)) (lf 16577781975)) (node (node (lf 11611218085) (lf 117659287601196) (lf 11611218085) (lf 11611218085)) (node (lf 12819341473) (lf 8560145012202737745934) (lf 12819341473) (lf 12819341473)) (node (lf 140202833862863) (lf 8191327255104513048646) (lf 140202833862863) (lf 140202833862863)) (lf 141304224686305))) (node (node (node (lf 1646761) (lf 3359035) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486540) (lf 1008905279020367902) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 8560117995003019984918) (lf 1663051) (lf 1663051)) (lf 136905372803241)) (node (node (lf 14026940557) (lf 3375473) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 9372081028500401651824) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 846764697050382368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192074417)) (node (node (lf 18144022421519) (lf 17046683653) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622809) (lf 972854491500707852) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 8191291214212866113584) (lf 1777753) (lf 1777753)) (lf 1153058410315186392)) (node (node (lf 15503581351) (lf 138550143057966) (lf 15503581351) (lf 15503581351)) (node (lf 17248493729) (lf 6789077440436839301140) (lf 17248493729) (lf 17248493729)) (node (lf 53332287299617) (lf 1153043564893814872) (lf 53332287299617) (lf 53332287299617)) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p33618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac7cf80ac9f7b1b7c295871a9f771b8411f83d3057d3ee61b983c7069d3ede36e87be9f6b1b6c3284fb3807a01042a84fb18dc20b7438e4faf86e61d5c3c048eb91d624544584fad85fa0d3a7d5c6730c693ea62cd85749f4f1b3c3204801921a2004035484b917e06ac444884a8a3f147c7becf7d00d5232648688c90b293e96462882d923220b27d1c1ab1f1f3e3c4184fa1918e208e48d882295630e945574aab95560e945584f9f9f121ffa7cec8c9121a3e6e42381b29f33042c0994eaf8352202e757880a9f2f14e4040490b809a013c1ab4737922a242c39b4f95921a23227c9c843102b246440a4f9191923e3e48688469f1b0dcc3c148c38e9e158c46186409f1722e47c4c91b10153e1e0b2810101013e16405891b105d3e0e022882f02653e062d48782900701ac40188ca9efb3df44004f7f91923df648688ba9ef703e40404f7982ce02027bbc59b0af13dd617482e701013dce11883a7070d3dc616a8f6f8dc20aea2b2c14502a615927b6c357069e045c0ac813c9ed7105c2a44f698eb21b8c3df48c1922a230247bc6cb0a1a1a4c47b84d8916b239c45a4f6782ce089c7b2c1050101221e44588869ec70b4c15b4f6185a60aea476c90711d93d7e3ae8f5d879e1efa7adc5d50b5d3d66225864e9eaf24ac43f87ad8f161eb439883829eab398c48e4f538dee0b0415b4f51875e3d3e3e587a29e9b24844704f4b923a22b649688ac9d93189c7644f498e961b3c3d54f4781ee03527a2c23f1dcd3d0e21d86409e8308fc1e483af1c5d3bb63598eec9e7f15cc1ab4f3d9c6a3b9a763c2fd1d8d3cee29385009e73121c25f4f3788ee0202720ce35073a16d418183051c813cd64218839923220e2799c8491e63200c0354f2f908e21e6486887891ef23dc49088ae90fb237443e4f2d8b2e15e2795c6c90f553ca6370872091f323e43494f278dba1ef2792c6b71df7124477d4f238dc20ada790c75b0f793c7e21d8de69e3b1a7c2d747f78fee247a78dc50d0df11fee3fd891d0f293c6611f83c907353c5e11f86a09e2b10cc25f47b18f161ec2789c24502e60e72788c07900fa06e2787c44b1c153c3636a87b09e17122c2d745418a8222b2472c6df1d251fe63fc88e49e130bf47638e089e0f08e47174f0583f23baa781c6bf0f4d3bce3568ef30f553c061ea8e089dff0f543e24efd85821be277dc6df0d41123e249848f00613be63c587931da23bde3c5874b0d9e1eb2322c6270c893bd6372844b0ebe1952779ced10f313bc610f82190c6d3bbe35983af1dd923d63fd88f50d253bb63f087a09c83125c7204eeb813e05c4720c4950061123617e8e408913123424480309dd33b3c4984ee7878e3b9617e839e9dc71d342e587aa9157241c45547a58d7e1e92770c91f1242240276fce0f11fd3b763618e929db71b2476cc78b0f593b5e35c86369dab08fc15d4ed38d7a3a4a768cebd12553b3e48a88ea9d9b08cc14b4ecb845e0b1414b4e139c261a4a764c43b0c89230e476890711853b1e34e8e409d8b1a1434886f90512136a761c5e30b5d3b0634d85ae9d7f16f42d747ab8f161eaa75ec92d1239219e48388669d77036c06c802500ea04f275cc7571d6f0dcc3c24eb586ca01ac43d880391fa200a759c417089d0a960278649054a0802758c8231d5f246c4224ead81ce06a2755c1150e753aa617b83969d4f1d8c09e4ea585ea0d42751c03d05ea0c040944e0b8ec2382a750c46d09d214fa74fc5690e753a7674e8ce9042e33c274ec213042a33da74dc03d02be020274cc0510832121c2264e9789c6182429e44f389e6106422642ab85560e540e2c1c5048d3a56235846d097d3a4e11c86a09d23121c35040018022000420f4e8f842a0844670421d809e08740404e8d822604a2745c21306bd3a260ba83951d0f16b43504e858226057c0944e83846a1b0c740c48b0d4139fe23684e70a8539f60288471010139ee69986f31a490f9e1f383e319e539e63ac873a9cef09c405a4e7582260c8c0944e738d8609ea738c38d02e902d601d80b49cdf0f941fd83ff1ae9213e48d884e9137246444d48818ea239b2297c52f010120fe4408921107d39b637583d10f7d39ae1df80c5033d0dfe35c87a086fb0df41bf80809cd311ec0404e678bae38f2732c495089d398e496887e83e70bfc1b781f3069d39862ae84d89cbf390c3004541925a237a29dc53b00f2150272ec50b090212ba72dc6c107721e9a72cc69f0b6d395e11c83ad073539563c583c10dae08cc3d88e2d070d394e36083b90f41394617b83289c9f20c448688189c9b1d8c39d4e4b83920b0412b4e4986f60c9a723c4750efd391617e873a9c87383c46f4e41878e0e5a71fc1dd010138f624885ae9c2f178470b4e3b83c638e6219863a9c6f0e7471ac69f0b6938ce24585b49c631d0435683a90f2938be17e83969c531e2c7174e1f8f1638a43fd891d1c3e22043fb892f1c5f1ebc3d887270d061e5270fc3850e5a387a716c92f1c5724844404e298f1621fc49583850e621eba706c4911c19389e17783829c4b0bf4711c23f072d388628586009c3f0e1c34287949c3b11dc3404e1b902a246445b4e1985fa0e6270bc4910b6d3856349892f1c27248447b4e118e7a1aac3ca4e0f925a24aa706c5e10b5d382e37381ff0ca938263ae87c49c0f16fc240843b09b1) (ReplayFast.packedGroup 6 0xdcc7d7835106aa087c847c2ff040142361b98fcaa11708d415d5089846a1a82559c6ab1565421e3a885a30efd421617b873aa1070e4439d50818e823f9a83fc0c509bd41f63af873aa08f1b9482350598dd6416283dc6ad0f253aa61e48ea8a0f31d5483a50778ea241d61bd8782a0e7078c31b4ab38d5a2aca838c6570ca141be0f1863aa0db0b048354ea9847e3aa2835c0c50db20a62645c17702f6322a799cf33035141a606286d91f9d419e39e8fe6a0cb1a7c13f506380ee01ec0dc5061872a1a8282fc4270a91417603a8544a0b70bdc193427384e61a8282cc3d10f893df62e486d51e1a142c7be8fcea0af208c3fe505583c61af431d50538dda1a82828c239072d3df60c286048a3b119c10b8f7d0a39413e04c80daa09b08e4754504b812602d2824c1d704f5411e22584fca08b23843014ea987563aa2821c6671fc541062d786970f3d40fe3ac86e30f79388e1e48e22a07b3b443d5503b82f6180a470c8e111be1fdc70787930d061eaa81cc657086a193a81bc48b0d7610cc7fc8609097d40d62bf8768a0673b443ca50318dce193a817c1c303c940b620b844ca0573fe47f1843308fa16ac0b08550a05316e47f3850b1f333e6449350278f2a3d541c250258dc61d64237847d0c9d408e0bb8c92a043349468d84d11779407e403841ea03b0c64094501b822e3a9a80cc41f113201aa80bc91b0ed2405645e890ea02710b42a450119a56346c2ae8c6c9c8f19e4723500f8d7218d2806c09701a5402e2d3878292231fdc488486b90d61ffa804c15f0251401e1778384a00b025c06d50039d5604a2800cd331a561d9c67c4fff8ffe21ac1684ffd83c60c927fdc217041224527fcc4330a913fde3f888169feb04d441687f29fe714947f8c4871e2b1aec78a4fef812e3d1a7f6c09701a93fae08b81748ac71d3c499856312610b6e16d82d70101158e47688c1120e158c32b857f0f0d3fa6177838a9fcf16e47f2c6ab0f253f8e35d84330c69246628589189fbb1ae43cf4fdb81f203627e2c6e91e413efe35f879e9f73040c0dc4fa78ace16aa7ccc7f90c013dce5de818117413db617182e101013d0e35585b91df13bce2c187689d9708cc1c54ec58ea23aee37487bc9d2f03dc06c44ff8d3613fa73ac41708a104b6096812f0fde1fca28fc0490a3d39c60198fbe91ef120447b4e278db23b12703c7891de524b60258fdc9187189c461492192163db248dc74f1e8524663688e06922b189c7ed49138f1a389a486c0451f31241e3138fa6920b1adc7e248fd85fa3ee247dc78d1ee523e63668eca91e7013475d48f188f23a5a474c15f1ce90f9e1f283e691cf024473843878f1a0e1a320c6270c81073e01b81ce83a300dc0e841cd806e0732211c0390845107e01c841e884300e421040ab806602aa053c033014d02a601980a8815b00cc0564135808a04d2099c045026504de0228136826301140984121806a0482063c043018d032e02180ca8193010c06440cd808603320f6c04703d907be02381ee83d7011c0f54123806a048a212c039084907c602381f0823f00d408f443f809210fa220c049088110f6024843c8887012422147af8f161eba321c6270c8522a649088a8917b24b4474401791fa005a44ac8fd1129217647e885c90a323f4428480f91fa203a434c8fd10d1206e47e881a914323f445e489f91fa2282449c90d1125216e486885a906324344184825921a2092445c90d113d21ce445887290cb222c432484191ce210246ec90711f11056483841491af241c48248d3922a244a437c91510dd222644488d69133222444c48cf911223ca45fc889119d229644488be91232224452488d91ba23c2435c8dd10d5217e46e885e90a7237442947f192361fc242bc91b11a5201e48d88908fdf24643f748059232215a349c8fb0d251056446841480d7201c03547ff900a01aa3fec7ff00d51fce3fe806a802f1fcc00b47f58fea005a3f8c7f1002d3f8649b87b29e1b1e2c78643838f1a0e0a1c5c78d07150e163c6838487131e341c447938f121e4a3cdc7890f351e663c487989c231e2470847b38f161eca732c0511cc93f5e0258fd69e8f012c7a34fc78d6a3f1a7b8c2351ee13f7e2f28e3c9d4f013475342a584360a92759c0511d653b8e36a8ee289e7014427942ab813a0aaa742c03d1d093a3601e8e8c8403013c100445180a21142227c051089d1136028844c88a7014422940bb807602ea05bc03b016d04a601e812881af012c06b40db8096036a09ec04d0279036602580d881a7012c06940d58096035205cc03b017102f601d80bc83cb00fc0f24e318f1238c27ecc04b1fb13eae3588faa91031f44440424f84a6093c5b447ef8fde005a28fc4590a3d3f7606980990137026c3504fdb8d9e190a7ecc0f909ca3f5a732c4e11cc93f5e04d80d49fab08fc1e982ba9fa7012c02782b89fa319cc3bf4fcf8902142c26d4fcd97c20a346af4e479c8e18d27e5c7550b361e0a7e4c15b02b21e0a7e3c6df0a4e1c827a6c6df0a5a1c823fdc7890ff5247e7a6891e9f8b0b9414148b38f1222ca495c92d12563bda3cac7890f29218e48388629f873534620830f1b253f0636f852b0a091e5e3c487969c4f08cc7134f578dbe14ac3904ebd8db61c72459c7951d7a3d5a43fc90711651fee3fd887e9f3f11947cf806a9f7f)) (q (ReplayFast.packedGroup 6 0x3f2c2bf86570ce6199c4fa89fb13f21b1c76285bd118610ec4f98f1f8dd23d72762c9f913ea3b144f984530b7e3c7a3e3d18d14023d3c4fe87c70ea21cac7d78f8d079e195c2bf8f690f7e1f044fc86c50dd216f484889f313ea10ec46151958eba44727a7c73f13da0edc8c68f4f140146368ca918d13fe1ae43cf918d0fba27fa8cec6c90d4e145437a519b84620e0a8c6d19b0e7a1d042dc86ab13fa27b48ce892f0fee02bc3cc89fb07421ac47d586730c6e078c8c682f70fce0dec3c38547064d46763a089ed0e7a27f48c38f4913f21d4c88e519b93e2466c497919d13fe1cf44fe904313f23d242e089f50b363fe28ced19d234b1f748ca519da33a27b44f886bf0f4146764f8873f233a27f28cdd19b13e1468e11889d4a343195c16086f6a33f1f743cf519b8fee466c4ff919d232b46544fe519d8fba3efa8cdc73d015e27f44fd919988663eaa8cbc7610e75465639e89ff0d721cfc4f69191876e1e9a8c5c27b05020b8c05b4e3b8d8638ea877c7550baa15d281bd0371e1541be0f186bd04f52b168778930815f1a9436480af0e8a1cf43c98fe713e2122c2d785bd0f5624cc49888d711a62b1479bc6571fc502be05789fc958b1bd42fc8768838710cc4f840afa3163f9c35285b90f321d040e18ac5015d19ee32b8eb8815f27b41d0894b1292463435e81e320de153431b842b08620dec09381250cf63cdc1928f6d05f246440578030a3271aec25f84c70c6a03fc33d867901014646141827f03ae08ec018518b83863fe44f851878b9226f23b7c76f0e75266e3ab836d1d49070e0e1899b13de0f0c4de4e3f8e820e943ca499b83860ef42d4899b158b462c4f64ac19dbe1eaa4cdc3070e8238c47f389f1133638cc2a8817302e20104213894b13aa00c418190508387166c2bf86c9158a1ec449a87f9230e27c42d481c3060e440c4cdce8d1c65070e364859b158a1ec449988d71c7e1a948818547007a3f8c35d86570eea45fc31d86f51d560bdc0e185090a22266c560848f097d463e24584bea3170bdc86b51878a2a16e43004e3f8b361a948c387990f261c9c3a086c91db224d43fc857f158a180428a8e3e958b16f42e085c51c7a2b1271fc9ef231a38fc4f851878d4a1b242dc9187231646364f783a713a9462e4f8918b074a27ba8c5c9ef1c7f1b2424585af0b7a1ec44978e2b1c6605ac1d085a70b5238fc116838b23130bb486b4e3f8d86252c4a489ed1eda09fc13d80b31c7d461e3ca87270e5a3b644978e2b13de0e140b58e3313e141ce35e9072a30b3b7c37a51838a8619ac2295181823245fe3ba873aa2fb062c883517b852a07aa865c451089a3a64865517982321cea8bbc08f01e602d405b90fb01a645d624386ed2111207e448881ea2e7055475391719d461cea8b7c23d03f645b637382b6a2d705d475480d2a233056c88c44c982160482260c4c90d2e1302425c0ef1096146a8b4c12122cf0d7c43e8828a2cb115c208811f2276107a8b1c63f03d9458635e8636a2bf039c0198045021645763fe915b9046047a8acc6990d3e13128abc16301ea3cda8aac02b004e05d2384c7090dfa1a827cec06900ca01847ce858e9d231ac489b450588e2193435d8e91089d13fe27f8504a2a71b8c3e25151883e453e44c8812a29b1a048a5c07b0b5545260828544a28f01d42d5514581fe150a8a1c131002607aa8a0c75d0f8144fe2388452a27b1a5434d84c4a1131b0c844513b913220aa89cc1650b5538163798e04a26f1df4340513588ba2002899c2f521e544c63b086e703fe1942897c6970d3e09ea896c4b309761a821aac20f006e01140a28f30869b0d5439c834ca25716ac3a9873aa25340b42cb853ca24f046c39d51258dca1d8432851238216047a890c11f219a243288fce750aa1447617a873a863f0c7c094481180ce018c03481cd10a620a4408911b8242003405351198ade04f288bc33d06621cea1a1c3430e75445685d811ea2271d8c2bc5111821a047a887c4e70ae61132886c091016d442e0f79109900a2132883c085019202a4882cf89102d440e2198550a20304848668132a1ff0c0401840cb810a032a874d0e9103120ee087816f026620c441d50fd82de20e440450fb811e03cc06a47ad9c1e398c3d650f98f1a43e446e888512661eb287cc72f0e6643de76c90f59c5a0e0a879c757069d3cde0208f36a1e33cc40358833112204d400a843ca1df234c3b547318e620e0a876c10f026143ae04680c8a1d320c409850e78ec21952872c1bb03dd438e3a58ef71dd2241a73ac46b1ce943864698930a1bf06ec0e650dd9c86181286dc2fd1c9943667688798a1af1d5c39d50d581f602f2869c0f501b1434637281fd0ca9433e09090cd904620ba865c6e50d41432607980bca18f1b5c3d950c583162ec218ac86f0629430e17e8350a183084479850bf875e38da85ec73d0f2d38de17e8e36a177203c41350b99f4a04d285acf31216942de3a287aea16b232c2c850b38eae41d2858c1ff06ad42be08b813ca15b08bc83550ab8eba0f543df50a9875e429e34c848c9eb31b943af8f58a14b0f143d7509d878a4272851c3692135428639887b2a13f0e94489509d8dae1ec284dc2f5064d42663ab8f8ca0a30eb482850978eba39b284ac7470e6d424e08081b88f430edc3d0509186e642442b58782a123) (ReplayFast.packedGroup 6 0xc340a58120a44b0504911c10b02614886413811ea43f03cc04780d2a41348240d44281807e00ec14052199e621d9c90c521d81ce486e04380a6a43321ec1b1511b90021ff440688232235485e00e806d016d485604780d6a42720cc099521182663e967d2858ea41f04a42a6520d81be3cc28f2c15523c9482e40581aaa413210c4168130a40f050c0995205804a04a2901c4ef21f5223644687fe929f253c4a98080a40301ac44c8424a3ff11cc07f84b90a8947f6742854ca3f721ac16751f981fe14f28fbc5cb15192b9e2e88ae6a3eb0b5438e51f3820a150a8f8c6c90e8a3b628f1c04523c62e82401c8030b1d47be34a8699057547b618791eb82522e328f4c6bd0c69479e1878b8ca3cb044409451e3808e477c5e251e1912a232a8efc34b068547767538342a3b706fc0f251bb81fa02d26abc2951aad461e17e876106a1429e1818243072d418631d82250c693f2e36182809d8f058474641c38ea2070a4a4c4070e32100a2cfc0f520190de638887050d4102be05789fb06f2436c4fa859f140225242e789bc929325244ff90db13ea0de42b1874d0b5e1a7c248848b13e627c436a86ab23763a4a732c48b0b65167e36e8f0086fb167c3aa8ec70a7214dc1be87870cd639942ba4ec78d361a5c31187210e3606d47634fc788663a7c2a4437986f2461a789c81b10793b1e33e8f749d2740cc3d54949815e3bbc4fd47259eea1c8e39286950e450de67e3918d13fe02bc4fd85631292252c2ec85d7140227cc36a8ee3126624bc47687f71e2627c43558795074239047638e931f960de2749c3a1214d0de64a589490b5a02bc4fd87eb231a27fc38d90611d261c7429b861113aa3dd42038e3106f227b27e5c8ed0cae246c33289f89e2702bc4fd87eb231a27fc24586b50a623c4c39287210cae1b6c4fc891b8c4e246a7e3d1dd0aa6476c2f48a010b7a3f2c4ff8fc7123a383c8ef4fcba3ba02bc7e54fc7892202bc4fd89f70ac63f9c4f88fc70a4e3c4e05789fb0d6a158c17482e513aa1ab4718879513da0e8417b8f13016a13128eed1db015e27ec500874d13ee16f42b187e10fce27fc4fe858323be24bc3fb8fe723ba27c28efcf49238e27e28eec0af13f61f9c4fe85631262234c79b8768a3b702bc4fd87d5015e27ec8ecc6dd2155474e0ab813c83870f2c0e151cb8bbe1f5c75d51bf8f262446488876899a719043b484350afe15d23ddc5e30f89070e3e887be815f02bc3a18e44815f02bc50091d30f76070c8df8cd31ea31d447224cd393ee02bc50085e513e6144436589f50de2158c4fe8583202e27e4669853b09163b744ea86a91e6e1da484886f499a727dc4fa89fd0b0602bc50085e513e614444de85bd23961ee48ec8dbd19a6181c8ed8f5113fd476e47188d70a221b2c2b186a5205227c479b86f499a705ec0c28cd3200a2f9a8ecc0af14021d644fb89f513fa160c3788563204a44e42d5807b00ea059c7a889ff205227c42458e331dba0bac8418402a3970f2c7b447bb815e28048df87bb1c8946fe8e989f7038627d40578a010de246fc4fe91cb13e614442df8f0b0a76475e3e88df6a3971d4477f51bfa37e472a8eac4350a1213f28dfd1d313ee070c4fa8583015e28042b1901713f21d648df50178d96189c32c9016a3a702bc50083d5015e473c50051d18dd238228e7c5d9117b38242ec8ec08f7b22f448e41c385fa02bc50085e30eb6070c2db869f0d360e741cf83e10f79070e0578a010bc61d6c0e185af0d361f5c3de51cd924a235c37a41c3815e28043ad85e313ee070c28889f31dff1ba477f41c3815e28042f181c3239738f44f941c393ee26f417e80af1402178c3ad86f10996171c8028f0b0a7637dc5f583cb0f8a370434e8185072e0fe469040af815e27dc73381c29f3720047cd51c18eae39120e1c0af13ee46344ff86a513e6470436491c713f21d2c7a48933126221fc46b88d3239a15342a481c32396195c32c89fd0f0a1cec75582f7201147362b1857f0b4627f432c8768a397070c32c89fd0eaa10cc4fa89f1087614348e4c48109b1070e0e186f4a38f1d8472241c38a1a070a8e2c5090cae1bd28e1ce6713e547062e889bc815f02bc3a69187a1b627d2057c6c9230e1eac49787f7015e27fc854c3af21521e9a8dfc3d522a546f61d7848ca3770e8424651b9879e3da28dbc93111a61da28dac239075a12328d9c1e323630ed419251af8baa16c28d6c201069d46ae2ea8f0aa35346344ff51a78ec60d428d2c80d014d46363f18fdca1df1dac848c8d312053f2e4fd8f5d8d661e7a762c6650db61c6a3e3c6dd1e411dce8708ed88ac71f1c4fb856313e21dcc4ff873d13fa168c7fc45638ac627fc3b9c6b9234a1e7a2b1c7c713ee1cf43a089fd13da168c733854d0a9227cc21884811d8a27ec365850d0ee6158c3e78a011eba27e47c6c7530cce1e127aec9f30c7a3acc3c890ef13e91e4621d8ee30b9624cc43f84d88ac71f1c4fb873d13fa168c39587871f961e0c33389f50ea227e421d8a010b96158c771477393e61f1c4fb873d13fa168c2a4854d0e8227b418c83210e761d543b9875313ea40b44fc843b1b4e1e446f24ec58fca1ac4339863706461e1a3e3d18d14021f1c4ff873d13fa1f447624f4f883a12aa762c7c713fe4634500873d13fa1d443a089ed0e560dec83a87812016))) (q (q (ReplayFast.packedGroup 6 0x23da2c8c45b0b21453e22f914ea1d3062c87452b3821e4aca981c74526054a3e073928ea57317c495c517d81be45f28afc14322bd45ce08891728f231b543c8514d88fa4532894c47322514c3e1149352a5cf052c99f51b186d246c296dc0e525b549b6072926ca4e70394939527b88d649ea92bc14724ad499e0729266a50b1254987523181ee48c2883c0df220d455e1159156a2c7082c8b14e9188fa3a4289bc22b226d41a62e39068a10f1f3c84344158c521052899c4ef1fb5443e238935089d311c4274433782aa0cda86fc6172509434610290dea0ef0db4899491b8da2246a762c6b11d893fee236910e9f7f1d8486840cb81be032a7aec74b1ff52ace3528ab2922b1f4483b490d8e962452483c141121923f63a5890691d31d5c47e403d807a23a24f7c0af13dd03ce07992e68fb71f6c7df47df8fbe3d72931c08f24c548de07b9236a3c7010c8f1521581e648528a9c75922a540b6235902c9d6711ac7594e158c4e385477b42fb87aa38ba17cc2fb05f14d8e44389290f2d4d8673183828d071a0c34290f6a3670bd41b491b2a6bf19cc3f38fae9e7f382c0ff8f3e9ef3089c7bc51e1844207922c8c1470822157421091e10b214d7607f80bca6b711b42738452a6b349fc2a4856d0579453e07584a3084a453c05652e7811e43ec37680d2a1e33fb4376900c800b43c4002800325cd4d5e022814710014d5610581bb039d035e07b80d7246e026a9a9c70b04d60baa9a8c64d089d4d3e07c84ef1fd94d363768500a69704340a6811ea693054c40053478072224c400800b8016107a9a2c0fd26114d0e07b900ca683386c28d533f861e048a8c1c4e70ace460c2d5533d8de214fa99dc4990a794ce64138120a66f1a5434e827a9cd308a47345335813e02743505333820a08a438b82eaa663040c2a244e98c8e13a422752d181fe4b4217cc2f900614cbe36f8487265b1ad4350532b8b6e4ca60b88030a5934b2420f4fb78eb63eda993c29f264b03dc49644ab890212aa8d8c2f5236143a6935810f21d1451e40a882d0192003409842bd80f2451a15ac2bd0d3a0ad2991c6270d8e23d2990c6b90f4d47be11a82d323de09fa98fc9370f613aee92c83ed1d754c761698404a6034c0425f531ba36a278297ac3cf25e94c663b1857aa62f0e9c50e530785fa0f1c9835313a626067a98ac0f51fd94c4e4208934a6230da4752530f805200b4986c1750b694c2e07d9309812202d2983c37306a14c163528e3ea6071cf47494ddf97e237b42688ddea6031b0c05a84c0a5ff1b6c32752fd87fe1e12911c10b24454bee3a485830e7a405a97cc14122454bde753873aa51b15cc09e528ba516133c94652f58faa3eda979cf311196164a978c6b10c6d4bbe226927908a14bb625292eb810a4baa71cc6bb1c714bae06f80a8a5d317e42c745d38bde174a973c83302694b960dd81eaa5c744b405b52e18072117c79852df8822115c20f520ba41602a296ec46f01014b6e046926ca5b311b4275844ca5af13e487d52d58932146a969c89100d54b4625c80b6a59f3cc442481aaa25711bc0b285670c1a44ac228524589d60352141c30f248909e613c869905054b360b29260a59700ac1008301232d4b268f0858ea58f47a40f252c581f602da961c0fb01694b0619e8326a57f12e429e52bd81d6128c05452bb810e02a295cc14903064a6a95bc75b0bce4962946c8bb1172222c7c4928d256b116421e52b3828605dc7d18132a56308ac04052af828a085c956c13106ca48e643e8834a447050491c9222a557010423a8080a553021406f80c8a54f19cc358871ca54b45e409e52a383523cbc1b252a186820d2439d529f88de113294ec84503654a6e0859234a533128420f5297811e03cc05b4337822204f2196c337065a1cea94acf0b22194a4e1128e7ca51f3e24403928e916f146c45d88b71126205420f801101914a462d7809f02e91f0e37487c2a51f129c20f928d802202a289ac0492269006e00d801f0101006600c801d01014a2e22c84cf0a354a2625380a8a50f45e4929528588f2040c29e528388f2139c2b3844ca5030034054527f8eaa1d4c228527d8092104480c52078306481a93dc4171cea113493cc6e50ca149de0a4911086430c8474240938126025435052758ad64992004c0350366211442388231002002408f527389a6061c0645271852a031a8edc21923b549be42381a8a4db1344064526b831643aa8aec03522b949a601a814d08ca4572933c085094602aa932c15b215d498e07980b4a4c300ec07d808089cb139427886a0a4bf11e430a8544a4bb115c208843d083e496e403889ca4b31ba43e24fc58e7a1e527dec5e71f890aa63588fbc853f0a7c15486a0a4af1574099525580f601f432686809f2306ac7c8858ea4a7056c2b5813ca4a31ffc927c87d06bd4936023845d0c7e1ffc925c85f03dd430601b8147008a11a486052498286043c0bb8fa302613e860a6811f1f42163a923c4f51fad4916107835ea48713e422652418456088c31b523f89f23fb291ec59b0a9d48ee0a0810b031e448291cd0cd023d001644f8f31000a10f291bc099053e035a91ac1ab1d62047a919c46b09f240b2734c1051cd148c61518201004e035a917c03908c23cc2916c08d018d48ae4e989c1078226f2914c0e701590d860a78360a44f) (ReplayFast.packedGroup 6 0x8d437082d5056d14c62989486a92315e43af8eb2a91f196448d4e218b8a38822bec44b0af9523635987e11f61522e36a85cb0f6552263af86e70ca1521e35a8f2884f7097413586a0807708d401d86b70dc23ca47d8827b1fa608947cb50ad858a42b2214c6bb091210a40185485818a17445ee4429885212faa41c6832065520620e84aaa8ff40145fb464f8cca193a38ec6b70e3951f61c18f550f35515636d9454955f2abc7188acca72f4e5c32a4f618dd63d82a3dc6a50f2551e603a82eaa8ef058c0dc4315862a248aa37c2d328dd515e3ad8e6ca073515c8f841af89021bd481c84d8835b06b402f81ae83f708f40fd54758d621c6aa39d0fb269e1312a2ac6b128a951c623d853ca8df08d4837546d8f1a08c45e9c48117a551ae32c8640a8d31d147955467877e244a399c7610e654b1604892c4a8cb0bbc18b5463878247c2a30c3c51db1517e1e1919a9e530b7479450f787821b5c11990f6a8bb4cd40ba545b85ea0da41a7545983ce4052761c7bb0d363b0aa2bc92f1c56466aa2ac6650e39514e36c848111e951460d1840a9f1f3e3c09b52ff8ec24bfaa27c69d04fd513636b9302a8971ac431a5449892a16daa23d1b313c14db6299936d0b5d511649787f71c61510e0fc9386a8831b542e887aaa87f1adc13f543d8d9e1912a1dc1891e914da6177868326d238faa1cce25214e0802a1bc2ef04660e22a1ac48b1d8550ce1df80c517b14d8e1d29362a86308d4169938ea85f04348b4538383ca4df49c15231843648c2a16c3bf26a150ae07a80d4a8530404a13c21b05d54bd63ae92f4a84b178c9da50ff85fe43fa9ffcec30d364ffa140cdb11b6e1d9c6c940bb8d3e125424b82810061025605d9377012a16d2a11c75b0e751f2635987c90f3d50862f185b6a83f1bac3dd541d8bca49623ddc75b0f75506e3678e14979733ac63b817f1795506611a86b705aa4e2aa0bc6df0a4e1c7aa0ac6d71db1504e70791f0a8231d847da51f784320802573cae70b9e47da573cae71521503e36486a5206550363708e82a8170bb43d383a1070550263649302a6c74d8c489540797aa061c6814f178dc23c5a055c08501be02aa9b3c6e126cd501699a93c6a8074ed42f29364a8031d6c2f187c0a7ff178c79053fd9b6a2f540cc8c8687270e4c35053fb8cca1c7a740c6b50a4e3a029fccbdb191a05fc68444c3890e130a9fbc1e70d1135ee2fe8d7aa19f042c0a090cea7eb079417f8356a7e71b8c3274f838fe205047c153f18b7a454a9f7c8d711c54fb624093c09e0b3c149c353eb891613129f4c6652261425631390949c97392c31b487390e624a29f3c82511754f9604980baa5e711a497953898afe0db2399c6e50c9d1a3e34787330705468632b836c83f707ec8d0436d8eae0db43c2439b847e0e7c1cd8303060a4e2434d8497092a4e1c0278030a7c7119c40053e18dda140a9efc657083a18d29eec7390f094f6e35d8636a7b3133c32053d78cae44c29eac04f00a2195242ec69f04f907ae0f5885d10654ea636393a89f173e2c28d53d3837e0802344c6c70cb21d1c32145178a2e039c37c8689095d4f467c981aaa417021c073920aa19f433c09853cf8cb21d1c3b553a585fa4e92784c3d51e114f3636586f6a79712442eb85b2a793143425553c7a24e05d29e2c7470c814f0e0f38642a783189c36888dca77f00bc2149378a77b05ac1c446538ec2194a9dbc6cb276d4eee37684910d414ee60ff834ea76f143437a507190ce235c14b86f703ce41c23fac8530fe900ee01f803b04f14ed637583d91c11127624e86f8a767176473253b1805200b40ba53af830e2f2a740c4870989340635a8e80990b03f405c4c5f99de32b40c78c5a97a71abc46e4baf975e317c0cc8d00972b2f4c642818717292f4e0c1817f17a52d5e5b28b4903322d5a9d6d0af06a13c6e3658f1aa757061c5c953a98cb21bda9d3c6e91e014e961ea839f0d3a3c029d1c4b5097a1a829d0c8d70df14e7e04980b6a73b1a5434d84bea7371b3437b4e2587a638929ccc06b114a146a9cbc051089200c29cac6eb1e014e4e07f9308a723056c09e538f83fe45b2858c76121614e3613f929705694e2e13f929721154e261c885b4a70f0adc7a382bea70b00a406a53838d0218da9c0d0610d0218d29bed37900fe11dc9be4ef19de208029bfc20106994df60f28636a02b1d1c36386590c8640543b5537b8d520962020c4c1098a0104244528b894a4a2a70ec6371c3a18ea848d0910ed14de631d906103c94dde04880baa6eb23d447f537385ca4dc635b8720a09308dc824536f83fe1d84898834f0cae0d643b551a18dce0adc8d08650873b401406d809907394db624b80308a6712542d7452f8a6614ba9b5c6df0bae140a855cac523e10bee855869d05f53d4e373913103fe195c7a95369a0664d8648e868b26c14d9e11a86b70d414d96705913126b311c422653539c623b4484e48e58d6e124447253138dae174406293130f6543be87786f6a317009c11b918a90cb21944945033a0663b627cbc5371f2d4d4671f8f55213d466e17783a3233504b6022812c80130524004437d8fd20df2002c045000938563c58e14a67f01e49ac51838c12460a964c46125914a2e075928aa4fb115c93e524d8416493291ac149246945a60a59168a02f1d3c80b48f78d4e)) (q (ReplayFast.packedGroup 6 0x14d6719848b0d6a12fc2638535261155f62ee87c0aaf7298c536865914d155e60a481a89fab1b847ea4f7b88f23deaabbcd2f1bea17dc70055759a5e37f42ff8df4aae70ea44a746378d7a199c31b55718bfa17ec6f7479b91da243218ac3150f3555be87f8e4caadb2464475891a8cff1aac39e8659239a3f9233ec67d0cfe02026f1cdf117ea13446f1556b97da135c6ee550d9bee379c2688bf89e771b7c028804b090e3ceaa6fc6b9233d535e1f0834ca97f12043c852938daa537a8c5d4bf12653fde371875927a934560bf8d1509a2347a57dc6df0d2e138c38d4af38dbe124438f93250a0121ce439831695d31ab4a86403f807e4a4a571c02d08992a66090801303a12a0e35e81d9231522f645e90db150522f645e8a8315c62ba454c8a930b922bca54cc5c10b9e2a62574ca83117a2b8c7338a8f95d2173c2e58a8e95d32a4c2e88ae895c7436c54f8ae315f113862d885af0b2e3c7434b84e10a992b8e2e185cd15f6399c5784adb9fee0322541c8bd15c655ac45e8ae31cce2a0a270c5972356479474694d70aee01d42704a8395b61744541556b95ba172454148bd879e22f22efc7d70bbd2bae2f98d04917b3b0c2de8aeb2ad655b42e688bd15e555b6575956b0b7a22f454c556b8b8e16fc5494aeb95d655ac54785c315d12baeab685bd23a22baaab6c5bd117955ae2de91d0aad30a7c4965567878642947168eca893f12a424f88dca6270f149894ea1816e02f435b809289c311b4750853f09c21a8296ec05125b9540e07e810522b1508617b95028f77508434d87baaacb1ba41e78e08aac717949da55618a1616e46fa4f3f85fa07fc7a290b11e7e0d3caafc159215d55761db949eaab70e9c11883c12ab31b5c4594e158d9e08c43578e14aaaf1f8caaac3af0f45554e92d8440aaa305e45ee554f9dee5536774890caa970bbc3a0947caa931d342e787b2aa8f1cb43ca4ec98e9e3b22aa2c74b0f6554f62d885b50922125424b85e921fe54f2a88c2c51e351fee3fd8388a1eb08cca8848b39166551439690f4aa8b3b6439388b2aa871a943ca46518caa194420c93589ec708d47b155418606090c1cf4e599cb23b9aa9fcc8702fe2f52a9ec75d0e7554ee21585509d931b4476455398eba5072a9bc21f06993d8e3758f62aa6b0f0c2e887b2a6c31a0ca4193610f2954ce2fb8dbcaa6305ac1c3552f8fae4502988c3cf262139ce11c83b11ce5442e5e88c8102fe33e2868c1bb22164342779c7491de554b60d281a724a154ae0e0824699a71d1c6695529879e1eeaa93c7d7237154967548a1894f70f0453d552387860e9c81954618dae518227ec6df09f95486a90860501da039c12c552181e203ac12c551fa49e20d2a8ed1ab1385546e22284fc9e5f053c0d98f2f06bd4dae248936aaa333aa405755178b924272a8ac74d1499544e76887b0aa230efc1c3550f87821ec2a86c22f1c25411e1e183869f7f112c2be90471f7e04ec24747318f621ebc3458730aa1724cc84e50a18f161b5424088dd110a24cc850838290a3214443d55098d921ec29ecd3d90de934063708d00aa0f0f3c8a955058fd64dca385c70b0d4150f6024804728793c9e3ea8f26aa070eac1cc55018fae425aa7fc6b51e2d53f637082dd0e3d3b3635286890f7a1e4a723c3c11d992b163a28ac528d1223636e87511c8d198e4468662a9f751a428a8e5ea9f306145fb45df8bbe45027f5c0971fd553ce3eb94f2a9ef1b242e7874d0f5553d60fc823d056d53ce2ec9140a9e30f3c95b54ef812e05d2a1fc6b30fc21e7a8c2c7550f093f4636491851e553d9e172943e9c8f1ac433992a71fa2391c38d8f670f0153b648f8604a9d742ec97c54e98ba23c328a0c3cf22814ac623d92b0a9cf2fe40bf8ca8a9cb1704a71c74d1e5553863ab8784a9bf1d143d554dd87723bb281ed03d20cd536e11e93baa287122ca10485b9062216c8a154d9810a031a136c26d2689535e2d8861d29ab057474654d3890e149c25f4fc79e163f1c81554d18b0640a2a67c6592979533611f9052a997484400188029c971ac4a2a86651c955326085915ca8075094a0153bf8d764efa9b5c52b26d540ae81b902aa7f71ac49fd546f876a51baa45c74d291550c61e69430a87b1d2ca1e51578096455a89bc47d226d1e8635987a0a98f19947f153f38292457299bc20303d946ee0158246a34708cc8d1506f8eb24fca55dc3a31575145e0768516a0ab0b948dd490585ca0ed482a81e320de4cdc482823b25a24dcaa62c0750a791e863f087a0a987142c25554c18b8e40a2a5fc8d7297b1b2c28886f4a9671b1c37a47d3811a52ca3e3c7d30f8d52ee1bb8e9a8f8f17743e3510182164402a5cc23307053c6e3538f1a8afb1d7c2be54b78b5e52d634b87a6a3eb1adc37091f4a967062c41d54b18dbe1402a57c5110df152b628a86a70df152ae36486f497a71b545e954a98dce3a0a8e4c50b23914fee36d93faa06b3f8c2198657206a1522908c14724214f7e37a93df0959525e2a4854d085a525a298c7eb0a61529e0b58e328f4b1f8c3d254a58d36131aa51c78d0dae08cc46e54a18b1a3ccaa4fc7e30f4552763c682310d5223727ffc2151ffd526e3678a5ca93311d42a847f58fea073a748c22b1d21525e0938080a71708d49c5508b8dda422aa4aceb30af5524e2c18600a90f) (q (ReplayFast.packedGroup 6 0x1d044ce892f0fee3f9cb3489ac933b172402895171e9226c4705899c934b26944cfd66912b91f664b583b30fb216e44d3898d0b8a267c6f149a787661f644b585b900a2012c02689630a1632745f489a71a291f664b187d9003e00744d4898b09164c324d4c96b0b8a0144027804b009a57c42f48de31a2e54324d3c051009601344d484d11bca269c64b49a980a2012c0268c9d1bea269e0cb83ed1b711f663ec895d12d60ecc025804d0b7226944c685c92be217a45fa8ca5032e0f1c6e549a5876625ac2dc806f00da0144025804d0a1632745f481b91a2a25023ecc06d003a1aec9f58e3b01690ece4b587d9076626d42e289b5009e0134af882f506d226dc1a987571371267eaf885e88767007c00e83b302ea57c42f485b08fb3267c3ec899929be265a3ecc7d913434c844be47d9933e26844be83a112d63f741d789a70fb21f744d249a78fba26aa3eccfdd0b8a1b541e1960f05de3c3447f892f1c56244c1c2838302d608b434285b50d36122c4bb894b12ba1f647e9850b1dfa25c24d0c9b529be26ca4cfc06f003e267c4da89a31fba4c841d0920f0eca01bc03985ab0e8a436c4d4961b2cc226724cfc74512d6013c02696011262234c4cf899913123f74990873f134215fca6b876c934301bc00f920e933f25acb00893111a624cc43f85c50e8a014402689a1134e26dc98c873f009e01342bf876d2cd20d644d79069069a0f344cf49b78eca01bc028804b00e617a44db85ab0b06377a4d0c96b26423f74037801f2cd22684b33920e9343580449a87f9126621fc2e286d500de007c4d0857f241d59a62458f14934301344d0850b1f9e181c0bf818507c23222b33c57f004201c439f96670cae3b5c72d81e4a9af0d64a6b43b387664c82287c151029e1db2060c4810a1e030426d56678e8a46dca20566580960134b31c18503022e7268bcd17009601342fe8beb02fe327ab30c04f009601341e6834d07fa0ad268bcd1707da0ffc1a64d1780a2012c6908bb909a2345ab2fc5f91a41378e028804b1bc54ca67d982432651597617a90d6acb713ec27a86a0acb30a2c103885aacaf3a5c27d9324acab22d44844ebd8cde3af2996cfd901b203542a1853d01321b8499652b19f664ac2ae5cf110b55227e01995ca887b206c44f80c9002210f2b29c41108ae108280ec15f2039594622f803901de053c3fe564f830e06aab26c03301be1fcab25d2d10a9559260a385ed1005591e07380ef16f90dd61ba90f2ac8b1d843b196439cea114c237854891cf045c4734fa98eaa3ea2b20c07900ee1a02b1fc7490d9610ec32c88eb8c8223ac26c508f869a423c1a84db99b722f6c2688dbeac7b039c95d41af8d96235c43f850d035d58ee24086cb09b148e61b29239026d58e653785b914b558de354822f058a095a1d8c3b1064958d68d5910cac67051c099563184820344050562f871a045c1ab562d847e0adab15cfb301023de41148780a2f73ecc0828e691ef21e02066c29522f6003c066466d8cda1c6ab14c0390946117c80c562797f6374414a8d64a94b1a54a5256258e8251eaa9cc3cb2a71588e352942cac4306140cb8c5a99c30c3c670561f8eba0f547d6561d9ade2dbc12a8d3aac370bbc87b4e538fba394ab0cc3a52ab30f04aac56178b7214546fa555984665562b0ac3a71165584e1e0909eac233cac768ced128f5583e7318e0f0b920f0c398560d91ae52aa3cdc1e70f35582e36486f6ac1308fc1e9938ea9930114a6456078ea619ac3bf56058fd63d5a7fac0451fe9390eb008ed120cd38867108e43252524867a282fd1e1e07fc3b08920ac0714548e656018b8a4a4aaffc3a9260557f62c187490ed957ee3528798abf3064c0c58c68abef2ee40c78b90a18b32bc8628c60abeb179406a4ae58d5a2b92af9c08501be56c4a6c4ebf89223afaaf8c76322393be63528ef8a9070f0c17783a5290557be027804b0d3e1a6c15f4f8ba5d613447c5542781ee509aaf6c0f908da13ac29f520d8066010c90642cf851a0b3a902c07700f6481405a55eb81ca4b82a91c6ad2a4557a610d95e787d20d32904c17702864822af2d2f51441578e00f8128abc323142c755df8ab6043c0c79210abbb21dc1af524b8376018492555db854e034aaecc5f10359575e208843c83d707ac09855d58e26150a85dd0bb2575574e22c8f30aba3117479855cf8246208c94e55cd9c9e4892ad0c0f72b41572e3fe8f89257502b640580ac9eff119428d8f7f0b1d57260bb810f2421571e1158e9aab8b185cadb55c389d63acaae0c0fb2b6944060a09100ab7f1844ad355bd901e029aa64c1412991207642f881ca693116c9a455bb82ae42baadcc6092b6f040cadac165037156ce0ae81b8ab634414053436384120d8aad7c0fb037156b623c85aaab57044492955a98be2050c0d555a782ba3ee2ad2c0f503710a0e0a58282ab47021405355a1854e4032acfc0ef035556761b188510399566e43a835eab331fa47d7547d8dee3b84aa14ae5846251f256bca15157729bc1d28a2695572aac5728abb15ad565e4f59595944e0e9c5375593803202d2567c4650a412aae55583a9074e2b3aac8c21f0401563e22c915cab1b226c21e4fd585ba3f52ac5c3b5081956263b38eb4ab0f0c3c8b45585806e083c7cd5583861a0c3c6a55581879a102aabfc4790a85) (ReplayFast.packedGroup 6 0x79294cc411253159a601280d2a70b025c04e82ba9533052c1878a98a23700d488d535d81ea490c27c9384a42f12e407f847302ba4d7490b81df01014afe07f8473257d575623d95d49f2305447c8562f820a1c5c23d853ea40f042c903504da616044c0ae8e8d209a5192a6cd17923a50d5e7128f4505fa08fc1ec875d0dd60d3c1ab82b7057e58bc0ac80f729b23fb2afcc1792bf151e603d9478accf1e7c34b85b4accb17fc66b566188ca1652b2cc0f7010158ee2d49181027958c607a80f7081557be026804f069957ae7169508abb7013c10f8080a48314542858a3ea3cf2954516850d1475437603c807f05d53dde3aa8f7695cf330c66b86f319bd2a2e57385c90b8a17045454abd98ae05fc5d442af855e3f643504aa194e60f145504a7d957a0f1453e4d8d8a2a43726a3c5c92a1130e66a38d8d061e30e2461c495092e00c2395d0170cb21cac46151bda3ce2f0285fc2131f353bc61d0949e923f181448f87988fbb1d2476788d3212a19042aa8768848b0ebc853837f0fba3bb435c91bd236a42fc712824526f210ac72287611de24e0c03892410062575e08b834caba7145451b53a1a74224ca9c3c6e7047e0f4c0ff8f4512424e1c04b82bea0bb01f482e54b38d4e1454a5955cb88c21082768ced129c956a632b81e71219561ea4c854caafb1d8c3b08e74aadf094490e554b821a561a937d65924dd489e0859226aa8b03fc13192e381264b8aa9ec03301d23cc2a9ac0f5247d127635388d7093a2372a89c0eb257538862e28e2091ef189c21d88f6930b0e944c2451d8bc207f2287c0ef0eda1da4287851ca7df1b2c28893eea9b34adc09e5151a57a128c8a8485b821e062c0b747d9847e3d141e995ef0fb10c9617a832483d7081c42d8819018e003400781eaa7a3037c9e88bd28eeb1ce47e38fe30eea3fe2863c3c1218d535e3a986670f014f563679544a7a7054c9284fbf84324f4a7bdc6b30fc21c8277ac3b91e0519be04980b88afb07dc3379410889711ec2a241fd9eb23bd410f81fd08961d8437293d51f7e15d42be813b02b6123c7bd8506a7df18049f786f4a7370b149cd54978856049401854858d761a8476e8245277e00c286cc6a521b253929b1c74126c551960488174a84f11cc29f53eb806600e424086a70a1a12b2774c91b1dd23b8a9e4c0fd05d54e5e32b9598a71b079c474536d8fd2168c84c5363806e00d41d294649e97419c7a59068a6931f5c9ff4fb3861a45a27bdcfb31ef519f67d9867ca5bb3ecc96e532b9f6655ba994cfb32a793efe7d98fbe911b3ecc44647259f661c9298ccfb3292d4c467d9939688533ecc21450ff9f6643fa986cfb326d90e6e7d9839a8a5f3ecc2974f979f663e5a17ccfb305f14b967d9932a9ef33ecc7bc4e699f6639a21becfb306f9464e7d9919285b73ecc16d4f6d9f663db27bacfb31ee939067d98e40891f3ecc2474eeb9f663baa244cfb3091108767d9821c9cfb3ecc73e40319f6600c2040cfb3010149f61ef83ed07ca49f472487390ce61e0293ec3ed07ca49f43398786a4fb151c7d5527384fe08ec11c8174a4bf2dcc1288d4ca48b3b24774948aa4270af492f520faa26550a904c6eb0dc608027b2cfb308f23d927b9cf73032e0614636519f828a04c28c1c1470aba13447bf4e1b89a617bc0cc851b1c364aa228bc6a70a2d26560898994932301244c850d182ca572a855c10f2411420607395a89fa701249a44f87874a552a574c78915d113862ea84e080771fac01d4f63813a4ca27b0c50d2c753c1602195ea9dfb055c0dc46518d361942766c6d52a693a2610290d09ca71cf476644c9828213226f2c1892cc9378e08692269bbf03e49224dcb88ae575a1d8c2f70761124e24996309b7303dcaed4d178546509a490c3d31241345610292e4994b1d6cabe4c978eba4c425fac3d11ec52f4e06f94d893330f444cc49b9879a0b5c0fa82b4936f08d49c649b5a66a3a2201dc2d5007526ce3c58bd293630f14a4249af8e824d8a05dc697017526b63a290aa935711ec8c149a9807249f24d1c6a72791266611a8f6084533ecc23e82291f0d265e93985f71f26593a003c4a3268e20340548007002258a24cac15d1d1a3aa40ba499384d24d124c8c0ef2ba5263e0cc81410216158421e92129317262c6878d31033a2ef24c5c98b1b9e06145fc498b8312061c5f04989875228524c3ce45278d26163fb8e2b05de38fc34283828fb33ecc0b9869b09223c121d9c04b00a20ecc24885010dbe25c44b5804b00a20ecc4ce898309fe12443ec89850b7a3d2449787f7130e007c00e85b502ea268c4be49879fce267a4c2c3b300a2012c24885010dca25ba3ecc3b300a2012c24885010dca25bc4b5872700a2012c1d984ff0b7a260c79589350ff224cc46b89a9130a124428086c5133a59a43ec895d0a2a1a9c37a865912fa467c4bb47d992ba14542dc87d8930b26444c780510096124428086df132a1b944c994e5126624bc3fb86c5269a261c46b89851e2a262a4c2c5150d4e1be437a82c50cae19644c289971ca641cc4cc9081131126a670683b2934f329c5fb817f1a5d26964be895d20ce25da4d1c3af0f4d267634a86970a010ece1d98982931b17a4785486b830a065c63142cf840e21ac16747d98096013464e8be902fe18121d9c96b07661f644d2898d1346))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee43da86bd1d623874812816702ca100a812cce30b5611d48f44eb18a8e0c7c31d4e1d98ba1edc35e860b07fa1ed42a8928708ea16ac0378ce9280a4ca218fc1611d560c7c39d4c5daa0e31743eb86f104c245348f48475227216ac0b383cf080531763eb86f10d7a0ff41f582e105a6454c8a68e1d20e63174b3e4d67a60202da5ffc69720c909de34a944e84c3359c3da826102c20ed480142619ace182c15e87b704c209dc13280930d42122c05b4bfd97fe2ff24ccc6f123ce49042888a2884c3359c3db860b07ee0eb41308999204a4a142da844d10ba41bc31885509333359c30587b90f6a1edc37883f31d62098415e914d18ea26648b081df211d09ce237845284c30eb413086bd266a4f1a130c6f1229a16b48b0826104e53ac66b3860b07ee0ed493a8c5d10ba16d26c7c161200535c694a85b09acf0ed46b381611d1a16c26b3c7d707e60f84ac385ab00f6056c6a4c75d22a6416484749a9894226a26a0c6c3098934dea9d8030985334dc6b3830f185133a61ea90c294f30c14018485d8d2e2172539ca73074a29e2671c7772d1530ce0a4814f186531760ad968b0b5601fc23a92c7005604f2144c24b051257ca61dd5791d6249da60ecc1d18ba30ec1878d4899c3052c8ae4c0d981a33846744c1d98ba0c341858c1c99ab1a948e68c7e997b35c4676817b197d31fe3a0954298ef053c9514c5d9a8230cc1888d8e983308841338b63a05e1cea30ac61524252d2e5a58b62981f17f45ed4c079a262d4e0c0817f17ad2d46b578b51108a21247c4882319aa303c6038b532ade3072608cc1119ea338c65882132a95303e109820d18312ff662e8bfd028a303a627cc4f02f605dc63b4c4f997a06046274a89950e2a2263ad2470b6931beb578143029e31d43798c7e98d74be49738c6e969703b45a54b63969603c40748b6296a300d401b803316a119560b3822318d65a2c32a832f284531ae8f48b9927e92eee5dd94eb18d53e9e2378fa6a9d7065c686465582ce44dcb4585670ca933c6a758cf0981330249118c52ad5f050c0a78c7cacfb1d7484750e9a1ba51e42d54cd5a4ee4be46294c9f99aa05dc0be8c9e973347a48ed4b8f830e2e3a435cb9910d6322266accd50306314a862c03901de5aba678d0c521d22e8c0cb8c4c9827304c678508180e243fa678ccf118193e3e627817d18f1348e0bb81810306333a5ffc14917fd344e0a18f8f0351304e6098d1318c63044b3e8d2298271bcc6094d1983064202065c043010a00cc40080cb101a0b140534c139826116468c56af88be3e6a67bcce90de633dab26c03708c64802065d64d102a032ab56c04f04360202b55cbcf1986062c63d56a983c25a0ab53ccf3179e05fc63d56a599e605dc63d56a382fe488a7b9cf7317c2343c0bf8c92ad43128c95e880d11261092b4fc0eb01be2fb290cc2172431315662a818119995a7607580ef16cd5a460779690a2a3117c8a84c5d829605240a08c5cad37117c210565980965962a75d0e929d606140c08b8e980f30244c88c069bd32db46fc845d1bb92db623384591bd12d86110822706552d2e5a580e701de2db25a5cb6101d633b25a4cb4b16925a6a543c5150a222a1ab4bd69717652d2607580e516915a6e5b180df17652d2e07380ef01c22d2ab4cccb7177a062c6364cf199da33c462d846729915a5e4358d04ad2b05fc0c18bccad272fb40bf8ca0a7a3050c9e84bff829e050c5ff569181c22fb2b47cdcd0bfa370aae7c1492b9d360e265902c9af75a3c6bd8d82ad1f17fc2fd8d7cad1b2eb462d819919dd5a2e23e85aaad1317f46c0547d8d4a1cf4a3e568788ee105c333844ead0b335c69281771941310e6088c0902f6310a15cc24101360ae2b41c05108d60202b40cdf90bfa380a5accb5918de55bc629526f828649baad8d5b1255159fe0858134acfb1174a64567ba05a1542b3cccab02fe2fea5adc17f16b557461bd87eca4df06049374b9f83022e7a648c17f030a32421b3c0492ba1002e01c836710ee21ec403800b1e6148662349218970f0a2c1478b86a7a305fc9e8516781fe1512091c14b22ce048a609cc13299231aaa69c6b529a559de0bb9222aceb241c866d0cd25f159ce237856f2ce3056c2d5501980724062afcc82d24494b6e22f841122a1207e26892db103e372aac2c0eb0fe6200440a880d2552142c0544c8584d232126adcd5b040e35b269fc30d062234fa063c1a91f26031a89dd13b2ca54f8e0a795849b3f085c9f14d998282547c9124d6b9ad636643798d9eabef3b7c8ce4245878e0912a75cc51195e05fc5d250e9a1d206440bd818d172143a6862817902ee2e5a0f5c28d03d52e766ea95f902ee05f45ce4dd59baa57e4afb4dd5974631340cc8cb4931f1164267898e9ba753ac0534b81828e43a25bccdd31baa2e042508b789bab128c2528dd49ba7374c5be84a71be959be5e784d11af159b6a8684d3099e2f92b0ec20f042634ea003c45f000d497eb0e824f849e497aaa3c959074e25f2669c3a704621ab4aa38382911b196466947cd8f9a22329e3c759278d59ae3b0911c9dbb122476e561582c6040c958555b846a1af435048d584625852468c6ad2ab522ee00780a6917311cc8a440018942117c075851b117622e44498f8900024a22008c5bb11aa23444498839083e00440b741c18382) (ReplayFast.packedGroup 6 0x3b0c3f6879d07720edc1d78e0d16a2585c32b89cf1392274c4dd89c52c021aa48c5562187224ddc74f8f0aac2f3b0c4e789d3137626fc4e08ed720721d8c4c38d352456025c4dc55eb9d8e567e70686f12b3d2d4670686f10b6a16c4719869b0ad214ec54393e5063a2d442a855e9a1fe0d429c0c547063a1d7c9c0559fa20614ea907c0e12c9d001e0758006932f03bc4cb4f8b8d92483a5d7c4591f152e565ca8baea1030bd48404b9d82d62e729cdc6a92735407608a901ca1cb1a94a5e4f3f86de57a2102c3d31e7d071610290e4813302640e2439182360e42acec1412cfd55be0ae95aea7bf1a9c9ef50718d9a41c2ab5c0452c91532e0a394ca859f011c167517b88f245ea475c6d111d555a60759628913f039c44f4f8b81d63e2aa41c74129054ebe107959c862b1d0418a467f8d8e19fa988c75f262145361c6840a9ae720b44834d5599ce31cc0bf8bc497970bd41dd4b93979658845c98181175931de1e18c7699d745346e14bbb8e76449c1c84b9f977632445cf4c2d985a35ca613c093184d31deaf58384985b4ebc6754c039c0617f4b4496811bba03b410a8c0298273834604cf0b0a75300e0248f3296a32d2c61685670ad62d443188c13180630225a8cbfd18222d440d44c49989235546d04c478ebe449a5e3cdf7188e4ae4650485b811a216a5dfc0ed042631da5c4cb89178e0c3c5df5565977a441c5b355418bfa567a601cc3b2156300a31cd3cb0c7135561878d54aa7f16c47339314a17703ac85d4c27984e02d2702cdf71c0a3622a9bc5e92a1b12442da540988ce19820e2c2ad03894206840902e9dbf3b6c76f960a9d3b19a473a4d7facd6479267bc6950d320ada67accf501de03b46bf4cf599de03c469041df83be4582676ccf719e932fe3529302986b27444e989cf0d4a502256cc3a907462b6260fcc3f186a0c2c60f48c3918616d2609ce9d182529e617c83bb2a8229e2616cced197e30b2560cac10df153ae751835098fb31f465b8c6d031e34c2a4cc0f9201931f663e817702fa32a29c0c47d2701513e08186172afd508e0c38183174150160868c58a7eb59b4ab5950ca78f03940788bce8c2b31b4698819917790286050861522814eae5e78d89033a35d273dc4791cf53cd607480eb1b01330635286a7146931e6b469695275631e263ecc590306337262fccc118bd30a6a9f8d0295132a246144c6783821a82194c2f90651185630a8c67205531aeb3c8d328f6f4be46358c7c801337a40048c4a8c2b176430a80a11fb9185663382bd0c2a4f1c3788f3524ea02843db83d1201a179495147b78c2a319c15e93c724ea16f4050857f0bca3fb43db53c78c1a43429d2cc7b030235d2994cb671a5e129469247b79ee61eda980c2b120094b9e07080e7169d4b1e963840698cf319c30a80a1079e1df493a90239ed254dc8114303860600c2963c26d08150e46048839102e94a8e832899923a35a4c6924df5933237d2613c6c304ca1a8260bd1d11b152a265448c270616305a94ad25f137518567198614a50f3da481152418286053c6405213995631ec3798ca0a3a3356431f8d78a29b1bcc6e841eb81c607aa8a5c373079e408a874c2a71d2d425e07e962aa0cb27444e1961713913ebe6568ae702ee5a1467186f319552e167d78cb718da06346874b7d96de2e143798b7ca047425cb3e4faf9f5e33440c08c589f5f05ec8114f8f80e601bc2d54c4b989630ba27ac4f52ad1185605096670c293cd623c86091cf741742d54c4b98961bcc6234cb182f22f8230ac5d9196202842bf86f1057a15142f290d118ea266430a8d251cf6335a701cdf51b0e1bcc7014e7b82f22fb269bd6991a6e2eac0bf8c589cf3425c479454588f2151270ecf3502dd3526112902e9a6f05e40bb8ba0997f30ec65f4ce981ee58aa671d6a5198532c61e780a10ea21efc34d85b4995b39ec6794c679f5e02861e780a123a21794050431b863640ba60ecc67032e2eda5b1cd0518c6063465847b599d606346564261890e1afc26241eb828a07aa050c7d7014209843e882bd017a3c2c13080a10fa2182c15e80bd261238ca32ac177199518e67eb85b6871f0bd473c40a1a32a02840b08e8d0b621ed46c740a18fa240ac3eb83cf01421f44378915320ca0e3c0b385ab1c1211d434a8634871f02843788e1d071e1f441308403276a43a230ac7b71392271c2df89c4871f1f440508ead04c21f2c1f083f30776352493293a4814302843e587b50b7a1bc43e8861504c215fc4cc838f24ea18e45b18c1d142228145058a070caa284a5b1cead16c50e3e3e8838f02b652642d5438f871e1f2c3dc85bd0fa20af42bf8c7519e21ede4e889c9138a273c4e186558e7a40a231cc7b70f6a1ee43e886f102ce338c2d584750caa18e21c7c7d1293244e2050c7d1057a0284182cfed18e902861f982610f960eec3da8ce904c21f2c1dd87d10aa21ee4aa087b508ea1cec2d5838f060a01bc69b8497014134d68ed902f069d2a3617c8326951330a4188830d1a692a1e5438a890a1a2a32660cf8f030605dc6604ce9a4ea33a2832c77722993ab603f914a863b1cec18e8d8e815b02b47564261a0ca559413051e7941629641d28a1ca18729ac51183a5142141962f28260a04b270c28a89c89c3b1f4486842618fa2098262ec31f04f109861308c5d0c16)) (q (ReplayFast.packedGroup 6 0x36aeafc88429b5348ac694c3c3078a27ba68ec2ef2acd342683a87391c91106e239846d083533ee1b88948954346ec3504a7d958636f42fe8d0686e30dc41b78080848f3fe412345279e16149c2f4424799b2091c613870d8e1a17a238cc3a70752280a386c6df06ef1ac46d442479b560ddc16e87191826336438287110b5a4cd41bc8247005651721bbccd91b5629ec1bb86e10bd214a4296854d02265174386840d29763a1253dcc130b5e1c4c24b84911a5215242a692f11a3a3a321bbca7d0a92153423981270bd216b436f852d06ee29ea53ec5e90b5a1b7c8fe8a7b881a100c386870119f64cd48dd4a7194f629c453e83a9154129c61d283a7078629c2561cdc51b7e17fc6844a7b94f62a141e28ac294f70f0c53d4dab9b561adc1728cbd8bd232f26d7c3691d0932f62d78c270d3632f48974dab8d6e1b7c66c8da9a8ba34b6089854c988f10ac2a44c27984e311a67dc5e90dbe26d2612cc2519f533a61778c769887310caba4c13982633a229ac535265e109c7b14cff9c561fdc6694cfb9b5e33fc2ff8daa988f311c67d85f50bee37aa623cd271a5a17cc68f4c27988e309a694c07d298934760ed9496984b30942fd85fd1b5133f611b803099f737c42ff8dfa99d334bc6fe85f51c013366a9b85b0997b55145ff4c8da22e5382625c11328b9310eab88d2b0bf23492613cc432cbe34a2609cc13184d311e2f685f10bde3472621c5fb0bfa37b2337c0ff0cdd2dfe5bf937719b1309e69885fb1bfd309667e85f919f5304e2f685f11a55304652c8a2d1416287452d89f70d565862603d639146d2f1e5dc819718d11c063808bc698071a5c34d872086ef0ddc0404bfda25a1c825c5c6df1ef52e1e5c38c25051a2e2a5edc5c90786466c71690b6979703e49964bc78e1a1a8255ccc99195618fc6394aaf95fa2b545e58ab895031ab45e34a7f8f5e24bc71587f714fe2a044c28cd315512a06569919b156d29fe5578ade94ef2a6c53f8a8114ee2f2e39e86ad05de2f1e11887fa97372e6c0c0817f17b52e6e64681851735141e36f8506935f0efc4d74bbb83ea0d325cec887263d0b7e0ba8cf085b30b6416f8080971f1aac2dc850b123d2df620e8faa96b31ad4a0b4a879c5a431a00cc6d50d5e08c48cd90a1110e1cbc7f04009803200241fb8fdc8cab3f5c14f42d7a5d644145e9426d809633a200cce0d00120f741fb83ef04da58c47a38e9705ae0062136c00904da0f741fa83f70caa154c5ac856b150d2d664c59064803316642ce8018950f3dcc5438d2519425a446034b5581c242aa136c599001209b40258e970b3a0b6a5a4c17b1b9d1edeabb87b71a4a17c46fb47b78bde17f4698426d9e16159c2b5849900120f741fa83f707de19542a98f731c6609b45a484c10a8e2ff45aa87b72ac92d565a487b720412d467708c7e95cf064c5d84abd9f9a0a2c1478bc494f3393c5e948e791ce29e40c68191174129e65d5819718b1239e5f08c930316334242ec41108ae11023dbc7b703510c6e112827106351ede4218845105a3e243db92eb04fa2e823dbcb55120e2d72334cb9d1baa2af40c18b8e8723241c21e883284fb210c422882d1f124a040994107828606a2004c6f10b3600241c881071fba570433495b52c821d7c18e90830aa21cec89386310c5a05d404e827d179519a62d88569020e00241c88fdd2b820f7cada806d063a54ec2a886310b6a1cec42e849714f10e46004859b0de21edc33488e707223c2c886907d2c81239e33485b08c2b2d6430a47b78cd21edc2d8811721b64a423dbc1070b36002432a866916961bc47068f0b0b5e1a5c9c08df513322f1c69246698caa041c2b585690cd21edc18e8e0d2206420c89394ef25451ede32a8669020e15ac71987b720c919563788c130ad20c74acf40098012570432a856b00122b9c2d89377022e239c1c8905128c919565be865516a12df60048599020e15a42b38b7d17763ebc49e8c0296fb1bc407f914522ce12ec24384ed184d00262cd8b7d2ce615ac2b8859d020e00241ef8fb92b6a1f0470280f509fe4fd40eac9c5148a172451d40098b362df4b39856b020e30447018cad169638142f88a57139207540c4811722e64a44004838d0cbe3742608cb7d0ad61bc46094b7d820e2df41ef8c112b6a03d49098c431c0a311c785904120c9311e0cc819b17c1310e90985530ad20c743ce8c4a98232df42ce8fb896fb19545be8b51820e32b47018e050be22d444e44b7d820e19545be8b4b0ace15a40838e03195a37a49098143063a312c8af92f9104621140d985fd1bf20854b444c03995a484c0a18de91f5e300c0ea4b59a846539a32acfe30ca92d460c1921295cf15ac78541d583aa27223dbd6851c1a26623ced2f9104220b4ace4669820e3f7232ac6f11c1a14ea0eaccad15ce3ebc0be856b1c09041e706859b0de20fe41f983e11d861fb43ce83b9076e0ebc2cc859d16a21954b1095eb03aa041c04b8fed02ea311cb20410787661bc408380812bb619a415a86ef266a575c0ba41d59d860ecc70686f11dae476c0ea8097200a3fb40ba948900ee00ac9c141d5820e02040ea834d022e15ac98646559c1a1bc42da85b11c661a6c24b856b0ad23a7c29d93e519e20c7406a899900ee310c65e902f0f6e3044413880f16b2060432a4b518b360fe437883f307c2) (q (ReplayFast.packedGroup 6 0x383c7a4892511ae23b43a58641099e52aa31bc1e30c6d332e32b91e899671f4484c47838cfe287a39cc7390f05323e072934121d5322e6d88c870ab636d2644c7530dce06be35381ae91d710ec4754c698dc20b74632c7e7254d315e32c947c98ab1a9439e86c92a863a4c492892311da234c32c88fd0ab21da2629c6c919a9244639e891121793136965834c988f05847d34a878dc20b549b8491387822a1c4894c278866464a60ed0c7182338b41234c07910e24a4afd41f783ee49e2600c6970d361c6a193c32717df1ce43c04afb95f652c25f4cceb1ae92a8634b869b09164e7a38bcaa10e2e342a5eecad1195e066c6264bd98eba1f541e7925915f92ede01a90571bc52ea610482131ab12e9e97380df17792e6e172871c96cb11c492a95da96c7088c1a64b5b83be5a0a5a6c22303c92bf603e80750a852b2e5658b62955f2abc6598d07031a319233bd665196d19d633b867501012aa65548afd1a0d2d265a48d3095fb2aa4659819117692bde043808d169d2bd67ec87110e0a4c9a10ec21d25dd1c7e34b869b0e3d2bb607882131ce12a8638b8aa095c32f74667818b191d11de23b95da95bf051c0a68c008a6b14d46e24add9bbe00a496c4ac9959205ecaa84ac9999e06145d4471795921c5a56cc2dd26851c5e6918c5703123142225c1050e2e112a56ac6990d3a1c7a568c18f032a3182567cc8504d2009c8f04acd996e2ef40c88d0e95972b2c0bd817719112b2e665818118a519be382866e959305ec0bb8c8e9563216c789926a955f322c62a4aa9955233340bc8bd8955305ec0c28ba6950b373c0c08ca894e729cc1d183a9150929ee04295b0933b417c018401b933a006c53d4a9d959a296254dcb6516b62d32545cbdd191e05fc685499d933a006c2d84a7f8122592a53bc8a1159d267600d88e58a9a044c94848b995162bdc54e85cd15d9006e990801a8e1b3e4c87544ed973630749fc436d8cce0db200dd537003612346238f6286ef59ac529401b80360ddc38685bd0bd205ac2a68113066e05d40138a771d0a13b44728403069a3ae415288b9133929de88e8369064a15243ab863114ae1fb41408a59262e2782472c3cd077a2aa42768a9b21ae0bb456a87411ff22acc564902714fd0b8620182e1081113b65548a570fda13b44728a7694ff3e2c57044ed955213b2472cc870302340a276ca5714fe2aba1bbc377156215342a4812709da10c47b644ed83c609e21bbd1b51562006c1bb82e505a616b46088d4109da22e21bbc5e91ff209dc1bb8acb00fa01ec03a905d11ca15343f68e9b13392b2e746854c86ef09dc1bb4a9b95362bd456f8ad315fa2b2c3a68d1c959b282c1d489e0956f1d5c9834ab195623fe49bb4aaf955e2b82558d1b51a5a5192554caa9156e0ea45584aa995a62b341d38aa8956f2adc1d18ade95932b745689351159129fe3a28a7e8ff71d0417787fa95ab2b4c5668e1f15a92aae10b9134954f279c2c189de94eb29d45f74aa1996a0634634466f8e220b943374a7597d217fc5db4a71a7f639d2056c0e70159091e1e08eca8037006c123876fa96a16d233cce33012913165128a13074627a2123c4c50036091c62187ed0b6a125c24a8c431d7243fc3b744c58036091c55085b485c30dcc3f6401b803636bc2a6401ba642091c1708c430fda470400d84c505c229f4613824718861fb461285ad0eae3ae433c8667223a2aac2f493b1130e29c422880972699131612382e118861fb400d84c4933b4ec42a685490862044c0ba945d012e2674316927f0f09131661383bd0b5a16f46128757078e0f3488e85231d72261c32b809114ea1aec26248b98a9a152408988b9096e51724c4c6a50d5227a21baca6f131227aa170c2e10806091c00d84070fda0dd4712810515b2301c25b854886eb041499982eb27ba086c1ba42e1848e2a8400d83c7079a2a9c1f5825518261aec27682e0954f0f1c20687ed0eae3ae489392910fda1d5c89384ed136a18b42a44aa18916124429d42e1936a4cd4550401b848e006c20387ed08060b4c1708757223a3ae43338aa71a0b47942a64c078eae301c78584ed89da17a2603d3b1266a517408b95e895b31d5c82e844b27ba4eb200dc2470036310c3f683eb0d7a46d43ab912728ca49ca561c6ed2ab52afe08991b528c9148e5078a67074a288200dc24700361fb41f58ff90d7a2ad49398757224d006e35e840d0036452445c847b0c69006e3618c13081a17a427689b5020a0b842918117022605a400d4ab581fe4432556c659143d2a9e3ab908e954707fc1a64a7d94fa2b0c2fc85fb1a0929d655595091266235c8ce8a7527362b6455f4a7595462a9c55a8a752c462ab25bfc08b01122372472c371081914d65f781851a4d149e0a9921884ab43748a44247848e149c61388e50bd2390429a82471c82149c5bf88e518861f9c6128eed04aa36f25bfc3c905ba3aa48fe840284ab309c2f48c430fce05ac0578dbf180e27ac5288a6d1312160c5bf8d270a9215341298255024e35ec6a982e90e1e1c54b548af29b7f309c2de8c430fce1b5c1e38dbf0b722b0c1e289c7139e1d3481e4dbf938628cc51583c50b0629f26deca6b14de293c4e88583078e29f467dc3c5197b38940574a7b9e3a1232293c527048e390453d85e90a5a14a41e38cfa91cb1adc17288e51979) (ReplayFast.packedGroup 6 0x1e7a057c9ef015e0e842b189d5074e4c844ff4563815e27bc8d989ed074a396c4ff40af8ac6239450080af13ee27bcb0789bc8ac724742b189f193fe27bc4728a0129be27f405789f71cb6275435c919113da2f6c4de4563815e27dc2b18fe70f2a27c4351877511f73fe4758910291cb23943ae80af13ee158c47d89ff13ea30243e887d5079e27f44fd9153283a1a944fc89f30e8e196484894bc981327d447288fb13fe02bc4fb85630bca27cc4de94c113e2178c3e8902a93eb239405789f7181227d42c187d113f9302647d89ff11ca02bc4fb89ef2be2178c4f683a50fa21f541e789fd13f64adc704915313e61b144fc85110cb2335247dc7cb11cb4bd44fd80af13ee1d7478f89f30a2226f42e3856311ca27d405083cf21323da44fe8dfb13f123967de85e3181237da057d4f3015d0df647285b0815f26f405789f51402173c4f783c32352158c1be89fb1f160e9c1d289d5236627b21bec9bd13de280405789f50e9a46a43f588fb02d64f2c4f986d506fa02bc4fa89bd13de1b543a691a90ac6548c4ea48fba3861fac4de89ef078602bc4fa874d23521b54a45892f1c5623ec4ea837da90624144f640af937a46a405789ef0ac646ac4f886ab2be227b417783a5269228046d4837d13f63e2c81385d102d64f2c4f9437da69228048d489ef2be227b41d291ab13e21aac2ea89bd1296399c2d789f306fa174436a930313f93a961b48ea4a4ab1f9c1bd857490e71d041d2930505de21ca40ec81d17a54866356879499fb2e8c528874914d908ee11d8cfc898b1c6426244b7896e12c4350443d81ca134421e5121828e042c89051bf8e7a46fa66ec8d31a39324e94f8da696932d2466e4c7d880e56842064ae7a43231f2568cdcf1a1e060c64947178e2e2b9c568523d891e546c0184f7181ce3e42167d3671fb23dc20d0c2cf034148e6a0988fea433403430a48eb8e9e23aa2bed3b1289115d6172958a889f14ac29b87630aea15e422781390af90ace7ed82b3055d3d3e24088ab1e9d47f607c8feca29b453420651f78d4a52aa2bec57d1f2d36f63a38dbca38b4e1c0574aa9955223cc55751a1827615e27d6c1e70ec63eb2675c91d1c1e249447691a11dee24341de8ceaa377104422051ad879a516a8c9c7ab1e921d34524518b8d4a1aac518471b8d321a7438d4779a0e6078c3bc832aa30f0eac82d51838b9e3b8c4e249d98d5a1aac4ed47198e3227641d289d6a2d7286c1d28a08a2bf50ec77b514b81d63dfa691c2dd2b0132d63a38cae8cab3a5c07b8654995f1b1ca354c51812e45aa5eec21523f52e9624893e095a31c5c5688bdd1a4631425d1c7452a292b9e0c48bdc95932b9c5648195031206745d14ac995ce2b2465a819117712b9e8a58ba515ce32ba5d2c17d030e2e928a5cac91a1545263728fbea25f17442e78a389f271b2436a8a3e959b0ef45664c3188ce30c26fad5ef1f251fee1d287fa8ce31b5c3384afb8dae37d227fcafb09fd2f663eb8bd89c37129470d4ad182fa2b425d3c0a3174d29ee06f8a7a86c705141b1512d81da49ba882c0432b0943e622f96a0a17b156cab540c781c2031a70dc0eb1c3542860729182936f33dc4db508f8fa2452a46ac6ad11a92a661078a98a107083caa54f79820a11e47bc507d87da53aa83bca1f13c60e9c5304ae5874e2b9283ac21327a5419603795e2a0bf01cc036853ca0bb1ff440396529d4b3a94192834d0ec247da82bce9719e138061b483249b8711a49ab4d5b9b8617fc6e4470b8e7a380237fc6ff0e15312e0a2814f18d92ff634e869918952ea65d48d5a959b2b340c2817b17551b7636e8bfca0a330140bf8b8c9df704041754ed384ee2ffc7694c5b8d624de2627cefb0bd11ed662787b518b539fe0818e7e9a1b0d348c382008cef19dc66d4c9197be3244686503d9b6636c42fc8daca05f1ac43905021980616d280bc02703c9400e41192269a7b084c1068d3c9feb154c2f44ff1822651927f0c00901413f5e08095b29f9b03eca3b4fafaab61af44964bc9979259f27d4c13d005604648d64bc980f653aa5e1cbc317911dce3a287730ed93e9e91e96871f513e4e3b195e89e3b4b9c5d38b669ddb08247764f138866153a776c1451fe935a636b82989a732af46ba8d59052a2f3a615cc2b1ad20c3c69c4ee18c9a5642108c2112c99363e2b48d8e9d971d9c91c4ebd81fe4b8a746c767255d2f0e1458bc2987b054c0a58c3c9ce303ec6b84e4f808a532a2a1c0f90a8534fe3b392f28c931924b204c318de614825b2cb650c9a59022a1c4eb0a85306e69f8c1b061630c25e1c28f1785392611281e48ddf191c3774e4188ca200a2c9c4650b25150e23685429aaf48f47598fa8859f038c1674bc99aae2f22716c15d2005319e11286bb18cd3816318854e9c071b84a0c4d8d8b823634a724dd98dc61d640d74c9d9bb2157464e4e018cb251ec77090e49bff05ac2db4dfda05a41ba6fdc583202d37e630087690a12195ca7e4df587822e74a5c4df191a644c432b8ef29bd31d1439e96109bab3f8c8e28ff09b8b15fc75c4dbf805e11426dec6cb0cb24f626d7d50305d508163b082049af71b9c15d4d538fc61e7a696c6a9058a08bc12c467184660f0487c41f78ea619c40fb4d278fd63ca268ec73d0ed133ae0f39076999f1d14a0a4ccd81023dd475e4641923a)))) (q (q (ReplayFast.packedGroup 6 0x176e679826519e6360407785eb2491147e661810f19e6361c3048d890a3e2dbc68c80871c39147e3048e650bd633cc661924919e6038494b8bce870b3cd404384a521fa02a2100c5db0aa617ac3088cf30402018c28f8c7b25660992100c61119e60e141008b6e870b184467980290bd63dc2100c0290bd643ec100432d9b0e17ec0448cc3064235e422d855d2b9109960448cc28117361c0a880290bf6039c0d58845011635dc4118843105a4d2c617826518f6043c95992570aa635e4190c4e720590996014851f066e154c7c8415f9b0e17ec01489c88117118494740898112057c045832d005226fc1c28321185e099493290cf18f50e160d1840884cb154c8808c7b0ae244720afc26518f6361c6c285fb02a2022c0448029034625044e4861f0c4a4d3c5e780e1035621144248f8910461324617815f064200f469d90c11b164ac407f8b6f24be568a132d117011108065e780e11f21022e04483071d0a153404580ad81ce03849378b6e8117022c2a98089060e3a146178149005206a4421882d120e31ec6c392751b1217c401485971391022e9328c7b01120c1c7428c2f005248948668c2e8113068c8a681a3005235b4a288089081a0e8418383bd029e05ac4e082ef070a221c49489371fba27441dd8e311c7e31fc35186ab139a51544e180ad13962dbc77b82650dba274a044d4510052068c8a6840d077a0f341e789bf138226f44e983b5076e1b5c4dd88d513a100a60d1802919c65a9c68a8c7b030636249a78d81113e025c9718045274a49e45928b230402361cb448f9b201a06cc8788b6f108a21242528f89114248a4054851b0a421aa40458089279a1b2c9ba51dd9ade0c1c1888ed3169a34ea878c20b06663562806c029034645dcb5342018052068cb538d150402068c0148ce32d4e31ec0c18d89269e5a246c34d158066305e8bb8b6e840300a463d81831b12068cb538ce3012e4b8c93c81b31086226c6b6934f1b02227c02293e31a76211c02593a51f36367c1018ba91b1606fc158930104023b8426583470c7a35e4893843f081e00c244fc46508b2117c6c28d791aee0d1627c81598ace40b2014c0291b12061c0be8189179e330c6ba8117066a025c0d1914d02e900a644f8d85182e227c6c280290aa615cc6bc9173185e00d41a2845b009249e40ac8802868b03bc07380e11b022dbc9018bce82b300a493f9117175204e48ee407b868a2ea2014d27f009a04f403a80291b0201ec277934f01aa009c461407b913e36140148d810a3e0cdc93f813d02b230bc8f18bcf01c206146ba8345175201ec60bc5fb1b0d147e230845b1aee35e420b8ffa80f700d493c8f9a80530cdc617803524fe04f40ac889f1b0a49e407785ff08ca4034014802f00f6478c5e781851aea0d145d48f9a80f7361423285ff01de05646b68337185e00d403a9279248e034c06a86ed099613e46bc804900f60ab4b2d9281042e58743178d8a80f735e40248e0b050a3614232807b00fa35645d487ff0a3e217c37881f11a2a305c69d86810c6218bcaad90b326f1403693f813d00ea013495b8d7502f606146618bcf012e43c480694f500614ade44f8d8508ca17fc93f813d02b20cdc93c83451ab22ea4023928181de30bc01a8f9aa4ff045c661817b1aea33861a49178913f49e493f9281256e35d46b6927524a615ac661802d004a0424088834502f230bc6ac8ba9179e011c9718ce121f6035494f8b6f01f235e46c08459113e12946c34ce189de13e46c08d7908b23382971c0dd01de03542778d80a56f49fc6ba815b1b1205f4661901b06821cea957cd8b254718c46bb5281a4fe0cd46ba527f82f6062466192751b1149e60a781431ada49c688b8c7aa4df45dc5e7510d81fe12e4750435582c635b40ab8c7b02ca36140ae8c2f00f603ec5e783551b0218446c481990ab64404483830f105e34ec411901686ab01ec2f5815718f605946c2815d185e058c09f80fb179e4f1c23283551af259bc2ae83912d564b1424c90a086ab36146178465278e00d46b68c7b23c60d5469d9017104249bc4168499221a5aac91250178992489c1838d6f1cee09c480b526f88ca35b4413882b11423cc445f85211752085cb3086f11b161d945b2435582160d541879338a3872f3c8488c2f258a126407d8c7b278e06e42f5860d1b0a11948508d792353050408594c9023e080c4139683112a10946bb5091a58a4c2c361809129aa044cab78995076a183473380af209226744b180c5128108ae1158e7ca0172fdc5f18bed08be4a626cbc5f70bea365a390c22f058a41c216cc6e11f2e0b643904fc9836e06d40404e2f87e238ba7dec5a30fca42623dfc6eb0f7d3ed6252920a818f061414780c69f4f065cae692709f1716942d08f749f031424a3a4f299f02402c7ba48659f924a9212bc6ad2432219412b4c8d8ec60d3a2afcc8d22e63e9a2aac55f0aaa328a6f0cde10aae3262758c3ab091939ae26d887f2a1537666ec89249c130e8cb0d483f84660efc735883f1fd130263328fb51403476c97849ff8d8e315a4fec73d0e8a503a4fdc3b513f3428c8b98c9693ef17241e183a52c1e261448e892f1c51026e827809b01b527d63aa873a93e70efc1e28a2693df0b7479483cd1c164e3c0ff82411bbe0ad24f6cf971eea1c824eac6e91ebd158e3e58f5f0d2a) (ReplayFast.packedGroup 6 0x3ee40dc92611b02037407a8b6f08ca2f3c798808524da2f4c5d48d79050a06fc77040ad815a361a0acc3a5138102b6056802919e6059402f8fb90372360407a80fb0bde2f3c5b78d89094a441c4e184cb2cde056426040ad80be2722014c265015a00a402f89c902be36146c3968908f2057c6c2863302d6151c6bb8d870b662f3c046805f2d1218e419b8c7b1562216c265883d101e38cc94491f916dd18e66c385f11b12057c6c285b3179e023493c80290aa615ac41d8c7a8b6718cc2d98d8102be361493c80291b0e5a247da8b6f0a8e43ec6bb84cb08be128442545b382be36140b5805f08f23f640c885b28c6730bc0148c3a82bf017c0af427984f24a52316c64709ee44fa2e9c5471aed144e6d59578887b3e9409b43e790462114abc4385828643b2198c4711dc219346df4295809200e422b92ce84234afc8ff86df221906462778bca80f7055c03d8d8100be3ee205ec30d1add01ee0ab805f037245cc617807b07e235b40a583df1aea02f4661803502ae017c03c80f501f608445e78af716de064488389c9138a128c28a85131aee27348828f4d0c66587203dc0bd198645cc61781a31ade0a541f38d6d1bc620a443e807a852b1014198833d02ae45e497b40bd80be3bf407a8bcf017a35b419a83391cde356415a8295015d02f60ab805f2b5e2dbc77e80f5179e02f4406835ba5da361a05ed173185e052c43c8f9500f635bc1ef8d8700be3bf407a8bcf02ae3c4410895af16de56ec2a980bd220e4eac93a8d8508ca4ba203dc14b07420d64186840500f60d7a108cbcf0996134cb378d89251a15cc57141c784ee2ffcaad416f81be00cc7cf92ec80bf05bc02f8d85029a0844617405f82de0d6c679814f1ada017c938416f870a33cc13281c71b0a10f42f5838519e600a43048d8902de18b45e7816b0ba518b6070870d241d05be0e38d85087a18246c4816b070a33cc014805f18f617ac2e98bcf011a483c26b88431af220e488c810902dd174e304851f81f218e221ec38519e600a40e38d851b0e017c63d85eb1b0218847da856b16de10f4265815b027a43ec016929f2cdd10f61c28cf30052361c6c09541108620542f58fb516de03bc875926e870b071c6c2835b8b2e071c6c2860d00be31ec1aad5bb0b61071e02f8c7b038e45cc617421180be45cc63d420188f6576a0e3c57f025704742a640bd89321294100408b908e0d6c4644089842e0d9a02fc0890116360402f93c71e6a305a02fc5eb0116071c6c3805f1b0a186c1aa8c2f017a360423281471986043c09592112d5608442528c16842311942c788c71f123dfc26590fb28562dbc04180a8817b360466185530aba35e405e8b6f1e6a021c25280a91012205436e90f91aed02f62ae8d790aa60574661812b01f64b5c5e793c72d56084424c84a1017a147c6bb42118aba35e42a98465028e05740228c8f099640b46bb807f1cfa362c1088d3b070a085c1058d6d1ab20c8c5cc4385808a051c01c8465240101fe03f8203089a103c80c405f86aa30bc6c381c71986043c0458d810bd618346c4818f070a2dbc07d843d1af2174c02f85530ebe18b494b475f99862f3c9e38ab08c5b11bc74c808f0a8e359a2e9cd8109a649ba02fc18f021e174c46c88db1062228440d813300ce017c935851b179e126494b443d831e043c22c84cf0ac2174c46c88db1062228421e8133179e017c96a929686ab071c6618d870282043c0458d810bd6047c4108827102a203c3168d850c3611947d085530aba35e436e8d770942544c5b780fb25ae4f1c1aa91a88dbb48cc8168bcf278e192e265926a8c5b05040e38cc3021e047c4158889104220e40458d810bd605943068d89031e48ec2dd838510b6154c2b0849909422dbc5e78d79219235dc07d851fad063a745ad41c78116360409581c71aee147c5e793c71b0e399c3168c2f0282042c2748b6f06aa470c6c4861b131e35e42cb902c8c5b399c6c3851f179e071c6bb808b1b0217ac2a38d850c3642445b784a5214235e42ea902c8a3f022c6c085eb22ee167c98a809716de132c4ca8f35185e0504085851f1af211646c385db894a146c9f3811e8a3f4c5427c953e89d3445497641c7883a071c6c4860d0a91071e0458d81038e117c2f585bd2a7e2f3c9e3819909a622da0e3c49909460802045c5eb0c22185c6c48d851b0e051c2ad81c71aee118404595df185e330c0689211002a4b2424c84a704034b145b741c78c22362430b8d850ab617ac1008417038e30bc91d808b198611a46c5862d09d24cd489081991bbe2f3a0e3c201082e184409581c72b864b643af8f2c838f18446c486171b0a156c0a38bcf038e1f4c66141c78402040c0ae96830406105c02884731b0e185c6c286111b12044ca6a832d16de00cc06f90bd08d2362c316803f08ee13a499a803105f21cec0e3864b0d3e3d6c228432d89724b12100c6111b12185c6c2855b028e17ac6bc845b011630bc068953f179e48442c784d7002a563446240d18332063c5e78cc30b3e4c5406889948117156c0858fa0811333cc28f85db0c1202246c28d7704020cb2044c51f19e617ac3048d8508c2022c5e780e101124924661408b8a3e18246c28cf30bd64d3c2778cc3011657245b785530aba48546bc935b08da1b9c27992972112498a28fccf30052187c31080890a3d)) (q (ReplayFast.packedGroup 6 0x2f45e081e5015a09c45ea830d23d502b60388307004202f45e081e50046013c0268bc504122e840a2805117ca478c5a78033015a2e34ace830d10662f54133802901d254f41b3845717f603463188be2817b0c1c05e40ad860e4192011c04d174201445f2856117f215745f9804f178a08240a291e3015a2fb422c80230c1a2fdc5de969101a22e342a389a917c5034608593f2804702b4068804d174201445f2855d17e6154c1ac8f8f0eca1d5c3c0802317c6151c31891bc815b01345d0805117ca15845fc855d17e6154c03780ac81a301345d0805117ca15845fc855d17e6154c03780ad02be2f8c0268ba100a22f942b08bf90aba2fcc2a9804f178a0824037807323c62fb406885ab0c1a402c5de88072ca1057e0268ba100a22f942b08bf90aba2fcc2a9806f02be02b630480ad2b59057e0268ba100a22f942b08bf90aba2fcc2a9804f178a0824037807323c62fb422c80d10b56151c3068b8d177a042cb4893f281a301445f28459009a013c1ac834d17422f14104814523c61d943ab836306a621ec17a893b01a23cc2011cbed009a013c1ac834d174201445f28bc5041205148f1803900460d8c43d92e101a326449e383e91779008e01c805117ca2fb422c804d17420d64027835305ea2f141048145003a008c8f180d106162f0475a90812d3e4f1c1348b4e81a301445f28411007211640278bc5041201345d0814523c62f5405e8bc118320c6c9e38b4f0ffa128c80f40bd80de007c8f640ad809a2e840288be50aba2fcc1ac87570f0215845fc806d0c1202b42a2844b0dfa4a9a056c05117ca01345d0855d17e601bc2a9856117f21824ad68765009e2f1424c80ad17a20514104843317c6115c208841f112e21f41b240ad8aa615745f9877d2b5901ee8ff86df23f1017e02f930b0cf1017e0ae80fb0372017c5f686111ae1017e3618509231e057407d81b922e62e842f5854717e6051c232805f025202b408490b90b1d017e55f83b5024a0c1c2a38bf308ca14240ae80fb0372186c21386c3016245cc5d091e31756043c03d805f11ce00a49e3904907ca00c45e8893920e901ee07d81b90bd648444a0807a815b45cc5d0855301f60574094802d003e009496180b700f62fe47f9855b0ac22fcc94f8be480f7126436185eb0aa603ec8f1860d0c222fcc2a48bed028e1574216846517ca02047b6844d2196080c9e384cb04c64e6401b8bc080bf0fa482688e6805300a4679807b18f6017c05680bd2d56330c0c68d7507ca35b40a2818f1b1203d40228f1107be56ccada9177032235bc6178d8516de360479a830d244e00d4293808708ca209c6c58bb7101e587495e92a2817b00a4679807b18f602b40af8d8903322f3c0688c2f0216066c6ba83e51ada167c1588ba907be02f48b4415f805233cc03d8c7b02be35e40b78d8704ca2f3c02580f522ee4c549a780970b3e2dbc2658d811e6a265422c84a5185e05042ed9165299217e46bb82031b0a059495542659b0e057c6bc802919e6017c1328c2f2ade56fc5b78d8108b212949768baf101a17e44498d852532174a132c02919e601ec63d80ad032e39bc6b681451aea0f7c6c3816f02be35e402f811d023e209c13292c504f203ecada84991b0236142fc90a084f30244adc964a84cb203c01a802919e601ec63d814516de021406f8dd325120224957925e82df057c6bc80ad005233cc03d8c7b00be0054085812f185e55bcad995bf16de03d46c08bcf2cde4ad444e8f8906b5057e0148cf300f631ec02f9535179e057c0068015021630bcab795bf16de36040b791511aed057e056802919e601ec63d9535179e065c6ba805100be361c0af8b6f01f655bc962809107ca56d483183df185e35b46c28d6f061a592c98c8d810bf2282a0afcd87015a00a4679807b18f654d45e7819700be021406f8e6f1ada05140af8c2f2b6656fc6c084a525da20340b78d7708be4d1c8a8961d081e152499f831e82df00cc0148cf300f631ec02280ad032e017c7378d6d028a360406f8d8725da20346cf8d8b094a028c2a384171b0a17e40b78a2d1752456489e850482bf361c0148cf300f631ec0a0805f023e13a44138d81101e040c23684e726764baa056c05f005233cc0af8c2f015a36140ae8fb91b0227242fc8d8682bf00a4679805f015a361403d8c7b02be35bc1328b6f139209e41418307061a35b4a3b8e6f07ca037407a8bcf010a3e9c6ac81bf23b6477413b91ef1ebe48aa141c11d137e44046848583139d09960af8d6f005233cc02f807b18f63f346b6810b233e400c417415f805233cc03d8c7b021600d402f9063015a36141f883df1ada3a348cf95ef1b1620d4417883310fa208c1418d3b02be01d480b8035005233cc02f83f107be01ecaf780ad1b0a31ec0858d6d1d1a362c8cf8833106a21f41418d3b02be3c445b782651b0216cc5e78bcb09de0ab22d9c02919e601ec63d810b1ada35d48cf88331036017c04280df1f4e4aa45e98d5909960a1457e94551f7d0ab62758d890aee156c4e34265805233cc1f8807b1ada31ec085919f106a21f41418d3b1066206c4178823015a36147468d8b006a051c022846501d63cc45d481bf04ca2f3c8888cc3262a167c156862f27750996042926d17a635e41428ee082bf206c0148cf300be3c44831807b18f602b46c28147008a) (q (ReplayFast.packedGroup 6 0x74986452f803a14ba425c01d1f2d20f600e92e4907700749304839803a39a216dc01d05b520d600e8f6c905300747ba448f803a123a3d8c01d1dd5122600e84888edf007474d4031803a00c2040c01d01011c863ea91d88e2717ec2fc8bb28e031c046e385ff1b811c062fa95328aab328c63685ff19410ece3638659195e475437a42df8d521c8215fd68f1a1d09e68e68fc481b70f1c201407383062ec2038c6c9158101be9d091f080db0a0ca9b404f9cbe1eaa026c5551bc1012e2c18dc880430ef4a0d401f878653a200ec04f077a00844be806f00da007c00e804b009a01c4039856329be260c4bb87451282036c13c83b707720ebc4a7894712b205d48cd83cd0cd2221c05785bd126e429213cc0211341036e010897d01b6013c1ef949e81b701bc03681b9009e0f1c0278941003e0074025804d02ea34dc1f080210ede25f2027c0db009e007c00e804b009a0b7c4a040db804225f4af783f107fe0dfa027c021215225f2010c021078e256401083bd057e260c02789710d9223544a380db0f6224bc4c291b312a5008606d8941057e260c037806d003e0074025804d004225640ba83c311ce33c457086130371036e4a082bf1306173c2e889691c1a258a010c9410096013401080db151637945e340db80422504037806d0096013403880732bde46d41b483f107fe251cab993fc80432504037806d0096036c0dc86130042175c4b180c5129608fc71795ee81b7250415f804f0f1e012c0268f7301b62adc3f640db9282012c026804f12e23dcc2eb860f12c6112c286899e80a300a415a8abd015d013e15f8983009e25ac13c806f00da007c00e804b009a25040dc85c90cd205d47ea80af078a0f1c545404f80a2012c13c8fc112c601344a083b30cd2007c00e8175057e260c4a08279009e012c7dd80af078e036a1d9c051009609e47e08963057e260c4a085d1009a1fac41a896f27ea379c30b843b0aee25a213cc83b04f201bc03683b312d217540dc43b384f201bc03681b904f20afc4c1805100960134309861126d625044b1843b1dd2008464c8657032e1c8c1f48dba84f32504028804f04f220a44b74279857e260c41c896b0b7a1e3c025804d1e9224bc3fb83b31a6e09e479d87e7134909e615f8e3304f10ece41c896b0b7a0afc4c18f49125e1fdc499887f10ce1b3c00f801d009605d42d683b30a1220f44b1827929fe02bc06283c50b66008426e86910e261c0414d83950c7e2f7a41ec78f0096013479d895d134a16e43f389a6907316f415f8983003e0074025883902ea16b49b585d512c625a43a6883512de20f48528fd5129520f641e8fbd12ed20f649888d3126621fc21d82bf13061d3436a873d0d6240d478b895d015e120483f483b906a25ba41cc04b009a1fac69b483580a2013c414c6db21cd0afe15f92f512e10afe41489771fee25bc363878f009e012c41a894b07a22fd437582b5057e251c160823f2a8e315a41ac0711fee1bc403988290d0225dc41a895912de1964352806f00da013c025804d079e325caf79627129e0ff41f983a517864d4241ac3cb05fa1d7448548299fee0134038908e90131ab4aac80ae8fff3e643cc47d3a1ca59547b047c98bc6157e2cd855f1eed1e1e6f5854d0a920cdc8168c9c8efb1b2ca57475f8c3e1116a6a854c8487385c0b981710922178436f86b10d4253347b18243088a48f4a4c85068607046c18181748e1b1d148db91f08dfb343c668817d1b9d1b76590937485f30be439d467984620e9c60383828c8f1b0c86546398dae5522319cca10aba37722e9c6cb0902143426d45b38ba21b540628e6a85271aac36a87890b7217147f38925123a249c455887f1c1e1fe472e8fcf1e1a3df43d595f305261cbca2940db8996036c4d8454589224dac36f93271ead141644289330e61124e2bb94910a91112eb4b8b5310d50f6e67c8cc502fa36821b3c213042e1bda1b1cd5b1a1d0d6e6878cb119a10c6e1d189d313822bec05742ad8126124a141c5b5092a125c70b8e33235e16c42f1932b04f3417c1d94265a9be0992138c39328b9099672d82710b5e52dc34d82650f9229547f08f0106f909964f089c904e216bc2488a3b296e295c52d85d1252624bc715826504e20edca5b427184e250fc52a42718b7a272452b89e10ac6296ca34892f1c564c841db8265875e282ca2f8a1c84c70f1c75883691d520eac8c38243048345cc752416f8b3602820afc5e3014102f62a38786815b1d8c7a981ff1c161b9c0fd824108924c4487f813b2161017e018842b18b5008e89d811e8043017c5de806f003e008403880ad02522e344a9802317aa0c445e081e506fe25f41d291b512b1008e0118bd1009e2f140268ba107b60fbc5f0912d005102b6011836917a1017e0118bd1009e0fec1f28029056a2af44a54023809e2f140268ba1028a082401180ad00be2e34a8f959c80bf057c011804f009a2f141048ba1028a01445f2806d003a478c05b80bd093205bc41a8897026a000c00a87ff083e017c5f18bbd25a25a420b7c0ad009e01345e2820917420514927415f815a013c0268bc504122e841ac805117ca478c5a78033017a057c0b780e92bce00a20b7c14524a1057e01980ad009e01345e28209174205148f18ba724a102f622b845b17c6151c5f940ad80de007c0108071060e) (ReplayFast.packedGroup 6 0x1d441d1828313a2274c05e891d1c1e27247a485c1138e17144e286e11dee0ef416e8e17270a16f411c823f0afa227a11cc75113a60a0c4e880bd123a383c1d18f490d6208e21d1c2dd0c4e0a0c4e882cf137602f448e8e0f124a23b43a889d30a62270c7a48ef70b7a0ef41d1852b138a26cc1168f6f1fb216ba1d1c7eb05ba349c39195a919ed0b3e14189d1017a2474707875113a60e8c4e5874b0d9e3b641d980af046a0ec422389cd0d6e08e437083bd059e54121d1c3b30745111e1d980af0506274405e891d1c1e1d444e984471dee50c44e544478ea2274c364828313a21a941d980af046a0ec405e892511ae0ef47a989cb0d7a08e422386570cb256644e744478506274405e892511ae1d444e986c9076602bc11a86a5077a3d4c4e582d311da24340f38641056e1bb44e243b3a36a270414189d1017a24747318e0f0ea2274cb0983c1137e50543a695f1138d0ec614189d1017a2474707875113a63d244e591b513820a441d1d431015d0a4636b950e85071d444e9918d13920a444e285c5050602bc11389bf29be273c3a28e5b13760c6c12289c086370e8c48942918522396c4dd4291844e26fc85489c105de1d441418ebf06350a0e8c689c90ea2274c14185bd0b8a38f44e242839cb626ec8c689c90ea2274ca6f89cf0522271436a96011266235c14189cd0d52144437a86570cb20c9e89889ca8507089c4df8f4113820bbc72d89bb04620e8c3a889d3231a2724a6f89cf05222714b00892f1c560e240b5893111a61cfca4686571de60a0c4e342918ea20f348c689d305221acca4682dd0fc22e2c32b8f4d13de14a41b889cb1a463d240dc815712661e6c1a642918dda1d447a094df079a46344e489d3139e1d1411389bf0e7e270472d89bb04620e8c17789cd0d523cac4998931125e23b446b88d31c560e240b586b9055a4eec34f823d0522272c9c183b30cb201dc4dc84ef233a412c13089c28523382c9b7844710d508e64e4875113a617149dd89c4844f0edc9904159847239cc1d88e511f9603f4113876f0b42404a05ec1591e160a444e480bd139a1d444e9893d127e270c8338fe7139e1d044df8327138e0bd44fa43278b8225ba05ec29113921f344e186ab20ce3f9c2dc8799139e1d041d087e70ce63eac4df837b017a0c9a3e6c1591e150a4614889cd02b23c2c2d78fbd13861a7c34d89cf1c220e843e689bb07520e9c4df8eb113810a469b6829092e3168c7858e670a92509c30d429182b2273c14889cb0cb21d444e98e67138a3ba44e385970a8b15348b98492852305643b0809f8a6616c42d7873b013e0c0a0acc78f0ea2274c2de8291139a15142ea89c712e2270c2eb89c50a1a52fc4e5936d186a59ac3b089bf1c8a05624b8c291139a40dc2a2c75113a616f44e48545139e1cf43a2946920ce24c44e188d3206915164e4875113a61b2435285bd127a24fc2a289c70bd2539449988d712de37544e1496fa9ca24cc46b874d0d9216e428a8d8d233a52b402780ed02a208542348f328a8b27242cd8ff9138657c47f38741137d0a4635885bd0ea2274c3c5896f13861aac9af89cf20ce27243f585450baa27144e392930daa1204499887f11da25c44e58ee908764f04764865709be3ec414880ae92e31b6c332966b0ec22e6c604490b8856242a4b7c5bd0ea2274ca6389cb0e963d2449888d32332273c39e90348f9b1adca828ebd1ecd1d4612183a10ac627443a891b513f226ec1d489be8ea3158c4e88243074227041d289f9137d090e3ae83cf283a1d444e587cd0486178c4e3896f0faa27324b7c9c512de2724121856313a21f4497d89ce8f9b3b043e24751a2a616f437189c512de27242b189d10f9a26ec35682430faa1f444e689cf0e7a486449288d7035e1d44a5e496f8fae090a3e6d1b50486158c4e889c10faa1f443eb89cd139e2724352873d0f2a249448e88ed11ae398c3e680af0eba0f3c4fd89bf286e05ac4b7925922a62714a6789ca92df16f471982430faa2734366856313a21f444e7873d0d4a1e5449288d70fae272449e893f138640942dc94ad19aa1ffc48f82c9058e1974a5047cd84861f444e787d5139a0f4411a82d317ea079c344938f13951d4679b89c2848745042f2824325ea2732121d3ff138e1d4432b89c50486240c767891b2372272a121c9c50ac627443a8865704861a9436586f50a123d7c34d8f14848745044e1896f228227143a886570486273c2ec89c92ada199c4e54751938a45043a88fe313864ffc4e38243139e1dfc05087cd1399090e2de856313a21cf4121496f8bc6271a3a8c9c522821d447f189c28ea3158c4e88751139e1cf43ad89c70b7a090e2ec94d11391007600e82428607007418142f9803a0be2056c01d015925ae00e8f2892d300747c54963803a3f2202fc01d00bd0b6600e82d88477007411d444f803a113a4aec01d13d9256600e8f7892a70074b0a494f803a33324a5c01d184d19d600e8674928f00744ce401b803a006a1b8c01d06e1230e00e88c2808300740204941803a2a3249dc01d212d0ca600e83289273007476e4929803a5212485c01d1ec5236e00e8f6491b300749664229803a08a2464c01d22f522de00e95c68cfb007433e489f803a4caa392c01d0e491f3600e87cc90fb007498c4429803a10a2435c01d21fd02ee00e80ba90b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292c3218531148e24ac526873d12cf48644aec91d127b583c0fd492b874e31a44044643949e28ac3558a1b0c8602bc468961912b9190e32189091496286c3f387eb149a291c39e93e914923d0c482c3c303f5190e4848a4b0c861b5c36780af27d22922321c6ab1212292c50d892b0cae19cc3328ba31492190c05788d12c32277c4828a088c871aac1e6896f13be51bca438a0903ce38fc3de864292571ac44958fb1015d24ae468961913be41cc504490992120b7c5238a09143624ac057893d149e3bc4b0d94df174524f6484892b015e286c352916b2ab124ae49e892b149924f6364874512ce286c16f893d148e25dc504873f079a07ec1e19483207226b452789df06b21f8c1dc931c92ef259c484ca1b0d9224248d98a4f13be25be4a781fa92cf24344b391b513bd259e7548a090792259c52786a50e8a1b241d48e312606249449185bd11da234c49e873d28fa335468e876b058214242bf83590c3a3d14b0495bb14924fdc1a6496785be555c52349658ac6294247ec1fb018a286c1df84cb12ca293c2b194df14a2293467e8909225e47c45048933063621fc4ef85d311f9259650d81fb0db225945289623232a28224b2c3bf11aa588c4aec9df127f46cc504493d8cae19648988a4892570b7c9b68a46921b0b7c523490985be557413248fd9dea28aa16fc2df145624244ef8e5b11f90b7e47e890d126607ec3d4893d125602bc1e288671dea1d844ef82df215a1b9451c490991fa243449988d703f61b243d494ad058a02bc495893c91fb293c4848a2b127e277c47e892f0fee38c450482f521ae3f1a4a7c3c311a923f60fd85c90d9223f249fca4f121228ac0fd893f236a286a49fc9f71c76282249ec6c90b92464c49988d71492537c5268659233a28ac35f8f031cb646441d789df14121b4c50d492b94a21b9c486893311ae07ec2e486c9270e44c4705876103fe286c32b8471233a28ac74c908913be1b4c8d68a08921b07ec2e4946929be2932484c1fb0b921b244b2896711be383c47ed1932a1242741e180af270e286a46fc5b91bd2145435386c911be23fc30086050df21bd4234815101da085485a48f591fe242470788ad0ff23df241eca4b0ac6293c2dc851103f6171c6fb87d1149a1c2c8338dd914911f3668284928ebf17543af91ae8f37537c5084017802e4882389c71317ce17f45da476fa0360d3a369d45f07862e72359c5110e9617147e84691a23a280a2a0c50b1232150430045e78e7a160c2f3466d8d4e235c0d78aad276d179e2df902883fb179c0fe45458b2e175473385448ccf45cc2a6464582e620f2148cc110521190637683cd05a64e2a2bec3c31a8d156610c8b6286d70bd419b92c1254907761b581dd064914a65da85f31771141e5f690d311e64014b4242c986d2516c1a68763066d07a63a583c1282a24cc46b88ed0d4a586439e8659196a1a249d4870d135a07a4164845b27a5137606286d30b9e10ec48d84dd09be195c284869120da1c8a27ec4fd0db6253c03b895c89fb1b6c29b866c89ab0e9c1188256888f1f9c11c43b38fd208e21d8c5c11de643847a44327946e285c4ed88d114690b3e51a8563146d0aa60a18fa3026d0a0e6768d971ad5093e34e869901f224b211cc3730eae1e0417e917f213107ee14189d10ea2274c05e80af059e26ec46889c105fa0aa48cb89ca817b02f432b8326817b0aa44e58239139a0a0c4e882cf137602f449288d7273602bc898875113a60a0c4e880bd124a235c11c89cd059e26ec356960b05824e6c05786c9074615fc15489cb1246234c3b081ff270e0f3415a945b03f602b493189bf077639244e38741049e1d343bb8769139d0e8e15489cb0746199c75c83a2864f0aa419343a3850627443a889d30472273405e891d1c1e273ca3485bd0746271c71e918287471d444e98239139a0a0c4e880bd123a383c4e791f1077a51a415489cb0d920b3c4dd86ad124a235c1d180ad015d0e8e15489cb0b7a0a0c4e88239139a0b3c4dd80bd124a235c162939b0cae3d644e28f1b1e16270a154c75113a608e44e686c90506274416789bb0d5a02f448e8e0f1246234c49288d711da24f449f874b1e920aa44e7873d279e196465a93a91a3a3d740a986f5059a116c2ac85f310050aa6154859b05520e8c86d89c087471d444e9828313a202f448e8e0f047227347a485bd0c4e1b2416789bb0d5a2494118949d08fe33ac4df8dff0ff50aa63a889d30506274405e891d1c1e3d244e385c10746460a11cc75113a60ec44e5828313a202f448e8e0f1dee0ecc32b828313a202f448e875113a608e405786d7059e26ec356822f0f160ec44e5862711ea1d2c707892511da48ac7a484470c8a079c47489cf09aa1fac15489c523061204a8e89c689ab0a0c4e880bd123a383c3a889d3139258042e089c5003a271a223c5bd0506274405e891d0ea2274c11c80af0dae0b3c4dd86ad045e1e2c1d889cb0c4e23d423f843509aa271428384fd293216da1d9c3b30506274405e891d0ea2274c1d8892b13950ece3a889d30762272c14189d1017a2494476890d03ce08e447e874b123a383c49188d3077a48ac17e88e9139e1cf468e8f490ed615641ac8c8d138d0ec633294110ec21d444e98239015e0b3c4dd828313a223444e09085140108e611c93e913950e8e73389c88473) (ReplayFast.packedGroup 6 0x7ec06287d70a0d16362de82830d96143435381fb018a174c45688ff0dea544432b865913c2178c8f48dfd14a512b67a581fa849b07ec02185bd0506031412685d2862f17644b2424d915a23fc00c82830d96143435386f52a22195c32c89e923d22984218842b20de178c2264043818e010a125d62303f5031e1e78ec280871264378952f0a760a0c240850d0142010c063824b107a291a125c24b0b7e17344e4424bac7e37b42c18a52818f40fc8a983d107da0f2c057875103f603142e68beb1a4223cc8028c9e80871264378952f0a76295ca83801914d616e41418a4d0b7e1e24240850d0d4e297cab68919087623dc32b88af1bb622a43fb902d23d212bc3cc824d13cd0066990918d076e0ee41d785630742537c14180431446279c5088a6d04c2241400c40a5a92a1522021c26509321bc429d83b707720ebc2b183a129be0a0c24086cb0a1a1a9c05280c70dea1df432b865f0cba0b04125878b2c0217144998b431bee22ac43f88dd07f20fcc9f584db09b2389c6908cf5008625c44b0424b8cae0edc1dc85630de227acabd9511208216bc76b80af07c21a7c8ed916c818f240447f8e2b1c1e580451389eb142a08c417793bd0b6102961328563075e0ee41db84810d961a9c24c85bd0496289c4f58a150f1a08c439f80951fba0fe41f983f7169612b405286dd0df1029650a89eb144e120436586a7018e094418b80a510e20d74594946c895b1b2c32e858b297a240c48088d31c261cbc3b440c7944e1e34581895e814b27ac51383a109021b2c35380a504a20c5c438886d10fe51b473184db0d1e031c58b431793d60b2c5138a1505de1cfc3c683a1062e0474a64895f0a9a561c58880092ce1092e2de84810d961a9c3c587452c0201c4499892f126a0b04455887f11ae1fe49f584db09b252ac05f804301c6197c32e858d226a1ff440688072ca612b404280a7058a092c12880af1c262c6c5a291db07c20ad22c6c5bd0b1a181c0d281fa92e331bc8f28c3292c31ff48fd88070496594c256495f8de2289c4f58231058a384c05789010ae21bd23e7c7550b361e1e8c2855fa22e15ea144c4810d961a9c455887f11ae23742578fcf05121df229fce27015d0a0e1418a43133a0a0c521853f1cb6277229fc7cf0abe2864522853f0a1a1a9c0378787015d01be1e082c500dd1e1e3e7855f1432291428686a70f0e52ac47f8e0f11bf24148f8455f8f9e29143a2853f0506290c28686a7236a27741d7855f19791f3e1418563148514fe1418a430d92263a141c2831482143429f8a3b20ce16e449387f90f9e16f4a4988de8f9f0a0c520850d0a7e28ec2dc867f147a1f3ca838a448f9f0a0c520853f1476419c48e8e0f28d21f262e481fa8a7f0a0c520850d0a7e16f42ec8a4528d224cc46b91f70cb21e1c51e80af0ec21f247228a188a7f0a0c520952f148a1d1439e850d0d4e14fc50c87c9015e1e1ca5589031202234c3fb876b260a38441ac8a0707420e9c19281e313b91f2635388d12c3226523c3c6570cb244c451e453f85062904a978a450e8a0e041e391b513ba1e1c0578e252a4a14fc1d08b51140d1e1e364850d0d4e157e16286f911fe383ca3081fa8a7f291436482831482143435391f70df219641608a3d22de16bc3d885b085070a0c3c386f10b461fa430f81b712e10a0e29f8a450d921e1c3c7896112be143435384990de214ec51d85b90abe28e43a694e50b823b446c689331bee01c40278741034603b446b82c10afe281c8fb95d10cae149c141455f8f0e157a29fc7c90f0e126437880a113061f3c30d861f020614fc23d9086930728e43c3850d09321bc429d8a3b23ae242e2e181fa8f0f242c2ec8a3b0b721264378853b11be154c050850d0f0d242e46f85bd0a1a2914a71893311ae47dc9cb8ff491bf16f44b0895f147217542f18a3b148a07ec46f8e0f2a123d2484e83c3147a02bc9c38a188a1b12644cc850d121629142ec89830a1a242c8a08a44930714344858a4509321f5c4cc490b930614344858a392be212644cc850d1306242c51c86f109c12676a6f8a40930714344c18a42931f158c5224983893246344cc490b8a1a263c4c18a411c220e844cf899d0afe28642a4848d121638da4c7c91d1c1e263a4cfc50d0e9a267450c8e4503f61d84a7b8a3d1262196466e499d8a1a263c49787f71c224c141d38995940e46cc4ee498f8d921d348c187aa930712649b6899892fb290c7648a6084c3295c2e28a4084b31afc24386a90742098405182591a5a08b482980ae92ef079c892496584ca296249fd13114c124568988a2e90231b1c87745718cae44c4abd44c98ae21d5cad6400f808a083c187911b09922044413800f2b7924265ae8b4f02fe2d9a47eca370bce29123a8c7511496190c97a8a508ea31d4447e80ae8ea31d4452386432a0229423a8c909149e1d443218a5111fa23941e8956314721bac52689150e1624fc9f88a48922b16e448a493f949a1cf4385947b149224943ac81af122b40ac51548fd91fa28e43218fdf14a11d464848a4f0c8629440508a1b127e02bc48a8a092c461d4249fc88114a124264b286439212292ca1f890914964d7c321492b8fce0b941da837b24aa49f42024643925624245258643149e286c526940d015e0f04667892f130a24fa495c9df1436293c1d388091212)) (q (ReplayFast.packedGroup 6 0x476c8b98a0b153a30e41fb8c2a81470bf486b805f014625948da89e114aa296c7548a0b1c62249411f83d30d4a1b2446b8f5314a61d2c71283a114ae436c62a8a46814738941d091b513c2017c52a8965276a0d5c10281e714a6028c52b873d0d121ef490c40a38dd6070a02fc05f25ea296a02fc9c90146287405281af077a0f1405791b504c63d14370823f05ba3c8c9c281f902e2017a0d7ca57014628744e481af14160764a7490b71dee28ec2e78a530a3a291a0ecc965125e1fdc718931a835f028c1318a1c814b028c2238a1c814727244b283c30146295c39e8745014a06bc77b8376835f028c4e483c312ca295c39e8745014a24bc71587f719a6511a052c38104ca259450591e726d1028e3f3876513920f0c4b280a3148e173c3a687af125e38ac3fb898519a6282c49589e08147423452b404f8032010c0518a6f009e29ac3a282830902143435381fb0b66510405789332c1a195c32c893e8147076400c86f10086013c14186cb0d4e028c0d789e7014a098450887410526295c2708cfd1d2646d4861426183b2028c02782830a1a57c452694bf2cd6297a0d7c04f01460764141850d035e0bd439d8743014a1b2c35387ab00e224cc49782c50fee02bc7548a23074e51b43949542835f028c0ec878900321bc4021804f0506143424c8a111c62249448e892710fe383c3fc8ee3149a138429d87ed14ae09845a285b91efa0a22051c1d90506120428680a3035e0a1c1d082f70e3106be05181d900320a0c28683172cd606ba18bc283014a4a4a0d7c481126624bc46b87f723ee384432c83a105ee41da051d1b30506076439e824905261d1437884810d961434353828707420c5c50584e11412029477194bf00e224cc50682c11156235c3b081af0d2a09dc05193de862f0a1c1d0828303b21d1424086cb0a1a1a9c1d280a5252601c449982c11156235c8fb865905ee287c35e876127be19b4051827685ef38940fd85b3015d0a1e0ec82830d961a9c143930283b300643788043009e0a0c286849914da0bdc32b957b071e10dc48e8e63062e0db48f4907322c2077cb1c8431085628540ec839d09c21134a1880af236a194c51392cb286e05ac46143178de229b432b957b071e27aca888316886f1264708839d13d60dd4a8895192b290e761d091e920e62a0c2158ad71c6e05c40b98030871f24043fb8e11071e41cc8da8ad6871f59ac1ba42f78086013c536801905061204365850d0d4e4edc48087f71c220e841c789eb06ea565475482f703f602bc1ce80c5058a2ba45858b0526662c221c7d1b523662b5a1b6c73d0d961a9ca3d89251156235c25586f5083a332a18bc571015d09362cb861e82df17442e68a50809f4db402740a5850e0a0a027c04300320a0c24086cb0a1a05bc052857f0b3609340278a471392172c77194bf0b6624cc5298c89015d013e2e285b9009e1c9c814424d8f12120436586a714b658e452885bf0a820db4814860127de298c21a872911c6195c3a9903111ba21fc46b853e814b05bc0218019050614340528a5b049a16f42df8a5113ea3ddc17a838e849b58e452d86cb0d4e0db421a831714a21d542bd838f210a093449287990742565483c89eb22e61de2126c7550d4e235c12686f4871f58e43538a1523ca58942a78f4f12490db624086cb0d4e13643e988af115a195c45487f711fe268c25787990df2107412991e913d50c5eb1c843b14c60c5c492962506da285218bc7530d961a9c37888ab11ae268c37a841d0cae153c3bf87851d56574480440a582de0a0c24086cb0a1a02942e58ee3297e24cc43f88d709b247dc21a8657062e272452985b30ea640c405743178d4e172c3a680711dc624cc46b91f7042a1204365887f09b6038c26c8437009222ac9f585b9009e268c2c2905c814b029448642878ba207ea126c6570f0d05be00c804309321bc429d82830a1a29bc4b2878b0b8a09341438b4102de0a2449994e5014a293a143c24d0a1a0a0c00c804309321bc429d8a6f12ca171424086cb0a9a152414385fb014a293c81694e5297e24cc530887f11ae1d4c6bf84d9233a18cc2ae865725fa318a052c9f50eaa02942a642878a1a0a0c00c804309321bc429d824d0a9a29bc4b285c51bda3fd4527875513ea02968b980a5203a3e32126c50d050600640218a6f12ca17142cd8a4f29ca52fc4998a610ea606bc34d85e90b5d05be47a867b2339010e021816f1965010e126897512e6006453580430b7a0a0c24086cb0a1a1a9c14388e50bc6293418b88af10fe22b445487f711c623fc37a86f90bb2295c2dc86010c0a1e6425785170b0a16041298bdc862f16f424086cb09b210d421d8e0b14bd0a1e14385e314990a1e3c485bd09021b2c353831714be23dc21d84d9116222b476788ff1d920a1c37c43178b7a1d6437181af124a176452b85b92c4a0e3c508424d80861264378824d0bb214ea126c04300320a0c286824d11ca12b42de8481062e2984b1f85e3149d0c5e37585bd0eb206bc18b88e30b7a178c0508a4f0b0637bc30387b9034629f42a681fb030235fc64d44ad8b7a0a0c24086cb0a1a1a9c39e84ad0bce16e483390290e1624942c588ab10fe12ac26c91bb24b6594a256c50d050617642de84810bc60284523963f14a6382c8168548849b010c141850d050a0934256858d0bba) (ReplayFast.packedGroup 6 0x2c4c583934f166d00be23e8053005e2c1c07c84eb03b2201442181b1167617acaea402f82c220e458f847d00b22c3c01788b72bb62c9c0f58b1c805f18ac31380ff160200bc58e828d103a07b2017c0ff1602016458780530c9a00bc29696410eee2cea017c64d221e09cc01785531dc20a1453c813680cb00e402c8b0f112e223c42f881500ca2c5407e845500d2118422f846308ae2ccc5988b39165e080458f8205161a076407c80ff160e2c040bf8bd325520a1414684cb163a443c0178ee0840b20b402c8b0f008a18ac314810b05061fbc0bf80831bbe2c1a0ecc62b0c4e0584aed81d8840303f42318b3908be2cc42308b33113220ac02c8b0f00a620e40b09123161903f60328b15111e20b444b8853113200e402c8b0f04c203f406e821d040103f61438b0d007222641028b3300b22c3c022805300d603f458f8213040e08345938b1d16320cec18f40fd80b22c3c0228053113200e40358203040a2ccc1438b0d02c2019458a8261111e20b444d86290c4e236c59880fd160e03dc96e8b2f087e132c7f68201870a2c4a07ec20516660a1c586816111262034447889b00720994597820101fa2c0404292bc84cb18a43138264850f00e444c8065162a0984447882d050701649128b0e84cb134421f426180b22c3c022805302ee05fc0c08b13160e2cacad08b1f01da01ac1098207164e0ccc58e421d8c56018407680e7163e2c0498489930492073c58c42058afe10742a44065912e217c0fc80648403226444b8059161e0114029862708de4b74101806b01e22c7cb568221163a492c58c41f98c4e118422f846308ae2ccc5988b39165e05940818201007e2c740e28b1880cb22644158059161e019497c8b0c80cb223c01c8059161e0114315862900ca042408987ef040a2c4a032c03902ba226409481f91666019410e41f98072057444c812903f22cdc10e822b8c262cea0fcc807118e016458780530ab607e42c7421d80b22c3c02280532b663f5c06e8b1f00d6084c1068b2706462c620fcc5eb02ba17cc7dc8b30827f05f40fd4123810e2c02033c08f1b71016688b91df163a0164599862b0c4e2c9c10481ef10b2201c03381231659019e59391df163a0824315862703de216402c8b3310c2233c0338b39027e2c3442781c30c622c620e1c62b061e074209fc05916662c9c315862723be2c7410481ef10c2233c0338b390222055409f8b2d025205363188324827f18ac31391df163a07bc42c880700b22ccc091c6292b95019e3138767042e11a433040658c322cea02cc059161a019458a813f222e4a8459a8b271656019c091830f1632070c0a686311671070e42c88051046210c93b8b1324ea2cdc0c495d8827f01642a84067841204fa032c059161a014c3158067167208a458f81c3113201945968631222e2c6469e8b27061e07444288e8a8387019c59c8059161a20ac42a81c3162607e45968631222e2c6454c8b2683f3045c88c8b2f2b76154c314862700ca115caa9406780ce05320e1c053222105363158627222e2c9c10b81ef027f477c58e406780b22c34029885910c2208c4278807112201945969117164e2a6458c86311672019cadd91111625019e31486270aa615bc597845d088101960ad86290842108cb4d965308aa118c24c8b31165e2ce430b8103266215bc33e913880b3016488b8b2702b608240324059a3ca056c315862700b220140f78065963a0d2c8b84059a22e0c1c593959b00a7014c58a814f02862c9c88b8b0e80a70194315862700a62ccc0a6814702a62c345878b2706722c740f78859109e479418383230385014e02c805300ca18ac314862700ce2c3c0a08145161a2c9c09f8b1d03de216442781f91626043c3f88205811a021c5839177160107e631594d5007a07e209fc067161e05145938141161a04fc19d917083f30c1c0e1c1d11631019e02c805300ca18ac314862703862c1c0338109022e04445898b0d011a052c3f88b2710b20ce40ecc1ef1639019e0338065027e18ac314862723a644647538553165e1104451885f03de07e20e1c06700ca04fc314862701ea07648e991191d4e154c59784411146217c0e181f986862c720ecc06700ca04fc31586290c4e00b4012813b2cd2044406a8285161a132c0a58b2706720cf458e81ed10c2224421f8b2f08de08ac10e41c38c56189c0f741af805a490a052c05f232a029202fca5b00be259452a86c90146287405289c9129e511a052c9c90146287405281f9015d0296505896500be2954051826523ce070c63f892511ae23b40d7868b014a278411a86a507a222045fa8a5703ce1a247a98a52838706bc34580a513c2259450580a3143a296ca188a530e96520c4e441af92ca028c13291e7143a017c52a86a5035e296c36481c3116506be0518a1d14160bbc13291e712ca017c52a86a50ff631fc48e8e63035e0e0a052c0a3143a282c4b2805f14aa1a9411881d914b6081405787fb0eba0f64052420583f6028c50e81f99416259402f962314a907660518a1d12ca017c52a86c9129e27220e1c3c3139106be3ae83bd014b05ac02f8a55283a38cc0278a2c8147017c52a826512ca46d44f080a3015e1b3416280a514ae098c54e8c57238e294a052cf51139246d44f0805f14aa028c05782c504ca296c1e283c711d208e41b98ab704c6))) (q (q (ReplayFast.packedGroup 6 0x48dc1bc40b980b62c3402c8b0f00a6241c13e882f1a323e2458a92bb262a2c4a03dc04500f5023602c8b0f00b62c34085803700ca011426584eb160e037c03dc0850332080202ec02f165a019423984b901fe017403d802f165a2cd403280ff0972016c5868059161e185c3048b15166e158495c8b2f01c244a42758b0680f7016c586806500b22c3c03d8617162a03f4b3a407b80ca03fc0178b2d097211cc02ed16700f63a8202dc02f165a151c599805700ca01645878b3500ba2c0402d8b1501fa17ec07382a880b700bc5968b3500ba2c0402d8b1300ae019423980530c56189c081815d29aa56fc0408307166e080c2f6808d163207444268855100a22fc2c78469167211dc0e28b1c811b080c02b803700b22c3c0228053044a088c1108b39164e2c7c0748d3e80b7015c01b802f165a01942398059161e01143158629021e016c0438b150fe220bcb19818f03162cdc5838611032101760178b2d166a015c01b806508e6016458780450c5618a425c8ab51626043c02d8b1502ba485c41d92d121aa2c64101808304921fd202bc55300ad016e2fd92b300c6572202bc065005e2cb402c808d161d00de032802f165a01645878035006e00cc02d805d00ae2c3458c8b01242e2c5407e854716662cd42fd8e4f0aa602362ad855d166e0c84597406582462cd40468b1500b22c3c0c18b37011a2c5459885fd00ca2ccc05c80a482472cc40468b15005e2cb459a80651666151c5868059161e014c6d595408173182c59d408d805e2cb40328b3308ea2cc402c8b0f008a014c315862902ca048c589810f011a2c0401980870fde20840998b0701ea020405c9111161904ce02c8b0f021e062c09940b98c5218ac02c8b0f02462c4c087808d160200cc02280870fe2216459880eb005e2cb40328b3308ea014c03b82030ffa07642338b38811b0194599802f165a02342a38b0c811b00bc596806516662cd423a88d901f6016458781231626043c598804500a618ac3148035023e005c4158083011a222458381970aa6070c59b85ef0ac216ec597849901723a740ef41c3805e2cb423a88d901f6183475695371102034a0cbc059161e0114029862b021e00d43148017011a2c1c08f88211136020c313923b166e50ac96b812f8996110c597412380ca2ccc0b2812f1602048c2cb95ae825f0194599802f165a2cd402c8b0f0a8e2c34085816508ea2cc402280530c56189c07584e9023e2c1c41080f50b3e20140408285040607b48ae8b1d08ce11dc59c412380ca2ccc0178b2d0a8e2c3401a847516620164587804500a623648bb92c5261612d41018b07084e03940918b2f08b24b4c132412388ea40b473a86470dca08ec281811b225501965988059161e15fc0328b15039e074c091810b021e04bc5868b1303862cd2091c065162a073c02c8b0f032e2cc40328b15039e07ac0fc8b1302462c340299177262a2c042658b3501d611942fc85da83f30164587818d03f1048e59a857f03a6119402c8b0f00a617e40e18b1303162c1caf08059161e011431586290fde45dc09141c38bf20574232805329aa0c1c0e1858e83a701645878035006e00cc5868b19160203ec8bb8b0703162c4ca6a8113258a024443e81d3128d07ae0e78065162a016458781eb032f2c1c0cb81f996560fb459d41cf80ca2c5459881cf161a05742328059161e014c59a85f903f2000c0878b1329aa0c1c0e1858f0ab62cdc11589c8838717e4232802f165a0164587804500a6231446388cb11363e2445081c3165e11ac102883b2d062c0406e810101ea12947988b1f160e148416580aa840b233442988bf00b22c3c02280530c56080c03581d101e22c641108b1e83f32cc459a85f908ca016458781f9160e48440f5c059161e156c0f58b3683f32cc459a85f900ca2c540e78b0d08ca016458781f9026648440328b1500662c0402c8b0f0ab655bc1158b36826703940178b2d00b22c3c02280530c5618a43f88201105e132c2688133165e154c81641f9966a17e40e78b0d08ca15fc0178b2d00b22c3c0418085011a2c045898113258a4c2c4a38499085a109c25e9211214208dc2a990cb165d073e0178b2d00b22c3c0e78b3703f2154c2ae8b2f205a2cd42fc85d713910806315862915b507e602c8b0f08ca241c41b88bf03f217e459a41f980a6163a0e7c059161e042c232855b0be64842032cb3100b22c3c032817f03062c1c59b8b3522ee2c040e781eb805e2cb402c8b0f0aa615749198b2e839f01645878181165605dc589817f160e568458f81830bfe03bc232804500a61cbc343868d0e5200cc2528261217e229444888bf0a3630c40e1859309be1dac46988b080cb2cc403285ff08ca00bc5968059161e073c2a9855d165e399c81641cf80b22c3c029843c838718a4313855d088101962ff89c8805f18a4032802f2b962cca017c0650c5210840e78b3108f207ac58a816502060204101802f161a118c22b81f916722cbc42c8953007e213c59381c3163107ae0e78b3103d603f602c80fd161d07ae0178b0d00b2488c58741cf80ca18a4b4d402f80ca18a40178b3908c61082017c0650c52108423e81610c5601a4031845f08ae2cc45978839163e00bc58a81f902062164040803f109e2c640e881cf060e09241289205160100be02c8b0f005e03f60bb817f0306) (ReplayFast.packedGroup 6 0x19603d802b00ca001c30f407b811601ec03284cb000e36d42b78da709ae2f548fe851e811701ec032802b000e36d46d68623099e15bc6d3407b80ca00ac003861f0056340c0038db524ca04fc664406580ca132c0038db500f6171c0fd407b8056001c6da89c9117239e4a0340658056340c0038db500ca36c42fa89c9280e06240be8da319920cd463e40658996001c6da856f1b4e133c26b8dad17aa11e45e5405d81da039c0708d6f16e62f5494b9215096612ec14f405b8be236ca02cc05d1b2500ae01580578256022a02ac2071ab900ae00383550b2e57046d98b73005615bc6d38553000e36d47068f0b21be36b42f7928a8057055c09e95bb1992055c0038db502223104ae0836b005600b607a95b480572dcc0168bd5032600ac95484cb09ae324a015cb7317aa037c0158819102e01547c48d9324360fec1248b4d24bd015641281090296047a003c00702ae445c6c980550c1a56ac9298c41005a042408c814b2256369c02480571b5a116402c805b16e603ec77e40599b2608241098217041e020c6ae8d6f1b6e353402c8da480b703ac8ae40578ad656b426491810f010156032805500ae2dcc06f80eb17aa36b47ec85b480af0154003815701aa45dc3088bd501ca36b202acdb100aa2dcc8b980651992310408691171b26054c02b8da70092116c8ae80830046369202bc0651992043400380fb222e364c0a9815725ae016c8f1915d0406085c73e8db680ab445c6c98db102a60194664800702ae01546d3857300b64a3419b802d021231047fd8dad00ae128c6d2807b0106457202ad1171b2636c40a9845b0066012402a8f31104e01946649111011745cc620405580ca332404391171b26001c0ab8213042e020c6b78db700aa20e46d64065800e055cadd808b16e645cc2b98da7222e364c93a8c3d1b62154c6d980d50bd618446d684a500ca452a06ac0a51f7240f2045c0fb2c6a56ba02ad2db1b49001e681800700aa03f46d840559a0649d466481fb02f64a846d14007a22e03e46d380d51a0602e46c9814f025e36c402d813309f248cc56e90fb066e36946d68b7301160154003413381f2369c0978db100b6340c06a80b923c60cdc045412f9a06364c0a780f91b4e035405c815b24ea332409781ab108620540998bd521d6132c94f802d027904ce2379243005a494a097d275199211bc06a8d0302f2494c0d78bd481f3340c07c9275199204bc0bd925319c2368a097c0f924ea33240978c41021a340c05c9234825f035419b4123867a45c207cc0d5066e36c422d8d0302a2012406a80b91882022caaf8cc901f206ac4228823269503e60bd80f8811731040458db08107364c10780828117340c01a81511f36364c68181510366022cae740838106353207ec5fb1b6503e619a8da281ab340c05c85530ad615cc6d380491b62116c8b98c41006a340c6d881511b6617ec7ce8802817303bc07380e11b5a2dcc9018bd480b7119402d8ffb1b5902d60a3855d1b4a36dc22e8033008a02d46b796530b22223c44c889b10ba372c31e863f0cb6132c6ae806b2462037c5ea40b588ba00cc074821520b902ae62085eb1f41023e8648249011e321412f826f1a9a139490a962f050a0b541518db72bda35746d381bb26aa44248b1408d81de03b40708dad1ade2f5494b92630d8612cc12f84e5053e4852041cd93042e18c46db407b8092478c9198da680cb132c268931517a9017619c8d5c80b7116c2308da7082e369202cc05b00b20fec6c9405b845236c4080822102ba0444089803f1072321c66492cb1b4e36b415182a10aba2f54473881e80b308a46d8835908c2009401681bf054a25048ed824904d209ec5b980591b5a016c2538db280b71094449880d01563f645ea405996e6476c124914e80af42ec88840538d7610cc8308fe3090e131c79c94d301fe02d423d9593004e1a042d49379024e152a01bcf8911dd00beabe927a802f00bc596806500b62c3402e8b3300ae01ec07e8b15002e2c0419681971625005e02e8b3300b62c34032807b01fa2c54081805700b22c3c0858037008a014c31586290c4e4be400b88210106021444d8b071bbe04bc06a407b80b22c3c02d8b0d0216017459980572c6620bc02c8b0f00b62c3441192f880bb00bc596806508e601ec58380b91796016c586806502462c5402e8b0101ce03e40468b2f00b22c3c02985eb0c1206ac59b88430ac235ca091c0b900f62c1c0178b2d00ca11cc30b8bca81f302e403d8b07005e2cb4032847301fa2f2c30b8b148173019403d8b0701f20234597805d16020164587805b161a042c01b802f165a11cc022862b0c52189c26584ef166e1584221889d114622443f8885f106e021c48392071626066c58a94991656059414282b101024cdc58e407b8c5218ac02c8b0f00b62c340858037008a017458080850fe220bc912806500b22c3c01b805b161a042c02e8b01011a2cbc03d8b370c1203f4adb8b1480f7037c26b807a811b01745808059161e016c586810b006e01940178b2d008a18ac314841725062cdc046929f0aa602e4583808503323e0a05cc123005e2cb420b805d160201949418b37011a4a7c2a98b3500b22c3c07c9129093202e40c791fd1625048e02e8b0100ca00bc596841725062cdc04680dd01ce03a406f9129162a2c7c58384b1289e)) (q (ReplayFast.packedGroup 6 0xae0158cc9000e321c04590aa80af001c643800b0f3a3102015d5b70056154c0058c41000e321cb3a80499a06001c6438c2903064d3c6da402b8f4600ac9a780072b7230a401cc00b1882001c9118c86805736d40038c871b6600ac6d38561014a293c2dc8f0b145500ae6d9800b00560234681402b88f2059489c8103010259ec0fb911e802311ec05a400b8056002c6d6815d1f720044015800b1b5a185c1d140118056002c6d695bf0206057400393fd2a7e06e2005c0390056001c643800b1992004406e810101ea03ec0148bd516e6062c0248db1028e119402c84cb09a2369c8168da500ae20bc4198f891036483493382c32459015e0058cc9002200ac07a8bd5009236c40038c87028e015a02cc0071702321a024c00b199200ac00880f501f62bdc5b98bd50a1200e40038c870a8e36945bc917d099613448a88da7081e4a7a008c04900560574008860d037100466d98db50bde002c6648007190e063c08785471b4a117c250801080af043c0c58130809336c42328007190e051c0058cc90a1200ac0ae80451b6640f40248b730066129407592bb101a204c7ca8801114a080c29080810b1e16542ae865f1b4e11c46db4055a1d20ac402a80288093142481e8039005636c4232800b199205740038c87009204a40128549016e12648bb8bd5031642846478d831b4d012600581251c6602dc01388c2801700aca6a81130092002cad9860d00ae2dcc04892c526163fc44a381d702b1015e005811300560124a6a8c5117aa0394ad9860d1b6211940038c87028e17ac6d9803902ba011401984a52142369c7b5805708d6152202bc081089a080c2659398801700ac0248db329aa0c1c01c8007190e01e406e810101ea03ec0148bd516e600cc25280570a8e18346d290d108be1d941bd8d93028a084c00540578a12001c64380451b6240f40a384652142369c7b58451089a132c03d9398809336cc0158509007205740038db50bde0124645861b152206e407a93fc809300ac7388b731b6a36cc08994d5000e321c2a38da508be386c5ea80f518a100e601c85490072369402485671b4e104474f85690b2e001c6438d8f063e0c646a68d93028a083c0158007190e0114adf956f1b5a55a45b940498b2e00ac024802d17a901266d980391b4a165c01e8cc9010e36b4250845f005653546da8553000e321c2698e1b24ba2dcc6d38091009100f60b585b08073151c0039113000e321c6d881470aa600ac022803916e600cc02c85eb0c2236b423280eb1c82163c04188c707f63e240148057041a332401e8d4c80b300e45b985530056016402d89c8810f569c01540599b62001c6438087011e33240c5805917a9023e0198007190e051c015804529aa56fc6d68fd701d639040148083041a0c8c6a640878056016eadf903c80b300ac07a8c7480af021c3088dad1b66129407580a8807300ac07d85d52b6500ae02b802b1a06023c6d881610a8e36946d9805b0bfa36b407f803908c6115c6db89ab1b4d00e60478db102c2015c6818db300b617f46d680ff08f2020410185471b4a00e401580b9000e321c0a18045100201ac40c889900b2126496f841f1b4e103c9414059811e36c46818db300b617f46d68479005602e402b8059000e321c94b8ab523f22f543258cc8811f023c68180591b6617ec4e4408f80ae001c8bb8c2880f708541038db70c9a357202bcd0300b236cc02b8db300b200ac68180070a8e369402d85fd1b5a11e403d8191185101ee6818db30bfa36b45b984a7000e321c03d8cc9021e021c87e963c80f7340c0738007190e050c9a78bd51d5e4baa02dc0a500b300ac0038c871a06050c2f5805d1b6601645b9805b0a8e18246d28dad08be4a3c94e405b9b66340c02e85eb0b7a001c64381431b621894284805b269e33240bb92b32416154c2ae84a71b4e01961908da480b7001c6438d0302862cf400b8bd518524f4404281ab1086211440a8f8901924bac05384810db212a41178693116a136422d855d1f21016602c8dad1b6618942a38da50942165c2d08d0300ba17ac0158007190e050c8bb8c2900b6103c2088da70bae113202dc45f083e201c42281b080b3340c02e85eb0056001c64381430c1236c402c92b3199245dc0488ab518524b4424c8da52592118400a921080b300ac3048db1000e321c2a9855d1b4e139c2368f6b0899015e6d885fb014901262b6853305f100ae6da8d03000e321c0c181fa800f015c06a805b00f601940158d03000e03b4024967100ba01641a4834b067a368c6ae8d930412053c0d68843011e20544028c41019a151c5ea8da50c420a546d384eb2c8901660158d0300f603b4024967100ba056c06a805b01f206ac02c808f908a208c03d802b1a0649dc04740f982b600ac681814900b345c4620404981aa016c0ad802b1a06115423a846f08f211f46d28da71b5a36dc01c804901de0164967814f0292364c0918c4081db169c88b87570eca03540158d031b26053c5df8d6f02b600ac68180071b6a2324136893b1b5a2f545b98085132d016e0158d03000e016c6da4059842e082c02c40d580f600ac68180071b6a05f4047d26519910176077805d1b5901ee03d802b1a06001c6da8db3011b17c4052408b81ce02345b9407b8056001c126405d81da039c070805d1ade2dcc5ea8525011d) (q (ReplayFast.packedGroup 6 0x7ea032c4fb00c9023e3d88644811b4cd4156408b97b24502043c4050002101a041cbff1f5d01fe3ae8bc880f7038c0654069863a3172032c0f709e9018e244892880bb166cb1d405795ce1edc4e440558b4e16a4040404986e61f9c3ab896a8003040400095b32b6a153201fd0a71c4a343201cc4310cea512a01ac2291072186a016cd951b921d9c6e8400180ba0fd4a4f804926da015c01a802d07f60fa42008001044200fc4b18d3508aa0b94134826b00aa167c8699325229200e2000c04900ae00b405781fb13e601741fa83fb07d2016c000405d806a00b40da83fb07d247940948f3f189900060248057005a02bc0fd89f307ea527c9b6803507d21004160894d1422284c4a88a03142a333c11986d7126600046a788d510ce131414b82e51d1207a4507405b983630e2024c02d036a0fec1f48401194a1d7402494d91e7d0166262800680931d740244057805a06d41fa83fb07d23c1c17e839900ae3beca14876f1e7d015e1fa848d0d320fa417e8399214e00b40da83fb08020b9c27e805728720d3a02bd01b0ec24dfa02ac1fb015e27cc0008d9516ee31145f091e32186148c56b8033061a052c06f91f10d9a284c92889330d4a235c1b34049994a3da47d49286807f00b40da83f507f60fa420087610eba3efc1a6901b1c6e00e60fd80af13e600046ca8d5f19a23114104830d285d00d61fa80350aa200b41f48e01059206fc1204035820206d41f4803508625ab4164403587ea2d842188962805b06d416d85a108621522015c5970925008e1518e96802313c4157824f09c9003e75191a68017139490a4007801e00040458d028003003c000800b00222f5407280df1b5a2dcc00386110422152a003c00f0022018c0008db1000e321c0058c41021605046da8c8b27fa58cc41b88bf1b6617b42c74011a2ee003c5b980e91ade018c0758dad000236c40058007190e31040858011191602ac1fd8d931b6a01840a08f1115ea2f2c7ec83e90a864cc42788da30f8615dc993819b1d962a5c54986bf1b32314c54a401189de18447888bca801f003c000903d001e00046d8802d0022001c643800b1882008c61492228047003c2f580350046369c23680011b62001c643800b1882042c0a08045020639fc29e86b5093200ac2a98581205a11349ad84f31b4a103c36d807f2032107c35080811132058c4158d930242084c10b83071f8635bc6db825d18cd00ae0118da708da00d400785eb020614f424c801117aa00040038c870016310408581412cea047c0c588271992203c9758a7f16e5008e00880011b62001c643800b1882042c0a0804508b615748ae8039020600ac6d28007190e002c620810b0282008a01cc00b1882001c6438c292ce900d60088007000236c464380391b4e15742658bd50016310401a83911852040c0858141008a45740158da51b96456c44e4039801e00046d884e7005900d6008800f000236c40058c41000e321c2c0845b1b4e59d427393fc802300046d8800f002200b66da85ed1b6500ae239802c8023003c000802b1b4e004481e402d8406020c0b18080802300046d88007190e17ac27790fb03222dcc23980108057003c2f5802b08da0642015c00f000240f2007c057000236c40038c87001631040858141008a154c645855d1b4e047c413800f24d248bc0328dac801f001c643800b1882042c0a0811f105622fc0008db10aba369c645855300d216543b2800f1a0600ac6c98281042608242388d6f1aba13cc1988b65053a1bfa015c203005636dc10a83fb1add00ae0b18007190e002c620810b0282254c2388dad26ba20ec043400f800e321c0058c41021648d40d180011b62001c643855d1b4e322c6148177030213e46648da300aa4012000c007190e002c6208141005617ac0008d0300ba4a6c01580011a0601742f58007190e002c6208141006a01146148177030233246d195a1005201ec7cd80011a06001c6438177199201246d681831b6a30a422c845f1b4e0d146d24001805617ac0038c87001631040a08035008a059430b860d1b5a36d46d981fb27fa063c0cd80f51992368c2cf9177262a56841588b73099600a46ae80eb094a000410393991b4a11642338da71b6e455c01f8d931a9a497c007402b807236d40158dad000e321c0168d03030617dc4e4402d805a00e46da802b1b5a001c9fe89c90bde36ca01cc02b1b5a001c643800b1882042c0a0805900b600e40b2859f2b5e021e5ea8b7309d236ca01cc05b00b200ac6d68007190e002c620810b028200d46818039185206049a190051b4600a427c811f1b4e209c4c8807b840e084c6ae83331b25016e0038c8700163104664805b2cee340a02dccc900b200ac6d68039000e321c0058c4102160504022818b031a2f546d1921f21a60fa41f28b7309f200a46c980eb1b4e084cac74059800e321c02c8165017a01ec664818b00b501ee02c81652b5e2dcc6d98007190e002c620810b0282047c4138895005636b40758165008a13a45ea80f52a6a369c22c929922ba369410184750101016ead28bd480b300ac6d68007190e002c620810b0282340c077805b1852016202dc007190e002c6208d0301de0a140858141008a047c02c88271046060443488451b4606cc15382b10052357410393f30a320b4202cc3e7023d00ae01595b71a05) (ReplayFast.packedGroup 6 0x42a45138121295a2404715919b13e607ea094d43f0ac629a2091c1030e121244a3841218f1e0274167411fa9be047c3e58a6d0242537c72d89e6824307eca6f811f0fc2299409080af058a1aa436487e314ae17241e2909d1266218c43388d7215a52b437c8a411466142412c8f028243537c08f87e114ca1b243f18a571e824c841db8a11144607ec2e486d2823f5554a6f856314da288ca1f90412cce1e8c53285bd02d60e841db804d19d207ea08ccb8f148904362e0858329f5034e37d87070d41020e0f08039010101ee018842b0c6900ee04e8a36804b00ec1b4804d03f60f940db83f100020ffc003811f02420dfc56b807b22e64024a6a88e7004a45dc0e380d280f70da41ff83f107ca013408f800706e600040db812106fe430c014837108aa07ec1ac8c4506260c446a78119038e04345bb8277015e148c0418d390dae0b1c5f083390ee6031456f807a823306dc1b8836f03f60f9400083ff02c645dc13a8119258a2a84297842f097d0486a4f8058823f001c1b78369236a123405581c101e731141888d4e80770da40fd83e507e200041ff8163000e00ec8da8e250f4634a41ba403b800e0da4026836f06e607ec1ac89f3015e00eca4f84c50a462b5c86181c7286208d41e1873f01e6516450f403b909600ec3708f7b00b10466473833900a10456566835a822302744f485b913b501b603685b08057165c2ea86670055003e8f2800e81e70ad407982b6821b0fc41ff82770e3a254c9b940ffab06350c1888d9081573a1480481150731015e0b0882908fa0b9c46d82e925ba00044b480fd066e03fc27f80570bd20f3c055405785ce058446d82e901fe03f419b896905ba000402b40ff85ce058446d82e925ba0b74414847d12d203f43ea870f021a0fac1fb80ff0b61043657985e8821305a408b85ad04e103fe08985332522429c04740fd8b3a166441440f980921f9c20540ed8e02341c5758d0a81d7044c7f8927281d32b240fd40e58ec6468206fc7ed000d03563898a74819b1cec74f877105790306b2e804c813b1dd435d88fa8127288c1d38a6a809b013404e80c10e7a037c05280d5141e1b7c7068a09019a24c449788d30fee3bcc8338657140a1ad47408b5901264152066c0cd142a037c052804d1c1a28242e0809d0e8a42dc7a487ab141a1b5c05781fb0786248450140e38e7a24c449788d30fee419c28740d5809a383406f80a5013a030439e8765019a285450480e31da103060268a131cce03040668a15014a01347068a090b8202742489469125e38ac99083a1075e0ee450189d7046216d40b5904703f50276508809d29be284a04ec0cd142a01347068a0903f6035450794f7126624d446b87f901be02940728a050b720272072c0cb1421037e733804c81ab4d7c508409d819a28548ce86570a2a28442e48dc50c0101360268a13013a281402780c1a87e283a04ec04d1426027405280d5141e0304aab8a0281ab0134509809d0fbe0292060c04d1426027405287db1422033450a8381250a281c8d58a090b96122ca348ef5126624bc4eb88ed1c5608c4a478a0d0f4a4d942da83a11b5254c204ec04d14261e6c3b2902b009a284c122804d142607ec50380cd142a58044978e2b0d7e280c1e187631dea275c118940b0e75013606a804d1412030486d80cd142a1d8c7198f0b250a0272060c04d141203545038a0501be030450840df940a013450480cd142a281c72180a50baa165c3e640c18d56033450a86d51f7a1d547d58673014a166c3c2841d0b8a16e42af94c3086a229c45691c8809b035450380cd142a01340528ee3126622ac0608a050bce1aac2dc94c316fa2842061d19920550306066804d0aa62632026d037140e03540668a150b961d3436a8a050d563b8c49888d3009a284439e930307421fac060857f0b4a16844b48d1d0eda195c1ac872521be1032060c0cd142a1b5450285cb09023b8c39e893111a624cc43f874d01863ba43b48a0d0cca15348f280c11956142473040c3940a120432b80c3141a153432b80cd142a3b8c499887f0b961b54060850909b210d497f40c18c4a300406040c3819a2854a5f85090c4a30042a680c1a9aa16d2026c0cd142a281c771893311da21fc24085cb0aa61b543c5894d0fca168cb0385490a9a2834b21841d23ca07ec77494bf08764f04764804d082a030432b8b6d09be326410581bd018604b206aca0f009e28147198ff91d8e440a066c0d5019a28243eb80a501ca242c06f40e581aa1f443eb80a50ac6284c06680e38b7240ac50240df81aa1f5c05280cd14121f4450885830e92158c509873d0faa283c352947b237e249c32b87f929263f8c28a8a0481ab1d7497a8a0f13aa013c50280cd141207ec50385cd014239b405780c501aa02949d985d9200a2fe206ac1fb140e02bc0628a0f009e28142f585110a0e2bf47ed8fb9177a2fcc2fd947f1c65033606692f5141d03360669457015e53c450381fb018a035405285c70a22178c3ad8f210f8237dc5fc869505650356a7887c7141e013c8d58a04819b53c43ea8a0f009e50d4502409d82d616f4722873b14060bb44358291013a340405740cb8916252c2d48ff8819328d40278a66817b1fac0da81b7000219d439140598776016205cc0d90dbe24b205bcd4b187e36448418cc6816b042c7d940ab9ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x1603580a503d608540fd86590d660ec43a283c30b9215f476f90e3135a058c386954f125e24d4109845b01e217fc0a98e2b10824f4c002945f034101ae32c862703d608543a286c90f1608940fd83c31dbe3b6c87189ad02c61c341098933126224bc22d80f102a638ac9e9806b28be0bbc44891fb212a1f74a518413099a4ad2112c65907021d14364878b045609048d9804d05de07ec1e18edb12621f748d5864283171d1439e818b044a2414a07422587020e9412781cba36601320c5c18b1262237a0c5c6590d4a1b243a2873d1d9e234c34493c5287a34749e7820908b60d640c5890513fa23540b183a1074a03c402693d305ea3ff44a1418b8cb21a943a289051dbd051e3a286a9050a0b146d48ede80df1d1405782c50d5201bc32b939b1dbe24041e087f70316080a037c0af058a1aa4366814700de1be410189010fee062e718966b1405051e12481471fc609620aec2c50d520924366826103c2289c39e84d52432072449288d70df238e451b8147809e1454733805e8127261449783a50e623d547144037815e024c53681fb006e29342e7820d11a24d4c5088263144500de10683c52be228441d4878b045e1b3416286a91c621d04492903304ae218c43388d70e5e1d2c0e58d2d1ad24e6c37c818b006d024e057875d028e0574842809282bb28441d4820c806f4bac01b9408828f465416283cf239e295c3548a11041a31fc49288d70efa1d74a0e8a40823b08cc1e086d70f59040e35b960482031d743df40df9a5e53e46e640b39fce38c40d640b184ca40141cf40798d321a5c89886ff271d014e05281e114d21a947f1865700f21e4c492892311ae234c8728a4500a6410c5368ef30a3a2942029ca691fc6195c0f080a521ca291435d8e3908661a9453180530d8e38ec37a8509098602cc0588e770202037c8da82448203014c0598e3b009a38e40e48fe3044a078402a8f13023a21cc8e08a2680f3078439e80cb14d901260248c6480d34d9450f4035866e01a430c8035057a1dec3b8815d20f901a601a807902ba01a40db85aa80d300d407d81030a8e1304080875716f201a418e831f24be276a01ad5b30b4656cc30c86170c1a151c000833703f609b42608b79005207dc5158a3312b61cf43a48035231628c40508025146e051c6d086c91bae37dc5c18ca91d26117c129814515d900d6ad986170c32183401a85ae84db56cc3068e7083330d3423b854e80e706640394265847e413a0c9c1930149059e73383048223058446d408188fa059c04040198032044206fc01901bd016600c80588127006404942618032565a12fc01912f9032600c80c884b30064193425180321312127c01920ed093600c8374848b006456b42418032330211dc01905c108de00c8522845700644c442298032430a113c01914e5088e00c9638843b006455d4215803225e2108c0190fd9083600c8a6a841700644f442058032293a101c0191449080600c8a6083f3006452141f7803228d20f6c01914cd07ae00c897a83d3006456941e1803229ba0efc01915fd076600c83ba83af006455241d59c6a3b920e9c6fd169206240ca8cb682df44bc0b78a4483a314cc0ed8328839f05bc733912f148907162d787d9200903fe07f8c1e83871c0c3879334837b0bf41e9835083774d3c98a862483732e0c5fc898b05ad06c6514804f147d06be30e8533089d06b604e89da802300441594197926624d446b87f92956180432b93888327171c0ea4169892e1254435873a82b7056c0b44191879e01761b9875721321e0402e9022831f1d5caf88865133506367b990051709062e1178863093a34b20acc74702b105f61b4808682d31d5c95241638d9248e437a40358c42186c6018c0102ca00d20acc6591021052e0278a3282931f642d74147946e173c515406d86d201b20a1c36905ea1d841e693b8828309a49e4413f808628ca099c2ff0236216a098c131150a34c2098c19b031231b2046c08d0bfe17dc5f8412f8d4a09e2096c6eb1da904ae616812b033a06245d6412b979a0614677411f84d208849e4866f0e2212e431a400b84de097c0054099801a4692046cbeb0bea2f9a00cc09d013202bc00c811f011a1d1409587a1009a04b44ed812f1c12285a097ceef025504b6a6e812b803204ac72d89da82570064518811f013202bc04690a9142e0f0481c8227140904a676f8121878a07ea04cc019011a047c8c680a5013a0f3404c89db07721b04a1882d30c8226dc7018a2f1452079c51886592a9a580204cc08d003202747a08a17023e089c026918d01320292066c6570cb22452036c3cd010d00be1e38086803342a48c6808d014a07ec2e4943f00da033435c808d023e0064a34893311ae467432b86591dae403c8c88e5b1c1a278c8ed802f0e6501b6052808d03f6172435c811f044e01345ed806d14423b5ca3486572bed01b63578249014a02340fd85c9023e1d143d4830717b6476c510851500e20b04162879f0f4e01b405783e107e6455415a81e51fd62eea066ce5b13c902665ed81fa811b089c85485630252048400c86f10932537c35c8e5b1aa6029428a812b0dda02347ee87a71c1a12449dd94db07f20f840fd928500da16bc9be830317fa1534b3880cd1cf63ab42259383247e0264873412b8ac6396c4f58129015e0b143668227009a) (ReplayFast.packedGroup 6 0x49c02582610b8238042a9802b0082020c15e966b04023d2449a87f90c06068c00d404183f602949af820d0b06082c8518127024a1704700855319fa0f0c3d789350ff21ac404181db05d20af400d81a301f63ee4303804127f607dc100849b1c290286111803a80d3172c36a874d00561e3410581f7046201a43578481126621fc9e084d9040210d436d87610c9d01fe9e08ec5040101a60158ecd03f5012e2a9807f014232cc0a385eb0aa601fc05086f103f600ac059820d079e1d742c1941d03f203240258069040202bca01943102864efa059c0b307a201fc015875d283a465402683a50e8231fc49188d3013a013c09f80cd1de502ce03f81fb005602bcb11810c80ff01fc97a81ec80ff4bd403f80af07a2473c052888114ca1d74a0e809b947e179c04e8a3080ff051c03f809b0faa3f7c51f409b93aa01fc97a8a3e80ff00ac03f81fb018a132c1df82850aa6026c1e78be0813707ec479900521a60f3c5c2407f83f6031426585eb077e0a142a987d10faa29942c18f4b14623c2c3dc8069057a434406c957f1762303c5eb406989960a14a1988f3200a434c557404b83da10ec36880a50b7e08342c1872a809316e451940438e8202ca015c043014a00ac2d18043014a00ac3f490988057012450c8043014a080c0158a2114461cf403f9543123a383c02587511dc6289c49288ed291e549c50f404b8056288402180a50092013c8d58a16809301247068750809300ac5108049144e1b24511874504061a940fd873d008602942e78e931fe6012a024c0430bbe0292015c043014a399c02180a50fd6010c052903703f6288c0248a270e8a2864a208a1700561d449428481126623b404d86e100d2246c3c886571f01026e02180a5206e07ec5118049144e1d1450c9441142e00ac3a88481126623b443f8867015e36a42d984dd0a123b1450f4049828e010e0248a271fbe012451395e50092289c02180f08093080c0248a230136286404e8e43142d026e0248a230406027450b9067123a383c3e4804914461d143d58f490dae287c0578f0f0ea203c40248a2304061cf48338df11245012604d80491431026e101809d142e1aac06585b901361b542e287ab126622ac5be94c28093026c36f80490135032e04d87430e9a1d2c3a88a1f0b3619ac75b409b9442026c0658a228137026c078c09d142d026e101809b0a2a16e43c140cb8d92080c35280cb142e05643a8859b0eaa3adc34886570e8203c20acc2030b723b440a9c7410181051ea7980a4821b4654026407f813a012e007804d00fe012c0278a17074e46cc4ed404b821a399c03f800f009a029402585b92cd6285c0c58a368097003c026807f03f6051c5138a370a2a19fcb35804a828f17246f4410d801e01341d089f881e3580c7f3407f801e01341d089f9001e01340f08005028601bc8d9820a8097062c531400f801e012c1d28a1f00fe087404e8a170137013c04d851d0c85026e0278e67014a16e4086407f8dc654a439f807f142e02847fc407f8eb2013c8e581fd03f602943a88fe70b0614542dc85c31f31012e007830704a20804025807f079e087203fc3bd04060bbc37891f1286224bc0578e2b048e05ac03f950d019101fe17791f1125e38aca5382468097080c177800f04020c1c128807f03c250c40579463125e38ac123804b0a3a1bc4a5380c88097080c1838251001e08043b283a105de01fca1880af03c2518c4978e2b048e05ac49983c104661d8437882051c66032412086e520e20b0473380a5042208ec868804a80ff080c8e780a50eb21b8c8a986f1283a178c06481f9040a02840fd94a90d86160c057809b2865003e39f863d001e001410e83cf239e02947618fdf040a37ec0fc400f8cb21cfc1d28153001e473c052807f279e245c46b90e51fbe286203fc3a502a6003c8e780a50cb218f4183825107420d64185830d0eba03c416084031c5a051c0f383431ca601fc2dc82350dd6071c2a893a3142d051e8e78bf5069a02bc0ab95a5170d03c635286590d8e1bdc0b1890280ff59f403f834d0ab2087c610400f82a60e944ab89550d4a0c1c128873f043a03c4007901502b20a2c16080af046a051a007c21d02a61a9418383a10eca1bc41ac80870422058c4818931275251a41608403036a18640fd854d001e073a0b1c7470cb20c1c76788d30d1234740f3857f0a9a47941a640f18d4a1e243a386590d8e1cfc0784153874a255c4aa86a50f121d1c32c86c70e7e0ef41e7821d01e347c4aa78ef91dbe058c4d6870d1262081c2fc80f106ba0c243ee8e40828f196480a93cf158a079c48b82b711da235c3768dbd143101ae35287470cb21b1c3ca812f124a248c07888ed10de234c34493c51a3a4f3c023820708b2054c8fd936312a9001610086590e8a01ac002820303f6051c05783c9042607e4a208ee90ba224cc1028ac511da0d647d68688828f518449988d7028d084e002820309220f2437694cd0d4606844999469029316f40a441a191da235c34493a903ce0b04b164147a73646d4105406b8e7e01340fd826300d60f0c101406b8e8a3b6c4978e2b04021964aa781e70e7e013439687a92366098c10582030462051c1c180af07420f3416490a2800b19641c0806b014a0ec43218763000a08ac12091b303f60f0c871870d086a15fc2bd91e51e25)) (q (ReplayFast.packedGroup 6 0x34049dd88fc8107005c8d98041009629a4025804103c200ac026824b00d701040258245009a078402a8a6d0e7a005c12480af2862298c03589fe80ab012c02081e1002e00ac02a87e714d2020c0fd80b7009a588c0578491158502eea188a62816f46cc00b40838082012c02a87e714d24db405280170056013c51b8fe314d229140f0865721ca240c4808ecf0fee246c9828a630c6e013202ac1fb009601040f080170aa600ac9af83730eae29a4b2e804d260a588c49280af11da0f34a188a630e9e1b1c3c088650cae4f0c1a640418e9a00ac02a804105da0bd40268741074a24149b04041a1ae010202ac041002e012c01580830176435c9af81ed0d9207ec1e195491266219c0f380b70b9e0dcc2a9833f018201544c680c880ab0dcc0fd83c30b9e4d7c0f686c92a9224cc43381e7016e0cfc06080a511ae013402a8eb90cae4674059405585fe0c04247837303f60f0c2e7935f03da1b24aa4893310ce079c05b833f018224d43fc82ef0e9a032c20183a121ee02bc0fa908b019e0152065c57f014a068c788906302ca5714303883b0a2a35040fb40c18fd21ce46e7860d081502ee0158083002e01041b980bb015e0b4c11a83cd056e0ad41a6869b1fd616d205dc1fb078601342e782ef0eae0dcc3a6961b183a0e840b580c101960d4c18082ff017616d2065c34121ad030602683730aa60d340ad83371d72381402d40b785820b4c72380ae81075974020c01723660102024c3b5214607741b486b70fd603ac2ba81b510964082020c0490e9a00ac02080af07821b5c76c892f1c5624cc476887f10ce08cc00b8553009a586c84f8fe90452003c0b581ed05ca1fac08181f903f6031426e829b0402079c3b086510b6901fe0438025081101a6015804d122608dc007822880931d340158041015e0f0436b8ed9125e005c0248985039501260fd80a50e9a00ac02080af07821b5c76c892f1c5624cc43f8017009205ac034806d9c6607da034c16b20d254340fc404983f608cc87a8fe9074201340f18e008083005c11a804100920f34a1880210402521c0f392451e4a07e2024c02b002e01040fd85cf012651bc0264041920a00aa010c1ed000b001410640178056005c0348021008224bc4828cfe8083012403480170056008446880af00fe01043f580591dc6050c51e81fb07863bda010c07f00d2010402487eb00b24d7c00b802b013a06b44f389dd13b20da436a85cb09024c0c1d0966b00da021c4f191a3004101fe733804080d301040348e6703f101a6105802b0082005c024809d03ee1abc11887eb0f1a3b8c03484811266142403f404981060124059c09d03ed0126041804903d9020e02080170056020c7338f92810725bc037404980920102037c9e500a706b4024ce67009d005e2a98041009627ac0f08261002e29a43f5935f14da1cf490c892510c600ac11886ad0f1a392c53180c31cce28dc9f68a44802f01049b6802b009627ac1188261008217ac3c68a6d02ba02bc00b804927ae0784536873d2432248c469855319fa34743b5857f06b20f340a18d05154501260f08a6d0e7a486449188d3124a23b448e855319fa1bc4356898112fe55ec5318d1d0ed6246c36389ff0d124c8c2c48587041204bc166849b2731005e02589eb03c20984536873d2432248c469815d015e154c67e86f1130225fc015878d002e55ec5318d1d0ed61b1c4ff8e530b12161c10487dd059a0bbc9284017809627ac0f082610e7a486449188d3005608c4356878d079a050c898936f009a076432b8d4905da1fec00b8d1d0ed605ac39b855706b202dc8f28c828083012c2a980a50082020c0298cfd0422016402481e104c202845368a690b06057448880af028655ea024c05301060104052802b00de0e9c065873d14ca012486c406f8082012c029821100b2020c10681ed000a050c0374053814a012c02981e1008207b4041802b03f653944978e2b28be0302029c0b30056020c020804b074e1ab406580a114d207ec06c80cd014a170c534817b123e014cae940d98056462433c40cda3122a02065c3a72432247449e80a4816701040a981ed045600ac3c68729010608c402581e10d920294a72893311ba24bc715872d08fe16d40b589050715020e02080a50096082c4f289eb0d4a53942e081ad003214546f490d913ce065c1284041814a012c2a9802b0f1a4d7c67e8041010608540f581e1041608341188583016602740fb80cb015e033432b8769127a243a066c6af26be08342c185c12262080431386cf1e9224cc498893510c6234c3fc86b125e237e40e4849f04b5032e35785830b820f0436b90c7063643dc08e86710ee624c439a82f305e2243c241848511823bcc3f88565042e5772059c20b04621704396873f15f60134057814304023d244978e2b120a0e0a041c0410aa6012c9af8cfd014a00ac0418a6d13ce170440489670e8201340a18a5f0d9e381c024c09d0091020e020855300964d7c67e80a500561cf42c1808313d625fc4c080a103f608c435692191222170c49189270ffe234c3fc84670eda180c10b952d0ff605ec7c340838e7a02744ec895d0f2901062a9804b26be33f437880a50056098412885c100820e9c4f3894512862a9c00c81ad0e7a238471086010c06038cb358f49049d0106052935f041a160c12883a12146) (q (ReplayFast.packedGroup 6 0x4ab48008631266634447828d2481f700041f5800b01220f7400380eb00ce015c60a810b1f6603be10b82091a66339c3328fbe80170fac00583dd000e0f1c700825080170f1c04883dd07d6001c1698117254203ec005830b23620132005c10101de039c0054101ab42040207dd2a10122045c0a7824907ba0fac0038001020646c40928c71178203ec0bf80e11fe206a4405810c82074a8404881170492040a092c30b0099045e950809107d60004636814519ca083c1ee8007061609241af887510ee20b442781cd0026005c09a410d9782568c5b4410387ba0fac0038001029e040c185820f06be21d443b882d109e0734009916901d2467c602410398e22f04b518c2280172da40058d50820331c48558cb881f733946388bc116aa32e2048c1fb07c60fac0808b71000233e408680fb00ce2f440bc8cc524ea0fac1f18d9b000233e4081810116e20f7400395a101222f440708d9d0bf606cc4228857078e3fc461b85bb2b9e12641888c851a8904061f183eb000204040fd810d01f6049400083eb07c6045a092c56b023b0f1c02540fb99f236841ed818701f5045e67c8d9b0bf63672080c3e307d6000408081fb021b320467c910b02ee5684662410187d60f8c1ee8007000233e40738103036621147c4810104920f1c8b9909b04a1040e95092408203486c0538cc5010a03eead08bd081f3058441a40eb84420502074d0511829016e02d832b0099037e857811480d701ac5de40a9883647ca04bc6f1042100b648e89271cc61fe481d8388804300b41d683ab004207ec074809707ee0f740008239014629b402681e1014227ac02186ad124a037c07b80650d2a1a647738ad9268648fc5348e0b0342298a016c02101d200b451340939ee63fbc5c2402d8082076401081fb01d20b4c1da82e514d20784057962300990086016802b03f6025c1fb83dd00020b041d583ad00420b7402680a5015e1b5c1e29517126624bc43387f70086082c117829920d602fc0fc86b1022a1b7c034c5ad072500861d683ab03f6025c2de83f707ba000416083a100d2028c0268093078a02bc05486c9045603ac9c3802081d71d049818e930e964e1c52f40a994ca07b44f287450e7e4e1c356949b1d25024e0498a6503da2794a2290b68127351c364822b1266235c37c8509057d01a61fb8238805b025c04987650e8a07ec1e1838101d216f41fb83ef07ba000416083a11b2a343c28290b711ae24bc71580eb01521bc43648069005a02ec08a8dc902d61d9c1c386852c1500b63788d95029e0b0468b80651abe1a8c02382090df21bdc9d480ef08ce195c0f8802d100a00243f985e9224a25b2054c3a1058216f41ee83f700020f0c68780eb216e24bc3fb80a90e5a03e470f879502d61a8c08a806580ca195207cc1ed05ba27c2075c3c30a0a219c1198e5502f235a2054d0b7125e38ac3a283a115f61a0c1c1868b04624c0c0f682e505ba075a049c093041a0fdc0fd83c307de0f746ca80011a1e053c049809701f202a405281ed01d60bbc17893af1a9e099c10540eb8b7a0e841e1850511ae0b042be86c918ee24bc0b58e2b170a04541c180f70d0a1be437b85090cae0d8c5f7925321e60a8cb3440a980020f741f780f9012e16f41d081fb078614141fb8b3f1a1e365404980e9058208c407580a9031e07a2054c1a7015103ae1e1945f0da6221c364893701d502a646b88630f160e841b088771f1207b436486a9295a4dec5bf80a881d7535c075409383f6025c2de83c301260e04020804c80d30b4c1da8069015d03ce532873d0e8a1b3c749809d156503a61d0824325ea03cc1fb89d51d2e3d7c000809707ba02ec07480a481e70fdc1ee810081d3025c1fb83dd00021a5437496571ee60454a008117027a2bf462140bb9ee649d408a4097812e02ec05283f7000203a49328c1281d30fdc1ee800103a607ea05dc3dd07ee000405d81fa812f0f7404b83ef01d216dca2484971be903a60998e4c812f0fdc1ee80e901e61d8c00089c91316025c4c340f38ec604e409d83f707ba16bc0008497092a00c460987b703e6236a074c3dd000216dc70b84971e8e03a2078c03f13e503ae52e93d503bd02de05b804a805f00bc86840d98fa2064205bc02f21a2056c55b402f805e165c02540359cce02da017c597000246d404181b70c1a186406c8035230e00bc1ef80eb01e20d34add91d31e8a59a402840f1809a476c62440eb839e07ea017c61901b200ba071d35313c9036606c83e5239e009205bca8f016d03661b990d107fe059484983e50ec63c441b880f500a20cbc39d40cf81560942066c151035629dc42440cb8fb23c5a05ec0bd0c49030e1d38a80818303cc00340bb82622b4205bca9f15f21734578408387aa473a035cbf30bfe2fb202ac2091e5d012e00b87508093000482b4041802e57c43a84017802e46cc020804b03f607840248a6900560134b11806a809307ec00b82e500aa020c024804c8107020c057802b0082012c06140838082012c00b82e500aa040c52280830aa614c48fa8a87146e195c0fd8509090205bc47580ba80ab005c020804b00aa29b405280c1015e02dc0268041009607ec01580c383c2154c06140838082012c02a8a6d03c2005c2a9802b01061fac05281fb2366013406080af018750b435580c3146d030635b823503c2) (ReplayFast.packedGroup 6 0x44006800b05ca000c02590a723c21c8416e80af05ce004c02d8171272203c40fd401385ce0ba41fe808112b21c6c24640119c6e012a006c0030016012c05582e723ca00fa005c00300160ff438a870f2be2012c853942120b6070c089807a801705f4001d2a10016088404883dd07d6001c000802304920b4c171826904d6011c0018ae7001a05fc03280111e3a24246358057042e00cc0228c4b1aaa02d4074801317ca00545f984692b1100560b092dc802700cc555924d101a22ea008c003008e00340bf83eb0002008c17182d315ce002c12e826b04d20b94124809118960f7400383cf00ca3c7469b89090022355410480b501d2004c02a8bf317ca0824019804508b615747768801013100460df82a51d0d00361f5800100460b8c169800315ce011c005826b04d20b941248091189608841ee8007079e2d9c03280331e3a34dc5de8085014e203444588251062489c60a800d1a66004c6958011026a005402a8d1b08b63f4c22082090c7a3efc673405580aa13dc3774055822609ac4da40118aa64044238862d09e609ea001c0470016008c13482e505a6092400083eb0122312c11083dd000e0f3c0088f1d00062d9c5de8033010a29ec05384cb101a20944189227026e30542a9800d1a66004c80886ef26b2106413d401388fa03e2006c045042e367c6e18d25022234aa001c04504d209240838843105a20140068b4f1a26467c8a380030026132c02a8b6b00af0cfc1a3873a80ab154c10481ef1e6618f421c845508a62dea008c00b004609ac13483eb00aa015c008964680af0fac005802304d2000402a969d04d600446924055ab42011c005802304d2092404883eb000201545b38cb7021e486c7c2919e80ab01548558b5e80ab041c006c8451f12210c41680a7001a467a023c00b004609a4124800107d602446258c6d16ba039c02381a9108a3e24053921d010a3164ad08ba0808f0fac0008c6d0016008c1348b5d01ce00cc13582e305a609240488c4b07ba001c573806523c62e8404280a7101a3e2443c88450366011c0df8c7304120152023c3eb0002002c011826b05c60b4c57380651a6e0974743800107d602446258c6d0016008c1348b5d01ce092413582e305a62b9c0328ba1010a029c7c488450366203443c91e300660f74003804700ab200422a883506be0d94186858b180a05846514047842e082465582a518e5008e0058221079a03ac0fd809107d6015c0118c730412011c0008c6d00aa2d740738033079a312c0058ba10c2a34dc03087fd1f363e242f592eb093201ac999825500ce32ac378847908da328c55c87670cc501ae63691d10bfa329a033c10504aa14f4388870509c64cd41bc83952a5501860fd8057079a002c1ee83eb07c600040338ca1266632ac0308469194501860338ca104420444030909b0381019e233845f00ce32aa030c221020a4ccc175806119561c1425b84631929018630a822105d6033465088f106f1008e1f5800100ae31b402a8b5d01ce0f340488c4b00160f741f181bf23b60c1c01181a9108a211c7c4887906be085c6559333029a18bc1528ca1192a4c9425192eb1741008e00583eb07c60f347df94d723b60c1c00083dd2146015c636805516ba039c01980911896018410b835f1e5e21ec2f580891932008c8f186150a4e311c651402381ee008c27c8ae680c332ac05c86651a2d015e1e6800b01220fac00080e100ae018410b806b1f7e42ac0fd80b92b42345c3328cde817306fc63586151a6e18bc15282ab1d0d01ae04880570412085c03080e1079a015400583eb000235945b593331ac601ac6aa8bc5020e02144228f89257a18c46b0406b87d6024402b8209079a085c6b2800b044203dc175930f0171015e0708045079a015400083eb0122312c005822107ba001c02b947921ba0bacb2c80dd020a01ac0bf890923a200cc06881b30bfa2fda068cc4b108e21246cf92e101a231aa035c107108e21e41af83c7044d015e35880e1008a0f3402a800107d6024462583dd000e02d40778f1d01f60d7c7978879108e06a40bf890901d200cc02b925117e601ac234933318d503ee1ee83eb000e0c1c1e3825081df0ba405c40e1879a015400083eb0122312c005822101c203ae07b82eb0d6202e2070c00107d62d9c019800b01220f741f18f1d177a02140708d2501d6085c1048d3319ce06fc8ed8ee1029a346c96d8d1081d700041f58b6700663c740708d25177a0214022800b01220f7400380b5182a03ac69980ef08ca117c69585471a2103be01987fd1f124af43188d1081d700041f58d2516ce2ef478e80330122367c406932925d50386022800b044202441ee83eb000e0f8c000810526660bac6998217016a305402b8d2b200211a475a40cd88ce117c63580678c62325202ac3cd001603ac03383eb23c603bc000809118960f7400380551742038407d8ca11d8a3efc6398209019a3cbc8628307192a10cc56740cd8002155402b8c05268a0c34a02916880ab002c077809107d64d1407580011a6e03ecb4890ab00aa144c02b8c0a80ab5a448558cd701d61bc40008055060e336c33b8acf0932033207dd333023d0156b488ec521563efc65d867700a903be00083eb0122312c0058c6d079a03ac03380fb177a4d1465b8d37021e02448cf883300160fac1f1800101de)))) (q (q (ReplayFast.packedGroup 6 0x65470b81188027017402b807307f20fb49c5400980560134177804b03f600240d180130e8201a40528f1113ee4c144928927019a588c46b87f9015e020c0448193148a144405086048113385c8ba816b018627aa041c0a50096020c51b804f0bc2147470b8ba514c63faca598f7700f501a6009804d009646aca79802b074a07ec63f891d1c1e383402780d1003e28da009c04b002646ac70680c480270024026802b009607ec052806900260782034c1a30bc61d6c82c8ebb015e03140fc91430b8e05ac41f40098012003e02585d50b2e039403440098096013401581fb0012004c0f085e30eb6036482c820d015e1cfc00786cd28ce221444188ed11a62234a83820080270294015804d05de012c0fd85c90d921b4c10580131c2e12440b58291158602ba009c1fb0d9200ac05285c90da6082c2be892f1c560f0c02582ef018a1b0c009816b200e0a447f483a1001e02bc116820d05a609fc3aa912728c9004e71980c48013012c052802b009a0bbc0fd8741074a27dc63f9623124a02bc46b80cd001217840278a371c66029402585e1148a439432b804f146e00ac0b580c313d63a0ca54807b00261f3a004c04d03f600ac05289f7019a0e9463f892311a6249446b88ed2c4602bc352874100960bbc2d8816b01861fec81389eb0d160ef416980ad0112002407280d50ec6298c446857914da45cc6ab40cd809a00ac0fd9623015e509402540b5815e0b141054073846a02d403580cd00e5035616986ed1c2e4e140ba405f83fe01e470591310892017c15c889e80d34a442d8402382d201a2008c6f10021004e3788022801b003400940bd817a004a065c0cb0025034e0d7801280f301e400940d18de206c2066c123002503260698012818f4d7c00940c58de2032200ec01d002502e616c80128017002c00940b5950e004a055d02f002502a66278012814f1bc432440a38e3e004a04dcad500250266538801281233f54009408d9a02004a045cc0300250226378823a810b3c9c00940838de24cc2040c6f128f101ee378957a80e747d4009406fa5ea004a035d40d002501a69b3801280cf1bc489b40618fce004a02fc71500250176370801280b71b7c00940578d6e004a024c6b10025011e3f58012808b14e400940358e46004a018c73d0e822842008c031002202ba018ce250eba39b437583cb07ee0fcc01a8f45270a4e543ae941f02e257d403a813d0379008e34d86951d2a3acca52914527390046011804507ee3c241e58023008a0fdc85380470f6205c40b980312a721f5c05483fd050a4d0c000801302be07ec05280d5018a06c4008961e808f008c02283f71c6d00fe5cf8c908047004c0228047236a0fe401f82c50fae418c71b83cb07f2429c1ff87d70046461c0f2804d003203fa023c3d5002600fc02287d7050a1d74023804924b21f1434e82fd072e0e7c0588fe1018e42bc04580a501da0a3c0468529176501261428013007e011c16280450fae01247a8875d1fc20eb405181fb00ae50743dd8aa71551015e7a883ad003207ec0518fe100ae178c5538534808f07ec009803f008e0b1402287d709da01568da801980320292023c013007e0b1402287d7050a1d74023913300ae395c56580a50a2a06b2023c71724b2401201fc045050a07ec02380550f7200fc5c987b500af1794802403f8f721f5c1fc83ff20c600fa011c02329a9015602380450fae01541fc906307960ffc01f4055808e07ec142875d18be31e477f9004808f07ec0228285008e01541ea82fd274e02c409540558eba07ec02d908505fa01143dc804722e60a141b7804d2c3e015410c805680b70bf402287b903f6011c8b982850eba46d4011804d00920fcc02a8d3500af30ac6068185171101563ae941d016101262018e370bc6557a023d1730fae3c441fc906302ae0f2c1ff883b214e3b4c8c381e515120132022d1b50eba3c7c0418013009e011401482c50359011601082fa804f08f4013400d8b42003201cc19b00e500d61eb812c80670f1431c4017802e190a013c0272885008e3ae90848027004c0fd80c72be213840f68a69014a01344fb90db0055004e009804b004653cc9b6838104c646d445e8e6714d207b4532873d0e8a00cc3d5892f0fee01bc00a921880671b543678ac7270e2bba011c04b29e600d413191b514d207b40fd804d26a601ba009c0a50026006e131804a8027006c1e7801314ca1d74a0e81ed0136292a00dca4b009a006c0fd81ed0b86012c8da8a6901c602ba00dca4b03f607b42e1804b236a0bf49c38e2514d2435c52e83a101e500561d4804c80271f4402e40118006429c005821b241224e46d7848c80170b94173800100160fbc01083f712d2004438887051096004c30f81090c3e049c03481d88027002c01082e7000225a4008884b0a561c1438882dd0006004c0aa80d719e207ea009c00b004225a42a6400d8a6e0042005c00b00fa0ba401c400b801620a409c800c8017002c001800d05ba07ec70b80488017006c001800d002603f400582e505ba0004057805f002a25240fd8c25049a0f1453e40158006003400982dd015e002c02682e507fa005200dc00d01fa002c3f5875e802b3a140038059049a429c8f081210181004e3ea8fb680231fac312400d85d2000c000804b0e42003400d87eb0c4a021c29b8370801b) (ReplayFast.packedGroup 6 0x440fd816f009e00247a28fef258e00340dc403780360134013804b002207ec8da8009000e093401b8087214e033c5a68cfb018100de013811c8037009c00d402b8026002411c4027a1b6004a011c03713cd0026004802304c600aa011c00907020102004c009236a00fc00480110456009c01180af0d9a0114028809700aa014c4f34055801200440288097008a008c05786cd007e009c115803700a701549814051804602bc026803f004e31fc48e8e0f008a1fa4052951703f5011601180af0d9a013401f802718fe249446b8863001200444f582c5273658dc32b81c9008a1fa49ed80a5295a28da022c023015e013401f802718fe249446b8009002227ac9cd8657012e399c0278fe3146d008e004801100a2009c0228097079200fc029804f146e1aec00791ab0736122c30994730045014e115804d18fe249400483c9002229b437681a1270e298a028c0090792009c02686c9047e00fc63f891d1c1e249446b822b1ea6014402987e9014a539486d82de80a7004404b8a5f00aa3d22028c009007e009c11586c902924c0a013c045041a002400881e1000a025c0288053047e0f2401383f7271d014e32b8009002207843a2822b015e02d40944051801200440f08045041a001404b820b00a2014ca3480558b7a003a029c0af001200440f0893310ce07ec1e290ad11f225dc0fc4051808a002400881e122620012022d1c1001100fe004801107420144029824d008a00fc1028097014a539449988671c4a082c0578121271a23e2029d1b50011014686d8008808b01341d4800900220114026874100121fa405282df00aa3b42022d1b500a6025a01fc009078e0e8400490a71c32399c007817302e203143078428804f00241e48e231e321b9c853811b00c6399c062402380ae399c02580230736011c00640238b7a013c02591b5045600441cd8039001a3aa40268023029603440628a3713b61b2caff4023809638940258ea9009a07ec0088cfd047e46d41d083f7057635ec15a86c5227a079c0119309004e01d405387ab215e01ec01f4043858a51344f5400d83f600e43128597009600340148e6702e63d1c00180ba801b00e40218625009600340324043809607ec8da80390c4a0b0493a914d00a60b14057823f07924e3c0338cad242606045f44039802607ec01c82c10c1e4d3c30891b5002e453402982c5015e0f2402883391ee500e6021860f0c1200e2021c0130a12010c8e78e6721b6005467e91b50b7a08ac02780710075010e30780030051005e00a801f001e175400b4015808e005402f800d801e010c0058e6702ce16d4006807700ea01140dd9005229a02e401a83c900f23a4200ac00b008e003c00a86110c1a022c2da82630889005600780910016011c2ea8e67078e0054205406583f60f1c05d405d80621e5200fc047003e003c0fd85d51cce0174034862500ca01147f68f732abe002c2054069801e007c30880bc80bf003c07a816680bb003c2ea94f3009646d479e8263071a0934003401f801e1824306860b03f61754733801f00ba017c05d80651fde02aa032c1d50095017e007801f0baa015e1e4804a803f003c304860d0c1607ec005808b00ae007c05d40579cce40142da401f801e175408e401583f60634aaf8114801f00540078545016e0df200ac2630a8a015c00794d5016e1532007c5450096015c73381c503f6017c0078669002a0e3402540158a66007c02f86690096023c00a8ec70a8e16bc34b81db0c750056035805f0cd214cc025808f02e62e540328e67009e3c2c0e881ad002a031200fc05f001e0194733861d00d2000c00f806ba36a012a00fcc79172a19a49c9801f04a6013c0d6406987c2187a032c1fb008e185402fc05724ca187430f80471cce015c857807500fa3c2c99e401f96ae2a6c0c18187168d003e007801e80871a5c032804280b300c43c940579cb2004a021cfd9011500e61d990b30011003e0078039172e061c630401f803e2a2a01ece8529aa4532016c00b008e01fa013c933125e23b43fb8c7f04bd008e5268205197e294200fd663178d004e0208008801f00e40c4819d17210026004804b00e600ac0268009001e004c063804b03f6007c05289f714da00f42f08a45004602bc7a5803a8047012c01e85e10b7a0024063804d03f600ac0078013003e02944fb8a6d1302002c1d2874105de01743b183cd0046009c02c81d9008627ac050805f0806249449189270d5a08c40618ae514c60d645a6886311a61fe418a816d02f600b43a3876b1d1e54849348604807b012c3b1809e8027012c009801f8baa165c06940138096004c0348013014a031c106802b05de012c0fd81e10b920f0c5ed90b70ec6082c499887f004602bc148816b1c2e07e4785906903ed004e05280c7041a00ac02581fb0bc2178c0f08bdb0ec6082c0098023015d004e0f081fb03f2007c499887f014a16f4177806a801f0024063802b009a0bbc02581fb00ae083400780a5007a16f42f085e303f2078400f8bdb1266082c43f8013015e01ae148906902d601b201ec069014a083417781e10b922f6c1058013015e00f41484013800201ac009405780961514004804b00ae01ce2f180698eb6021202bc04d03f600ac05289f700020e943a081a300120bbc025809d146e16e44d780af002627ac0618ae502d6)) (q (ReplayFast.packedGroup 5 0x7ec2e490b7126a21043fc849100b6004c30186070942129428485b5012a05ac0cf80bf078e140404c8b74800f00040374005804e012c00287a90002001c1d08009014a0f1c0164009804e012c8da8001018e002401381a3000e012c1318027000a2e8c0fd85c90bd6013401883a900322a9c8224009800e0e84013804b197a0004003800b000a07ec1d080270096545c06d893111a60004003801100120184013804b06b2098c02680310752277cafe89e68013000400583a1004e012c1e38408800f00140fd8015014a1724004802700960004131804d0092001a00ac001002d0026013804b000200540044011804e01aa004c0270096002400191b513cd002600281fb014a1724013804b0eca1d1439e91b5154e00644ef879711c224743018e0f22be00cc8e289e2800f07ec002800126a6032c0574005800201bc0028001000e01848464007800a38345228545014a29b439e80071e1628dc11186ab1fca142c49288ab095610742a4857f298207ea003ca6d0e7a00142a28e0d148a02942de8007034600ec1118fe50a1653b2003c00503f629b439e85451c1a29140528007091628dc11186ab1fca142c0044007800a15145368e0d148a02942da8011000e00ec0fd873d00025304ab08f4b0afe0324057823f17fa1532008c00503f629b439e85451c1a29140528509013a28dc11186ab1fca0026a6089250afe22aca408548800f00147068a450a8a029400480070142347a004c00503f629b439e85451c1a29140528001001626044bf81a5034e002404e8a37044653047a58d7d1be6162c7ff4009800a15147068a45014a001e285803a800b0004005804b14a207ec00191b514da33f44f5873d0d5a001c00280a50b86160c8df907b0cae249c3fc86010a12028c04d85af009202a2002c0030009001e0508001003d0016007804b04c63cf402583c70002011c0058039001a00f401a81b5005e00940db95bb0331000e0638001804e012c00080a500060b7ca72892f0fee00ac8da8005000e0064718826300990016013804b0056000c8e38004800f000c00080a529ca24bc3fb85c1004e012c8da822b1bd2016475480228007009c025801103c21a945288001014a002411c8263236a33f40fd8a6d049a02842e18583000e1ffc48880210de600a2000ce67004e012c0088009005633f48da822b03f605bc00d8037074200040148003047e0f2401f86c90f5624bc3fb805d271e001201fc027009600440279037146d000e013804b236a08ac00880af0046010c05a400183f6009c02591b50012000c00082fd012600fc058808101bd00fe1428001006e0fbc00180270096) (q (ReplayFast.packedGroup 3 0xe00981fb000a001c0f08001000608343a2800903f2002c0078047002205ac00681a3262a4c4c04880ae80233cf4009400b814a002c002800703c2000c106874503f600240fc85d10daa1ecc499887f0026000411f8091011a02fc7e781f6801702940018007000a0784106874503f600240fc85d10daa1ecc499887f015e41a40594009800a004c0008009003a0812004ce670aa6001c00481a319b2001400381e103f6399c05285c90006083485b893111a6004c1e380130002002c73380a50922016c131804d0e7e57f41ac840300920e4a004c005002202740fb80010016000c1068e67014a160c2a9800703c2) (ReplayFast.packedGroup 0 0x8005000e07840fd801300060f1405780490195)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33618 : (runProg 6 (evenMask 217) (s33618,get4 s33618 0) p33618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h64 h78 h79 h91 h96 h106 h109 h110 h114
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R (R Z4783 u14 14) u78 78),Z966,Z966⟩,⟨(R u96 Z1652 96),Z7044,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2475 u64 64),(R (R Z7850 u64 64) u110 110),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3591,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1127,(R Z4972 u79 79),Z1127,Z1127⟩,⟨(R u53 Z1874 53),(R Z7247 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2717⟩,⟨⟨(R u68 Z377 68),Z3827,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5989,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2026,Z7450,Z2026,Z2026⟩,Z2893⟩,⟨⟨Z711,(R (R Z4047 u14 14) u78 78),Z711,Z711⟩,⟨Z1447,(R (R Z6880 u64 64) u110 110),Z1447,Z1447⟩,⟨Z2247,(R Z7677 u64 64),Z2247,Z2247⟩,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R Z4822 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1736 u42 42) u50 50),Z7093,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R Z2504 u110 110)⟩,⟨⟨Z225,Z3647,Z225,Z225⟩,⟨Z1160,Z5059,Z1160,Z1160⟩,⟨Z1935,(R Z7282 u64 64),Z1935,Z1935⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z464 u42 42),Z3875,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1326,Z6469,Z1326,Z1326⟩,⟨Z2056,Z7476,Z2056,Z2056⟩,Z2909⟩,⟨⟨Z730,Z4268,Z730,Z730⟩,⟨Z1500,(R Z6916 u64 64),Z1500,Z1500⟩,⟨(R u106 Z2279 106),(R Z7731 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3465,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4856 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1789,(R Z7136 u64 64),Z1789,Z1789⟩,Z2634⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,⟨Z1182,Z5197,Z1182,Z1182⟩,⟨(R Z1972 u110 110),Z7340,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1379 91),(R Z6657 u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2080,Z7516,Z2080,Z2080⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4737 u14 14) u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,(R Z6958 u64 64),Z1568,Z1568⟩,⟨Z2407,Z7784,Z2407,Z2407⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3506,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1107,(R (R Z4896 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u4 Z1833 4),Z7193,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2690 u50 50)⟩,⟨⟨(R u4 Z339 4),Z3759,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),Z5571,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2004,Z7399,Z2004,Z2004⟩,(R u117 Z2836 117)⟩,⟨⟨(R u68 Z587 68),(R (R Z4007 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1417 u27 27) u32 32),Z6781,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2207,(R Z7611 u64 64),Z2207,Z2207⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u114 Z905 114),(R (R Z4761 u14 14) u78 78),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u96 Z1636 96),(R Z7008 u64 64),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u109 Z2438 109),(R Z7826 u64 64),(R u109 Z2438 109),(R u109 Z2438 109)⟩,(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z4790 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u96 Z1656 96),Z7062,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2485⟩,⟨⟨(R u1 Z181 1),Z3613,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1132,(R Z4995 u79 79),Z1132,Z1132⟩,⟨(R u117 Z1903 117),Z7259,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2728 53)⟩,⟨⟨Z387,Z3831,Z387,Z387⟩,⟨Z1289,Z6077,Z1289,Z1289⟩,⟨Z2030,(R Z7457 u110 110),Z2030,Z2030⟩,Z2897⟩,⟨⟨Z715,(R Z4060 u79 79),Z715,Z715⟩,⟨Z1472,Z6889,Z1472,Z1472⟩,⟨Z2252,(R Z7686 u64 64),Z2252,Z2252⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z4838 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u114 Z1744 114),Z7108,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u57 (R u53 Z2524 53) 57)⟩,⟨⟨(R Z250 u14 14),Z3672,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1165,Z5081,Z1165,Z1165⟩,⟨Z1944,(R Z7291 u64 64),Z1944,Z1944⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z487 u78 78),Z3879,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1339 u122 122),Z6509,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2062,Z7480,Z2062,Z2062⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4380,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1518,Z6929,Z1518,Z1518⟩,⟨(R u106 Z2284 106),Z7754,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3472,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z4871 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1805,(R Z7171 u64 64),Z1805,Z1805⟩,Z2646⟩,⟨⟨Z303,Z3727,Z303,Z303⟩,⟨Z1192,Z5294,Z1192,Z1192⟩,⟨(R Z1976 u110 110),(R Z7361 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z557 4),(R (R Z3982 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1386 91),Z6716,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z7525,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,(R u57 Z3002 57)⟩,⟨⟨Z864,(R (R (R Z4744 u14 14) u78 78) u79 79),Z864,Z864⟩,⟨(R u96 Z1581 96),Z6972,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2411,(R Z7790 u64 64),Z2411,Z2411⟩,Z3292⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3548,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,(R (R Z4900 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u4 Z1838 4),Z7199,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u114 Z2696 114)⟩,⟨⟨(R u4 Z346 4),Z3784,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1228 96),Z5721,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2009,Z7423,Z2009,Z2009⟩,(R u117 Z2846 117)⟩,⟨⟨Z595,(R (R Z4016 u14 14) u78 78),Z595,Z595⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6805 u64 64),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2221,Z7634,Z2221,Z2221⟩,(R Z3073 u64 64)⟩,⟨⟨Z924,(R (R Z4766 u14 14) u78 78),Z924,Z924⟩,⟨(R u96 Z1640 96),(R Z7023 u110 110),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2452 u79 79),(R Z7832 u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩,(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3378,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z4796 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u1 Z1663 1),Z7076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2489⟩,⟨⟨(R u65 Z206 65),Z3633,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R Z5022 u79 79),Z1141,Z1141⟩,⟨(R u117 (R u109 Z1911 109) 117),Z7263,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z415 65),Z3859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,Z6209,Z1305,Z1305⟩,⟨Z2038,(R Z7467 u64 64),Z2038,Z2038⟩,Z2901⟩,⟨⟨Z719,(R Z4096 u79 79),Z719,Z719⟩,⟨Z1479,Z6902,Z1479,Z1479⟩,⟨(R Z2266 u42 42),(R Z7693 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3177⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z4845 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z7119,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,(R u114 Z2602 114)⟩,⟨⟨Z264,Z3683,Z264,Z264⟩,⟨Z1172,Z5114,Z1172,Z1172⟩,⟨Z1951,Z7301,Z1951,Z1951⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R Z514 u27 27),Z3883,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1370 91),Z6545,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2070,(R Z7487 u64 64),Z2070,Z2070⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z783 u32 32),Z4536,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1531,Z6937,Z1531,Z1531⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7762 u64 64),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R (R Z4875 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1815,Z7179,Z1815,Z1815⟩,(R Z2661 u113 113)⟩,⟨⟨Z323,Z3742,Z323,Z323⟩,⟨(R Z1207 u32 32),Z5399,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1984,(R Z7369 u64 64),Z1984,Z1984⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z564 4),(R (R Z3987 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1390 91),Z6734,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z7556 u64 64),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z888 u50 50),(R (R (R Z4749 u14 14) u78 78) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1588 96),(R Z6991 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2421,(R Z7796 u64 64),Z2421,Z2421⟩,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3568,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R Z4905 u79 79),Z1119,Z1119⟩,⟨(R u68 Z1854 68),(R Z7214 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2701⟩,⟨⟨(R u4 Z353 4),Z3799,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),Z5749,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2013,Z7432,Z2013,Z2013⟩,Z2859⟩,⟨⟨(R u109 Z644 109),(R (R Z4036 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6838 u64 64),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2225,Z7654,Z2225,Z2225⟩,Z3084⟩,⟨⟨(R Z942 u27 27),(R (R Z4772 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1644 96),Z7028,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2458,(R Z7837 u110 110),Z2458,Z2458⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z4815 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1698 65),Z7084,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2499⟩,⟨⟨(R u65 Z213 65),Z3641,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R Z5038 u79 79),Z1153,Z1153⟩,⟨Z1924,(R Z7277 u64 64),Z1924,Z1924⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z6361,Z1317,Z1317⟩,⟨Z2047,Z7472,Z2047,Z2047⟩,Z2905⟩,⟨⟨Z723,(R Z4116 u79 79),Z723,Z723⟩,⟨(R Z1496 u125 125),Z6911,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u106 Z2270 106),Z7720,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3441,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4850 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1773,Z7128,Z1773,Z1773⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨⟨Z277,Z3690,Z277,Z277⟩,⟨Z1178,Z5177,Z1178,Z1178⟩,⟨Z1963,(R Z7319 u64 64),Z1963,Z1963⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u91 Z529 91),(R (R Z3894 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1375 91),Z6561,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2076,Z7503,Z2076,Z2076⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4724,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1541 96),Z6943,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2362,(R Z7778 u110 110),Z2362,Z2362⟩,Z3247⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3500,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1100,(R (R Z4887 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1825 4),(R Z7187 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2671⟩,⟨⟨(R Z332 u79 79),Z3753,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1215,Z5530,Z1215,Z1215⟩,⟨Z1998,(R Z7388 u110 110),Z1998,Z1998⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z580 68),(R (R Z3996 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,Z6758,Z1394,Z1394⟩,⟨Z2194,(R Z7577 u64 64),Z2194,Z2194⟩,(R u121 Z3036 121)⟩,⟨⟨(R u114 Z897 114),(R (R Z4754 u14 14) u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u91 Z1597 91),Z7004,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u109 Z2430 109),(R Z7819 u110 110),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3301⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3583,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,(R Z4919 u79 79),Z1123,Z1123⟩,⟨(R u68 Z1862 68),Z7235,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u114 Z2706 114)⟩,⟨⟨(R u68 Z367 68),Z3806,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z5813,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2021,(R Z7443 u64 64),Z2021,Z2021⟩,(R Z2883 u64 64)⟩,⟨⟨Z707,(R (R Z4041 u14 14) u78 78),Z707,Z707⟩,⟨(R u96 Z1432 96),(R Z6862 u64 64),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2238 u105 105),(R Z7672 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3096⟩,⟨⟨(R u91 Z954 91),(R (R Z4779 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u96 Z1648 96),(R Z7035 u64 64),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2465,(R Z7842 u64 64),Z2465,Z2465⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R (R Z4785 u14 14) u78 78),Z970,Z970⟩,⟨(R u96 Z1653 96),Z7047,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2477 u64 64),(R (R Z7851 u64 64) u110 110),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z175,Z3593,Z175,Z175⟩,⟨Z1128,(R Z4975 u79 79),Z1128,Z1128⟩,⟨(R u53 Z1877 53),(R Z7253 u110 110),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2721 53)⟩,⟨⟨(R u68 Z378 68),Z3828,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),Z6005,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2027,(R Z7452 u64 64),Z2027,Z2027⟩,Z2894⟩,⟨⟨Z712,(R (R Z4048 u14 14) u78 78),Z712,Z712⟩,⟨Z1469,(R Z6882 u64 64),Z1469,Z1469⟩,⟨Z2248,(R Z7678 u110 110),Z2248,Z2248⟩,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R Z4823 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z7094 u64 64),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,Z2505⟩,⟨⟨Z228,Z3649,Z228,Z228⟩,⟨Z1161,Z5061,Z1161,Z1161⟩,⟨Z1937,(R Z7286 u64 64),Z1937,Z1937⟩,Z2753⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3876,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1328,(R Z6489 u64 64),Z1328,Z1328⟩,⟨Z2057,Z7477,Z2057,Z2057⟩,Z2910⟩,⟨⟨Z758,Z4272,Z758,Z758⟩,⟨Z1505,Z6917,Z1505,Z1505⟩,⟨(R u106 Z2280 106),(R Z7740 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3469,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4857 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1791,Z7139,Z1791,Z1791⟩,Z2635⟩,⟨⟨Z296,Z3721,Z296,Z296⟩,⟨Z1183,Z5233,Z1183,Z1183⟩,⟨Z1973,(R Z7342 u64 64),Z1973,Z1973⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z551 4),(R (R Z3977 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1381 91),Z6661,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2081,(R Z7518 u110 110),Z2081,Z2081⟩,Z2999⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4739 u14 14) u78 78) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1569,Z6961,Z1569,Z1569⟩,⟨Z2408,(R Z7786 u64 64),Z2408,Z2408⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,(R (R Z4897 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u4 Z1834 4),Z7196,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2691⟩,⟨⟨(R u4 Z340 4),Z3761,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),Z5583,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2005,Z7405,Z2005,Z2005⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z589 68),(R (R Z4008 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u27 27),Z6787,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2210,(R Z7622 u64 64),Z2210,Z2210⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u114 Z908 114),(R (R Z4763 u14 14) u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u96 Z1637 96),(R Z7015 u64 64),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2439 109),(R Z7827 u110 110),(R u109 Z2439 109),(R u109 Z2439 109)⟩,(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z4792 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u96 Z1657 96),(R Z7067 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2486⟩,⟨⟨(R u1 Z182 1),Z3620,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1134,(R Z5003 u79 79),Z1134,Z1134⟩,⟨(R u117 (R u109 Z1905 109) 117),Z7260,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u1 Z389 1),Z3837,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,Z6093,Z1299,Z1299⟩,⟨Z2032,Z7458,Z2032,Z2032⟩,Z2898⟩,⟨⟨Z716,(R Z4076 u79 79),Z716,Z716⟩,⟨Z1473,Z6892,Z1473,Z1473⟩,⟨Z2259,(R Z7687 u64 64),Z2259,Z2259⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z4840 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z7109,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,(R u57 (R u53 Z2525 53) 57)⟩,⟨⟨Z251,Z3675,Z251,Z251⟩,⟨Z1166,Z5087,Z1166,Z1166⟩,⟨Z1945,(R Z7292 u64 64),Z1945,Z1945⟩,(R u53 Z2761 53)⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,⟨(R Z1340 u122 122),Z6533,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2064,(R Z7482 u64 64),Z2064,Z2064⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z780 u14 14),Z4412,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u96 Z1527 96),(R Z6931 u64 64),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2293,(R Z7755 u110 110),Z2293,Z2293⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3475,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R (R Z4872 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1808,(R Z7172 u64 64),Z1808,Z1808⟩,Z2647⟩,⟨⟨Z304,Z3729,Z304,Z304⟩,⟨Z1195,Z5296,Z1195,Z1195⟩,⟨Z1977,Z7364,Z1977,Z1977⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z560 4),(R (R Z3984 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1387 91),Z6725,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z7527 u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,(R u57 Z3010 57)⟩,⟨⟨Z875,(R (R (R Z4746 u14 14) u78 78) u79 79),Z875,Z875⟩,⟨(R u96 Z1583 96),Z6973,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2418,(R Z7791 u110 110),Z2418,Z2418⟩,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3550,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,(R (R Z4901 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u68 Z1848 68),Z7200,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2697⟩,⟨⟨(R u4 Z347 4),Z3787,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,Z5734,Z1231,Z1231⟩,⟨Z2010,Z7425,Z2010,Z2010⟩,(R u117 Z2847 117)⟩,⟨⟨Z599,(R (R Z4024 u14 14) u78 78),Z599,Z599⟩,⟨(R u91 Z1422 91),(R Z6817 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2222,Z7640,Z2222,Z2222⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z938 u27 27),(R (R Z4767 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1641 96),Z7024,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2454,(R Z7833 u110 110),Z2454,Z2454⟩,(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z4797 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u1 Z1674 1),Z7080,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2490⟩,⟨⟨(R u65 Z207 65),Z3635,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1143,(R Z5025 u79 79),Z1143,Z1143⟩,⟨(R u117 Z1913 117),(R Z7264 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z418 65),Z3860,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1307,Z6253,Z1307,Z1307⟩,⟨Z2041,Z7468,Z2041,Z2041⟩,Z2902⟩,⟨⟨Z720,(R Z4104 u79 79),Z720,Z720⟩,⟨Z1481,Z6905,Z1481,Z1481⟩,⟨Z2267,(R Z7696 u64 64),Z2267,Z2267⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3427,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4846 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z7122,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,(R u114 Z2605 114)⟩,⟨⟨Z270,Z3684,Z270,Z270⟩,⟨Z1175,Z5134,Z1175,Z1175⟩,⟨Z1954,Z7302,Z1954,Z1954⟩,(R u117 Z2781 117)⟩,⟨⟨Z515,Z3884,Z515,Z515⟩,⟨(R u91 Z1372 91),Z6549,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2071,(R Z7488 u64 64),Z2071,Z2071⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4544,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1533,Z6940,Z1533,Z1533⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z7765 u64 64) u110 110),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3237⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3495,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1090,(R (R Z4884 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1816,Z7182,Z1816,Z1816⟩,(R Z2663 u113 113)⟩,⟨⟨(R Z328 u79 79),Z3743,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1210 96),Z5401,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1986,Z7383,Z1986,Z1986⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z566 4),(R (R Z3988 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1391 91),Z6742,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2189,(R Z7557 u110 110),Z2189,Z2189⟩,(R u121 Z3027 121)⟩,⟨⟨Z892,(R (R (R Z4750 u14 14) u78 78) u79 79),Z892,Z892⟩,⟨(R u91 Z1590 91),Z6998,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2423 u45 45),(R Z7807 u64 64),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3570,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1120,(R Z4907 u79 79),Z1120,Z1120⟩,⟨(R u68 Z1857 68),(R Z7226 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u114 Z2703 114)⟩,⟨⟨(R u68 Z361 68),Z3800,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),Z5798,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2014,(R Z7433 u64 64),Z2014,Z2014⟩,Z2878⟩,⟨⟨(R u109 Z645 109),(R (R Z4037 u14 14) u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6847 u64 64),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2233,Z7657,Z2233,Z2233⟩,Z3085⟩,⟨⟨(R u91 Z945 91),(R (R Z4773 u14 14) u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u96 Z1645 96),(R Z7030 u64 64),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2459,(R Z7838 u110 110),Z2459,Z2459⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z4817 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7086,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2501 u110 110)⟩,⟨⟨(R u65 Z214 65),Z3642,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R Z5040 u79 79),Z1155,Z1155⟩,⟨Z1926,Z7278,Z1926,Z1926⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,Z6377,Z1319,Z1319⟩,⟨Z2052,(R Z7473 u64 64),Z2052,Z2052⟩,Z2906⟩,⟨⟨Z724,Z4192,Z724,Z724⟩,⟨(R Z1497 u125 125),(R Z6913 u110 110),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u106 Z2271 106),(R Z7726 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3183⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3445,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4852 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1782,Z7131,Z1782,Z1782⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨⟨(R Z279 u78 78),Z3691,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1179,Z5192,Z1179,Z1179⟩,⟨Z1966,(R Z7331 u64 64),Z1966,Z1966⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u91 Z535 91),Z3910,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1376 91),(R Z6565 u64 64),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2077,(R Z7511 u64 64),Z2077,Z2077⟩,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4733 u14 14) u78 78) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1551 u78 78),Z6944,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u45 45),(R Z7781 u64 64),(R (R (R Z2370 u14 14) u42 42) u45 45),(R (R (R Z2370 u14 14) u42 42) u45 45)⟩,Z3254⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3501,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1101,(R (R Z4888 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u4 Z1827 4),Z7190,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2675⟩,⟨⟨(R Z333 u79 79),Z3754,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1216 96),Z5538,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2001,(R Z7391 u64 64),Z2001,Z2001⟩,(R u117 Z2833 117)⟩,⟨⟨(R u68 Z581 68),(R (R Z4003 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,Z6761,Z1409,Z1409⟩,⟨Z2196,(R Z7587 u64 64),Z2196,Z2196⟩,(R u121 Z3037 121)⟩,⟨⟨(R u114 Z899 114),(R (R Z4756 u14 14) u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1633 96),(R Z7005 u110 110),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2432,Z7820,Z2432,Z2432⟩,Z3302⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3585,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,(R Z4935 u79 79),Z1124,Z1124⟩,⟨(R u68 Z1863 68),(R Z7237 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u114 Z2707 114)⟩,⟨⟨(R u68 Z371 68),Z3808,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z5849,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2023,Z7447,Z2023,Z2023⟩,Z2890⟩,⟨⟨Z708,(R (R Z4043 u14 14) u78 78),Z708,Z708⟩,⟨(R u96 Z1433 96),(R Z6868 u64 64),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2239 u105 105),Z7673,(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3097⟩,⟨⟨Z956,(R (R Z4780 u14 14) u78 78),Z956,Z956⟩,⟨(R u96 Z1649 96),(R Z7036 u64 64),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2467,(R Z7843 u110 110),Z2467,Z2467⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R (R Z4787 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u96 Z1654 96),(R Z7052 u64 64),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2478 u64 64),(R Z7852 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3594,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,(R Z4977 u79 79),Z1129,Z1129⟩,⟨(R u53 Z1881 53),Z7254,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u68 Z379 68),Z3829,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z6053,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2028,Z7455,Z2028,Z2028⟩,Z2895⟩,⟨⟨Z713,(R Z4052 u79 79),Z713,Z713⟩,⟨Z1470,(R Z6883 u64 64),Z1470,Z1470⟩,⟨Z2249,(R Z7681 u64 64),Z2249,Z2249⟩,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z4824 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1738 u42 42) u50 50),Z7098,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,(R Z2506 u110 110)⟩,⟨⟨Z238,Z3651,Z238,Z238⟩,⟨Z1162,Z5071,Z1162,Z1162⟩,⟨Z1939,(R Z7287 u110 110),Z1939,Z1939⟩,(R u53 Z2755 53)⟩,⟨⟨(R u106 Z476 106),Z3877,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1336 u122 122),(R Z6491 u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2058,(R Z7478 u64 64),Z2058,Z2058⟩,Z2911⟩,⟨⟨Z765,Z4304,Z765,Z765⟩,⟨Z1507,Z6923,Z1507,Z1507⟩,⟨(R u106 Z2281 106),(R Z7747 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3470,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4858 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1802,(R Z7144 u64 64),Z1802,Z1802⟩,Z2639⟩,⟨⟨Z301,Z3725,Z301,Z301⟩,⟨Z1186,Z5259,Z1186,Z1186⟩,⟨(R Z1974 u110 110),(R Z7352 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2806⟩,⟨⟨(R u4 Z554 4),(R (R Z3979 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1384 91),(R Z6669 u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2082,(R Z7521 u64 64),Z2082,Z2082⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4740 u14 14) u78 78) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1573,(R Z6970 u64 64),Z1573,Z1573⟩,⟨Z2409,(R Z7787 u110 110),Z2409,Z2409⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3534,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1110,(R (R Z4898 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u4 Z1836 4),Z7197,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u114 Z2693 114)⟩,⟨⟨(R u4 Z341 4),Z3762,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),Z5586,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2007,(R Z7410 u64 64),Z2007,Z2007⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z590 68),(R (R Z4013 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6790,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2212,(R Z7632 u64 64),Z2212,Z2212⟩,Z3052⟩,⟨⟨Z911,(R (R Z4764 u14 14) u78 78),Z911,Z911⟩,⟨(R u96 Z1638 96),(R Z7021 u64 64),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2441 109),(R (R Z7829 u64 64) u110 110),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z4794 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u96 Z1658 96),Z7070,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2487⟩,⟨⟨(R u1 Z186 1),Z3627,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R Z5005 u79 79),Z1135,Z1135⟩,⟨(R u117 Z1907 117),(R Z7261 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,Z6129,Z1300,Z1300⟩,⟨Z2033,Z7459,Z2033,Z2033⟩,Z2899⟩,⟨⟨Z717,(R Z4080 u79 79),Z717,Z717⟩,⟨Z1476,(R Z6900 u64 64),Z1476,Z1476⟩,⟨Z2261,Z7688,Z2261,Z2261⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4842 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u106 Z1749 106),Z7112,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u114 Z2598 114)⟩,⟨⟨(R Z254 u14 14),Z3680,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1167,Z5103,Z1167,Z1167⟩,⟨Z1947,Z7295,Z1947,Z1947⟩,(R u53 Z2762 53)⟩,⟨⟨Z500,Z3881,Z500,Z500⟩,⟨(R u91 Z1368 91),Z6537,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2066,(R Z7483 u110 110),Z2066,Z2066⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4472,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u96 Z1528 96),Z6934,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u109 Z2336 109),(R Z7758 u64 64),(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3488,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1084,(R (R Z4873 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1813,Z7173,Z1813,Z1813⟩,Z2649⟩,⟨⟨Z307,Z3730,Z307,Z307⟩,⟨Z1198,Z5333,Z1198,Z1198⟩,⟨Z1978,Z7365,Z1978,Z1978⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z561 4),(R (R Z3985 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),Z6728,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R Z7530 u64 64),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,(R u57 Z3011 57)⟩,⟨⟨Z885,(R (R (R Z4747 u14 14) u78 78) u79 79),Z885,Z885⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6979,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2419,(R (R Z7793 u64 64) u110 110),Z2419,Z2419⟩,Z3295⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3563,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R (R Z4902 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1851 68),(R Z7201 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2698⟩,⟨⟨(R u4 Z351 4),Z3789,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,Z5737,Z1235,Z1235⟩,⟨Z2011,Z7428,Z2011,Z2011⟩,(R u117 Z2848 117)⟩,⟨⟨Z611,(R (R Z4029 u14 14) u78 78),Z611,Z611⟩,⟨(R u91 Z1424 91),Z6823,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2223,(R Z7642 u64 64),Z2223,Z2223⟩,(R Z3075 u64 64)⟩,⟨⟨Z940,(R (R Z4768 u14 14) u78 78),Z940,Z940⟩,⟨(R u96 Z1642 96),(R Z7026 u64 64),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2455,Z7834,Z2455,Z2455⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R (R Z4798 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1680,(R Z7081 u64 64),Z1680,Z1680⟩,Z2497⟩,⟨⟨(R u65 Z208 65),Z3637,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,(R Z5027 u79 79),Z1146,Z1146⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z7271 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,Z6309,Z1311,Z1311⟩,⟨Z2044,(R Z7470 u110 110),Z2044,Z2044⟩,Z2903⟩,⟨⟨Z721,(R Z4108 u79 79),Z721,Z721⟩,⟨Z1487,Z6907,Z1487,Z1487⟩,⟨(R Z2268 u42 42),(R Z7704 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3428,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4847 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,(R Z7124 u110 110),Z1765,Z1765⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨⟨(R Z275 u78 78),Z3686,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1176,Z5136,Z1176,Z1176⟩,⟨Z1957,Z7304,Z1957,Z1957⟩,(R u117 Z2782 117)⟩,⟨⟨(R Z517 u27 27),Z3885,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1373 91),(R Z6553 u110 110),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2072,Z7501,Z2072,Z2072⟩,(R u57 Z2928 57)⟩,⟨⟨(R u96 Z803 96),Z4548,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1537 96),Z6941,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7767 u64 64),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3243⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3496,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1093,(R (R Z4885 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1818,Z7183,Z1818,Z1818⟩,(R Z2665 u113 113)⟩,⟨⟨(R Z329 u79 79),Z3745,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1212,Z5402,Z1212,Z1212⟩,⟨Z1988,Z7385,Z1988,Z1988⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z574 68),(R (R Z3993 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1392 91),(R Z6747 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2191,(R Z7565 u64 64),Z2191,Z2191⟩,(R u121 Z3028 121)⟩,⟨⟨(R u114 Z894 114),(R (R Z4751 u14 14) u78 78),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u91 Z1592 91),(R Z7000 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u109 Z2428 109),(R (R Z7814 u64 64) u110 110),(R u109 Z2428 109),(R u109 Z2428 109)⟩,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3581,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,(R Z4909 u79 79),Z1121,Z1121⟩,⟨(R u68 Z1859 68),Z7227,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u114 Z2704 114)⟩,⟨⟨(R u68 Z365 68),Z3801,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5800,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2018,Z7438,Z2018,Z2018⟩,(R Z2880 u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4039 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1429 91),Z6848,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2236 u105 105),(R Z7659 u64 64),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3086⟩,⟨⟨(R u91 Z948 91),(R (R Z4775 u14 14) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 Z1646 96),(R Z7031 u110 110),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2461,(R (R Z7839 u64 64) u110 110),Z2461,Z2461⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R Z4819 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1712,Z7089,Z1712,Z1712⟩,(R Z2502 u110 110)⟩,⟨⟨(R u65 Z218 65),Z3644,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R Z5041 u79 79),Z1156,Z1156⟩,⟨Z1928,(R Z7279 u110 110),Z1928,Z1928⟩,(R u117 Z2745 117)⟩,⟨⟨Z440,Z3873,Z440,Z440⟩,⟨Z1320,Z6409,Z1320,Z1320⟩,⟨Z2053,Z7474,Z2053,Z2053⟩,Z2907⟩,⟨⟨Z725,Z4212,Z725,Z725⟩,⟨(R Z1498 u125 125),Z6914,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u106 Z2272 106),(R (R Z7729 u64 64) u110 110),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3199⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3446,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4854 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1787,Z7132,Z1787,Z1787⟩,Z2613⟩,⟨⟨(R Z280 u78 78),Z3692,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1180,Z5194,Z1180,Z1180⟩,⟨Z1969,Z7334,Z1969,Z1969⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z3973 u14 14) u78 78) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1377 91),(R Z6567 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2078,Z7512,Z2078,Z2078⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4734 u14 14) u78 78) u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,(R Z6945 u64 64),Z1553,Z1553⟩,⟨Z2401,Z7782,Z2401,Z2401⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3503,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1103,(R (R Z4894 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u4 Z1828 4),Z7191,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2683⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨(R u96 Z1217 96),Z5568,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2002,(R Z7396 u64 64),Z2002,Z2002⟩,(R u117 Z2834 117)⟩,⟨⟨(R u68 Z583 68),(R (R Z4004 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1410,(R Z6763 u64 64),Z1410,Z1410⟩,⟨Z2198,(R Z7596 u64 64),Z2198,Z2198⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z901,(R (R Z4757 u14 14) u78 78),Z901,Z901⟩,⟨(R u96 Z1634 96),Z7006,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2433,(R Z7822 u64 64),Z2433,Z2433⟩,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3586,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R Z4938 u79 79),Z1125,Z1125⟩,⟨(R u68 Z1864 68),Z7242,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2709⟩,⟨⟨(R u68 Z372 68),Z3823,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5852,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2024,Z7448,Z2024,Z2024⟩,Z2891⟩,⟨⟨Z709,(R (R Z4044 u14 14) u78 78),Z709,Z709⟩,⟨(R u96 Z1438 96),(R Z6873 u64 64),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2241 u105 105),(R Z7674 u110 110),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3098⟩,⟨⟨(R u91 Z958 91),(R (R Z4781 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1650 96),Z7038,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2469,(R (R Z7845 u64 64) u110 110),Z2469,Z2469⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R Z4788 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1655 96),Z7061,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2479 u64 64)⟩,⟨⟨(R u1 Z180 1),Z3596,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1130,(R Z4991 u79 79),Z1130,Z1130⟩,⟨(R u117 Z1900 117),(R Z7256 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2726 53)⟩,⟨⟨Z384,Z3830,Z384,Z384⟩,⟨Z1288,Z6061,Z1288,Z1288⟩,⟨Z2029,Z7456,Z2029,Z2029⟩,Z2896⟩,⟨⟨Z714,(R Z4056 u79 79),Z714,Z714⟩,⟨Z1471,Z6888,Z1471,Z1471⟩,⟨Z2250,(R (R Z7684 u64 64) u110 110),Z2250,Z2250⟩,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R Z4825 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z1743 106),Z7107,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 (R u53 Z2518 53) 57)⟩,⟨⟨(R Z249 u14 14),Z3671,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1163,Z5076,Z1163,Z1163⟩,⟨Z1942,(R (R Z7289 u64 64) u110 110),Z1942,Z1942⟩,(R u53 Z2756 53)⟩,⟨⟨(R u106 Z482 106),Z3878,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1337 u122 122),Z6493,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2059,(R Z7479 u110 110),Z2059,Z2059⟩,(R u57 Z2914 57)⟩,⟨⟨Z767,Z4308,Z767,Z767⟩,⟨Z1509,Z6927,Z1509,Z1509⟩,⟨(R u106 Z2282 106),(R Z7753 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3471,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R (R Z4869 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1803,(R Z7162 u64 64),Z1803,Z1803⟩,Z2645⟩,⟨⟨Z302,Z3726,Z302,Z302⟩,⟨Z1189,Z5264,Z1189,Z1189⟩,⟨(R Z1975 u110 110),(R Z7358 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z555 4),(R (R Z3980 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1385 91),Z6714,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2177 106),Z7522,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4742 u14 14) u78 78) u79 79),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6971,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2410,Z7788,Z2410,Z2410⟩,Z3291⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3540,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1113,(R (R Z4899 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u4 Z1837 4),(R Z7198 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u4 Z345 4),Z3763,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1226 96),Z5718,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2008,(R Z7422 u64 64),Z2008,Z2008⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z592 68),(R (R Z4015 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R Z6792 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2220,Z7633,Z2220,Z2220⟩,Z3072⟩,⟨⟨Z917,(R (R Z4765 u14 14) u78 78),Z917,Z917⟩,⟨(R u96 Z1639 96),Z7022,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2444,(R Z7831 u64 64),Z2444,Z2444⟩,(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R Z4795 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1659,Z7071,Z1659,Z1659⟩,Z2488⟩,⟨⟨(R u65 Z202 65),Z3632,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R Z5008 u79 79),Z1137,Z1137⟩,⟨(R u117 Z1909 117),Z7262,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z6193,Z1302,Z1302⟩,⟨Z2034,(R Z7460 u64 64),Z2034,Z2034⟩,Z2900⟩,⟨⟨Z718,(R Z4088 u79 79),Z718,Z718⟩,⟨Z1478,Z6901,Z1478,Z1478⟩,⟨(R Z2264 u42 42),Z7691,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R Z4844 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u114 Z1750 114),(R Z7117 u64 64),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u114 Z2599 114)⟩,⟨⟨Z257,Z3682,Z257,Z257⟩,⟨Z1169,Z5108,Z1169,Z1169⟩,⟨Z1948,Z7298,Z1948,Z1948⟩,(R u53 Z2763 53)⟩,⟨⟨Z506,Z3882,Z506,Z506⟩,⟨(R u91 Z1369 91),Z6541,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2067,(R (R Z7485 u64 64) u110 110),Z2067,Z2067⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4508,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u96 Z1530 96),Z6936,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7759 u110 110),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3489,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R (R Z4874 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1814,Z7176,Z1814,Z1814⟩,(R Z2660 u113 113)⟩,⟨⟨Z317,Z3732,Z317,Z317⟩,⟨(R Z1203 u32 32),Z5339,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1982,Z7367,Z1982,Z1982⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z563 4),(R (R Z3986 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1389 91),(R Z6730 u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z7538 u64 64),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z887 u50 50),(R (R (R Z4748 u14 14) u78 78) u79 79),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6981 u64 64),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2420,(R Z7795 u64 64),Z2420,Z2420⟩,Z3296⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3566,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R (R Z4903 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u68 Z1853 68),Z7209,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2699⟩,⟨⟨(R u4 Z352 4),Z3794,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5743,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2012,Z7431,Z2012,Z2012⟩,Z2857⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4032 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z6828 u64 64),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2224,(R Z7651 u64 64),Z2224,Z2224⟩,Z3083⟩,⟨⟨(R Z941 u27 27),(R (R Z4770 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1643 96),(R Z7027 u110 110),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2456,(R Z7836 u64 64),Z2456,Z2456⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R Z4814 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),Z7083,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2498⟩,⟨⟨(R u65 Z212 65),Z3639,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R Z5028 u79 79),Z1151,Z1151⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z7274 u110 110),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z424 65),Z3862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,Z6325,Z1313,Z1313⟩,⟨Z2046,Z7471,Z2046,Z2046⟩,Z2904⟩,⟨⟨Z722,(R Z4112 u79 79),Z722,Z722⟩,⟨(R Z1495 u125 125),Z6908,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u106 Z2269 106),Z7718,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3430,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4848 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1770,(R Z7127 u64 64),Z1770,Z1770⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨⟨(R Z276 u78 78),Z3689,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,Z5176,Z1177,Z1177⟩,⟨Z1962,(R Z7306 u64 64),Z1962,Z1962⟩,(R u117 Z2783 117)⟩,⟨⟨(R Z518 u27 27),Z3886,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1374 91),Z6557,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2073,Z7502,Z2073,Z2073⟩,(R u57 Z2929 57)⟩,⟨⟨(R u96 Z804 96),Z4616,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1539 96),(R Z6942 u110 110),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7768 u64 64),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3245⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3498,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1098,(R (R Z4886 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u4 Z1822 4),Z7185,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2666⟩,⟨⟨Z330,Z3749,Z330,Z330⟩,⟨(R u96 Z1213 96),Z5417,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1995,(R Z7387 u64 64),Z1995,Z1995⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z577 68),(R (R Z3995 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1393 91),Z6749,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2193,Z7568,Z2193,Z2193⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z895,(R (R Z4752 u14 14) u78 78),Z895,Z895⟩,⟨Z1594,Z7003,Z1594,Z1594⟩,⟨(R u109 Z2429 109),(R Z7816 u64 64),(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3582,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,(R Z4914 u79 79),Z1122,Z1122⟩,⟨(R u68 Z1860 68),Z7229,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u114 Z2705 114)⟩,⟨⟨(R u68 Z366 68),Z3803,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5801,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2020,Z7442,Z2020,Z2020⟩,(R Z2881 u64 64)⟩,⟨⟨Z706,(R (R Z4040 u14 14) u78 78),Z706,Z706⟩,⟨(R u96 Z1431 96),(R Z6855 u64 64),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2237 u105 105),(R Z7666 u64 64),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3095⟩,⟨⟨(R u91 Z952 91),(R (R Z4777 u14 14) u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u96 Z1647 96),(R (R Z7033 u64 64) u110 110),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2463,(R Z7841 u64 64),Z2463,Z2463⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z4821 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1734 u42 42),(R Z7091 u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2503 u110 110)⟩,⟨⟨(R u65 Z219 65),Z3645,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,(R Z5053 u79 79),Z1158,Z1158⟩,⟨Z1933,Z7280,Z1933,Z1933⟩,(R u117 Z2751 117)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3874,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1322,Z6453,Z1322,Z1322⟩,⟨Z2055,(R Z7475 u110 110),Z2055,Z2055⟩,Z2908⟩,⟨⟨Z729,Z4248,Z729,Z729⟩,⟨(R Z1499 u125 125),Z6915,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2274,Z7730,Z2274,Z2274⟩,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3462,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4855 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1788,(R Z7133 u110 110),Z1788,Z1788⟩,Z2623⟩,⟨⟨Z281,Z3696,Z281,Z281⟩,⟨Z1181,Z5196,Z1181,Z1181⟩,⟨(R Z1971 u110 110),Z7337,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 Z2787 117)⟩,⟨⟨Z546,(R (R (R Z3975 u14 14) u78 78) u79 79),Z546,Z546⟩,⟨(R u91 Z1378 91),(R Z6597 u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2079,Z7513,Z2079,Z2079⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4735 u14 14) u78 78) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1567,Z6947,Z1567,Z1567⟩,⟨Z2406,(R Z7783 u110 110),Z2406,Z2406⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3505,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,(R (R Z4895 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u4 Z1831 4),Z7192,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2684⟩,⟨⟨(R u4 Z335 4),Z3758,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1218,Z5570,Z1218,Z1218⟩,⟨Z2003,(R Z7397 u64 64),Z2003,Z2003⟩,(R u117 Z2835 117)⟩,⟨⟨(R u68 Z586 68),(R (R Z4005 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6778 u64 64),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2204,(R Z7604 u64 64),Z2204,Z2204⟩,(R u121 Z3039 121)⟩,⟨⟨(R u114 Z903 114),(R (R Z4759 u14 14) u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 Z1635 96),Z7007,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2435,Z7824,Z2435,Z2435⟩,Z3304⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3589,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1126,(R Z4945 u79 79),Z1126,Z1126⟩,⟨Z1871,Z7246,Z1871,Z1871⟩,Z2710⟩,⟨⟨(R u68 Z373 68),Z3826,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5871,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2025,(R Z7449 u110 110),Z2025,Z2025⟩,Z2892⟩,⟨⟨Z710,(R (R Z4045 u14 14) u78 78),Z710,Z710⟩,⟨(R u96 Z1439 96),(R Z6874 u110 110),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2242,Z7675,Z2242,Z2242⟩,(R Z3099 u122 122)⟩,⟨⟨(R u91 Z961 91),(R (R Z4782 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1651 96),Z7042,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2472,(R Z7847 u64 64),Z2472,Z2472⟩,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33618 ok33618)
