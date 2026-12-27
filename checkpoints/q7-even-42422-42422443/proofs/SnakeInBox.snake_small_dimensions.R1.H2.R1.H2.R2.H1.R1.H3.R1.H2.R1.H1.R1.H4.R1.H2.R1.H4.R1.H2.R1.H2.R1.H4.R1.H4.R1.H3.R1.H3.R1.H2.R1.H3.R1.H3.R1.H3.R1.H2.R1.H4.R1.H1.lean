import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s23884 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026919677798285319) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 1022421578950361108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027415749) (lf 8117423157731438084116) (lf 14027415749) (lf 14027415749)) (lf 1666396739890462770)) (node (node (lf 9597722763) (lf 8412526040109193527340) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1022439172210409508) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 999883785980313626) (lf 119311441649815) (lf 119311441649815)) (lf 1720444884026638398)) (node (node (lf 10182836929063844724740) (lf 9371927873127721943092) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098977826827436180) (lf 1022439174492110918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1859683) (lf 882802288551755824) (lf 1859683) (lf 1859683)) (lf 3211577)) (node (node (lf 2214813711) (lf 131956025983066) (lf 2214813711) (lf 2214813711)) (node (lf 139650796044462) (lf 6493974567954688507918) (lf 139650796044462) (lf 139650796044462)) (lf 811083) (lf 3506539))) (node (node (node (lf 1597587) (lf 126452897726518) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 1022425977131155478) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 7010483406417541988374) (lf 52232238784583) (lf 52232238784583)) (lf 16712114405)) (node (node (lf 1187981) (lf 119858310889516) (lf 1187981) (lf 1187981)) (node (lf 8781505959783715618958) (lf 1022431476434206768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120901719) (lf 7674638256163890004000) (lf 8120901719) (lf 8120901719)) (lf 3482023)) (node (node (lf 2214797335) (lf 639030) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136297) (lf 5903633720499123699724) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003074085041039229092) (lf 990896377800671292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293509)) (node (node (lf 6375530511) (lf 16845135932) (lf 6375530511) (lf 6375530511)) (node (lf 13624729795) (lf 828740400788733966) (lf 13624729795) (lf 13624729795)) (lf 1941613) (lf 3375481))) (node (node (node (lf 1171591) (lf 14362402902) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 1022424877887946778) (lf 11611234443) (lf 11611234443)) (node (lf 6107619411) (lf 828744798835245078) (lf 6107619411) (lf 6107619411)) (lf 17114783959)) (node (node (lf 5435957261) (lf 11677384750) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 104460248924220) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12765570287955625000986) (lf 6789194542823244169252) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227925)) (node (node (lf 12416458905) (lf 1144050653250650166) (lf 12416458905) (lf 12416458905)) (node (lf 34638576050203) (lf 999876089398919180) (lf 34638576050203) (lf 34638576050203)) (node (lf 1908841) (lf 8117540274411494113342) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 29140078338083) (lf 1022435872064864268) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035937878814244998) (lf 8191327224318187470862) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584211023) (lf 3408255))) (node (node (node (lf 1646727) (lf 17046683653) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 1022425977802244128) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241689621) (lf 8560289131788860375062) (lf 6241689621) (lf 6241689621)) (lf 16712016057)) (node (node (lf 1812111379) (lf 9371972905825460846638) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1022424880303865918) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 8117360117232259432486) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 10805797013) (lf 14362001486) (lf 10805797013) (lf 10805797013)) (node (lf 1423171021246464044) (lf 675618013457858574) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 132506789388489) (lf 3391845)) (node (node (lf 8412490009117514285188) (lf 1022424877082640398) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 8191093040436098662420) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510992464) (lf 1144008872278605868)))) (node (node (node (node (lf 155659) (lf 1116991672560844852) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 1022435872601735188) (lf 3825541159) (lf 3825541159)) (node (lf 15906513093) (lf 5903651740395191353366) (lf 15906513093) (lf 15906513093)) (lf 2007251)) (node (node (lf 13624270987) (lf 11543167020) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 91266109374502) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804653068487) (lf 8191210137324945391642) (lf 135804653068487) (lf 135804653068487)) (lf 140203773386943)) (node (node (lf 3691192343) (lf 136351522422836) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796951) (lf 1044959922079203408) (lf 31339772796951) (lf 31339772796951)) (node (lf 811043) (lf 8191210149419573297200) (lf 811043) (lf 811043)) (lf 3359035)) (node (node (lf 4228128791) (lf 131956697071716) (lf 4228128791) (lf 4228128791)) (node (lf 12819243169) (lf 7231844330904412749838) (lf 12819243169) (lf 12819243169)) (lf 1958125) (lf 3408241))) (node (node (node (lf 172037) (lf 12483338298) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 1022438071759241238) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 8191075027137100775446) (lf 52232104501263) (lf 52232104501263)) (lf 8121147495)) (node (node (lf 5301985295) (lf 131952938975276) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688749) (lf 1130525564072607792) (lf 62125695688749) (lf 62125695688749)) (node (lf 136903762043033) (lf 855771894291857440) (lf 136903762043033) (lf 136903762043033)) (lf 3178761)) (node (node (lf 3825410069) (lf 1117010363385823286) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 7010483400919983849484) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731273252903) (lf 999906875724562492) (lf 57731273252903) (lf 57731273252903)) (lf 3260743)) (node (node (lf 10551960982613441822734) (lf 1022401787203895308) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 6778560579) (lf 999877188910546958) (lf 6778560579) (lf 6778560579)) (lf 893029) (lf 3473785))) (node (node (node (lf 139271) (lf 1117012563281772634) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1022438072027676698) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 855766396733718550) (lf 14430134419) (lf 14430134419)) (lf 1693419988264484952)) (node (node (lf 9731956877) (lf 11677581358) (lf 9731956877) (lf 9731956877)) (node (lf 3557187619) (lf 108858295500860) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350227) (lf 8117396144929766834212) (lf 122610379350227) (lf 122610379350227)) (lf 3326231)) (node (node (lf 1269787) (lf 1116994970222968890) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 8191210129628363997196) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 57731273498665) (lf 8560289153779092930622) (lf 57731273498665) (lf 57731273498665)) (lf 3277145)) (node (node (lf 88255274378863047984037892) (lf 1044959917515800588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 6124994653782087483412) (lf 5436416071) (lf 5436416071)) (lf 7449927727) (lf 3539327))) (node (node (node (lf 1646725) (lf 1035953267547095140) (lf 1646725) (lf 1646725)) (node (lf 1062946280693907620) (lf 1022439171941974048) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 7010483408616565243930) (lf 52232641372183) (lf 52232641372183)) (lf 2089211)) (node (node (lf 10134659219) (lf 837768490630168628) (lf 10134659219) (lf 10134659219)) (node (lf 11363464594523139899412) (lf 990896378270679102) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6376087631) (lf 8117396146029278461990) (lf 6376087631) (lf 6376087631)) (lf 3408175)) (node (node (lf 14832328853) (lf 16107044942) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705591) (lf 7674521152677973508110) (lf 69823216705591) (lf 69823216705591)) (lf 9150666052579048063144) (lf 3359079)) (node (node (lf 1368103) (lf 1022438071222370318) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 792714902304587796) (lf 14564335817) (lf 14564335817)) (lf 16175194321) (lf 837765197128482862)))) (node (node (node (node (lf 1138821) (lf 1144013270459334708) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 1022405086409916438) (lf 7046766629) (lf 7046766629)) (node (lf 14832672909) (lf 7010456384819777716246) (lf 14832672909) (lf 14832672909)) (lf 2023603)) (node (node (lf 1155085) (lf 8855274919476792344620) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 1022425978204897318) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076798002144061571270) (lf 8191345245313766752282) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089201)) (node (node (lf 84023517546404981246148614) (lf 9150611980239078457396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 1044959923018727518) (lf 65424767508519) (lf 65424767508519)) (node (lf 1859747) (lf 855785088431390776) (lf 1859747) (lf 1859747)) (lf 3506491)) (node (node (lf 6375858209) (lf 136354877866086) (lf 6375858209) (lf 6375858209)) (node (lf 1515697) (lf 738668408241160206) (lf 1515697) (lf 1515697)) (lf 1958115) (lf 3506545))) (node (node (node (lf 1220741) (lf 119855827861582) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 1022405086678351898) (lf 3154485291) (lf 3154485291)) (node (lf 1513254010252492816) (lf 8191093041535610290198) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8523800663)) (node (node (lf 95667109314694) (lf 9371981911925203976236) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702701) (lf 1022421581366280248) (lf 11879702701) (lf 11879702701)) (node (lf 1117012018962432152) (lf 8117423164328507850784) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293449)) (node (node (lf 5973155865) (lf 16107044918) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280873) (lf 8191093036038052151308) (lf 136901614280873) (lf 136901614280873)) (node (lf 131407277777095) (lf 999917870841004092) (lf 131407277777095) (lf 131407277777095)) (lf 3457359)) (node (node (lf 1319057) (lf 1022413881831981068) (lf 1319057) (lf 1319057)) (node (lf 15369576645) (lf 8117423154432903200782) (lf 15369576645) (lf 15369576645)) (lf 1974509) (lf 3391869))) (node (node (node (lf 335889) (lf 15436144742) (lf 335889) (lf 335889)) (node (lf 33538393350181) (lf 1022407286104293408) (lf 33538393350181) (lf 33538393350181)) (node (lf 6241853523) (lf 7969849206241004863510) (lf 6241853523) (lf 6241853523)) (lf 16712130745)) (node (node (lf 10805715085) (lf 1116988373153202222) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 124809065988156) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029675210) (lf 990882084149493796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244321)) (node (node (lf 12550627475) (lf 125356808634426) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 5534689832924518449166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500738633) (lf 8191327255104513048646) (lf 66527500738633) (lf 66527500738633)) (lf 3391835)) (node (node (lf 99517413499043) (lf 1022405085873045518) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 8191029990041315360788) (lf 5973286981) (lf 5973286981)) (lf 16175194343) (lf 94566925910060))) (node (node (node (lf 1384601) (lf 1144040758250029158) (lf 1384601) (lf 1384601)) (node (lf 1062946280693858444) (lf 1022413883442593828) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038389123694614) (lf 8560009910810986151962) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 25502253148)) (node (node (lf 10403111059) (lf 102266661453876) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1022425980218163268) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523604055) (lf 999890383050080294) (lf 8523604055) (lf 8523604055)) (lf 3244337)) (node (node (lf 14832377997) (lf 125358687682646) (lf 14832377997) (lf 14832377997)) (node (lf 4228309039) (lf 5903651735997144842254) (lf 4228309039) (lf 4228309039)) (lf 9150666052578913616040) (lf 3178857)) (node (node (lf 88859811120682653817520134) (lf 1022401787740766228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214723) (lf 8191183112428646236180) (lf 5302214723) (lf 5302214723)) (lf 16174948529) (lf 1144009971790233646)))) (node (node (node (node (lf 1204363) (lf 1089590) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 82470016352278) (lf 11342766245) (lf 11342766245)) (node (lf 1062963874826322060) (lf 8559982887014198624278) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1859795)) (node (node (lf 11610988683) (lf 1026915279751987244) (lf 11610988683) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 96763667513392) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061472918) (lf 8191093047033168429088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 117657945956486) (lf 12482723894) (lf 117657945956486) (lf 117657945956486)) (node (lf 93696104730988573316399126) (lf 7010402336126691033100) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 13134568226422340206628) (lf 8191327247407931654200) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3350935)) (node (node (lf 4228079631) (lf 139654620758136) (lf 4228079631) (lf 4228079631)) (node (lf 1597507) (lf 8191102044336818536462) (lf 1597507) (lf 1597507)) (lf 1859755) (lf 3424627))) (node (node (node (lf 122887) (lf 136348368306254) (lf 122887) (lf 122887)) (node (lf 3154468875) (lf 1022418280818081818) (lf 3154468875) (lf 3154468875)) (node (lf 131955422724240) (lf 8191102048734865047574) (lf 131955422724240) (lf 131955422724240)) (lf 7986667575)) (node (node (lf 3288473615) (lf 98967723868206) (lf 3288473615) (lf 3288473615)) (node (lf 16174686383) (lf 1022435875017654328) (lf 16174686383) (lf 16174686383)) (node (lf 51133398212635) (lf 8191291205416773091360) (lf 51133398212635) (lf 51133398212635)) (lf 3244301)) (node (node (lf 14563877015) (lf 1144039658134208566) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 7674638245168773726220) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076870068535266394278) (lf 8117450202418946539582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342673)) (node (node (lf 12013838499) (lf 1022421578413490188) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 8117459183229922230286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941677) (lf 3506557))) (node (node (node (lf 79791760605869320014184452) (lf 16643981317) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 87967574491168) (lf 33538124849165) (lf 33538124849165)) (node (lf 5570600981) (lf 8191237156723686408214) (lf 5570600981) (lf 5570600981)) (lf 16712114361)) (node (node (lf 14027071633) (lf 126455514972206) (lf 14027071633) (lf 14027071633)) (node (lf 837768498751226002) (lf 124809468690492) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956382669815962) (lf 8191246171619522560036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260709)) (node (node (lf 14698373275) (lf 139650460008506) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 5682272792713718054926) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404901) (lf 8191345279398627213400) (lf 132506789404901) (lf 132506789404901)) (lf 3539291)) (node (node (lf 125905692598437) (lf 1022418280012775438) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159881) (lf 720657308266528788) (lf 7047159881) (lf 7047159881)) (lf 16040911023) (lf 11543830572))) (node (node (node (lf 1138699) (lf 9371729710346070769708) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 1022421580024102948) (lf 34637904994319) (lf 34637904994319)) (node (lf 122610110881991) (lf 8191147086930162090010) (lf 122610110881991) (lf 122610110881991)) (lf 2089087)) (node (node (lf 14161240211) (lf 12080234548) (lf 14161240211) (lf 14161240211)) (node (lf 828761849185206420) (lf 1022439174357893188) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967062742) (lf 8191246172719034187814) (lf 14967062742) (lf 14967062742)) (lf 3424565)) (node (node (lf 120957017735308) (lf 139652339056726) (lf 120957017735308) (lf 120957017735308)) (node (lf 12819325103) (lf 7674539167076483022862) (lf 12819325103) (lf 12819325103)) (lf 892971) (lf 3342697)) (node (node (lf 783718705347707014) (lf 1022413882368851988) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1794251) (lf 990873288056471572) (lf 1794251) (lf 1794251)) (lf 974899) (lf 98964972617780))))) (node (node (node (node (node (lf 90119) (lf 1026919680147488820) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1022424877485293588) (lf 1384489) (lf 1384489)) (node (lf 14832722117) (lf 8191210134026410508308) (lf 14832722117) (lf 14832722117)) (lf 2023669)) (node (node (lf 10403029131) (lf 8486313016404165951532) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 1044959919126413348) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804250415255) (lf 7231979445490303877146) (lf 135804250415255) (lf 135804250415255)) (lf 14093884494345342271550)) (node (node (lf 12147925139) (lf 125356405981236) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296204436) (lf 1130525565549002822) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 827491) (lf 972874282441343024) (lf 827491) (lf 827491)) (lf 3227961)) (node (node (lf 4228128795) (lf 136354072559706) (lf 4228128795) (lf 4228128795)) (node (lf 12819308721) (lf 6789122473134578204686) (lf 12819308721) (lf 12819308721)) (lf 811051) (lf 3539307))) (node (node (node (lf 1597603) (lf 131950321729590) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 1022431474689376278) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 7231844335302459260950) (lf 44535523106831) (lf 44535523106831)) (lf 16712114357)) (node (node (lf 1417357) (lf 9371927868729675431980) (lf 1417357) (lf 1417357)) (node (lf 8781505959233624260750) (lf 972874283179769904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901705) (lf 8191147090228696973344) (lf 8120901705) (lf 8120901705)) (lf 3514795)) (node (node (lf 3825410071) (lf 136347495546934) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136281) (lf 7010438364923710062604) (lf 66524279136281) (lf 66524279136281)) (node (lf 8707908163813707907236) (lf 999903577189630012) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3342661)) (node (node (lf 6375858199) (lf 1022395190134030348) (lf 6375858199) (lf 6375858199)) (node (lf 14161600707) (lf 7010591488410552565774) (lf 14161600707) (lf 14161600707)) (lf 7584194661) (lf 3408249))) (node (node (node (lf 1237127) (lf 14630821978) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 1022425977399590938) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 7010591492808599076886) (lf 6107586579) (lf 6107586579)) (lf 16577781975)) (node (node (lf 3288604689) (lf 1144009971319881774) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 124807320944700) (lf 1466419) (lf 1466419)) (node (lf 12765570287955624935450) (lf 8191147092427720228900) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277077)) (node (node (lf 14563942553) (lf 981886979388588090) (lf 14563942553) (lf 14563942553)) (node (lf 32439015923739) (lf 7231979437793722482700) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243941) (lf 8191327250706466537534) (lf 62129454243941) (lf 62129454243941)) (lf 3490135)) (node (node (lf 29140078370853) (lf 1022438071088152588) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 8191345238716696985614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584210991) (lf 3441023))) (node (node (node (lf 1187973) (lf 17046741118) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 1022431475360464928) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531274456344330260) (lf 6493974574551758274586) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 16711884985)) (node (node (lf 3422724115) (lf 9371981913024715604014) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 1022431477373730878) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909938767) (lf 8191147093527231856678) (lf 52232909938767) (lf 52232909938767)) (lf 3457325)) (node (node (lf 10805797005) (lf 14630469710) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 7010438366023221690382) (lf 1564735) (lf 1564735)) (lf 136904835899593) (lf 3424613)) (node (node (lf 8412526037914533249156) (lf 1022425976594284558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 6789149498030877360148) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510992432) (lf 1144008872412823596)))) (node (node (node (node (lf 548875) (lf 1144013269854748677) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 1022438071625023508) (lf 7046766631) (lf 7046766631)) (node (lf 14027366541) (lf 6493947550754970746902) (lf 14027366541) (lf 14027366541)) (lf 2007219)) (node (node (lf 11476885643) (lf 1144008871808253996) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 124805710315558) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976533143) (lf 8560145018799807512602) (lf 122609976533143) (lf 122609976533143)) (lf 9408965512754617893054)) (node (node (lf 5838675991) (lf 139650057355316) (lf 5838675991) (lf 5838675991)) (node (lf 34638441930791) (lf 1044959922616074328) (lf 34638441930791) (lf 34638441930791)) (node (lf 1876195) (lf 8191246178216592326704) (lf 1876195) (lf 1876195)) (lf 3391803)) (node (node (lf 6375612439) (lf 136354743648356) (lf 6375612439) (lf 6375612439)) (node (lf 1564849) (lf 8117288046444081840142) (lf 1564849) (lf 1564849)) (lf 1941731) (lf 3441009))) (node (node (node (lf 303109) (lf 12483354682) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 1022439171270885398) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929432590) (lf 8560009908611962896406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121147479)) (node (node (lf 783705509597364358) (lf 136350985551916) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 1044959919931719728) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354006221000) (lf 999887084515196960) (lf 136354006221000) (lf 136354006221000)) (lf 3211529)) (node (node (lf 5972893717) (lf 14630469686) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 7674566187574735667212) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563847118798918) (lf 999907975236206652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293511)) (node (node (lf 1318945) (lf 1022405085738827788) (lf 1318945) (lf 1318945)) (node (lf 6778593349) (lf 7231979438893234110478) (lf 6778593349) (lf 6778593349)) (lf 7315693613) (lf 3187075))) (node (node (node (lf 204807) (lf 15301640199) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 1022439171539320858) (lf 12550758539) (lf 12550758539)) (node (lf 14698569923) (lf 999881586957058070) (lf 14698569923) (lf 14698569923)) (lf 1693419988264484920)) (node (node (lf 10805715087) (lf 1026916379263615022) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 124807857881148) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 8191183121224739258404) (lf 122610379350171) (lf 122610379350171)) (lf 3408159)) (node (node (lf 6107127827) (lf 1144016568389845050) (lf 6107127827) (lf 6107127827)) (node (lf 11584834533905444192282) (lf 8191246158425383026700) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66528037642343) (lf 8191345268403510935620) (lf 66528037642343) (lf 66528037642343)) (lf 3293529)) (node (node (lf 88255274414891845003001860) (lf 1022398488803180558) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 6789077440436839301140) (lf 5973286983) (lf 5973286983)) (lf 8523735119) (lf 1105925))) (node (node (node (lf 1253521) (lf 1035953267681312868) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1130525562998865952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 7674566195271317061658) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411)) (node (node (lf 10403094675) (lf 12080037940) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 1022439173955239998) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523604059) (lf 8191183122324250886182) (lf 8523604059) (lf 8523604059)) (lf 3457327)) (node (node (lf 14832328845) (lf 16643981390) (lf 14832328845) (lf 14832328845)) (node (lf 4228341807) (lf 8117243010447808053262) (lf 4228341807) (lf 4228341807)) (lf 8855486620552901755048) (lf 3408231)) (node (node (lf 56628540203047) (lf 1130525561790906382) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 8191147083631627206676) (lf 15638077641) (lf 15638077641)) (lf 16175145169) (lf 981880385204600878)))) (node (node (node (node (lf 1204357) (lf 102263507337270) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 1022407285433204758) (lf 3825606697) (lf 3825606697)) (node (lf 15906414733) (lf 7674539171474529533974) (lf 15906414733) (lf 15906414733)) (lf 2056419)) (node (node (lf 9887652990688889487364) (lf 9371783753541599313964) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105872015) (lf 1022431475763118118) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191327264458147414166) (lf 8560289133987883630618) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2040049)) (node (node (lf 118207768879251) (lf 9371972909123995729972) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 5534662810227242549260) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 990893079265771576) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 1812127759) (lf 139653412798566) (lf 1812127759) (lf 1812127759)) (node (lf 1515681) (lf 7010501416418004992014) (lf 1515681) (lf 1515681)) (lf 1958091) (lf 3539313))) (node (node (node (lf 1351813) (lf 1089614) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 1022407285701640218) (lf 3959791659) (lf 3959791659)) (node (lf 12396716465226540187664) (lf 6494001593950499291158) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8523800631)) (node (node (lf 1187857) (lf 810743594062610478) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 1022424879901212728) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117012018962432152) (lf 8191210140623480274976) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3326217)) (node (node (lf 10268893333) (lf 16643981366) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 7010510422517748121612) (lf 136901614280857) (lf 136901614280857)) (node (lf 128108608413863) (lf 999920069864292412) (lf 128108608413863) (lf 128108608413863)) (lf 3490127)) (node (node (lf 2617548835) (lf 1022418279878557708) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 8191210130727875624974) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175177901) (lf 3416479))) (node (node (node (lf 598033) (lf 16107217008) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 1022408385615937568) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973368901) (lf 8117423158830949711894) (lf 5973368901) (lf 5973368901)) (lf 136905775456473)) (node (node (lf 11879456909) (lf 117659421818926) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 120952923586620) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675162) (lf 999889283538452516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277089)) (node (node (lf 14698111123) (lf 126456320278586) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998013082) (lf 5903624714399380570126) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108807456308923179341512744) (lf 8191345269503022563398) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440987)) (node (node (lf 125905692565667) (lf 1022407284896333838) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 8191048004439824875540) (lf 7047028805) (lf 7047028805)) (lf 17114734831) (lf 837764097616855084))) (node (node (node (lf 1646745) (lf 1144046255204073479) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 1022418281489170468) (lf 1433647) (lf 1433647)) (node (lf 122610110882003) (lf 8191093043734633545754) (lf 122610110882003) (lf 122610110882003)) (lf 25502253116)) (node (node (lf 12013723795) (lf 8855274923874838855732) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1022431477776384068) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523604047) (lf 1044926379994873894) (lf 8523604047) (lf 8523604047)) (lf 3260721)) (node (node (lf 14832279693) (lf 126458199326806) (lf 14832279693) (lf 14832279693)) (node (lf 69823216672815) (lf 6493947546356924235790) (lf 69823216672815) (lf 69823216672815)) (lf 909421) (lf 3211625)) (node (node (lf 96218610196643) (lf 1022405086275698708) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107553867) (lf 855765297222090772) (lf 6107553867) (lf 6107553867)) (lf 8892402629997261095088) (lf 1144009971924451374)))) (node (node (node (node (lf 1335435) (lf 442375) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 124804636573718) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472298791052) (lf 6493974572352735019030) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1859763)) (node (node (lf 1155211) (lf 1035922479140945964) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 124806381404208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798001593970114710) (lf 6494001599448057430048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907)) (node (node (lf 117657878806662) (lf 1026922976333217846) (lf 117657878806662) (lf 117657878806662)) (node (lf 1515577) (lf 8190993956846249820172) (lf 1515577) (lf 1515577)) (node (lf 13134568224772871192612) (lf 8191345261806441168952) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3547567)) (node (node (lf 6375563279) (lf 9150621013826612281444) (lf 6375563279) (lf 6375563279)) (node (lf 4765294659) (lf 7010555459613533536270) (lf 4765294659) (lf 4765294659)) (lf 2056363) (lf 3473779))) (node (node (node (lf 188423) (lf 139646433083397) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 84669039607834) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 7010555464011580047382) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 5435957263) (lf 9371756733043346669614) (lf 5435957263) (lf 5435957263)) (node (lf 11879686313) (lf 1022439173552586808) (lf 11879686313) (lf 11879686313)) (node (lf 52232909840411) (lf 8191327234213792120864) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 10805780629) (lf 1117019159478976566) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 8191147079233580695564) (lf 1531963) (lf 1531963)) (node (lf 8781695141208057757862) (lf 8191237178713918963774) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133)) (node (node (lf 11476983971) (lf 1022424876948422668) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8191246159524894654478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1957999) (lf 3539325))) (node (node (node (lf 1187975) (lf 16644087928) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 124805307662368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6241853509) (lf 8191246163922941165590) (lf 6241853509) (lf 6241853509)) (lf 136905641238745)) (node (node (lf 14027202705) (lf 131953073193006) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 138003608223804) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 8191327236412815376420) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 120409073868947) (lf 9371972912422530613306) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124085) (lf 5903633721598635327502) (lf 4094124085) (lf 4094124085)) (node (lf 136904835916005) (lf 8560289170271767347292) (lf 136904835916005) (lf 136904835916005)) (lf 3318163)) (node (node (lf 125906229469349) (lf 78071969841166) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 8191075026037589147668) (lf 13490512069) (lf 13490512069)) (lf 17114718383) (lf 1026915279751708679))) (node (node (node (lf 1006739467) (lf 810742494550982700) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 1022424878559035428) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804653084887) (lf 7010591495007622332442) (lf 135804653084887) (lf 135804653084887)) (lf 1720444884563640414)) (node (node (lf 7748434236364146507923) (lf 1144013269854961716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 1044959921273897028) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139652943790294) (lf 8191327237512327004198) (lf 139652943790294) (lf 139652943790294)) (lf 3408183)) (node (node (lf 120956615032972) (lf 8486529212276024311894) (lf 120956615032972) (lf 120956615032972)) (node (lf 17114325179) (lf 8117261024846317568014) (lf 17114325179) (lf 17114325179)) (lf 909411) (lf 3359083)) (node (node (lf 8486285992611741450374) (lf 1022418280415428628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 999880487445430292) (lf 1663115) (lf 1663115)) (lf 811091) (lf 981883683739484212))))) (node (node (node (node (node (lf 155655) (lf 1035926877187244039) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 1022425976996937748) (lf 2751782949) (lf 2751782949)) (node (lf 13624713357) (lf 8191237155624174780436) (lf 13624713357) (lf 13624713357)) (lf 2056437)) (node (node (lf 10403045515) (lf 9371756731943835041836) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 1022413883576811558) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609976631495) (lf 7674701303260138422298) (lf 122609976631495) (lf 122609976631495)) (lf 17114718431)) (node (node (lf 12147957909) (lf 126455917625396) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930803) (lf 1044959921408114758) (lf 34638441930803) (lf 34638441930803)) (node (lf 843875) (lf 999895880608219184) (lf 843875) (lf 843875)) (lf 3277113)) (node (node (lf 6375612443) (lf 139652607492186) (lf 6375612443) (lf 6375612443)) (node (lf 12819308705) (lf 720654009731645454) (lf 12819308705) (lf 12819308705)) (lf 614443) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 136348368306230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 972859989528608790) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784527) (lf 7674566193072293806102) (lf 52232238784527) (lf 52232238784527)) (lf 16443547829)) (node (node (lf 1171471) (lf 125355869110316) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1022435874480783408) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495359512) (lf 828750296393383968) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3547567)) (node (node (lf 5972893719) (lf 14362001462) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 8191029985643268849676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003074083391570215076) (lf 972885277557686332) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 6375858191) (lf 1022398488668962828) (lf 6375858191) (lf 6375858191)) (node (lf 8338874188302428700867) (lf 8191183109130111352846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 925805) (lf 3424633))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1022431474957811738) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 8117396137233185439766) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 5436088337) (lf 102266258800686) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 107758783856700) (lf 3691421747) (lf 3691421747)) (node (lf 12765561280206010400794) (lf 8560081973902582349860) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293461)) (node (node (lf 14564139161) (lf 12482887738) (lf 14564139161) (lf 14564139161)) (node (lf 11584834534455804051498) (lf 7969849200743446724620) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66527500755045) (lf 8191345265104976052286) (lf 66527500755045) (lf 66527500755045)) (lf 3178841)) (node (node (lf 55528894341157) (lf 1022439170599796748) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8560289127390813863950) (lf 1646665) (lf 1646665)) (lf 8523735143) (lf 3473791))) (node (node (node (lf 1253509) (lf 17046683655) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 1022435873407041568) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 6789122479731647971354) (lf 1761367) (lf 1761367)) (lf 136904835801273)) (node (node (lf 5570207763) (lf 9372026949020989390894) (lf 5570207763) (lf 5570207763)) (node (lf 11363464596172608782372) (lf 972881979761164350) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 69825364451415) (lf 8560081975002093977638) (lf 69825364451415) (lf 69825364451415)) (lf 3522861)) (node (node (lf 14832378011) (lf 1117012562409111630) (lf 14832378011) (lf 14832378011)) (node (lf 34638576148527) (lf 7231799294908138962958) (lf 34638576148527) (lf 34638576148527)) (lf 136904835899561) (lf 3457381)) (node (node (lf 8412526040113556504708) (lf 1022431474152505358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270277) (lf 7010510426915794632724) (lf 14564270277) (lf 14564270277)) (lf 13577312605488510795824) (lf 810743599364210734)))) (node (node (node (node (lf 286739) (lf 1144013270325116980) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1044959918052671508) (lf 3288670245) (lf 3288670245)) (node (lf 14832771213) (lf 6789095455934860443670) (lf 14832771213) (lf 14832771213)) (lf 2023651)) (node (node (lf 13624369291) (lf 837764093925867564) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904807) (lf 1022421580158320678) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804653068439) (lf 8191291202118238208026) (lf 135804653068439) (lf 135804653068439)) (lf 17114800369)) (node (node (lf 5838659603) (lf 8486529193584326639668) (lf 5838659603) (lf 5838659603)) (node (lf 34638441930775) (lf 1022439175968505948) (lf 34638441930775) (lf 34638441930775)) (node (lf 1892579) (lf 8191327243009885143088) (lf 1892579) (lf 1892579)) (lf 3440955)) (node (node (lf 4228128783) (lf 139653278580836) (lf 4228128783) (lf 4228128783)) (node (lf 1564833) (lf 8191075022739054264334) (lf 1564833) (lf 1564833)) (lf 1941707) (lf 3457393))) (node (node (node (lf 565253) (lf 1116994971095728186) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 1130525562327777302) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644899552838074382) (lf 6789140491931134230550) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121147447)) (node (node (lf 79174434898054) (lf 139649520484396) (lf 79174434898054) (lf 79174434898054)) (node (lf 91882494582086001678942224) (lf 101161714024504) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311374549144) (lf 7231979448788838760480) (lf 119311374549144) (lf 119311374549144)) (lf 3227913)) (node (node (lf 3825475609) (lf 15301640246) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 8191075021639542636556) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563847118798886) (lf 999913472794427452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663)) (node (node (lf 158331889188880) (lf 1022407284762116108) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953940559313576148996) (lf 7674701296663068655630) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 892973) (lf 3219847))) (node (node (node (lf 335879) (lf 15436128358) (lf 335879) (lf 335879)) (node (lf 6862972516324592599178) (lf 1130525562596212762) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 7231979443291280621590) (lf 14698569875) (lf 14698569875)) (lf 1693419988264353848)) (node (node (lf 11879456911) (lf 1035923578652573742) (lf 11879456911) (lf 11879456911)) (node (lf 3959840803) (lf 114355853721660) (lf 3959840803) (lf 3959840803)) (node (lf 122610245066907) (lf 8560118002699601379364) (lf 122610245066907) (lf 122610245066907)) (lf 3490079)) (node (node (lf 6107127819) (lf 117660227125306) (lf 6107127819) (lf 6107127819)) (node (lf 105015911211163) (lf 8191327223218675843084) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243881) (lf 8117504250012521594950) (lf 62129454243881) (lf 62129454243881)) (lf 3342681)) (node (node (lf 99517145063587) (lf 1022399588314824718) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028807) (lf 675621311992741908) (lf 7047028807) (lf 7047028807)) (lf 8523735087) (lf 783720902088310828))) (node (node (node (lf 1384593) (lf 1080989263820882020) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907596) (lf 1044959918857977888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 8117288053041151606810) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)) (node (node (lf 12013707411) (lf 1144013269854765108) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 1130525565012131902) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364418639) (lf 8560118003799113007142) (lf 69825364418639) (lf 69825364418639)) (lf 3522863)) (node (node (lf 10805747853) (lf 17046683726) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705583) (lf 8191029986742780477454) (lf 69823216705583) (lf 69823216705583)) (lf 9150634525732254580904) (lf 3424615)) (node (node (lf 88858040197222780681601030) (lf 1044959917650018318) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 7010591491709087449108) (lf 15638143177) (lf 15638143177)) (lf 16175145137) (lf 11678031918)))) (node (node (node (node (lf 1204359) (lf 8926117942) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 1022408384944848918) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472298791108) (lf 8117261029244364079126) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 2056403)) (node (node (lf 1206973497100812292) (lf 981879282807193644) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131403384938639) (lf 1044959919260631078) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 6789140497428692369440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17047683312)) (node (node (lf 83573018345606) (lf 8855473082258443518004) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638307581975) (lf 5903597691702104670220) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139018789) (lf 8117423177522647384120) (lf 57731139018789) (lf 57731139018789)) (lf 3195197)) (node (node (lf 4228079639) (lf 136355548954736) (lf 4228079639) (lf 4228079639)) (node (lf 1450145) (lf 8191093037137563779086) (lf 1450145) (lf 1450145)) (lf 1958059) (lf 3359091))) (node (node (node (lf 1613957) (lf 1105998) (lf 1613957) (lf 1613957)) (node (lf 3154468899) (lf 1022408385213284378) (lf 3154468899) (lf 3154468899)) (node (lf 1513271052884049936) (lf 747680005542428694) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 7986798679)) (node (node (lf 1140973581) (lf 6862999539014284247086) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 1022425979412856888) (lf 11879702697) (lf 11879702697)) (node (lf 136354006106264) (lf 8191237162221244547104) (lf 136354006106264) (lf 136354006106264)) (lf 3178765)) (node (node (lf 10805780631) (lf 17046683702) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 8191102043237306908684) (lf 16711622825) (lf 16711622825)) (node (lf 131407143297191) (lf 1044957166320730172) (lf 131407143297191) (lf 131407143297191)) (lf 3244369)) (node (node (lf 11208532131) (lf 76972458213388) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8560145012202737745934) (lf 1630279) (lf 1630279)) (lf 1941733) (lf 3441021))) (node (node (node (lf 335897) (lf 16107044871) (lf 335897) (lf 335897)) (node (lf 33538393350157) (lf 1022413883174158368) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973368853) (lf 8191210135125922136086) (lf 5973368853) (lf 5973368853)) (lf 136905775456441)) (node (node (lf 14026940557) (lf 119858445107246) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 124809334456380) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 8117423166527531106340) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195173)) (node (node (lf 12550627467) (lf 131953878499386) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 666610814203101198) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108807751456828358694338600) (lf 8191327260602071187536) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473755)) (node (node (lf 125906229436579) (lf 1022408384407977998) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 6051252713483388846100) (lf 5973352521) (lf 5973352521)) (lf 16175194287) (lf 981879285692973100))) (node (node (node (lf 1646761) (lf 6862972516317008347180) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 90166597746724) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441748167) (lf 8191102050933888303130) (lf 119311441748167) (lf 119311441748167)) (lf 25502122044)) (node (node (lf 14161207443) (lf 9371783757939645825076) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 1022435875822960708) (lf 134702591025301) (lf 134702591025301)) (node (lf 140202699612375) (lf 8117423167627042734118) (lf 140202699612375) (lf 140202699612375)) (lf 3309873)) (node (node (lf 87971266199692) (lf 131955757547606) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341879) (lf 6789095451536813932558) (lf 8523341879) (lf 8523341879)) (lf 893027) (lf 3260777)) (node (node (lf 127005338443943) (lf 1022407285298987028) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302214667) (lf 882786895388966932) (lf 5302214667) (lf 5302214667)) (lf 974947) (lf 98964972421172)))) (node (node (node (node (lf 1597579) (lf 1105974) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 1022421579084578838) (lf 12416524455) (lf 12416524455)) (node (lf 1062970471896088716) (lf 6789122477532624715798) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1728691)) (node (node (lf 11610988683) (lf 1144008871808450604) (lf 11610988683) (lf 11610988683)) (node (lf 8781442908838841073806) (lf 1022421580829409328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 7010510433512864399392) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 1253401) (lf 1116994970222805046) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 7010429357724455305228) (lf 31339772813353) (lf 31339772813353)) (node (lf 128108474179749) (lf 8560289150480558047288) (lf 128108474179749) (lf 128108474179749)) (lf 3178821)) (node (node (lf 6375858203) (lf 9371981942711529554020) (lf 6375858203) (lf 6375858203)) (node (lf 13356277955) (lf 8117360104038119899150) (lf 13356277955) (lf 13356277955)) (lf 1663147) (lf 3506547))) (node (node (node (lf 319495) (lf 139646433083399) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 124804905009178) (lf 11611234467) (lf 11611234467)) (node (lf 712787) (lf 7969786155846221561878) (lf 712787) (lf 712787)) (lf 16712130775)) (node (node (lf 2214731789) (lf 95662746550318) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 1130525564609478712) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 8191345248612301635616) (lf 50033349713947) (lf 50033349713947)) (lf 3178773)) (node (node (lf 12416393365) (lf 1144040757645852726) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 8191183108030599725068) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076843046387410583718) (lf 8191246185913173721150) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359063)) (node (node (lf 12013854883) (lf 1022425976460066828) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 8117504219226196017166) (lf 127008023044291) (lf 127008023044291)) (lf 7584211047) (lf 3359103))) (node (node (node (lf 1253511) (lf 16643981319) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 1022421579755667488) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6241853461) (lf 8191291199919214952470) (lf 6241853461) (lf 6241853461)) (lf 136905641238713)) (node (node (lf 1204243) (lf 136351119769646) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 127550328954940) (lf 33538930286629) (lf 33538930286629)) (node (lf 761947) (lf 8191345250811324891172) (lf 761947) (lf 761947)) (lf 3162407)) (node (node (lf 120409073868939) (lf 9372026955618059157562) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 6493929531958414721038) (lf 4094124077) (lf 4094124077)) (lf 136904835915977) (lf 3514795)) (node (node (lf 125906229502117) (lf 124804099702798) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 7010501419716539875348) (lf 14027399367) (lf 14027399367)) (lf 1974385) (lf 1080958476085460999))) (node (node (node (lf 1812045835) (lf 810742496161595436) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 1022435873675477028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881943) (lf 8191183115727181119514) (lf 122610110881943) (lf 122610110881943)) (lf 1720444884563640382)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 1022431477910601798) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 17047478490) (lf 8191183127821809025072) (lf 17047478490) (lf 17047478490)) (lf 3424567)) (node (node (lf 120957017686156) (lf 125358956118106) (lf 120957017686156) (lf 120957017686156)) (node (lf 17114325167) (lf 8191048001141289992206) (lf 17114325167) (lf 17114325167)) (lf 909387) (lf 3391851)) (node (node (lf 1035920284480454790) (lf 81370504724500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 7231979442191768993812) (lf 14698504387) (lf 14698504387)) (lf 811059) (lf 12080021511))))) (node (node (node (node (node (lf 286727) (lf 1035926879402246196) (lf 286727) (lf 286727)) (node (lf 3288670247) (lf 1022431474555158548) (lf 3288670247) (lf 3288670247)) (node (lf 14832771269) (lf 8191345242015231868948) (lf 14832771269) (lf 14832771269)) (lf 2007267)) (node (node (lf 11476787339) (lf 837764092583657516) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 1022418281623388198) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211661586583) (lf 8117423161029972967450) (lf 118211661586583) (lf 118211661586583)) (lf 17114587327)) (node (node (lf 810731505810817156) (lf 131953475846196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 1022435876628267088) (lf 31339772796967) (lf 31339772796967)) (node (lf 811075) (lf 8117423173124600873008) (lf 811075) (lf 811075)) (lf 3309881)) (node (node (lf 2214780943) (lf 126459138850916) (lf 2214780943) (lf 2214780943)) (node (lf 1564857) (lf 7010483402019495477262) (lf 1564857) (lf 1564857)) (lf 13355938164704931299370) (lf 3375473))) (node (node (node (lf 106501) (lf 139647037456438) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 1022435872735952918) (lf 12416589993) (lf 12416589993)) (node (lf 43435743043599) (lf 8117288050842128351254) (lf 43435743043599) (lf 43435743043599)) (lf 8523817079)) (node (node (lf 3154255887) (lf 126455380754476) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365777) (lf 1022438073504071728) (lf 26941189365777) (lf 26941189365777)) (node (lf 136903762043081) (lf 8191183119025716002848) (lf 136903762043081) (lf 136903762043081)) (lf 3383707)) (node (node (lf 2214797333) (lf 1035945568885194806) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 6493974566855176880140) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892455) (lf 990899676335603772) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 10551960982613844508694) (lf 1022399588180606988) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1613893) (lf 855761998687207438) (lf 1613893) (lf 1613893)) (lf 7584194605) (lf 3449251))) (node (node (node (lf 1630343) (lf 1080983766262743130) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 1022435873004388378) (lf 11745452171) (lf 11745452171)) (node (lf 14430134467) (lf 8191183113528157863958) (lf 14430134467) (lf 14430134467)) (lf 66527500640313)) (node (node (lf 5436219409) (lf 9371783754641110941742) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 124807723647036) (lf 3959857203) (lf 3959857203)) (node (lf 12765570287405265141786) (lf 7010591500505180471332) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162391)) (node (node (lf 7969822190145161576596) (lf 1026922976333381690) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11584834534455803985946) (lf 8117423153333391573004) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 57731273498697) (lf 8560280146579838173246) (lf 57731273498697) (lf 57731273498697)) (lf 3227993)) (node (node (lf 88253503491431971867082756) (lf 1130525561656688652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 5903633724897170210836) (lf 4899528773) (lf 4899528773)) (lf 7449927759) (lf 3506559))) (node (node (node (lf 1384581) (lf 17046757502) (lf 1384581) (lf 1384581)) (node (lf 792728653582860428) (lf 1022438072430329888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 720660606801412122) (lf 48934106488855) (lf 48934106488855)) (lf 9187586568371679461560)) (node (node (lf 1812127763) (lf 9372062977818008420398) (lf 1812127763) (lf 1812127763)) (node (lf 11363464596172608782356) (lf 1022435875420307518) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 69825364451407) (lf 828753594928267302) (lf 69825364451407) (lf 69825364451407)) (lf 3359023)) (node (node (lf 10403094669) (lf 15435874382) (lf 10403094669) (lf 10403094669)) (node (lf 4228341815) (lf 7305586271203111387150) (lf 4228341815) (lf 4228341815)) (lf 9150666052579048063176) (lf 3506533)) (node (node (lf 8412526040113757855876) (lf 1022435872199081998) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012101) (lf 8191102047635353419796) (lf 15638012101) (lf 15638012101)) (lf 13577312604388730732592) (lf 95666437537838)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269854748679) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1022401787874983958) (lf 3825541157) (lf 3825541157)) (node (lf 15906611397) (lf 693636810013884438) (lf 15906611397) (lf 15906611397)) (lf 2023635)) (node (node (lf 7453250302387237781643) (lf 102266124582956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1022424878693253158) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 8191327230915257237530) (lf 135804116066455) (lf 135804116066455)) (lf 2089209)) (node (node (lf 5838921751) (lf 8855464075059188760628) (lf 5838921751) (lf 5838921751)) (node (lf 31339772698647) (lf 1044959922884509788) (lf 31339772698647) (lf 31339772698647)) (node (lf 1859779) (lf 8191345257408394657840) (lf 1859779) (lf 1859779)) (lf 3473723)) (node (node (lf 6375612431) (lf 131956831289446) (lf 6375612431) (lf 6375612431)) (node (lf 12416589985) (lf 8560009904213916385294) (lf 12416589985) (lf 12416589985)) (lf 1941675) (lf 3482023))) (node (node (node (lf 1155205) (lf 117656804573262) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1044959918186889238) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 738672806287671318) (lf 1712209) (lf 1712209)) (lf 8523800679)) (node (node (lf 95667176464518) (lf 8855464070661142249516) (lf 95667176464518) (lf 95667176464518)) (node (lf 11216124826914795094032) (lf 124806918275128) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136354006220952) (lf 7969849211738563002400) (lf 136354006220952) (lf 136354006220952)) (lf 3260681)) (node (node (lf 5972959257) (lf 15435874358) (lf 5972959257) (lf 5972959257)) (node (lf 16711622837) (lf 6789140486433576091660) (lf 16711622837) (lf 16711622837)) (node (lf 108203214782563297027211302) (lf 990910671452045372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440975)) (node (node (lf 1319065) (lf 1022408384273760268) (lf 1319065) (lf 1319065)) (node (lf 15369543875) (lf 7969849201842958352398) (lf 15369543875) (lf 15369543875)) (lf 16175177957) (lf 3375485))) (node (node (node (lf 204817) (lf 15435874311) (lf 204817) (lf 204817)) (node (lf 1417261) (lf 1044959918455324698) (lf 1417261) (lf 1417261)) (node (lf 981902380672499858) (lf 7674701301061115166742) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712130777)) (node (node (lf 14026940559) (lf 1080959575597367342) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 118753900298300) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 855774093315112996) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 6107389979) (lf 119859250413626) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078634) (lf 8191345237617185357836) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642341) (lf 8191291226307494019142) (lf 66528037642341) (lf 66528037642341)) (lf 3359067)) (node (node (lf 125905424130211) (lf 1022401787338113038) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436416069) (lf 7010438369321756573716) (lf 5436416069) (lf 5436416069)) (lf 7449731119) (lf 810742499852582956))) (node (node (node (lf 1646737) (lf 1144040758115811430) (lf 1646737) (lf 1646737)) (node (lf 1062944631225090188) (lf 1022408385884373028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511405016791359471638) (lf 8191075029336124031002) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7315628093)) (node (node (lf 14161191059) (lf 837768491972378676) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1044959920871243838) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054863) (lf 855775192826740774) (lf 6376054863) (lf 6376054863)) (lf 3211569)) (node (node (lf 14832378005) (lf 119861129461846) (lf 14832378005) (lf 14832378005)) (node (lf 8523341883) (lf 8559964868217642598414) (lf 8523341883) (lf 8523341883)) (lf 9150666052579047833768) (lf 3457383)) (node (node (lf 88859811084653856798556166) (lf 1022399588717477908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8117396136133673811988) (lf 1663051) (lf 1663051)) (lf 132506789224625) (lf 11678048302)))) (node (node (node (node (lf 1597575) (lf 119855693643830) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 1022418280549646358) (lf 7046897705) (lf 7046897705)) (node (lf 990906280788394124) (lf 8191048005539336503318) (lf 990906280788394124) (lf 990906280788394124)) (lf 2056371)) (node (node (lf 1206988890464952324) (lf 11543363628) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 131404458745999) (lf 1022418282294476848) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076770979996205891734) (lf 738678303845810208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371)) (node (node (lf 963853893275631750) (lf 9371981916323250487348) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 6493893502061884063756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 13134568226422340206660) (lf 8191210153817619808312) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3244349)) (node (node (lf 6375563287) (lf 139654083887216) (lf 6375563287) (lf 6375563287)) (node (lf 104465954111648) (lf 8117315068041846112270) (lf 104465954111648) (lf 104465954111648)) (lf 1859787) (lf 3391859))) (node (node (node (lf 1105927) (lf 126452897726542) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 1022413882771505178) (lf 3959808043) (lf 3959808043)) (node (lf 16174948497) (lf 8117315072439892623382) (lf 16174948497) (lf 16174948497)) (lf 7986798647)) (node (node (lf 2214731791) (lf 8043591159733843034158) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 1022431476971077688) (lf 11879702673) (lf 11879702673)) (node (lf 1794139) (lf 8191246169420499304480) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 12416393367) (lf 1035953265466703926) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 6789194529629104635916) (lf 16711622809) (lf 16711622809)) (node (lf 9076870068535266394310) (lf 7969876249829001691198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260753)) (node (node (lf 11476967587) (lf 124803965485068) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 8191237152325639897102) (lf 56630687948871) (lf 56630687948871)) (lf 15906676909) (lf 3473789))) (node (node (node (lf 598057) (lf 16107233392) (lf 598057) (lf 598057)) (node (lf 59927477755949) (lf 1022418281220735008) (lf 59927477755949) (lf 59927477755949)) (node (lf 6241804357) (lf 8560145016600784257046) (lf 6241804357) (lf 6241804357)) (lf 16712114393)) (node (node (lf 11879587985) (lf 125356003328046) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 122052435230780) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 8191210142822503530532) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227941)) (node (node (lf 14698111115) (lf 136351925076026) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 8191020979543525720078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205487591464) (lf 8191345275000580702288) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490139)) (node (node (lf 99517413531813) (lf 1022413881966198798) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094345) (lf 6789122476433113088020) (lf 7047094345) (lf 7047094345)) (lf 17114718439) (lf 11543814188))) (node (node (node (lf 7379454317793767374980) (lf 95669054717996) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 124805576097828) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 7010555466210603302938) (lf 119311441748119) (lf 119311441748119)) (lf 208914457788476)) (node (node (lf 12013756563) (lf 981883680853704756) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 1022438074846249028) (lf 134702322458773) (lf 134702322458773)) (node (lf 139652943790294) (lf 8191210143922015158310) (lf 139652943790294) (lf 139652943790294)) (lf 3375413)) (node (node (lf 120957017735316) (lf 136353804124246) (lf 120957017735316) (lf 120957017735316)) (node (lf 8523341871) (lf 7010456380421731205134) (lf 8523341871) (lf 8523341871)) (lf 893003) (lf 3309929)) (node (node (lf 127005338427555) (lf 1022408384810631188) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663171) (lf 972858889278554132) (lf 1663171) (lf 1663171)) (lf 974931) (lf 98965106638900)))) (node (node (node (node (lf 1335443) (lf 125353251864630) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 1022424877619511318) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472298741900) (lf 720658407778156566) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 9224480056518695862450)) (node (node (lf 11611021453) (lf 117659287601196) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715651726) (lf 1022424879364341808) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973401673) (lf 8191102054232423186464) (lf 5973401673) (lf 5973401673)) (lf 3416479)) (node (node (lf 1677910037) (lf 1144016568389681206) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136309) (lf 8191020978444014092300) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003074085041039229124) (lf 972881979022753852) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227973)) (node (node (lf 4228046863) (lf 9372063008604333998182) (lf 4228046863) (lf 4228046863)) (node (lf 14161584323) (lf 8191147080333092323342) (lf 14161584323) (lf 14161584323)) (lf 9224444023323630321834) (lf 3252619))) (node (node (node (lf 581639) (lf 14362386518) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 1022421579353014298) (lf 12550774955) (lf 12550774955)) (node (lf 745555) (lf 8191147084731138834454) (lf 745555) (lf 745555)) (lf 17114783975)) (node (node (lf 3288473613) (lf 981880382318624814) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 1044959920468590648) (lf 16174686381) (lf 16174686381)) (node (lf 12765570287955625001034) (lf 8560289137286418513952) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195157)) (node (node (lf 14563877013) (lf 1144046255204073526) (lf 14563877013) (lf 14563877013)) (node (lf 33539064487963) (lf 855760899175579660) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076870067985174806694) (lf 8191291221909447508030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 1351717) (lf 1022431474018287628) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 8191291195521168441358) (lf 963880284776317062) (lf 963880284776317062)) (lf 8523751535) (lf 3383707))) (node (node (node (lf 1384583) (lf 16644104312) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1022424878290599968) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973254165) (lf 8191345243114743496726) (lf 5973254165) (lf 5973254165)) (lf 16712016089)) (node (node (lf 1543675923) (lf 139649654702126) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 127558583386172) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810651) (lf 6789194543922755797030) (lf 1810651) (lf 1810651)) (lf 3211559)) (node (node (lf 981886983751221386) (lf 9372062984415078187066) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094074925) (lf 6789077437138304417806) (lf 4094074925) (lf 4094074925)) (lf 136904835915945) (lf 3375461)) (node (node (lf 6641602578041397330052) (lf 1022421578547707918) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 8117306064141126238228) (lf 14564270279) (lf 14564270279)) (lf 62129454063665) (lf 1116987274514333740))) (node (node (node (lf 1812062219) (lf 98967589650476) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 1022438072698765348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415303) (lf 855768595756974106) (lf 135804250415303) (lf 135804250415303)) (lf 1720444884563509310)) (node (node (lf 3556974613) (lf 119858847760436) (lf 3556974613) (lf 3556974613)) (node (lf 9002839869819446395028) (lf 1022435875957178438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17047478486) (lf 8560118009296671146032) (lf 17047478486) (lf 17047478486)) (lf 3473719)) (node (node (lf 2214813719) (lf 126458467762266) (lf 2214813719) (lf 2214813719)) (node (lf 140200551866543) (lf 8559982882616152113166) (lf 140200551866543) (lf 140200551866543)) (lf 909355) (lf 3457387)) (node (node (lf 1035923583082487942) (lf 124804502355988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 7969849205141493235732) (lf 14698504331) (lf 14698504331)) (lf 679987) (lf 12080701492))))))
set_option maxRecDepth 524288 in
private def p23884 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35a234bc697001d3a3605580871d1702242cf4e8980b2040435f86aa9d0f166412582490c3e3a16223844900493a0e2e2852c9cff033c73f4e8187420f0273fc089015939f60208045053939ee2e684f301523674140cdc90501356e2d581c504b5352e023849299bb356c66e85151a9534fe25484969a7b2ecc69f84231a7939e628285c90c6e39e273bc36d1ced39e60f5852c9cef17343844dc18252370273ac3731ce707ac67746f78b52140c3af86f70f5e146c17484610ced39c62d486728dc71e3c3714d6b87e635aa6e5c031006627fc53b82e1155d35ee11b8d7a8e1319cc6e587088e631e3c3984e6f89ca19ea736c4750c3d39ae11b8365068939a615f82709ccf00c40198e629ccb00c40198d8a9cc70cbc17c4d979b2e1802730c1c514ed397e1028a949ca3394402c4e5d80b2394404b4e5b8ba214e23b2c78f0ec91ab63cf86ad00b138fe71f80589cb31d8c3d387b49caf04dc03b4285850a07ea363c7ab0d8d1e5e3d987970c0120be2118467105d1afe3d686be9cab0d6c4474e53910a0d6c4494e519c8e1aaa3a3c7470f3e393e36881ac9c9b39344b684e312f1393627284e712c11ade4b184ed12dd03be07786b69c971f0c37ec7a70df91e663d387990c0139263cf87469c8f1eb435b4e45861e3702721c14301ae01da3e7c35d06b61f3a720c0d900ed38fe356879f0e691b5e3cf86d6828b051403b4e3d84660d741a34e3b8566175414f4e399c0635aa71bce1d09ae167c71ac44d08960904719c23d004938c616b82d51bd91c4e165814f1b0a1304389871b0eb138be1b48e048e831e9c3a047338eba1cca716c0db00ed38ae38d87129c530ac414d476f8f1e1dba6ebc3691bad1ef6165836706891c263de87091c4f19f42fc83449c4b177434a4e239b261eba710c15906a537ae0ac8d6e899f19b41bf85db0b3e133c1ff83fd1bd60d5a6edc5051bb5387e31785c50cf537ae16a8dea9c3b165c30c84d69c370edc29544c38ea2130a70cc09b011d37c606680ac9abf0f9c03b43558cda35741aa8d5f05aa0b5c6f846af8d5e01626aec66d0b3a09241258d5c9c2f1b44381c79f0e051c1e3ad87069c2b16fc33d477f8efe161a709c0a9163537be336861d05aa0b5c6f784d89c2311746a147b18cda134c30e83568d3f1a7c3d84e0f8f5e19ca1a9c66d048a0de41a94e0d848a167a705c7510d4e130a6ffcdff0e810d3e336824506fe176c1a786110d1535d62dc8d748e9f08fc6ba46a78d4e1d3a6f3c7bf0e9d130e26184c10afa379a0aec66d049605741aa4e098b961a02703c7bd0d4f1a9c3d786709c0b18cc33f47518f7a1f04353869f0f5e1d447024dbf80b236fc1944e058986380e2bb8670895f03c408d44ab8cda0d4a24cc4ab00e612ba249c4990c1e124a700c5cd0c660dcc33e4dff8f4e1f0a6fec6710d4237ee31785c50cf914be282852e9bf3087c10c85209adb143428881fa8ef71a9c3bd85869ac3142c3058d6d0e4a087c29047578eae35846ce46a38d461d5a6fbc66d06a937a63368de89b13139c33887af0d4e1d3c3de8d889beb363425f4df38f661d426f8c3ff1bdf0ff40124ded87f60fdc0124d8d9b1a1d426ecc5b91bb137ae16b80249bd305441aa476d8eda1f0a6f3c5f70cf5379628785110049378e31884ed0cf537862f187b10f661e223c3cd650f0d1b9e2d38ddd0bc61b9c3df87869bbf16e46d6470b8b7e19f2376c50b0b6e36b2350cdcb0f79109e282870b0e1e1a7c35086e90ed61dfc140852f084e161a352c6a50dd91db63d3876c9bbb08c4154827c9bb70edc2974dd9814609ba6ebc2cb0689375611b82cb0695374e09c81149ba310f42354dcf8b2a16246ba4dcd8e9e372e3df87ae8dd71e3c3754dc98dd61e3c3e24dc783f217640fe4dc581d2041a6e1c04503f217643924dc1864e01646dfc7050d5f1e143574dbd873a0f02181c033043206d40f142f985f2182c18140ef8f5a1b3a076c0ef01da187a6ddc2cf069d36e6308861d092111ee239847b0c3d36de07c84cd089d36d6018813d00ed36ce28685350b3d36c60da81e09b5f086c10c82689b5b19b411f859e9b57011410e80769b53084c1924da7847616e4244c3f90b3d121624484850c3d36961ee84389b47011c1f080769b431434334863f0c3d367e1f586610bd615ba36ac7ad0da91c9610c8045036a07f2005c285008a086c0ff40018016000c000805907721aa4365c7ab0e4906a61a581a90e161ecc3654335866a0cdc03b4d9d8c660dd43414d9b87d601da6cccd990cee1ebc35387090f2a0d142c186009b3315d42bc8601068a365e3cc87a70e19365603584ac9b271efc3844d91859618cc1a58d8f9afe19f26c6c69f0f8115a62b484d89adf19b46b74d798a0616ac6bc4d8b859e0c0228fc50b0a3d35de3358d769b13172c1f9867b0bee12fa6c3c32f05f936160a7834a834f043c0d34d83875e00926c0c5ad06be19ca6bfc7c11afb1ecc3854d7b858e0d126bcc1c50a3535de1fc84d69aeb028c1364d738cda0d3a6b8c74f0ea21a9c34f87af0f8219c42b9867a9adf08fc1a9477d8b9a08c433e85870f821ecc3be4d6d85aa07f26b5c43f09ba12fa6b4c39d07b618841d94d67829e0d1a6b2c7bf0f79358e2d686709ac31a8c3e34d5f89ae18741aa4d5d89ae15a6225844d0049159e2b380750ad1) (q (ReplayFast.packedGroup 6 0x3dc30f4f7f820200240494f7d8902045a7bdc6d70d72024a7bcc51d07653dde24583be9eeb1b6c3624f73861e06cc0f8410d873a04342ad83b29ee317ac21c4f6f9c8e02527b6c081019202b2713cd651b26389a7b5c67d1afe0d127b4c26d04de3d9e11081e29bc337843384f6585fa0c047b1c22303c1357e01a8d5e9ec313744bf4495888a12527afc5730cf93d761ea8b089eb716b43394f599d0a12527abc6110c3a1252086c3db02193d560d981c684c309840f04f53806a00bc20c42c983d61e7a0e0c2c903820ba27a8c13502313d3e06580ae9e9b064c5c34f4b86ae0b5c08d4f49887a3c327a3ce871ae53d1607881169e8708c477c4f398c4e3c923acc7590d4638ac3e38f389e83071428c4f3f86ea381279ec2c50f313cee1bb867e9e730dbc340867f0afe17e41a54f3786b635ea79ac5cd0d013cce31487989e630dac11b8d849e5f08ec1364f2d84760a7a172c1c505c922be2d485ad115d3cae2ed837f0d153ca61678e871b753c9e1f985cf0859161e35285869e4b19c4350867e9e473a1c6fb4f218c86187a78fc5b51e3b189428f4ec18c423b0278dc581097d3c1e2d68f069e33150473c4f17887e130278ac08100493b8e2ed8ee29e2738ac3dd86709e0b171478287c31b393bfe1bc8efe9e230b147824f0f8b963672786c10f094211b23abc13302291c4e0a78713098215fc3ab4f0b83ba1482784c38b0e9d3c1e1af86769e0b141431b87989e070b3c1a84f018a8214e277fc2451b753bf60878c509df708cc1ae87bc9df302a42e7827e8e2f028c2dc823b056209b2360c7170d82040277bc11b095e03cc1a84ef58d661eba779c07500e212d26c3c6231b0d3bc62ce826c9ddf04e408c4eed871635ca775c2491ae53ba60ee8dd89dcf0b3c17e4ee5826a0452771c37d0d153b8635f86a89dbf16d41d94edd87f23b1a76dc1591dad3b6611f8d729daf0fe426f84d69dab0b3c30f4e3f9c7e10ca769c5a90ce13b4604380b09d9f08fc6dd4ecd83a209a2765c43f1ae13b0631d8ec09d930de47414ec78b72028c20d4d7189ba15f671c8d71097e1f042be4ec59bfe11b22bec57d0cf53b0e2a083b50a6d3b062ad8eb69d7f08fc0ac8df69d6f14dc29e85890bb237e475b81f89d7b1a843394ebb8372077a75cc15906a91cee39d87b89d6f06d42904eb5873a0efa300c7430c013ace2eb863f0a7e14dc10f85709d6313742d48d889d5f087c0fc4ead8f7219c2755c79d0c923aa63ae87a0876316d41d8851e9d4f1e5c3e04ea586360bea751c08501553a8607481149d3f03c474ec13702293a6e2a2864a9d3308fc6fb4e97853e0a8412181fc9d2b02140584e938d561bd41574e919b9a19da746c5ad0ced3a0e1228d729c7337cc34f8e389cf70fe42684e69810a37c272ec085015938de15b82b500ed386e06780ae9bbb08a42b54dd5887e36de1f984be85770af415d80769b2303c408a4d618b5a37f269fc4930922112408a47bf846e0d2a3d9c0cd015d04361ce83c28217042c08686970d391eb62508648884f173c21347ab804e39723d3c66b1c6d133e12284ce8f4b0104746471386ce1c4a373c2a90dcd15a633585688f3f0dc473d479d8c6a386a3cdc3691b211e562828e828f1f16cc7344285808a0a123c6c63d1a7d1e160228d608f07170c6ee477586ca37523b4c4731b6d145e2818516820300a4080452b8a0a14aa0e4c02b0391072e01581ca838f00ac0e343ad805a0eb2049c027012502560138094812f009c04b4111807604420f7c03d03dd07c601e81f083db00f40f643bb807e0eea1dcc03f077114b6282852c8ec31ecc3b046b38f7e1aca3aec7bf0ed11cf63df873c801f1e1400746d98f0a1b6239bc7850ee91bce3c286f28e531e1439b471f8f0a1ca234dc79f0d351c6e3cf871e8d831e7c36046e58e361b923a1c75d0e851cee3ae873a8d9b1d74366477f8f1e1dfa3bcc78f0f191d8e3d387a48df31e9c37c47238f4e1d8a38cc7190e451dde38c87788e9b1c643a647398e321ce2396c7190e591d6e3ad87768deb1d6c37a46e18eb61b8236dc75b0db51a663d686988e2b1eb438a46978f561a5a36ec7ab0db918063ce86008f031e6c30046b38f2a18022c3c7830b0d1ac63c0858680b31acc02c46ab8d620162354c6ab00b11a763548058801f1a74007469b8d36003a34cc699001d3a3e0df851a8a33140c28c451b8a06146a740c0471d01374e0218dd29be301046f84e5b8a1a396a3a7c5b90e9d38ee11d8e3a9b8708646e14dc7808a371a6fcc50b1bf137160188dc49b7b011c6de44af808612ba6f1c5cb1bc536ee3368dba9b6308646d84d9f8456367a0fcc04503f107ee02281fa83fb01140fe4201808a08021e1c04707850f0602383c0877f011c1df468b8cd21a2a0ffc04503fd078601981e089ab19ac26a44d38cd6134a1abc66d06ad136633584d889a319ac26844d78cd6135a1d2c50f074902c602080b08a7f143429f41178086045a08dc043023504660218118815f010405740ab808202aa056c0410159041e0188106822b010c08a45218a16148229ec50d0a7914ee286853a8a73143429c45378a1a14da0efc03303bd079e01981e683c700cc0f141e5806607921d9c03507650d4633683508a47142c29145258a16149273fc0411cfd38763358e1c9adb01146b64d69806a) (ReplayFast.packedGroup 6 0xc5a861d089076541ce1f39072a183190c29e50bf807604943564f1d83be3c740f050bd8c42148285dc247052a3a2a85cc0cf1cb942de28e81e2a16b085c09886aca167033475140ef81de06b27bcc1e100463de2858c6f30da542be31e849a9b3708a46cd50ad831e2d82855c2d1004942a62d8859e9c8304d47204ed58cda3b526d6ce991b5a429e0aa81511bc90a0e14187a5819a1e927c8c3dd07810a860378f9085330a842ca8298a14b14142de877aa147135426b844509fd42861678d86834f13c40d3509f86d6347a76fcedf083535a66f28d69073a187c16a8024a13b1edc84dc7650a353eb62d18faca133032c72e46cd888a13d426841a79e7e069c36687c6a12f0e542f94eab8c6a128475550958b4a3ea204ec09d0482023a708ce111805424e11b879a9aab2f046aa84231aa111a61e7839b084211a2848ce4720d1423e2a28328a11b405c2aa4f8181f23e02845c07b016a0252844c5b50a410ee621083b8a10f0054009813f07d201da842c3df00ed420e01f8e4ea1031cb402c507f81e205d21dfc021077d41f634384fca0f7195c3278fa2a0f300640565077819e02b2138c1430969099e133858f04e141d61f684b4877f12041df46c982221b241dd428b82860a2a839c51d0ad941c629981fca0df0f9c1d9506d8d960eec2328118a0d70f94256506980fa02521dcc3c90771419e1158076a0cb032c05650638d9e06b2234c4690771418607481169b4708946d144b387d212ca7c3c03f1f0d0bce0dc82d885d70bcc175861e9eff391c7bf42f5845615b2176c10705da0bd430f4f7987ce3de27f8c2191fe1417e03d80929e8b04e47a2428b805e034403b428385060a2c2cf505d81c20b84080505b87c214cc74050598dc207c282bc3b30042041a82ac023003e0ecc0398106a0a703c46e94d9580de3652828c2050366072a827c4390b62107275ac3db1d69366e06d8d9aa09b0a1c0fd801b0155411e4fb8529140936be6d781fc9c8b02146f24ab18b32411a50ecaef13722ac45468a1d042e009c05e812d1c89412e81a8a73155e0b8c4fd5049816e2792823c26f1ece09b2822c5df14c540c64f9812b14c9244616f81290201243e285850d121a24442a5890ea05f40bc57d83cf1611397e8188e5f1505410e1718f54a08317b42b3503f825e049c504503d8192409a81dc033005e09ba81cc0bd206f01f40494f678a1614447b35035a06a27fc16e89f4a06b0b7c1708a76a0672a2c16f89f6a06308441058a6ea05f0f5c1e98af2a05b02f406289be9eff1afc7bf502b85e2408a814c03d00722752813c08101550ab62ef82aca04b409455582071529409610a820b1509212e01e884b15292806500845f15c124562a28914a047142c288900ea043145452f501f8c1a1864286850f0782125a80ec5850989406e2858511044a078a80cc50b0a1e0eca80bc75b0d550ab613b82aca02b0c3c508500b8062402a809c3e30765213e017884e90ab29cc28a8ab2909f165c01a841c9097142c286884b109e150c42a501183fa0a6a4b0c4f312c1403e11181e2a01b1f0c6fd46b78cf2393435b500b81d6020c6f250098a16143403980710ad5401e1f585ef200b036c21c500382ae054c01250018b7e189c33e4f0b8c4a3c2a7ffc4e512993ff62c4858f053d3fee0de82d89ff30c0c7f885b70a3d3df609c8f7c891f0e741d94487890e123c30f4ff78d7e04027facfa302353fce10e81fc9b8b04cc6e24ff1836a077a7f7c21b045214f275bc6110c16147c1ce8eb69dd70b547754fed8a7e3abc29b4feb8a4a089428f4fe98b6a0ebc2924fe78b7209ba7f2cb4119a6094c6824fe38ca2196430f4fe182b2137c1aa4fdf81963a8a7eec4f31191136630e84d88ad31674124824b0ad13f6e22084c69ae310fc2738d709fb318cc33e4ea58b5215147524fd78f4219326aecebd0cf51e76282879c899b067c5c244c98c3a13242668d5d06ad36de3388dcd1b6d3f5627a868a9d571704282854b1d553f4e09b81188ebb1d743d74def80d6045226cc4d907fe37ba248c445092139be3188e6e9c9f1ab47274fd189ba36227e7c0bf0556024c72386ee9f6f3edc32444558cfa15fc1a242e78df21d8c3cc82e708aa19327e6c64b0ec61e2a7e5c6430a6d3f2616286b29f8f156c3334fc5829e13027e1c23306893f060da81f8834f0dd40d34ea58f8a1f0c3b287630a32192c0df8ea49f7f184417d4fbd83ba16dc13447618ec21e227ddc54f0a323edc3254fb98a9e145a7dbc7610f453ed66b2867c9f670b4c08182fc9f6316d420a841d0a3e03542b2856300ed3ebe138826d03a209040124fad8a86145a7d5c60f0ccd3ba611f8ee89f530d6c3394fa78f0e19ea747c3a71d1d3e960ac84451dad3c2e2db8f0a9e5319b4794465b89ba228207ac0f301ea196c329861e9f4703d4079861e8d3b176414d41ed83da1a7220fc5890b26106220bc41f0b1a105a7d0c2d5049237da7cfc101064a1c1c36241ed8dba07b413980aa9f3b009c060869c8a6314c41e04f9b8b1e167420d4f9985e2041a7cbc6250a491b2639686c89f2b00fc01d8c5a8deb175c34542ad8d561bd41564f9387a61eaa7c8c06b09653e3e06a84389f1b137c76e4f8b8b12164c20d4f8980ea01b421c4de18b4a37827c3c3cd0d593e162c6859d04d13e0e19583969f03))) (q (ReplayFast.packedGroup 6 0x144470e884f200546d60198031060146ce2ed8fd58c823f528d8c5cd1d7946be17387b49e47190c7914759829e13ac3ac84c0a35b22846b88896a357139c6ea4ecb89ca3b2a8d4c5cd0cf920fe41f88411fc2468c4b7496189e22582464c5cd11913ed67da87ae88ab1c343e18454a1a3434427984eb12c543464c284e912d923262e588c89af743446bd51a78baa38328d2c94f12b2189c8d1c4eb1d954686304849aa33f028c0bc519d8142106a8cdc863108620cc3138d70a333152c482519782b23c0a8cac3f909be1b328c9c94d128a3aac4a951918cd2176c6d3518f89ba46363539150a317433c4be51898ffe38cc481516591fa23e4482843d094218ac2779164a30f137c444881d103238cc496518591aa45444645183929e45444a2514187f2137c76b8e1d089611348a0859e9ea701a401a802f00c6413c7a95181859e0dfa8bfcbb118a6061c658517d856645ee11d8d74a2f30b3c11f8dad1bb207446f451779d562412189c3130f3145d61de8feca2e71dbc2965171a25a10721bfc37f1d053f263168fc8a2df175c29b516d89c21bd28b5c5c30bc945a601a80330a49459e133817305f145961db846a8ec31d843db51638c92116c28b4f338a0a3cca243c0471d0a121c07d51619b9a3b4a8afd0ab0c3d41860829060a2bb10f4899515b8a2a0eb287fc4dd1e2d3eae26e90fe95cf18247d54a0194022b9a8acc63b0a6d455e30586110ccd45562da90bca14b173c3bf43419bce169426e912f07e60d0485244538c92114c7dc5153808a011c29f515189ba453a0fdc07503f5453e2748dd4a25f10fc89742e78c5a0b14173514d82b243b28a5c1eb0f0514b62de854b0c5214b28a4ce5d053d451e3208490a28b152c314864aa287053c88e51338a0a44ca8a0c2470486009289fc3ff07fa42ac01281d105f515863128560a27b16ac28b513b81463e6c6ba5139888a187a89bc023075e37d289ac3b3082d1eb631587ac8ec31b8c12e45e78a9e19243d487650ef23ee42f383a7085e10522f0cfb90ec217822b8c5390ae214fa899c6350f313c060f48f00a26303ac083509b874e426a897c3f309892e3e65f8b8f034230aa896c58d0b3a09ba895c033005e099a894c02102bd12262d884889e7b18b479e5127815213a45d251259946318c0cb8c1a9847059c178826697132e240d08c22997732f422e8cbaa2472e1460f81a1195544865c58c27034232f2856d121215a312a890c18b030e2ea286bcb5f21ad447e0eb82f8a1af329c60e81a117052d7e86b8c47031e2d7a5e3c0a302f92d4e5e38bdb03422d4a590cb2d162a0684590511d887e13a41f984c6a237063c5ae4ea983d63aa22b4c245095513662b484d91bed44662a08d838c4a360a5ffc46117fd104e20284130b3d445e3bc85e49f77168c7dd51158a9e1462889c5a30a9e3ee4888c7610bc5443e2c48593082944362e185e2a21718ec29c4d838b6a147c6c18520a21318842ad90888c9b18ac250864ca11b0f5c8465107827e041a1dec047077a0092882c42f082d440e72e8298a20304e408b408d811a020c20d50ff887e13123d8c7b10b3a135287ec29b1be20a8a6fccdf903f936e66dc8dd3093515be2b785209fd73fac2b7851ea1f737d403a83e703be1482754c6290b7a152c2968ea90c9539be20b841b006a37b26c1c1d51b0537d62928feb03bd1bfe737844109ca37d22b8c3e10ae109f618b827d0dd61bfa7dfc6031f7d3b3611e8ecca1f31d943bc851904a2178a87bce950162021c6fb50f58b521462879d0f12006134c26a844d07fe0092878c44b07fa1342877c3f9014616e420e43a380460e8c86c50ed859e3a62875c10302ed43a6874861d09a13e1617c8f8504ce059c26b50e989aa1344304844b05f6074480147bd8ce6388c3de458787e6161c77c50e78a8a39e2872c54f21bd3da62dc8f689f9b3f342f150e386be08c41548d811ab61b9637287ba9d7b3af433e4f379f52388c79b50e18a8639e27e1c2c706b23f0a86fc31f0c5a192a085c03b02153ec63108fb09e4719b47914f478cda3d1a703c5a51c0d43562d290d485db04f41764f9f82523e7a786c6391e193a1e3368e869b1f18cc6c750b587b242d27ffcfff129d3d2631c8f488e2713ac38946e78b861b9a86dc2cb21b543662eb90d89fb316fc7ec4e418086390282ec12920b9417e05d905ea0870814821504d819a4132427c58b109d04361f3810c9c73137471c4e9b8c523a6a863c139218d41ce1129072a16f089485b44b3828612ca04ec3fb013941c609990609f83087c8384f55840a3d527dcc5a31f712ac62c58ab09f3304f47cc453187c214c23cec5c70f393dde1ee8f7684c3088413048af8b4a22ba787c4f31e1d1e563178794850b086c1424769873e1da210cc2191f81123e1ed848ea1bb0f9480c46f58c7e1bd26e1c1b51b8536f61ed8dbc9b6300cc6d84d8f86d2363c6eb50db84660da41a250d98c7e3fb286bc18703162e92703ce071fb142ae16990aa9bd337b47188de8a1ab3af47ec4dc99b923be2719c0a30a160fe43d3841d0b3e054c0ab83af1c65434e0a487a6a1a338ac3dd86748ac315841d850cf8c4a07746ec8fe9048208f401282d302060c02866c3f909be1352865c2bf0e9d3dae2b985791ed505161138144a19308840ef50c78906045a862c7970df6) (q (ReplayFast.packedGroup 6 0x8f421d844d08963ccc80691b6984722b44538c23113e37ec21d91330f851f262228c23057e38ec2f4d12b0b6619ac76e91ef1dae35d42f484e1029208bc1a5870f1c561dbc3e48e2f10ce264c46f8e3321ce2632611c66b115a1f643eb88a70b8a37ec76b87c10292055c0a98d7d0f361dd46f2822f10ee175424446018a5621343488fb9184618046a384df0c8a1bd427a88c89a8f3ee46118601232a137c6a34e8f84763ef26a3c645093234846a0835b094225d44b988fd0b4a152c2de86711bc2351c3db82a50ace1dbc7de8e790476234a68fc4f523dd180645485a50ce21edc3da876f1a3e229c37a84e109ea180268fc54b22ba39e444f91b310ed308e32284db23ea18a437a84e10c02232631f85d722a619ac1fc85b921de3b747a98e3322c9180632284990c02227a314c4db23ea18a438b80a321de3b7484f83e30872036406d817d072e308c0bc4629914e22a444b83f91d561b3444f452b909a19147dc88890a5624d434a86270c52426c3138eb31bfa23ac1ad8f6a8c530afc26d87171aea23242ca8e8f0cf914ae34889310b4a407433887b70f6a1dbc3b18d1f125e18a4295501d8c8a136c1fc871712421b3476388c11c36126449280a909422eba426c2cb058e23ac2fc8645109a24d434a901d1d66426e49785d1213619c43d78d650cfa172c490509b8cd616842d485ad230d407616582c711d6207440c85f90cd6136c759892f0a1a17442448e8f0cfe19f427085cd21e6090c4604e8f8b6219ac3e287c10eca1a7c8e68889230e43bc05185a91d1d3ace40e88191bf61f143e087650d3e473444480a3219e1e3c49681bf0a8a43d2426c2cb0bf21a4449885a5109a19c46ccc7b70f6a1dbc3b1852b125e347e37a85d70c7e13d48ec89248a57152c2de87ad0a56192449283b5093a13d48a3484d859624c416388eb103a206432284db07f224843668499124a12847558d1f125e0d7444490ef219e3b1c24783e31d65115632284990a0a2b942508972868740741a542e78c8a0d0c426869524160b9c8d2862d08aa10fc26e8d9906b6242c6b888f888ab191434a862d087e13747dc8455057e44ac84d85030aea15ec33887af014635943c7867d03ba263284dcf5f0f32219c3da8ed3219e263222ad1ad11590b9e905862d129e26147dc88a1213623fc18f835b08aa2b04173509ba136462c33887af1aca19f42e6871711a9462e42188450b52462a84dc5b3057e210c42284db22fa35d405190cf119216743c7897d0cfa10740df85a921361f12905c2cb234945b6414882b0b5216b44a890cf111d21361a1862d0d22460c905898f109a137421f8d9906b6241c2d286710f6a1ebc7998de70bfa24124c7c43f12aa13742d286710f6a1ebc3cc8f331bce16044a9916d097d213631684dd087e3ee44c785a50ce21ed43d787991e66379c28185fd130e229c4268851219d263e21f88a9241e1ed43d78f331bce17f44c7520f90a6215c76990cf131148362508ae4a417460c316894f1302169490588ff063e0d6c7d491af958246ba905cfb9114226042d28843108a483433887b70f6a1d943b1920b0f32462c229c54f08a548367dc88a11086211490590cf0f0225f48b1c45108ae3eda7dcc23306ba473471183449f6f153c7db8fb88f03169442188450f021e643cb87650f6a1e8c8e688a1219e25f42a79162a417210c4228503158225f41ae90cf1141460e165912f929e255426e85a5230619c21a1c92b12320d0c7e2c9350c4e1dee6b88920868710fc26e86911262169433887b50f5e379c2fe892f06863cca2fec43f0dea13847e24343924217f46f383f30b8244bc1a1877a86130c243265209887a12845728798a40f35fc1a5520583d614b27afc7970f321f043da8f5ea40736047e487ae8c030b2c250843d0c5a0d9c7868ae50c01480674283bd092e41d429b51ff86de3f0a8fec8a50e2e235a8fdc71711b547e62a785030c4e1f143e187650ec6114c3cc51f79b261d7a8facfd50b261b328f9c18f174d359e85287548aef053c26e8d670e2238ac35187bb0aed42961f990a48aef19dc2bb8faa801f003c36951f18b2a09b28f7c4df1cf53d7e7af8670a3c347841cb51ed89fe43ca8f5c3af074947a62e584f30cf5479e2d9826ca37b0ac41368f6d1e5938ee15f85b31c7608ec8de51e582923b5a8f1c7171159478615c86948a5f171429751df8ce21ebc6f3915112d939de1ae82330b5a39da747ce8f0f1d380e6f9869f1c063eaa8eec36d23510a06140867ca3b701bc75946a78b5a1a9c6b551d989c23b0a8eac5d31c6545de1fc86cca2cb0f8c75a8eb29d8718ac250843d0e821d8c2358ec30f59427e84f85a523ae45943da8fa922ee23e28b2c64509321d048b2835b058e475284fc6450932241c4ba88db06b6128484f51d791fa471c46951d5887a12843158acf0f31474e4a9854b1bc1474648388db06d635ea8e7c4df21dd47361ae8f5a9af70d6c6bd514f9b9a43fa4b3c5a50ce21ed43d787631bce45144bf914f12cd472e0bb817d0106057a87dc4dd0cb625f446a90e311fd15be0ef90fb0add47264a788d5238e23fa826c21b2099460e3d78de72305471e1b58f36a38b086c16051c3915e19c28e0c6070a1636c417d51bf9eda0a728decf6d04d946ee11987bca373388c71e51b790ce218c012484f8a1e) (ReplayFast.packedGroup 6 0xae2189cae918a60c4c67a456f849a36ec2ca8eff057218b430186250d221a2c27086fb0c5616742c7856f0bcf170c450897d115e0aa42a791131bc2116c26d85e68df715bc46a462b930215be26e914f2385152e03582c0898345a489b856e857318ac316854b087e137412682b90982242c1628669131a3bac322873d0df61a5239ec5b51dd635bc25583510496182c16b9137236d1bee316843f09ba0b14334898d0b6a0c7c46f8863029205540a88e03236e1bec3d18371075e193486f831712f215040f5851f1326180c2e891748cd3140c77a8ed28983137421f84b71d9e3c0c45681491ac61ebc6f390d1098115be334856e8cff1c5c2da91370ade45a42ec8669a2a6009215cc54b096e191434a824d1d92186c77582450572175473e82450cda16c48cd8de9234d18ae2a586298c5a468a0adc2d702b60d42300c85103d61fba2b7c5b522d215bc89b805f004917163ec88a71e32360a2a5c645049a152c24c8583130a25bc25085c511fe0c7c32687a11aca378c4b145c592de3bfc78188d5095e0dcc77e4583849a05641a8861d1db5152e12686450d2a152c2e28583130916be1b991a88b07210c42285af0a163bac2c1897f0c5223fc77f8ecf0c02235445084db06e63582314c97f10862114316866d063e0b143148e31234e23541b981eb1bf6392c18b462992fe3bac76c8e8311422354100835f1ce9160e2d78eeb0ab2190c2c18e5b1d0635cc0f4896311aa08bc3cf46018b5e3c0c6dd815502a216740128d83075e17ac20a45c59f4a09322a5c24d0c8a1a542e2854a8bfb218c4338fe113091716126861d1db616c412682cf058618b44be88ff0a060c7c2e285a912fe151474d87a90f461d9434f87970a2e115c33845c5849a3bac2c1c6110ba2454c16b861d0c3619b476d88431c62469c2cf8fed04960ef22a5ceeb0c5a3a0c6b983510b2a092c0ac8151130a210c4be88d506ea173433e87c50ede439c4bf864322e914b61588e8e88df0c7c754446d888a3c821a0c3690596134426b84e10292481c33f4321a3f24002184c43f087a25ba182c4f11e910936126830506120c84236892b09ba1a4449885a50ce21ebc6f385fd125e0d04490446d849a0d9c182434b8f6a1ebc3cc8de71e350c8618483671f8a24aa184c64506120c841b389250c561a4449885a51b324734338888909b62324314432186120c84492893506da230419187af1aca378c4904323a39a1c5c44443218c8a0c2424c836912f21a541b4836511be0ae419091cd23c50c862ee84a1087a0da4432886106ca0b2c31687b70f6a1b8c3a087630f3219343d685030b0615d4551830d06460c8418f8541131a11bc4858f0b0b5e0f3431288ad1d2614841ae80bf037e097a184c34b23663f548fa86910b76175c26d83091262230449785a50a9619c46f087b704ea45ca184c36511b623642d286710f6e1ed43b7876306110d2e1b3836f12690c161a58691049a0d2c182894f123218b48c1898e860b19a448c862d0c8a11b424c894d087a128434889552326143437a863f09c2043c786873f0e7a1e8432687ad063e0c142a788f10f2e254451286251fe911b68d98fd523ea1a4446285d709b625544a985a50a9619c43ae8e7888ab0dd448c434b92b224641ba824c86134514185852c85cf360c4a842c98e1a1dd2126c34b123218b4322824d0932253421e84a115ca0b2434889550b4a464c17388f1063e3f247eb42e7929a1284322849912321bd42eb863f09c23b0c3da810f0ce2314426d8f51095e41840bb42c98c8a093424c834b129a24644ac8945094210f431684ed1bc61f0c3a0876324120c24236424d86960b9c222824d1a3e2464322869512b20afc22a89530e2e35d44a288c5045e0b2222ac82b08a909361a589190c5a0b9c322888f0b5a180434a8959049a254c3e485c511e20d7c75e424d8696256444785ad05ce111448c862d105220ac33586450a1a190c2e889450b9619f475e87c50f820d7c375869f11e219c426d83f90b623b5c244815702a61e3c1268243184606bc4b9424d845e223c462824d1df202a40db82511725308e321824323c20cb44b9c11524011f262d684451232254c6fe84db128a0fe42d88ed70f1e213446282b90baa0a6474b87c90e4a08740b082f8909b08c416447c9857217547c18e968f1f3db485c841a8c031a448d98fd523ea255446285bb0bae136c15491d28bd316fc703452b9f7217a222ac4df18450d2e32282e70c021a54295862d109a3ee422a834b0f9225cc26f878e92e7191424c889f241a38d23e4c6450c021a54426852b08aa17442868fb90bd2137c2e8864322a61f222f4c4450bd10d2e32282e70c021a54426852b08aa17442868fb909b625cc1a5878f8ba21c5c8778edd0f1e3ad42f580450a75308e38b878e8697191424c862d0cd622b444f843d09421224572822f0f321c343e1834b1c5e052427090cc92e7136c2e8850d088a190c8a985e90f9338ec3c7c2bf225616cc2e8866b014643bc76e8e330f1e123c2f582190a7517a633588ad112e3b5c24485cb029208bc3cd44558c5a17a43e484551a8e264c61189729a8f137c3168fb90bd21f2422a8d471c6b22b444f8c23887a3d7a3e4cfb909be1f222f4cfb909b61f2461182bf2256351c42887171aea38d42f44d47857e1c5c6ba85e90482)))) (q (q (ReplayFast.packedGroup 6 0x28c6ba8267045e07748e885a51e263612229c4dd05963ee4454845310ed11b64c488d708a716947898f3084870c4c22782cb002e0b9c1be82430c5a26042d291c9002e0d8c7dc88a1108a210c867897d0a06114c8b18780889f090c89783138d220b9a184c4dd1ebe15d42bd8fb50ce10b9e00b8451002e0d8c18482430c5a482c8d28fb92359090e121831305ce113c2424463a2ce3e12229c5a50ce219a43db87b50eca1d8c229444f802e0df424485a50c8a0fe426f86cd093243bc1d380350b72005c1be866b0c5a118c8eb84a1021e3edc22782a51aea08bc2ca87bd06b64622231c64507f2137c366849921de0e9c01a8ec7085e028c00b837d0c5a130421e84a1021e3edc227846d054a118c13381dd11ad130642088d3219e170c4b8854f0bc1122632283f909be1b3424c90ef006a16e4316801711b6215c4ba843d0942043c23190cd0d121e9a242c2e70626090c4aa8829105619ac31680170c8a0fe426f90ef0b721b341d38499129a12840878fb7089e2544152846f9b9e38ca228c7170701100e2df90d48627005c1b182430c5a1914189849908060c241be845105963ee443b889f087a1284087846308db0fe426f868709a9118e1658149095e1dd45128d9688a3005c1b1824308060c241be86450932223c4a688c512aa128408782a9089f0e2c3438c3d095e4332201c62d002e0d8c22782cb1f72227c20188a8889f18b44a6895508070c142788dff1c290c4e2228d1f05cf19141218694851b1a842d7424384861a4400b917d0701090e00b828d06260d8c173869107f2137c1a7824307010d3e2d88f52862716c426f83f906c60b9c33584450d9a3b5c8f7838106120c4c7a9814902a6055c27085d50b96379470284890f8208bc34f879b111e3604478428d851a005c1a7917d0d220e021a7c01706c61a44184c959069e22b2146c62d002e19e41c0828d22fa19e41c0836305ce0c22189c945069e225a184c67906c6137c18486090c3a11148da82428613137c1fc91ef09c23c942bc834122d90a3600b8679070245f426d80170cf20e041b183f90b620a341738f53048716c42ea866b04864502173c82b069e1f62121c15702a617543358de50912090c8f6428d802e0d8c2d883f909b6175433c866b0c5a111476b91ef06263d4c0a9815709c20b0c308861b05a23cfc244852b0f860a3441587630612254c78284510c9215042a282e6869f0b2c7dc4313888a005c1b18ed723de05242708f3f0f8235f4189882b1c7a1f62189c7c30ec61f143b284451dae055c0a984db07f216c47a991ef0baa19ac31680171bca12241178243051a0d04801888f062611b42428953074a3a941d789508627180c31289510612254c2a2864908b644f2184c3bd0a7d005e00b858312560c2426e89210d2224c42d2918c8613005c49a86270b060ae63bd892a849b1624231401786120ae412680171db218443488ecf1ade0c4c37a8f2b0d1616ec74a874f069e0a941c8840312ce378418f91988807260448388db12d20c7c893434b8b4a19c2189c24d002e0ae476c861106120c4c77582d71ade05541a5824d1db21a443058ecf047e3bac32280a31bb216e47b48033089e100c34286ec880737a420180611fd5113e3a782bd0b72028c348844f0b26118e7c5841d07c610e2227c23f1bb200cc051874f1db20b5c30d8ecf1dd6377c1ca8de902fa0e8e02e8106869f13747b088ff11aa11bc4c0434b847e175c27c917500663762189c24d002e35bc0aa830905723b6434882d7047e3bac32285db05620a6c14f8f6d06261c9413343138bb60ac414f912b09f246f472e83bd0b6e476a184c24d1bd6005e37d8017049a19141a78309062616d477584ab06a21654125860b0c220b5c260431382921bec00b82b9062610fc26e8e030ed60d2c1d185a50ce21ed43d78de721fe3eac27085810dea3cf490289048747241c454920306be0dc4560434b887e22e443b8d8124061ebc2c08de71f550c4e2c1801711fe228446a831f1b020d7c1b891ae86130d3c2c186fb002e093415c862d061212ac1a8858f0b2a167416186110bce1a2c270843f07460d2c8e1430982920ae418484e10dea0e8c8e187b70f6a1ebc3b787631bce0c4c21f8fab0b023cf445c890521ce240a189c8ff062626021d1c4dd21f626021a7c5830df6005c1268eeb057219141bf834f06a6182c30882d709c205240aa867f061318ac18491c30f6a1ebc3b18de721fe23fc189d0e512f90c2631684dd0cb623fc4be831f038a3eea00bc309049a465c78181490ade1bec16791b502a236ec125859d0b1e0ae477f8eeb0c5a118c21f873b09ba380c374876b0f461804257801702d23b9c18d864d0c96210488c4017849a0b3c77f82b90c5a191400b8da1040217146b187b506e20c4a00bc44f002e0ebc1d18d83082a0fac7f54601859e46d46dd824b0b2a3bac32091751e521714300885706e21e0a39dc24d1dfe21dc26e8d630f5e379c8c24463a36a2114450898111aa16940128d830552170c1d785411bc23f3426d831b083a059c17e4309849a465c78181490ade1bec775873f02d2059c1268eeb029215bc39f80fd1b7616742cc858f1dfe0ae47cd841d07c60e9c1d9839f1daa1904184862d0bce13748e1873b08c51cfe773873d9b160cac0f045e79302179c46a46fb8d22) (q (ReplayFast.packedGroup 6 0x43140d68239046a110c00747819ade05644c184dd19e91bb62ed8e2887430dec77585b7047e175c37691bd074243623bec5130146131411f8f690ba33c2477544c59dd2262c3be914d130643b40a48ed30f5e17446f384c507e625aa3bed14d09ba260a2e8c7af1aca1edc3b785d1132a3b3c1b182cf02b610ec2fb870b13320dfc6d0893311ba43844c845d3810600922e8c77d0b660b3c2e985d10baa264446e896b1d7e13f487b90d101520afc7668933040207ac5cc477d8b66217c42d91788ef716a46fe476b8cd644e23aec2cb0d66383a3acc36712651d460ad803300620bfa39ec15b1f66040c39e45ff8b86169433887b70dd60aa43c18f011bc115465fb84611a49056e00b815a89d30eac2a88516898f16e48b841a989d2053c1f981a90e1e1d5479885ff098d1cfe2e88fec8e7716a437446fb84be02fc12d4683818e030412e46779b1a19da311c12d035a385c19242f782d610520adc62302b60bdc4cc415d89d20572312c35d06890bde311896b0c460bdc2e586250d0624ca340c36d0d011a0e319868306e60da446e8eff12ad1896311860909c2139c8f789828bf33c3c4b54347829208cc1b7834685ef1f0434f86250c463b4c26d885f10b613744c18eb905ee255c8e688aa835308dc852415b8d22056a0aecd6b09ba3a420adc15b0df6188c0ae896482b7056c270860923dd05760d484f302b71cec31286230c12056c7698e7110be216c26d8d7702b2255c1ae82f71155056e0d485f90b7e188c3d78d650cf618cc3188929035217e42df87af1aca19ec31986810e760d8c70f86230c16180c1b7873f02ba3bfc0ad8d731dd624ec412859522e91cfe311891c8e771bec31189828bf3188c4ca44bb8c623b2a1a1c5f909760d0a37dc43f09ba1bec3ac81a88df7137431285a90352188c7e889491dfe3b4c46887af1aca380449146e782ce106a345c5bf0d0106a6311896b0352188c4ab86e70df61a2c31285a90c4618241bd8dbb045e1a9c37fcedb13051ba621f86e88df706a437386232302255a374c4dd1b6d1a2e31188dc835318942d4918f03521b9c31188dd12660d9c16589830c0e46447dc88aa8d0f08cc1ae87bc835308dc31285a90a06181430486230dce260c34389331a3e02a48f282cb046e0dac0d4810f12ed18166b3915085ef028c30486070c0a180c8e78ed71f1a0bdc1f182eb065a1a2a373c62313311a9e28184dd214a1edc76946a189ba4582312c623002e18944c5444d8c660d1217bc4df01463e348e783e3089a05f417b81050d170aec133444d835e06c422645718432075c2b84689a3724732297c03f007a14ba343c4e123dd1a160b083968cff032c05546778b96139c33d460187e61802334c3df0785193631e86668c570afc6ba4573857e479a261c75109861a0435185731d5918a6042815e8c4f0fac83346018b961bfa2fec6311c29179e3408e390f81178608c81150c7a3e8a2e2c3e5006a010406681448b770b5c1ab45afa1ea396476945839ca240e2159c23b05663ef22bfc61b238115e61e9915a8aef16d489b452f8c5e14ba2bac5ab1e8107b601e81ec8adf011c6b445618c7e45ba29fc1bb040111be895866b09be11ba189c5ad062514e61b288ba8a57028c13344d5859639aa260ce590ce112f612a8fce894319ac28685d91b4d122609d8106869b0b2c2d7837d0f8a1f0c3cc84bd069912162ca90d306f90d0611b834d07de0d021a6c5cd046e1dfa1a2c2cb06d23dac3398345069911b67088d4488a7190c2ec8538889f01b40358338889b058488f8076874705241bec5cd21250d3e1548f428647026c1fd841a83b716d46f681db00490ae61d58e4e83b70ebc20a401783b6207440c801706c60e2c15c837d06f61a444608919126208dc2d28f3711d60c8c49584dd0aee19c41ae87b711121d9405190cf04ce24b40df91148647076c00b836305720df4460837b12321a4449885a51e6e23ac343838b070e207440c86450646126449284a1069e22241aac3f909be43a21a7c35d0552340a191c0170d0e11148f742b983b624d431382b903b6207440c8fe103b624d43138017123224d41c083230f5e35948f48920869b3dac75e4309887e0c221a2c7af0afe364c6eb430583d61b9a146c1eb0dce22b2124c23705cd090e2ec8fca83b7076c121801706f6092426e828d132e16948ef428d83b60924121801706f6137425b90cb115a25b486886a6849318a40edc645002e090c1bd86950486005c1bc837b0c5a0d8c1c38249219616c41468843108a25f44c288d5114216bc2e685ad0f823af434f835f0ce223fc26d82cf0ac218947d982fd05f604140ed81d500ee37b421b919c851b05641fc84df2145092600b838d0491005600a83a28493090c00b837906f618b41b190cb04920b6c146898511aa22842d4835f23610a360ac8edb07f2137c226834f02ee0e8c1aa42498486005c1bd85fd002e090c1bc862d0492136c26f88d5051a3b4a124c5b10486432c281801706f219b43168363068a16bc3e287c30ede1d048738305089e3e9442188ff114225fc2d4877d0a1a174432183ef0b3e092c124834d21d645d2227c62d107d0d163f787ed1d722352173c2e706890c4e1ae8efb05cf388c33b424385ce090c21f8313089e0b2c00b837d0c5a0d8c26e845306fa19a423683630716) (ReplayFast.packedGroup 6 0x433c38b80a711ba06a44c191cf1f1a0f8c1d98023073e47920d4c85b10be433c4c585a90a06003c4ab81a912d5008e42d885f219e262c2d48503001e255c46e823700460f8c7c689830c0a25aa011c48f131616a4007895711ba0dac11b83b3004624cc86c8775132218dc0f5842712d508be286850b0ad9027e04f82668153385c0d640a7814e16b445585a91316168411789951332003c4ab885f057e0c64484917d08de23744c1836d09ba35ea053c00f12ae029c1ad835d121222ac18c8999045e265405389330c66003c4ab835d1156262c281917d015223741a68982815316cc007895710be216c8be862b07f2137c24288dc814f26640548999014e08bc4ca8999001e255c38482350f5e359411c867c846b003c4ab8233115608dc46e8fa9046908be4cc89330b7e1694007895705960da4319867d0f8a1f0c3e08d7d0d3e425448482b3115609f44c183191316140c769879909b610ec1a0822e8633217c42d90ce84fb003c4ab85bf0c660da433e87c11afa0acc13e88aa85670d7486d427d801e255c2df863306d219f43e0869f212a24242d2885f10b6433c4c58503069a08be38b88dc82bb003c4ab87c702ba2654499822f13320da47ec422f9266003c4ab827d06ba22ac1ad890902ba26542d287110f72217c42d82b30632260c38b8dd9219e2374117898b0b861dd42818ed309721ac218cc2b3001e255c13e835d115605744ca85a50f221c5c7c6852b11ba10bc152916a8567003c4ab827d06b624241ae88ab02ba26542d28767037e07744c585190a86264431f85d70e2e15c213ec2b311ba09f4455815d132a1ee400789571ce242544c5852d12110ace388800f12ae1354499427d8f723d6a11cc633126508d648482b31ce2262a0aec69113321f1c1cc40a78b9625aa007c85f10b6003c455823502ba0d4c7d088dd1266029c4cc837b06a20b3c13e890907420d7c11c40a7801e22ac0ae835311ba24cc0538991109a25aa140c22b0671029e0ae835311ba173400788ab04623e84221898b0a0616ac1cc87c50eca1dfc1f780a712120b3c6fb8595050210dc7f6853b0c1e0c6221bc15b043207e410e82fa863305741678df70496003c455898b0b563e8442f885b0a82145c1d383a50e7a009218bc22503c10a060ae8933014e2424167885b10be056c7918977021e13c41cc87c30e8218cc33c83b508e211044c184ff09b1029e1cc87c50dd61d943e1800f1156110c4c58503126618cc16285750f32150405382810c8610f44bb428182ba0d4c46e8235001e22ac72d8436814f110c4c5800f115616ac0ae835311ba0e643e28765038a146c2ba83d312660b143e186fd0dd6149c3198fa1046a217442c81e903f20a043c18319062e080c05385570246405a221c15d126618cc1a988dd001e22ac11a885f10b60e643e287c30dd61d04262890902b60b3c791897709e2043c21b815d059e37dc2ca858f10b6217c0ad8f2312ee0d4c2ac8521043214ec1da8442898b0e643e0869f001e36044554437932a0d3c4b543a19f420d44255860b0c220b5c2c78595049637d47f6839d00490a060ae89330c660d4c46e85cd001e22ac118823503d20a021ccc5f9126505760ae815913050dfe5e6818716a90cb65d38ca9030e3122195cba1030e310211cc991040239ca0aec00f115608e44cc85ad06f6217c42d815102aa3bac0128ded09ba0dfc048839902d20cac484835f02ba25aa195c85f10b60dec7758ded004a08d400788ab02b60b3c8c08dbb06020bf446e858f0b2a0cac19681e1075e360c20c83eb00ee10dc6cf89950c7e17fa1ccc0911dd608d400788ab1a420d7c12c8255121233546838dbb044207842c783af08390dfe0a8837b046a003c455837f07320d7c48482cf23020e845a3816302ce40f465882fd17620cb40c3811518a50e86167885f10b605440aa8eeb004a08d4007816b02d22c7417e830106560cb40f083af1b062d0c83a845f16890e66690816b167d0dfe00788ab0b5a0dec305815b0d220dfc6b98909132a2374117835f1e0e0aa43b0423989d6052411c427d93163bac11a800f115624240f2835f038a333a11cc23504fa38244b54235846a242477f8238846b08d44b5869107320d8c499837111ba176c1d082a321fa021425543a1932a24cc1b888dd001e22ac1af85ad03d20e843088f2b098a13d40ae8982898b003c45586111b021ed43a087b70ede1d9479584e10c36170442f885b12ee13e431c810f1bb6133c4c88443076a15842a085750b6a262a221c43d08e10e861b18d730733091411cc8dd06e224ca11ac99901530dd4499400f9266217c42d800f133202a44c882351fc2260a11ac4c512120b142758234815308e41bc88dd1266003c4cc8633047e02a46fb8ebf0292260c2758f3b04fb1f046f990fe815308e41bc800f0c22187416a86ff126626644b58f0f0f8a1cc446e80a909e63c9c1da873f0d2908e6499800f0efa262c2db885f10b63b646b78eeb05ae055401282391d6e156434a4239933235bc0ac898309d6131448482c5132208d621f8f04801f13144848933058a1df44c585b7047e217c42d885d10b20dec76c8d6f1dd60b5c0aa81590d2200944c1899507320e844c887850a0a18dc2de86ed11ba0dc40f58cef0f0205ac0b2816904da2ccc64e8be5054a02f416f812704fa))) (q (q (ReplayFast.packedGroup 6 0x29dc8258ea11436064c51e900b136e094c03d8fce82670cf455782db0a1614441878a1b0cf20454038813303c640d233cc2db067a2abc285850d0a22143c07490352036078c56f80750a520f04565462b808601143ba45218a4217fc2c885990b16143433c8ab10c560ac434182688c57166430d88bb06b618ac46346798b32186c33c8ec90c5718ac6fb4521894217fc19e861b0c0e0bec3c783178a22142c303833d0c360bec3c881e100ea0c5c28c85210a1a181c19e861b05f61c9417e87510b22166428785c11f66231c6f2829d053602141a083c10f021a140bf838d0e651a1650a8a2f0a522882290c607067a186c17d87910a32143439282fd0ea216442cc833b0a4203ac6f28085053a0e043424521867a186c30382fd06820cf428686070c360bec39287810f22053c19e861b0ea20d7429088a28f23181c19e861b05f606fc2cc858b0ab2127c1364781946a283c1878a38893f186c3a88607093d1566285850d054a0ac415f88e111ca1d742d485590f011e3e28687250b221664285851100be01043f981e105620a723c1d01514a51e0688890f4894314342ff88e3067a186c30384a1155e1e043c182fd0afe1e161a087748f071434458850b133a14440f28e61122d1e0628685910b32162c158826904da1a0e39291be8943143430d8ec912a621bc438833d0b32162c303835d06b622c448b82b1094118fe0e28a728bff1a0c286851104e608043c081eb151a0e2c4ac8a8b150a166430d8df70c7e1e0c4d782550bfd1e0e545833d150e186c28585110c0e1e0c0b382fd03ca22141288a6e8c7f186c2cc8df7067a2a1c2c5824f207609b43c1861b0b3237dc19e86070c7e059c773478382ce40ca3c0c6830a1a21c443785c112a51dd650d830f15151db62cc861b1dd91a0e3b6833b0a1a1444139820103d61a0a3b6c50d13251a0e1c08a8c867b1bf41c3876d0eea0cf41b2868315190cf619e85910722166437e83870536142c286875d11c623843bec6930a8a239a3bac33d0c3616641c38d730a1614344ad89530a8a1d662a1895f0d262572341c76d0c3616641c38d730b220e4437e829b0a1a1d643b38ac3070e14342c883910b321bf414d861b1ae61d643b68767153a09dc4ef81eb0d06162c1ae88b1207a09b23b6c33d0a16143449c893d0a8a150c4a08693127d1d9e1b286828eb30cf42c883910b321bf41c3829b0a1614343ae88e311c21a4c2a287588d07254c0f588c6867b186c2cc83871ae616441c886fd05361a0c54a8adf15562bbc13a88c711860cf418a8a4f0ec33a7c517475d8a16143447188e50a8623823acc99f128207ac4734757a08e283239ec73d15f91cce3998a608e871d0c1ec83d7160d1d0e7ae8b0a8e7f0f341e58b0a8e7b2c242948a928e67294c2948a6c8e6316a484e8ed28e230f4c1ec8af48dff29ec8288a8e8dfb14342888ff28ddb143428783c08d9b270422f89a48d63209c43881eb0fe51a362d98a6c8a5b14b455245c18b32186c2e045398a7223d2343c8ed06b6247a341c661086d15d62ba91f71f85146628585110a3119f652a825114b519e6729835f06ba23d2320c5910b1619842f9463f8b22165c30d858b11ea20446d688848c6f136c07e817c8c571fc43f990a68c4728bc0bf8a4e8c0b26ac52a825314a117fe3f187e1214d17e650789cf030e28c22f5c20f042629c22edc60d0c0e17ac33345d78a1a143c24083c28b9729bc28a8a8e8a43137c29045c786be39822e0d0a71bed16ce8108a508b43186c3a885990a16162c288860705f63ecc18b8de5013209b22c1cd7503c9155e285850d0aad15c630d860705f906a62cb858b03511486288850f0a4115861708a7c8ab3170c2de88e28aaf244c2a189168983130428b453b8186188a296c9f908be2a7a293c171082914868018e1c8a3308840f044d594da411452a44cf94fe145457b44c58b2e162c1f1841a8973297c4dd8a41017a049c2c144a184da127e7d980991bc912260788e44890b0b7c1708cd088e30fa421c44438b4a362221bc017001d10ae6ab8bc30846354a213c4451cf50ffe31e84b487eb1904222839887e30174030868d09690fbe2eb863f22a50efe0198da287430f7c1df8f7c8733010c023849a86f718446dc436b86de3cec6bf87be869b0c3c0f8434181d21d5a166c04721090ace0bc848902f508d66938bf908be34ba0aec35f1ab9042e0c08bb2814f37ec3b6879480470f741e1400f846a260c335885f10b6029c26f800f0b4216a42d685a5131622ac8ea8994801f08d44c184df014e0fe4366897702ba1d0c399800f12ae21641a08991056635dc8f7814909c225ac01188ab06ba08cc1db85c70c6a141421e8dd108e2127c8e686890f6e1ed40cf86e30ede1dfc3cc842b0f3a376c1fa83f1059a1a0c105810a8047216c42f82351306137c1598d7702ae054c6f280a7001e008c4ab42b38682264428280a7046a260c00789570876186415988ab0047008c8c88909238e2372159c2351306137c05383f90d9a25dc15989328683003c4ab83411212008c455835d04661ef44994341846a260c00789571f52471c3d788dd1b26128445587591f850c660ad866b0b2e0ffc8af42b38b5a003c4ab835d0c721d7213ec5ad0d0d08e621f8798846b25ac007895702ba1a8c8a141a981361072011c85b10be) (ReplayFast.packedGroup 6 0x83c170810106520c94002800d01ca038c31686ad038e072c35985ab0ebe13a217ac4b90a4e0bd452f838715c206342a242f58a322a7c29384b905ea391c0b18ac71376095405f809300f6151685c89e08a33149c17a86bf0a16144428c89bb005e020c1308a7b158e0b8c0b18a5f024e040406e80df1bca010c50f451985ea391c2b3854513c201ec049824f0a32175c53d45458ace151417a86f114f60e3c52f81271efe175e12c8ac68acf02f42eb454585b6408c2a2454785123a8a293c56714be0bd47238a410a4e26ec2a3838f153d151e05f8547206d159e52081270d61149e52085270ace2a7c33c86b1958e038417a86bf02020b6c171902314f519e60a084b901aa00bc17a86d50256047c57a8a1f07d236ac7208a8f044629ec56382512085159e25c802f01c20bd435f82270ace0404095811f15ea287c1f48e408acf144428582610a8b29ec1718ac68a4f297c5208f6d0302278225cc0290dfa2a3c01e86870a8a2a7c103852714be049c2b3827304ee278481e86b10a4e1bf45478545153e081c01e8679005226ec2a384b88d63151454f86fd151e00a401e8687040e149c52f81270ace09dc4f082731d29159e57985670cf23a4a293c545153e0bd43438e470b2e162c358852713751ac604b85478a16144412782531ec629ea2a2c2f50daa1bf454786871c8e151c4f08545137601ec049824f0a321ac453d45458a22142c1308a7b05ea1afc56382e30b2e162c20a816b02e2290452f80e10a89151e17a86870d7e01043788a7b0a8e297c09386ef005e02046f280dd158e0b8c08046ef8dfa2a3c17a86d50d0e1bc43778a7a8de3010411382f51c8e142c28880332046078413082db049e26ec7bf9037023e29042448a1e8a8f0bd436a86fd151e29ec2a386ef93761ac6563825920851a1e57980c1018a26ec2a38a5e8cf30f1433c42f58dfa0bd22ebc38f14bd0e0e1e08af085eb2a3c17a8a1f023e175c01e8029070601bc05986a90cf2033c06c86868cf3142c28686ef15e50e0e17a8a1f0b2216641c8838313c219e4570829b032a3a8c5204383833e19e457042f58d622b8417a8383153d0bd63588ae105ea030c37842f5951e081c3588ae1007a00a417a87230e221aa2391c5c90cc22bea17ac6b115c22a3c01e80290a16143438886a9078a172417a8afa8e23049c378c38514bd1bbe1ea902f15ea199417a46b1951e1ac454786ef07222a7c10386f115e6031c15785678a1614342ee85df15f619842b346f1951e0e4454f8207007a00a42868d9f15f6172438886a901861bc2388c1270de30e4c52f46b184ea0e4454f45d7840e082c54f85d715f519e633c83850d0f27840c38a5e8cf30e1452f817f1cba2902315c03d04161aa22ebc50b0a1a198482045c9878a1c441e685c78bae2bc22d0c61b0c0e0bf47b3457f81be3a222acc6450a16143482045478b2e162c2934545824e040219ec0b70186275a18bc545001d0afe2a3817f03022732005c00b057e15fc18b83630b32162c1b38371118e156419e82b104d10cf60058363062e15fc15f837106ce231c2ac850d12a623d428585a1067a224c31581c5063e1d642e345a186ce256a2bfc00b06c6166430d8d728ab316442cc850d0e4a3d9c14d43178afe1434288820100160afc2ac830b061a285402185a111c60c5c54545a1857e0dc400545598cf206fc2cc800b06c636ec28685110afe080419e82bf150e1d9c2d085590a3116862bf850b0a1a166400583631b760afc2888201067a2a1c3b388e111c616842e4877d0eb91686286857f0a22080419e8a870d62168233cc33d0c36181c17d457f80160d8c19e85910b32186c28686070afe0a6c39282fa8c7f094c7e7457f80160d8c19e82b10afd18ae449850b12b60cf428881e50c7e23d22bfc5910b32186c303857f05f6146414d45c9957e0c2c54a45c794e62a0c185831d14dd0afe2e3876d123e172449f82bf111614641ae862a8b93171c3b6850d127a19e446185c90a1624e42d482a5067a186c30385430bc61e2c3c487230d3e43d473881bf05f61a1a33cc5c7067a186c30382b1111614643b682fb0d0e18ae2858939067a186c30382fb0cf1171e286893d0a1624e4378893f0d2625042a285c70c551bc6286893d0a1624e42a186f10c5718ac555800b06c616442cc829b152a09d446146f18a1a171e39285c68d0716f46f0400b801624d2315c62b0b8f142c49c833d0b32186c2c586070b8d19e673088ec8c57209c19e85a12035171e13482fb1116171c47645ff8a1a144410d81fc8aaf1e0c52b45479422064c4e8452180621444287808501d60092250c07d1f9d0b9e165823305cd0c7628685110267087c0fe400b8bfe12842908ac3067a2abc315800b0266372c2e04133867a04cc557862b101a1702099c61b155e143430382fb05fa1c943c2400b867a186c303800b143604cc1a082fc82670e2c54d8133017202fc4ee8f6d136d04ce19e8aaf0266002c50d838b1536084c28589130b5223d418e86f123760aaa18ec33d155e0e2c54d8213068227fc0948703002e0ca2005c133067a2abc30d850b0a1a1444303803b061e048c54581fd04020a4c00587250406087c4ee8a9b05f62b7c05c880b1226155c2a38e9282670cf4557862b0a1a144418e8133151607f4100829300161c9403889dd1536)) (q (ReplayFast.packedGroup 6 0x27cc53683d704562944108802b008200d42c885990b1613542f9860504d61f741c184891422047c3d543838fba26ac4f98a31206e1ae4356812b07050f0e20890dd14ce27cc22e8a648707437453242a394ae29b43068607093a0e0a115ca6d0456295c306860721ba0e0c532422b94da10cc531850b0a22088c811902b03c20b6c4f990dd14ca04ac11584110052093c1eb85990b1626ac13680c11efe18ac28c8a528457165c76340a5845636d203fc00500fe0294002901907c614346de850f0a1641bc151807521ba044430685910b16181c1c98667212e142c28685110ae2078c8258317921e0c5c48243b5840e095413b8fce85472c242118b0481cb0c3c7cf40a58a1a36f453084230a4101fe002850d014a01fc6de8a6080ff00142198005070a044407285970c32166430d850b0a1a0c0c5828a0500fe05c40b180a309ae290c5658df7076a0a8c4a9835d11350ed644c835d128d0a8e01483d7017600e42a185491c7e047c0958a2115fe066c1e18b0080ff0c0c58280e507ae02ec03f40e58a1a36f457e40a5800a03940528520822305b40b78110814b0e1421983b50b2202942cc850d071a2b8c2ac85ff0e7a2a4c151827b119915665718b09014a16442cc850b0b1614342f98aa1053e09e446588cd0a86233a2a2c199071226e218ec50b0a1a0c72290ca6308670f8c80c431d8bde3772072c0050792039418e8a67070a10bc86e8a6d14ca02ec01c84111356009c03d80950d721aec85a873914ae10cc1c884d4870b142c287906e863b0394002842f079202ec18e807f8c3604440b285991bee137c0b790dd0a161444287901920de01d41c281e100fe27c44d289ff13ea096444a814f11190e162cc861b0c0e2ac46ba838f05f901fe01480390a1614440f08385147a26dc5688adf14ee01fc04a812b042239421c2c6070c360c042cc8df709d2412c1718a3303320e1453c431d8b2e166430d850b0a22181c0b1817102da37dc56a8a0b1d8e3d94285851103ca148453f40e5876a10bc00284db063a0394088816302da27c426090188a430b8c274c8ef06ba21f2260c3e508ba291a24fc2511ea9039651880e5093d12e62ee856a893f136c21781118b2e162c20d40e5806a10bc288850f0222400c26e80e48223142c286806100be011408888370e66197c2b640e594b60ab45088831214e250c1ae835b033e225447b80e514b90f0e23e84f8863b136c30c85970292135c2cc861b1bee0c7426e8942863b053c4b143038a1a36f217ac5a909810ab602180f1055904465318a650086011c17a8a11105e2982002c00514060d0408842f58c1a18640218047092d044650f82f5000a280c08885970b1605b420e42f5800a280c0b781118222297a157c0411e2904460028a0302fe061c52080e313c103f60748de481cb0e1c24f40e380821482011c50d0a1e008a032c0170949001600282f5156603f4109820f153e168453d400581c60bd45598129000a287c06f84e902021a1c06f803b15e60bd455981290052143428786bd0d861b1c35783c5205e0f2457883c308ca0444187831d151d00160718af305ea2acc09480290086039415786c30a8a00144f080390d521b540328a7b05c241740808a4101ba00340e382ad0bae26ea156c5110a1e00bc2e9406581c62bcc2a280e505ea00144f080fd0c36181c17e82f501fa168454f8039156604a4014850b0a220c0c80d81e5151e2bec12782ac800b0abc361804305ea2acc094800514f600cc2448a4101c212e40804005855e1b0c0328a9f01c62bcc2a280e500860bd4559812900520b8482e81011482001400684890d5200bc36a89bb04a6071a032c04305ea2acc09480fd0b4229ec170905d0202290406e848900ca04522a2c0c7018a2a7c1ca8a5e855f038c34382ae8a4f086c28cc2871ad90abe0718af301ca0bd455981290052183430386af007e2bc415783df07c22bd457d83838cce0c96323800e855f00a40718af301ca0bd455981290d5e00fc3768af081cb0f141ea83c90b8e2bd2071c2f501ca038c52080e105ea2acc1c181290052143c27481010d861bcc1928a5f0a322a7c061818502fe060457c8a1f13c23ddc70d80cf015a2bc41398019007e0abc08a8dd30d5e1774804873e8a330bd407e85a101c629040708ab3025213a408086c50e0e1b0c36c83830a1a0ca42ac85ff15f61bfc2f8854f12290c961ca8a9f0a3229ec0718a4101c20bd4559812909d2040436287070d861b641c183250a4e094456345278a16143444088831eaa149c547831d15f50c9628c83248a4f0bd45598129211d14660718a4101c20bd4559812909d20404362870701fa142c2d08303153e2a3c6d4830b071a2b82280c07d017e024a274c2f509722aca071c0e314be165c2c584e902ca1072274c0e302c6297a071c0e3016e151225cc2df158d0e0e285850d0406085c1098afb153e17bc1f5856a81c70bd4559812901c606b2192c5990b1609a2072c0fd0ae1038e17a8ab30a021b4425c8a7b01ca0b6c07140e585ea2acc07e85a1153e084c09480290a161434288850f2036078c57d80751f0e0e0a071c2f5156603f428084b914f6168454f82130da21c0c36786bf025200a40808329064a001406f80e501c618b43568a1f0f2e128c2e487a30c9112e636887030d9e1b5435f81290052) (ReplayFast.packedGroup 6 0x1fc4f685110a1609844e9851513aa14a41c889e713da1834285850d0c0e199c4ec8647133507c605b8f6d0222278c000805500fe27b4288850b04c2274c28a802f016614341f481f1139a17fc4ea852910d605144ec830f126d07c61f48001016e3db408889e30736015403f89ed0a22142c13089d30a2a00bc05980430272051403b89d90436275429481b30e4215e20d9c1b300a6014437086db0eb607c4828831f0aa90446286850f1f21038e14480aa80ff0fac18e405585463db419e4009818606b2002c3c90d5d000600290dd000a0e14002811108220004071820b05ea002403f805500a2080c28585110dfa27dc4d78e5f2046078416d824f062d038e17a800100aa0144101800900fe142c2888a0d0456408c0f082db049e038c4e483179efe418a181c0cd0a8d0bd60008009205608ae37e8e5e800300240028111080e1d0c03f8001160e2c2c062822b082227040b48a4720d21aec39c84350bbe0e44552422b80020e0c57f807f000a04442038b07018a2c2c81f8a0900523e1c2194101a1221aa2000c0050222101c03f8303022200142038743001208ac1c18001064a01fc097831b05ea13a418b84c10d520164723873920d204045028169148504062038519020205a421a85df072228da28cca0713e210d421185df139639a44fc44c1864a01fc097831b062e016439c84c089d3104400242f582220014203874300120e0c192807f025e00a417a44338da210ca260c005080e26fc21a85df072226c2219c1ad00fd0006192807f025e0c6c0028407006a40640308411205a0c5c35480591c8e1ce42188afd137e41a45228095211600044f284670912288a18bc0290056009c18b89a4864b1bf42624303882240b2115c0050a1a36f403f80050222101c58480c5025e1d0c582803f01c6272401386a91c8e40640378095211601e405689ec81c7001420881108013001408880e3001208ac20889c88457001408880e30012183430386670822270419289b281c71664285858b0a1a144410180e3042e08441058a73150e36bc0f040e3840614342888abf041207f454a400980fe08ac0028111080e1d0c004807f017a009c002850b091e420c5824009800a0444203800900fe02f4013822b0e860c0c8418ab4801301fc05e80270c1a181c333822b000a142c00483251412123c57f8f870d72038a080ca0702d22912004c07f0c1a181c333822b000a0444203874306060c9457f821700fe02f40138005007e3e1c35c80270d521afc2858511203201d404a87ab0012093c08081e10ac10e0e1818004845f142c2868383045d0f0e10a820d04262a0c8158abe8707176c2b540e3812a422c03e89e701c6291a18bc9ad205626ca07ec04301f90446002850b0a1e41bc08842ab835a42c41554111800a10cc08842a3818602f44d84131825e0484513412b82fe26a2088c07f000a1d0c26083c3026207b4274811113ce274c1c18316822301fc00280350b1614442878111025e40fc0908a2701d2010c1918024822313a403f800509820f0c09881ed02221d0c151812b042208541c88a708257001426083c3025600e417ace4f00fd04ae015812b05ea059c51944e980fe04c408889ed0546293c0c38760862f04bc0158316898b00fc01e8a908263165c2c58f6d0835044600284c10786044409844c180ea40621e1c5970a16144476381e0826301fc0f6822b0e86001409889ed13b2274c10b802b1c9e0e0e01f830313c508ae097812d157104c6098807f0b2e162c15186e704550c5e1088e4e85eb00ac01389ac8547060403f422b830e0d04507413180fe00142cb850b0a2240fc7639019091e018403a81e1045606048258131149213044f841318c36181c17f858b000a0c8c01a8de501ba165c763807f03da429c8318ff7026108ae4f389e908ba272a0f6c0c5209104c64e58a0513fe281c21184e8825700a401589f48223001480c8f6d098901fe002812b00fe04442c885990a1a144480c8075098a40f41ca838d202104460958005080e437426d81ed0c1a1644285858b0a22181c0b8816f203201d41ca83930ae217cc33381e32096044455589c9157e2b7c541825502622832088c50d062d01fe095807f000a04444e585990a1614441ca83930ae227744eb8d7513b2079416f89d304a221fa088c433022107b61c28004825701fc002850b0a1e2744837812a8263166430d850b0b16181c0df82e105fe09ac17a8880825710cc536822b14a208440158041006a14342888a6307ae04ac86e8a650262295426a82a3018e07b436b90bf142203a46f280810c0a3fcc5298f5505b637120f6c0c70e6a10d2098c12b21ba29945318a6d008200d4306850d0a22143c303852714a604c406089ab010200940748a110722295c3338647061e24ec6de8732826308ac528852714a606cc066812b21ba29940718a6d14c60f5c108802b008200d4288850f026226ac040802501d2284409281ed062a0c3c52e838714ad04c6529803d146229b453183d714a20844015807d02623dbc3544131a1ba2994098839114ad04ae5368a6307ae27cc1e189ab01820e0c28c81290256295c2e28a648a3308ac528852714a606cc01e8a6d042200ac01a86a91c8e14648348a308a33149c52980cd008202142448a1103da0c542a38a5c8707298c1e189ab0182))))) (q (q (q (ReplayFast.packedGroup 6 0x204c3e8836d1e6e16e43fa8f9702b646d4733881f05860c84412402f83f616fc017803306e600c486a82a504ce1f4c00b81bb0fbd00c60fd85a50b7e00bc01a8e0106e61f142f4877909b644142f2401383f60c5c2d285bf00d201bc3eb80130fce1f94319835f06ea3af2009c1fb0bba0c5c03787d70552018c0348067058216fc0188033006a004c18f8be91a0216d429184610a823782009c1fb062e01bc3eb85bf005e004c1af87f506e6381c26d84dd06360aca18fc1fb1eb61ebc6b28e010fea438c40f4317805e00cc11f8fe685ef0d7438441fb8192214a0ddc0310066398c3e740c98d2610da037c15b1cc901a617b8e6700d207ec064806f062e01bc06481fb0c661f42064c06903f616b41e480c90c66205c0fd863309ba3c1c3d78de723562052064c5ad07920d7c1c7806903f6032442381bb09ba140c18e81c51e0e1ed43d786f9063e208a064c5ad079207ec2df85ad06be357403480c8879301a40fd87fb09ba36243fc438f8d260bda1c2c58f08310e0e2df83751c0d06ee17b869310da18840dd434586de1a2219ec6330c490c962df85e2863f18cc16286b308b20ba2173c36906ba0b9a18ecf071cb235e218dc1590ff50c5e8d187d485ef005c17b806f0fbd0bde0fd82f7104a18cc1a2882d062e38844244317904a07ec3198d7110710bde1af835d10123bfc41642af853e371c14c42a3838a16ba14ac25519850a160cd8193185109c65c6819716b5099664a82e31949098e6348f4d184107ee0e3868f10c507b62d286e880d3018c017803500d2137c1fc904f082d071e00b885a837716d48b440c99086139c419406f856244aa024c4eb09e620c2003c03d00723e5461c8b6d009201bc0dd8b25038e16c42da8db1019230c463081ed187e094c3ee87db000e145462e840918b107b606691c4838f16e402441bb80de00e481e8b6c8193087c1f085330ad501be625803d187200e45b68287187e01bc024803d1872093c1288c310b6a36c2037c03916da00f461c8287187e09cc001804d1f9e3db4592404980722db401e8c391f2a28b4515804900de03340678c5d01920a3c149829518aa167c82d8e8118c217cc37a800712620dd443940c980722db402480cf18ba032459280cd187e01b401e8c391f2a07e40ff8219037614d42998c3104d631842f98253000e1f72024c03916da00f461c8f95145a01240e34007800e177c61f41c78156007400d8087011236cc0fd83c0809300e45b6803d187228b451590bb0159001e01e8c3900722db45158a2d1f2a07b42ee803d187200e45b682870436033416080070722311a003c265164a00e45b6824f000601240268f7b007a30e47ca8007145a28ac0f6824f04c6312c61882dd038d07b6143904d0a6a1e92088cf7520b90146109853a801b0154000800d00a228440b8816d145211844f74051801a00041d385970b1607b40b9841500aa00340f6816d04e2059c02885110a16098400083a702da01fc346861b02ce16646fb8a5b0a1a149c02781110e66040c4a9835b121909c600681ed02ce01540b685990c32165c0b984d70a16144452a80b913a2013c08185830b16299c2cc826914a219f432d41ed801a015400081ed02c605ac4f9846114cd07b600680550c32186c07d804f00a2186430d80fb001a00bc2cb817109ae09c405d80b903da0a8c03f85ff050a064c524428580020e9c2868f610352379402382850ead0a8e0c98a3684e305c4000804f139611844f441ed83262912028c2bf14610046532801113e5013e01785110a1e0aba008c45f0001003602a8001074e004405f8271001a29540f6816f0a590036151827101ca008c00880b500aa02cc00083a70a16143403f82f7001a17fc1c78a1113a229945368a530e66298418a846714ba25ec14485b31d4640ac0ba400d85ee004405a8055001a149c1c789d0801b0bdc151807f04e203940118055009e014c0288001062e0e3c5328a530e6629841cd846707761b24395800d20b10c5e17b8055071e284217bc2a300fe09c4072802300aa17fc17b83950c1a181c3338a570a1a299453687330c8e24ea17bc5ff072a155a072c60d0c32039424b42a385460042138c01104e20a8e060805514c602fc1ca8aa084e302cc1f482a308721a4c13842f580020e9c28a85cb10aa0c3c50942a387d2004405f8055016629542f88438845700041d381f18b2e162c20c40e587ba407a008c9a7002202cc0cb81a1135239744d1401183e2269c11589a3002226fc06389b10a4e26bc4d280df00aa26ac028838f0b4226cc82580e48023271411589a3008207c405985910c26162c85c80ad015e004415183e908721a448a084fc85471b34000422b83e2269411589c3050b1184000422b80aa26ac05c89b102ca15144d441f180aa26ac0b781ed80020e9c095c5970b16107202ac0bd016e07b481689a300aa269c85c812a80ab02f40f68055205a01fc4e480b71346149c4d78111137a14a41158041091207c2115c0010a16143401988690a2a26b20f8c0bd03da26a40f680bd00aa02dc4d1902d03e2060c4dc41f18512386a0f6c055018a02cc0f881ed010208ac52280e303062b8a115c001074e165c2c582f683e3144402a80b70a1a3db40f8828513be08ac1568183139d08ae4ef8189139907c605b8f6d03e204444f1800100aa) (q (ReplayFast.packedGroup 6 0x1e0239fc20303fe1cfa3d3c7ab0f4d1e1606187848fb31e1406380bf16551f5e00e91288fab2f140c58b6e8fa7062462f47d18fa205fc0c28c608fa330640c58c928e13065c612468d8bbe1c22302c68d0c0a22923e7c00104ce26c454d8aab0d9229c2388c30d062a33a2131c71104c503ee07d848c8f9b065463347098e1205fc0c28c5c8f93063c5ac47c7818a0f5c7274709991a062c609426384c61c245b8819f18111efe6058185187d1ef60bf818903163222155c0c305551eb65b485df16dd1eae10a820d04261ea466647a78f4e1ea61018ff90e7d1e9e107821719891e8e12888a48f43011410d80768f3f1e7c61682e31881099613282df05c2325a3cfc2df05c230ba3cdc79b18ee067c605479b8332064c61d47978036007c0af40cd80820332388c7090e2206340c48b588f2b06c421c4791836211c23c2c785017a031459c4785964e030465040b58f0a2e0405a8b268f1f061c0c58b9e8f172e0460d81a119451e1605e80b7162d0a761238e8b05391e0e12980968f0300e45b3477d84a6145205cc0b9017e2c523bac18f030e31823b6c18f030e2f423b3c18716491d86197869481270954049475fa0f6045a3aec48b02351d661fa81148a6b130429a451f8b6e188428f475782fe29323a8c6d712151d0e0ad82ef0c3d1cfe39f8743042a081c67647438e7e337c1058cfe8e7f082410b821319c91cf616f82e3198d1cce58f82df1679171621e86310b890dee16b837a8e4732bc5d7818718a11c466088c69030e2dda384c7090332060c0ca8b5a8e13098c0c0817f16c50a16138828502fe06145b642718e120a14138470996e230240d08c6e8e07068464f45fb8b5a08c41f985cf0bf61dfc3db8d628bf717ec6db42c18982377a0a0c14101b20b020dbc61b036d1bfe26e90ff1b9a3a3217bc23305ed1bce119835d1b1d1bc61f58f708ddf050c256428583020a122a5c0710a9506f60de81fc8dcf1b9c45044e591a6139446a46ed8c6618bc3188926858b0b1c16240cd819a01da162c2c512311ba6022821f00ed06e60dc81e48dcf139444f46d791fe139447e42959fca0a54128825916750a5614a8b308d9b085c09680a981520ca21b3c36f06cd1b2612c85158a2a2292363c92106d225b21b3c93506ce256235ec37506ee22ca1b2c37312b224d41b288de86e71af4462837312311af61b6836911811aee402852f101d167e726859e8d6f305c0c38b7c8d6701d403884ac8d6334ec6a4851519ad167e35b898485230a4473f859e8d570ddc43a46a786ee22d2348c35b08991a1e6678d1105c22fca33cc2d103c107e605880af003601b40fc43fd8426393a18cc3fd0631192688b87c48c5b0f9c1d9c39f076514e629c836906e622d2315c0df1221189e09283cb08ce0192312c50b0c42187a30bc5b72179184e09f906a8bdf0aa488645d781b6401c1d884388ba7028c8968ec68b970fdc1d245c98c9e171a28dc5a90a351716278810f1d8a17122e3c0ed220d17162788d9c8a0302fc1038e510a0103f6103830f05be3e7a009c01301f9170600990a68b67004c2e0431980260c62166c013059916c6009917483b7004c0ed44d9802613621aac01306a9121e00984868b5f004c8bc4583802644fa1dec013077915e60098d828ae3004c879456f802643a22b6c0131c8115ae0098de88acf004c8674561802642aa0a2c01302891566009856e8aaf004c75c454980263f822a3c013200515160098d9a8993004c264453b80263eba29ac0131f6114ce0098f588a5b004c7a3452980263a12290c0131c6d14660098e868577004c15d44f58026390a279c0131c6113a600987a68983004c6f6448d80263792012c013004901de00980768913004c1f48e2c88df16a43534005807e0012034c0bd00d10b9e2d682e680670b1c019437b8c3a0dea117c3eb045d1166070891081c70334071443382b63b9a211c15b1da90fd60ad8fb28603056c18042fd82b60bf2003c03b000d0f8627a83f48793168c87c43358b6a11ba126c59304990c7e00983ed0452390a002c0c5000901264338049106a0c7c19a84fe868b18f424b4335888a3e3476d8d770fb220ac0a48344863f13cc1e48335063d0f2627983e10082010c5b680471776017403084370792210425684671aa90f260238043088a42ba024c041008613f44338049108a20d419a831f079238243e08df307c22db40bf911c87c3011c021818707bb316c2118c5c87930104021838f831a06245b64335808e01140208395071a34f414c83770fdd0c865df818718b90c7e023804119722e342118cb6863703c46f78ea285ff056c17f431788fa3bba08cc137022a04642468fa285f7004c19a42d39cfe02bc0568439010e175485442c18026189a080c02702010ace01380c10d55092635c908a83f702f483441e384f209dc67a41c7973a2e5c13a8bb08377169c11882a904b506de00986171c623832077c15b05f501be0ad82d3060101a6077903880cf099c13681b703c5018e00980431cad00d600e83fb0646404c20e403386b60922009c0130d1e071a009c01310c500c62ce8418805f330412c8b36802707ec009802f006639dc1548031102500ce017801300d21fa419e87e6805f004c0348035005e1fa43f387cd059618cc1b48309239e1faa017c01303f616940198035005e) (ReplayFast.packedGroup 6 0x25c3de8c1703223042086c65d0caa187a055c197033a308204bc18302fe3152045c76d16ad00d604580350b66167c27d8ad9161a209c1a4408b909e00d601a808b0aae167a045c03509fe022c1a9817702f241c481e8270811700d427f808b1a6632f46ac812f0156059c8388b4f18be02f40d686cf1c8e422c04b8bc304aa343c0c483031a8902ae65e80ab06f2351477b87d2815705f481e84af0f15022e01a81550aae13fc086816720e2022c77f880b019202ac32d80b1104620bc3638235071602e440a82551c2625a2055c74f0b5e0af4126408b806a0434838815502a2155c33684ff03a602ac1bc8ec90c221874176865b072e37c404540ab89fe00d42ab810d20e2074c0aa8151020e196c03580ab0117022c4114373965a1d9c58d4235976631540c38cb283a704340b38035047e15cc0a8874f0b723f9c15e810700e610e41fb81d31cdd043627f8235021a34c422e8bfa846b00d41678d87086d043601a8557178e196c045c35f09ba23fa01ac81909fe022c6558035190208d40bb408b806a05dc27f810d09fe00d404590cd069108d6838817f18950436838878e8117467c01ac08b021a13fc06480350d2a0cbc1fa86291066472a01ac08b006a10dc19783f5021a13fc11a83498cb60d7422a408b806a04340a48859011620ac3a886e7058e08cc1a48e2b0f763602045c03510b213fc6558d311a66043422e8bfb01d641c431490ac806b04343eb87970116028c2dc856702fa00d40758024846b08d48e5408b821a1e5c2cf84ff086e1a4c05187170b7205f4075907102be39bc045842f1aea0a941b3868b07020dcc691423581d618a441c410d903204342b784ff086e0cbc0648149086e43c40ab85710ac203bc0df81d506ce47bc57385410c921a24337894d12b217f44aa410d8ade13fc40c810c82a7154411a410d886e21646998d311956216c22e812f17f6054c0b39071020e2d04625813d017a06b48f786d115ce392408686271a5515be27f843710aa0cbc0a985830add215627f8571047a21540e98dd890b734a4699845b1a61215605191cf20aa05f240cc96112f213bc4b6477590321dd48bf4837915a22241b4888e8d170d9c1c08cb1103240f4859868a8cdf1f143e087650d3e43d48e689508c9322b441b888e88ab13744a7436786ce11544ac43738cde216c1b9864910a9216e4ac835b1215216642c835f1ca92166478835d10fd15462a8845b08ba2fd242ac955120e3cdc46d485397fe34da426c06b0871212663781951851211e1288843972a30c40c38c98907341c43c5468b872e05f407588388c9316fc324868a907f0dbc448835f11e520e60be8f9904cd14e635e853911d907360e680ee8d5703bc7df861d0632135a353c36f0d4e0d7c35548379152227c45288890d1610f4318850305963a9a419d07110450cc619983309063455c07744d389fe134a417c4dd130920b6226897890573ffc4ac4829971a067c614482780020e9c051812a85a7033c16948258332067c60a4819903206240c38bb09033314c0c68b6a902f030c05e8b3a8fe708541098d1c882f0f9420b47c980020f4c1e38b048f57137c4274331866201da11cc62f04721ed2363c3771015188e3118a6c88371b1c4a243f788360fdc89a479b8b4a382a3c5d121102e317c0c38bc28d6f066c5c3439b8f362062142c39b078e0eea138c28504e21adc0c587c88e1311146bb468d8d1a1eac3c587f30fea177c3844035813600d2411d0ad22451e0e05f8782850b052414245ef8b4e17ba102c2051ee5185e1fb91ea8b9f159430b4487803e121a2c3c5cf0b0d040605e81008b63190c2d8458382b6160a2acc66d0ab116be2dc85ae8ad716742b5481f95d6292c0c18a6890332e6c5ae819516e5205e0c5818f16d5205632d82a910151ea62ee87a8902717747c7481189ba2112407c65f20e9180e30191a08f53033c23847a78f521e9a406c30d061630da405c4dd11a9194e1f686530961202645682a911bd1e1e1eb85548dcf1b9c45643258e161e1c19247fb825a048462347f98b12163c14d47f5997e328c2ef8cb88fe7318c63885df18d51fc66828d350bbe34b23f7cbf917de0b745ef47ed8cae1a5230bc1d90c2d1f9e0148dc08fc33e9c2f247d18b46169c452478f8f1e1f9c0c2818b18291e3e6368c27032e32f2214c4291a9919e633c8b8e8f171f443f040b98f1e1e2a05ac0b901691e3e3c7911b187d10a62148bbc8f571eac892441787d2105a2fcc171221d0afe15f85f88173030c05c47eb865e03ba3f4c20919e5186630c8c1316f2067c64246198fd218645b447e98332064c6274619832a2eb20f1c55f00ed071e0f181c70c32341a3f3cc9102fe317a3eac189031a2d8207ec0df01f91dd6613819f171519e63ba87d48063163c01843fb882e00741fd8ede83e310540b981f0882b162c2cb841489e719e417e438586a213cc1c284aa8cf319e417c461984f6338207dc61b0c3203ea3f2c56105f91f8e34784988fc330ac65f819718e11efe50e8a5c8f0300ec3c0468d8fa21a343d5439f87ca0e7c86147ab8f7e062c0bf8c788f4f1e9c3d58cc1042233fa3efc2290199078e0f181c68fbb04b46df426f8b161664137458d8b1a3bc23edc58923e11f666208d11062a339a132c26517aa2f5c16e8bd88f0b1e143ec4781807e))) (q (ReplayFast.packedGroup 6 0x2c42011c001074e105400083a70b2e162c20c813100261684825861b05fe0044347838b0016137c011816b0272013c25385210d7a3db452e89df030228fa027c00b0dae13dc40f4023813605ac07d40138c36013c098801305fa03bc00083a70a16144441381a90206078402f848c8027013c285851100aa013c00083a70256008c0b38e1d0022197c2c5859904d2049432d81010262008c0278001074e105409580d5002206a40098673001a197c09281671c3a181c3d3802d0a1a441c7b09087045a07a41cb868f06c6002c6fd80a70f8a0f4c3b7852f1c9d008e027850b0a22008c02ac82703c9008e00080110cbe013c092802308c227ca011c04f026200041d386070022197c3d3868f00160e5c1b1904b024a04ac322802d0a1a01540118177055a024c0f480450f563d846fd80a70f8a0f4c3b786bb0fba11844fd409380aa00041d386070f4e1b1c049413d80aa1914000802d0a1a143c3d5855d09f619a455d87c90fb9013e0088001074e166430d858b0a22013c206826d0262197c09e80ef1e3a1a4c7c4413d8022197c2cc858b009e1034136861b0a1614440f287cf0d4e04f40b48df710b104f6027840d0c0a04c4008865f00020e9c30387a70a2216642c5826d0a16079482586c90046136c1cb868f06c6002c09e8093800200b428582b91205013e00083a70c36013c04981f105f9024e027822b0022199404980a30fa5024e00083a70c3607c4180404f8456142c288804f01460792027c1310126412c00083a70262181c008865f0f4e162c2c885f309b619141cb868f06c6002c09e890700020e9c81787cd005a13543ee804e827b142c28688010ef62012098c663002104962cc858b04d200041d3850b15aa2a9c5878a7f099e1e8a080c67d14a1013e55b8a970bbe2afa011c127025a27ea008c001074e008c22a804f0022049411781010829049630d8071044a03bc89841018046176c3eb804e8023013c0a4802308aa166430d85110a1e0bf480d904b0ffe151c2e0801111fe23c46ec887f10b21a240c886fe809f013c01185da809f013c03fc001074e1052027c02308aa166430d858b1bee013c117807f081a087c112826d0a0203bc42c40e58ece149c262404f809e024e00083a703e1013e26d87d9009e008c22a85ed054a186c17e901b2096150428689050d06241a027c73d0046115430d82fd2036412c3e681310ffa17aa011c153027a1e3c01181790046054c0498103009e0d0415f409382a6190400a8dc50d1e039401a40238126054c3208173205609bc330850b07221f3c35385990c3637dc37e83870d1e002c1a0812501ca1b1c011854f0201024e0a9864102e640ac13786610a160e443e786a707861814286851105b6040c7f98341024a000401685110a1e039436380230a9e1aa415f8e470daa01040128079012626b424f89ae8a0300040168ad1147a1e2c4db8a7715362a2c1e88253007a1402364c26f0002142c364464180020e9c2cb858b0832054c00083a702e610520a9c6410cc2054c41387d282a7190430d830102a6166430d882710b20e1c6b946a78002142c4db8a770efa2b7a320c3910c8219840b585910b32186c2c5826d0fa60c0437e83870d1e35cc14d800b0dce1a9c388464182ee19043ecc40d02e9181602a8a55017e26aa080ce5f00020e9c2c885990a16181414d86a71372040451f47d780020e9c2cb858b02d61062320c3910e7a19043e686610dfa409442585ea8fa700041d3858b0a22088c78e47cd80aa298c0638a548f1f0cbc898454f8a9e00023c5ca5b025e2b42388c001074e28020a9c001074e054a373c00115a2117c4ff45eb8e2200040168e4f002104c637385eb041a29ca092c13102491d9e01f803913c51cf600083cf07a22c1a388d03f20611b265288a5b13561b2453645db88aa176c7c4822e8dcf17ac54b412594ca049450846c7807a00ec50a46738ce6295c0918a108ce704840968a168c5b18b40ca818918c918b660e81831819157e2af862d0f9a307a195c32b194918b60c48183181d157e6548c4902fe31fa2a7c3c707a22bfa193c3270a9e246c1b789388a2b14543ec8c49061e33ba11dcffd047509fe2e6827e8a67085c3f445158fb20c341858c3489271c444068c44862b2f2c5f1831517d911fe69a8cd31a520a5428a44298926011c299426b8abe18b211dc23b0ce609aa0e7c577004a073c844442588fe39b2210c429084210945dc46958bbe10d2345c3bd040119ce7968dc3053119be014802d1809157625484a700ed078e2ae81e28cbb1cf45ee82dd17d912961ea84a480cf16e4033425f838a16ac12f43b18c42158c1d8451f8c42158c28f83e50ccd06de2ec81b68cab17648ac425d8b4e0aa4118825c8abf15946af41f583ea157c88546398ab618e476046499ce219cc2d688a48c733ad428f46278c7618847e3460d8c720b2c3cc427b8cc60e5a13cc27904f6338a1a4c1f30531025e1a48097196517f60558c69034630221dac07b076916be0148ee108b1023e125808e8993132426b45738446077a2b8c073109915be2b78bb118a6064c643456f904a2dec0ca8b6a8aa310cc3eb87e487ef0fdc126819516d91156303860d0ccd0fde0cc824c8693025c424424d976632240c98c5483a72f040c08c8e8217074c0c1810a83a732240c68b7c812f) (q (ReplayFast.packedGroup 6 0x2f420e0c2872165053e1a0816d04c50536126814b8296066c0cb8b6282972ddc0d08c10823304641ba837111bd04664608377126903fe22281190921025626e843f096e4344241848711f620f441d814f029a052c2d4894b042222741af8f07038a0a8c18e87b70f6a1ebc1d583a90dc61be46f384bf0b0a097c6ad86fb012a085435c86ad0d3603fc0e04487896e434439d4483896e43443508f1688f70b1c1ad86f688d7092c0aa84aa878713743384099803a006404c83c28233046424b4455868205d206ac0d5020605d2033c5dd00cd110606a810686df0dbc006443b86ba08cc12d40f587260e3407a40bf902e328c05f8b2c882b04e420a42098272082221cc5cd0d0107363e385e4808301040e640678082019a0dbc041036d08460208210821701040854141808205020e7c041039d09ae020826a83c701040f1443580821572011c041004510ae0208550806b010401a442580821aaa211c0410fc90e1602083848843010429a441580821222145c04105150c7e020831e814b0104052431980820c6219ac0410669076e02081da8827010426c435580820d52206c0410a910fde020858287e701042bc43f1808215aa1f7c0410acd0516020814487d701042ab43e18082151a1eec0410a890f0e020853a876f01046af439f808214b21ccc0410a510bee0208520857f010428c42bb80820aea148c04109e907b602084e8821f010426040258082009203bc04100ed018602082fa80bb1d841cb405b833e305a024c18b170d011e2df87e0808706fc28d40418082016c03080c9087101060208017001e1a3c021404589fa3e9427f4043873e13f2020c835009201140238041008621141f0884109de0afc087881c808b012402e8061008a138c42082910d1e12d2022c04903da011442041ed85220fc40f68856808b0fbc42887cb0082011c02182bf07e612dc0228441076e18d45dd8cf91a9e02ec0c98fdb0eaa1d4c351876f0e821ee43ce846b07b2082c85f8735086a20441a54049906a0f0c02483dd10cd01264338841078620d4273805d008e011403082910092136c25a880f0c7a43041cc843b0afa18cc317882087bb180426d8048878721141cfc4df00910a0608682808713108421543399712063c0c58b6486631eec84a41cd8036158419881cc864f0d040bd430186ba21ea033cf8d239e0f8c0518f89200a0cd403341b786f206dc74142ff996a2edc0c38c5885ef315c0c98bb485eb31ec6218193174503b607684831ddd0bc616787ea81eb10cc0b08f0281d303a408b90c701e90bb61788ff085d70a4c0da8eae8447056c111900f0c420ce2169c1351b2103d623b80f485830fac37442bf87ba2db2108c5d10e9e028c2dc82bf047e3da42b5821121960af40aa8025075e106416086091b4a185a160c3af0b72175c20c42118e9e0afc15890cb014608fc7b482111ade0e240ba81070ae2107c1d780250f66027215fc2d702a23a62099c1331fe6199a15cc5d91b790ab60c3870281db03b46e9429d820a13ca12dc5ad1eb61b9412d42918086352a141c63d02a509be21f894e84d30dd46e48f0e81df0b44077421d945a1d5c5354097a0f2440202fc21d2205005604b805f00290746165830881170ddc04540ef83a203ba085c63d0a52042a130c4eb0bcd07d670d829703e900060008424821b0004086422f80021d0a115c0011fc5084600082c0841300043af41fb80020a720fac001052107c600085c683d300042e44119800204620f0c001082506a600082d282e70004141415380021daa09ec0010bc104c600084868257000485d412580021e92085c0010845040e0008f808203000483d40fb80020baa07ac00105d903b60008fa281cb000407a40d5800203b2055c00108f5029e000861e8137139c33b8dd481270dd47ec408b86ea22fa03fc08b16a5005604b80150bfa1ef4608405f832217f202ac05500be06740c881a516e1017e02a810b18de06645c6405580aa017c35b8c6880bf06140c78b7680ab042c659404f87ae1a5201bc14907ed008e26487b0802b061405540138c120e7a008c5d903e900362d682f6801704a42d74001886e0034000800b01b20fa43498438801b000400580d9001a1bc422a400d87260002005c07f000205c411540018022004c005805b009e004c098861b000203bc285851104c208aa000c0130262004432f800b008a017c02387c9000200b401b8043001a19cc35486bf002a011c02280430c36142c28685a105fe412c3fb8803100e0bd43428abf15be18ac506400b8022004c02a807f0022008c09f81310026186c0b9800b01de0884244822a80bf017c10b820b150d017e55f82091529002e01180111b8a004c0b981690016015606d804f8be211c2005c013026217fc3638f670022197c72f8673001a1b2455885990c3637dc3228001005a0e9c285902f0c461ab435786b90e0a013c349868f07162874005883f0c5a0dd4193404f936e07ec51e40238262004c2d0861b05fe008c2cc8dd90b66216400089ff08c22b52011c13100261684008865f0046103406d83e92096186c17f8645000216cc0ba868f0716013c25487a10a423a8c29c8d9120521efc1e98aee809f004c09880110cbe008c20685a10d92186c17f904b0d1e137c06d850d0a1e19a4359875109f60394540813d0422) (ReplayFast.packedGroup 6 0x1424283805300de28ec05289db01221d1434b807b00ad02960158a5900de426451d406f800a28640ca838d158101960148027054627f202bc163136900ae56683d500ae27f4014802b00a603a43a6806480af2b340028a1902fe28ec0b389b500ae014e0108ac5000a014c50c4057800a28640c48ac102fe28ec0c389db06062a640c580c507aa00ec07485f50af61604013802b07fa1ce4396874d0862013c02b84a5085a192c3b1872e80af141c28284670775014e23284670199008628385030042014c56783d1075900b60168a5880a700842838503075a01bc56683e9014a29640a180d900ee080c02b89fd07a60f1c0298add15921b7c0a083bf0daa2ab40e58a74814b01bc0168acc81032b7410b908c80df141c2818021079e0eb2031c17f1475015e01085070a06015c56e83d3075901661ff84ac80af00842838503075a04fc284850300ae0f3c1e38acd15920f7454c802d14b2014c06c86df077e1b5453a81c904a60a8a016c005143205fc0c38a3b2172276a010c02d000a2864390871d0dc2008452c8059078a015c1e883cf07a62b3c5668add00de27f403180cf00f3061c4ed406f800a286401d85090a0e037c34b818700f241dc4ed4063800a28642848505027e02943748aad069a2a2202cc02114b21c64016802b800a286401d80e902fe061c0c48a3b13b62b041818a99018601641038215041a2a2456e82eb14e9008638e802d00562b3c22f802113f900ae39086e100a61c6c35c87190e3a00b40028a19007603a4284850700562b3403180b301ae032c06880591532276c4da81210426083482f807b15122ab453a824f0d2e0bb406f89fc80c700ac56681430e421b84029871d0d9600b40028a190a0a018c5648469050a2b5c23287e309fd018e38c8721000a286401d80e90a0a140c1ef82cd0406016405d80c713b62a643ef87a1028a088456e8a89155a06cc53a402b82861c8437080530e3a1b2c3ad80051432141428180d907d201dc25a86ef040619142328555050a2b7456481410dd200aa029c005143214141e883cf07a60f1c5678acd15ba2b240a180d905820504015c3bf15122ab41028a748043001450c803b0a12141c0b68161136a28ec03e80e70d2d0016069802b000a2b142828f5108ca014c393828515921204010405380560b4c51d80e1000a2b1401685090a0e117c56784811592118401f8ad30d3201f40b889b4805729640158acf20a60c5c51d818515ad00ae1a089fd000a117c562402188be2b3a002c34100a62b340158a990a0a140c03181351ea23b9407980050e6e1b640108add042a0f5c2ef85528043006400f802113fa26840378aad0846084c0e590b714e900160318ee501e6006400f80211ea204d40028a3b068227f44d086c301022b740378aad084642dc82e8a7480df1124086828100de03ec321907281031d240318f5108ca0d044fe802900562a640298acd018e03a410a83d704160194567406380562a640748a5900c61b4c004406380a62b34283871f00c63bbc18b846509022b5c1dc8ac880c700141a08acf13fa1174569841102e900161a089fd005200ac54c8053159a031c07482d31d3e414c2578a59155a2b3c232821307aa02443a587490db61d6c00286af03960dc4564803d14ea2b7454481b51f81014e0298a5905a60d04205840702f5014e0298acf0356414c1a0840b02e9014e1a080bc805700ac1f18063155a014c52c81350ada0f74101822115ba29d40408acf06e21dcc36a81cb01a70d044fe4081826a26840408117020212ca029c02b00c62ab4029907113fa034c56784151e8a080c1108a3b022229d2069c02b00a641c405ec9fd080e117456940538056018c55683e30102014c567408181b604e420a83dd0f42080c1108add151204bc53a4063844e018a029c02b08ca014c04883d915ba0f740898080812303a40324081805626841e58ac90eba0e742988ad70812063c200817313b5014e24e846501d23924368808100a606b2040c1ab0056024405e840b136900ae0f7802b0102119452c8acd159e0f540628091959e2964074874700c902060f78a590102276c08d80f1030228ea040c091136a07bc52c808101c62b0408d80f1030628ea048d07103de024408d40cd9d6a2b22048c09120fd00ae0f78a5907222ab456689a102720f940158add0fbe276c066811701ca12c2066c47d063900ae09c80c501d21424283821707ae00ac53a822100ee033406989db136a00e40138f9d00f6082c34b80dd022d00ae10b802b04163d148388a3b13fa044608881ca83df0e4455681ef159e0f9418f829104362b742998221151229d4777812f80561414281812f041606cc39541ef81ae04d41c88aad159a03a4284850507aa0ddc3d080771512080c1148221007a2b7453a837100561dc43bb875b00b21b7415980bb03de26d44ed8273204d0dde1ea81350a0e14141f383db15ba2b241b8906d0ee1018e1f180db00c5072e284850305c2072a1b8c5050a06191c10b83d90aa90c760c78ad68437086c148420b89022b2401f80e9025e0f34840412f8a0e1414232848115920f341dd4121840e082c54c831f15b903a618e8a590242286409389fd025a2ab40978acf023a2684074431d87262ab4094812313fa0d0450c42a382da26d212fc161147509366018bd3032a)))) (q (q (ReplayFast.packedGroup 6 0xe341f4869307be0f941f680cd207a020477783950f020f1403a856f013a18641cd80c702721cfc0ff893100b214541ba82f5001611846414081806240f424c838d072a0fa434983ed0fc6020209cc13122b102067a8809d132d00c61c9838d09320e5406687e307da0fa41f2803109be05ea018c07509f2167c1d88385006235d427981e710b2020209ac16302ca105a07fcf7f01fd04ae0958c3881a71384069859e81f70b5407d40139b7a004c24d40b58f0a42e405a41318bf2107a097c3e11dad044e2818112825709dc5b640218462170c15485a71b02438c3db8ebd04b61b8c37587790c5e070c12e827f0bde179484580210f0d048611b836d0b9a389a08fce9f0b763a7207dc61d05ae172c01240eb80da0ad48a440db80ca199a06bc32303b5033609d816d02de105c256404983420122065c2451da102ee30980cc81230d94048409d8c320e6c2ef809d01762dfc0ca87ac8177067c0cc8c18813b0e6c30c85df05ee03aa04ac33905fd019619780648123024404a8d3908ba2ff204ac45f08b63002048c8531a81023616b802480cb19ac19b8659027a0194347839107260e1c32886630cc213fc141809109be1034220866b02ee05f40818f6d05e63fec14c908906ca123c05d877480cb19ac1c986630d1e194419b8659027a125426f803480ab01547b684550029018606b87ee805705bc0b084d6803711142398477003600ac03080650f2e0e3434783650299019630e86090c7a0afc1c68d7280c30e64015801b08ee11d42398447088a187430484a709520e5431e880f0d260e341cf8061040214dc3ca85890b2a164c70c816501190186349806102c605943ca83fa80c303ec347838d0d2601848688795014a202c06d816f1b0e027404a402b9e9e006e25384a900ee006c7b68395023e0e341a4401b8c3a3b2423b847508e6111430a84a7072a0194065811f00361e5c0154065894e12a41ca807700ca006c0f980ad071a0a62032c445095211cc31e8ee321a2129c1ca917b0c3a05bc6c38ec908ee112430a80610732047c0878065035204ac0fd8419052e1754135809590b214543f8893080cb0e542da840f03ca0a544528095101e0e3404086b106ea0192015c02b02f5032e25384a9019601dc23b86090c3a18540008473089211140908399005607cc0bd80cb0c520de4881412183520fea08fc39908e60e34090816302ca047a090c247053e164c70c411f8952203c304861d0c2a000432a84450c1e0e34764811f04760a647fe87970e4a37e414a8013114a196c66e411f9dc6434208dc58921f9045e11582fc822710f430641118aea07142d5823306b20b1c387870d0eca1b8c37c8d791ab61bec17282e907a6084c3f340e788a6090c0fb83bc809f16e4051817902f606bc1ca81b1009e44ec2c6841d07c601dc0eb81d920ad03060608326814b039c05240db81b6071c01688bc80b700dc0a6805b16f904360868b7518fa063c632410d821a2e0c0c28ba4821b06040cd8ca682030fd41f940ff8e020ca207dc63b0a7902564528095114503ae6458c850bbe31da01dc11f007503a60b080cc81cf09e45cc8275173d03961998105086500ee01d80290afd038e881856881bb052c0d181a5033a2d6206dc3c1071103667b6829880bf01b402f40d7890a33241718d1281a7056420940d18c761c92067cc0705be346a066c1690069031606f80bc81830b4c1a0817c80ff2d4c3b68b51031601fa05ec6c106c102ee05d845b0e4502ee6268bab030e32b2059cb191646061c59440ab82523a4a052ccf71a1209dc5d940918cd603fa040c26708fd01f61f981ce80f7006409840798cae07a2037c4ff04e10196032835f06b6221a034c88906be23aa032c30111d1015e169805680c722ec1af887880b30c5402c8be5061e2f3a02cc30d06162f22016c4930059015e1a882d71dc9014e32e8686809f028c13385d3098e0f8c15d4041850e1eca016ccf50926314c1878d14805710d431e8603093607c422380410731009e12980688043391c3b94009844a14747bc4005800a276c0108ac500120f8c4d081a8800b001450c8027005627f406f802d136a00ec283850900f61a6c124402d801200842058ac480570024016825f00422b1400483e3000a28644d081930352276a013c0090052009c4fe89b502da00b2004c0051432014c52c818b15ae015c0048ad30996062483e8ac08013016402b805314b2001450c818915820c0c54c802b159e0084562818b15ae1da403189b501d201944fe80eb220e00240ad802b159e04fc566805314b203144d086cf0da6391c3948783009e29d456e82ef045e02ac329406580a618da031cf6d00b3014c52c800500f2286202bc05314b200140318a1880a72b340028a190076142428380531476039c02b89b5004e030403e86970d6a41a202bc05702da27f202bc02900422b140158acf02e22b4c1f2828b040603440298a3b02862b340028a19007603a42828503080a015c37784b500b21c2423c86451ec23b1c00881e31fde196c4058add15320a9c8464057800a28640cb8ad680a70084562802b159e05844fe802902860f945668005143200ec07485050a06058c25a89b50c8a0304331880f01022ab2015c005143200ac52c805301be039c12f89fc80a700ac52c8065159a0f540028a190076) (q (ReplayFast.packedGroup 6 0x1c40ba903d04c61d7420883a480e312ac1a080cb04c501860bc8177207a053a02cc57321920e5a009c04d0026046201bce9f1b2201c41cb40139c42004c02684fc802700dc009835306c60e547348048806f004c15a82b11dfe3b2475d82d70c3a184430583631dd60d4c1c88023048a01343368037013636440398e250cce01641bd8fc102aa02042ac84b90236149202cc353048a00dc764848b011600741a98d9100e60ad41588eff1d923aec3058023048a19b47f480fb00c217640db81e1081e030201bc4af1e95004e06e8ec906c63bac1a98eff048a013401b8011072e033408f85730cc63d5c069803502d60a544448375115900467758353048a03b43a78eff0362038c7f883531dd6091406b80531d9218443058011043e04cc005807901d6004c098403786c60d4c122804d00b203c4712803701d503c67758353048a03b684c82ae80b33bac1a98eff048a016206ec04d1c4213f202cc39700b2113c72e405980b20e5a032c065072d016602c82ae818b2c841b9818b031e2c4a024c0490189006e31e801b0935000e01c800316f9026e30580ec8093026c0248b63031e308202dc0dd00b5029e1bc8e94810f193c04380a681b3167c27d80c5818a08d206bc2d30b763b92066c211047e3c246dd40a9870e02a2064c0ab0ff6329a063c27b054102ee40c84ff017603161c78828817713fc40c82348163229c7d688a4815f256449a827d1159027619687d5013902ae0968123025230a41a08bda81532e9416f8b56813b133460f409b809206440d28b5a801b16fc00688768117055403d404f8746013a044c7f901b23cba02ec5dd00b9008e0648022810f17743f6407d8bba1e5203cc5dd0f2101d62ee847080e317742a540618bba3772029c693004500de2ea8022805b103401b8693010e008c347880b00a605240b281610136018402b8219005a230c3cd88be80a7103401b81b1072a1a4c011868f08d63bac6b783510956015c305861105ae1654044808d0b62197c21a853f045a01f40dc4037881a0e5c349808700461a3c2358eeb00a63b641a890c90a9605240a8880b020e026c03080750fa2041c08a803680a70e5c349808700461a3c235866d0c16184403d82110a9604f40448eeb219211ac336808d00f2202c2bb87d1006e12ac2ca8070806f0524859809b00a6022c03180368117382c045409b91761e6c45b408d89fa10a202ec04d00b9022646f88c1117221dc2df84e50b4a18cc0ae40879fba013446f408185ae0b541de837a80f70b54046407582a205ac012821107e216d41d7854b219210641ee852280e319b425582630b1e0492036c65701d901ae0c08185173d017e0b080ba80b3089c02f404983460122025c071053901062da81d501ad008e21b868f132e01044aa84370096241c02c88db06da008c3f582c30c3a24c4319837d0612052476b8980804701044aa8e771152173411b836d004606fc0ee89890a0616a476987310f6e1ebc1d3877f1bce35946c991cf087247744c085f7068501660208955004624c417387171151012e020895500460d6c33a87af1b26012c8ff88a8809701044aa835b004619d43d7812123f501062068981086e012c49880230c66026c4b4402389ba2604206893100460d8c26e898109b625541658fb9115201044ba917708a10106011836312620b2c7dc88a9014616e426e898107f2136c1c587170fb6236c19a81ed1312052408982c8804713744c083f909b6008c4aa804111520d748e687af1aca364c026899700b225d41a3870880b3378c4b4404d8d1e10da020c437009613744c091cf07f2136c76383e30046255438b88db009a0d6c48383ef076601046bb404d87f2008c4aa844d1261012e3478996808305241be893080470564011403f82261f0a01ec03f007a2ea40c68d22807f32a45c281a5195500f60c891f2805300a4411403784ca0cac1bf82e10f3e061c5c84029a1ae0b7c03f402785be009c25180a8804f00a4727401f86c21c54831401984aa0312001c03703f200dc149827300823db4001804d003234245a484bd1a45006600380370526009c00c8ee500790066003803705260a3c00f801901e203cc056835700da07f437a8366804f00fc24e803700823db4003804b1d3e04dc74e8fd3068207e400f801901e60a3c1498ff320ca0d5c37a86431a7e0d9c00f8aed1a122d246448cb300f6009c1118cd6807f016401b80411eda001c001804d007e07e4139806b074234345a680750c7e336a03ac007007e013400180371eda010402c81f904e601ac1d08d0d169a3fc41278fce80d7342c5a58fcf049e094c7f88cd880b300dc0208f6d000e00fc0ad81f904e6016458180ed1aa101660038003009a0e846868b4d097a34c201ec287072d00de01b8007016202bc00c8dee806f00fc01e8cf91eda00dc02c9065003a021c04483950ff20a6c34e82b91f22106202cc03d193e00dc67b8059007a3db459a8273000601347348ce31f9e09546784059830631d201bc03d0512338c7b68b35000e00dc63a8e5d00d6364201bc273009a128412a803d19e100ce01988de806323ec2fd89008017050c2568135072a0fa41ef83e507da0f143f1838d019a0e4c018800b04e63bbc7b68781103213fc337809d0c320e6c1268037018e1fcc0558c7c801700c40b884990726) (ReplayFast.packedGroup 6 0x24d4444806911d6007400980190042230200ec04d00a624d42df836f1231006e26d83eb0cb50026001892d00a6013400d898d1206100c348835f12a208444524003809a056c0298009131a24b42df8633000618f400d85e909b613744be815307d61c2421382c312a2052427086f306d647f200dc04d131a004c1b48950800701344c6832f00a625c425d843d12fa006c001838322ae2b9c26d8d8701d2134a00dc04d12e226342a0801b0cbe007200dc1b10035007602685bf006a136c2f48de106c60a94032401b809a26340d581af034e078c1ba801b09e2261c2018951067e3c1200ac94d06d22492004c04d0052014c01b85bf00120054197836704c2455408081d5003a00ec0978ae7088a000a01dc8a112561bcc4a74029806e002419783f500a6056c3368013059e0bc400881d5007600a426d85b50082040478f810f081607d40aa808e80773b0401e8626806f01340048015065e014c0ad88ad007600dc4c98ec10c4e44240df843b12b219b4167803d8002000a01bc04d00a60cbc01d88ad126a00dc1c5801112b20b2c7dc91cd08760d943da81bf056e0ad48ae8831086a25e201bc04d00a622b42de832f007600dc2a6893510c221942d2803d0026006417880e501ea086446f8759229607ac3528c3319361e4c08481cc807b0134057403b809a202400c80ae806f01342d285e31bc21e2426d84dd0d3e26148e683eb12b100260268015065e014c2b1855b0012039432f80af009a06bc082814706ce0be41fa802909b6030440980408013156c2b185650a82005419783f500a6169403b81b10cbe00ec1cb8363007a00a426d80a102fa00dc0ea8009084100f60268935132622b40578019060a237a01dc04d054a0bec08c803911be24d4146899280730c94319862f125d00de02687eb05a2187417881b1002a0cbc1fa805306c602bc1a0802909b600d41a28dbd084100a62d283831bfa24ba00ac32f03ba3c2c2e782f90ac6041403b82bb013d002e0338858800f364c23d40038fc600c427d803100161f8c2cf8eef002a0e1c1c580c900062af456d8aa914d628b410e8213030e27ac7b68e95138e09cc12a82aa8007002c00a838700621f8c2cf8eef01920e2c01b8e250016435c05c8213104609c4322864f0cae197c08186790052001c041816702be10ac0668002800f208c05c8271000e02fc062817d04aa017c7c980948053435c05c8213104609c40b58169017e0314014807f04aa03fa01bc0371c4a197c3d4868c806f3a54042801902be03e407b80871c490056777800b002a012472e8e69018d00c600587e30cd612640188037041201ba01bc0311b2a126400587e3012e197c27f87a9002a0e2c34640319b2a055c0568f451b2a126400587e30cbe206427f80bb00ea19e41c580b90fea177c190402f813a157c0e08514805b00fc7ec4027805e09541288b2e803f007c0f1821f0e4a06f43f5401f8cce0344418401986f20042001c01b00220e2c1bc804d06760e1c00c903d0062000c5ed8beb16ae2fc4061812d03022f4c0ac801f04a22f84028821917ce09dc18888b72346018a001c01100320de481e801b0716000c05c8ca300d631e40b590531a1e1174686400380220e1c00c803106f240f400d8013009a19b419d80370156084c0168fa102ee09c426d800318de116407086c5017a1c1c12b83291e72242a001c213018600e4001887f004e09440e98c7300da3bcc0ef40398186116435f9062805b004400d838700320de481e8031006e02ac009804d0676056401680390186007c1288843043200ec0c380fd173100ee0958c39116e018c459830706220c2201ccc29171a03f406f82ad017a3fc4423402d803205ac0ac801100360e1c1bc903d006200dc8298cbb0426004400d80ab06f20cec061801f04a200e46ac8cdb178208640168cfa8073009c01c845d178500de0868ca716be05ac8298d1b08ba3462018c01106f240f400d838b015200c416f82e319fa329c6658127043233ac103827706be0aaa018c01b00220de41c58bdb17d62fc40c082dd17a62f840ac816b0432033c5f3802d84ee202a00cc011070e006c1c5837902ea006418d802d01521ccc0188beb17e20ed416e8be704322f82018c2df05c633f466583b5043233aa016c011003605d41bc817d09b605640a48013009a21fc01688b70986018a016c17d09b605d40ac804d0b5a00c40098f351e721f04007869f0696014a00cc01b00220e2c05f83870676032400c802d06e602e40148255003d00665ed8ca3194e2cb461482df003100b600d8175014e004200dc38d0023011401b8159009a0e4c27e804d08d601140ac8eeb02a210dc01b816502c200ec31e82d3011a42840d88395003600443458fdf005a4344052403b8026013427c800b01a611b201bc437008a004c0268037007a11ac0ac8eeb072e03343288e9f0cc2198c02c808d09f2034c6598d231a12335c62a8d431a92030c10683d901d2300c171803a807b01740294037886e011402680231dd600f477f8dbb1d9e42cc12580370216465c06c403d80aa3bac0228013009a0334864815909fa4344024803d19662ecc66b8d911d3e0d048298039016e047468b8c031a86083c01340559cd2011602a805706a611ac33f805b009a011202ac4ab0b3a0d4416b861d08d601ec1a9805500c2))) (q (q (ReplayFast.packedGroup 5 0x10dc004800700020cec0018053001622b44448837005a227a005c04d086e014c0018009000e000419d851306ba002c49a89250c9218c43d78d650029002e026800106ba000c003800b022620b2005c7b5239900262dc84df009a001c0118031001210dc19783f507ee03bc0ad8001067619ac01a81af03620e5400f8099071a0224012844b08c600ac0eb811701220edc8ab400980ce008a003c003086e000419d8513000e013422284df0e2e473c7c680a30702123c1f180c10f1a0aec029807d00c9001e026800106760d9c00b80030012001c005881b11d6222408891fe8017000419d800910b2002a003c04d0006242c45681c5000e3f0a005c04d067611340574009809a000c2d4800106760d9c21b863d088a144c281815b00a60cbc18c828307ea0b0c0578fb9111218cc7ec83830f8a1f0c26d87650f32135c26884570292055c270851701620dac2a080e70019000621b840d009a256448c800105b6014c1b3800b0805000602688f100a60cbc48c89590006144c26f8009111e006c1c58395000206fc212804b05f2055c6c8816706ce00bc12c8df101650006026800312b22464029832f0012223c2898000803701340018959123223c4029832f0012223c289801b000300746d8804d12b2014c2df815b123218cc001866b0a060d9c1c1809308061f143e187650792146c2a0854308b6115c4a985c50f3218ec29e894d0586000406d401d8c66140c3f582c30706024c3e287c30eca1e6422b851a8037013426f80530b7e0cbc0018645037e109417c816702c20d9c05a809308061f141288259004e0f243668b26801318cc2d491cf1f1a0d541d3842f09c2024c02387c5054a1d94021852a800b16fc1304003886e000c00480530b4a006c00e8021005218e437680150f821a7c1e18067000a23fa00ac04d0b7e1c2c33d801509da106a014c04d0042014c00e801b0b9e1694310836700520a9415e84350722189c3268541007100a631e80210036173c2db8621005209b42cd823d04820e6431282d901aa06bc0d883930a3e01da014c0a300350086108801a800b0b142d28005123209bc4a7895307863c443da40058d220d6c84a892f1256001411c401d8036014c033801b00a61694014804d1216084438b8959023200ca00dc04d00a6007400d890b115a0d7c01080130032237c20680291e0e1edc37186eb0376452c0df910913250086026801b121622b4029895900423f0c7158330805301344174021809a0d9a00dc04d003a014c00d885906ce100a00dc01d00a6004c00c8fd90f821a7c00d887f117208c4154826911f1006e6c0801b0695007602680530c8a) (ReplayFast.packedGroup 2 0x22841a78962800f01340008009000e2614005833d1141002e0268001000e002400b800f130a0da438b88d500a617a426d804e80130134003800b0c660cec004836503a1002e02680090006237c11b846f12d90026026843f000e1374389831323c5001e0268001086e24ac49a84dd00a6110c4904001809a)) (q (ReplayFast.packedGroup 1 0x237c008838b0e9e22b411888090a0600042d1858712d900160098005000301340008007129e24ac011801911aa26140098fd90f8a1bac008838b0e9e) (ReplayFast.packedGroup 0 0x11804d0002001c001800512b23ac44a24005809a001400980030032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23884 : (runProg 6 (evenMask 217) (s23884,get4 s23884 0) p23884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h48 h62 h64 h78 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s23884 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4291,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),Z6134,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z1951 102),Z7141,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z202 65),Z5082,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,Z6390,Z1155,Z1155⟩,⟨Z2224,(R Z7359 u94 94),Z2224,Z2224⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z461 u14 14),Z5396,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1339 u94 94),Z6642,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2507,(R Z7644 u94 94),Z2507,Z2507⟩,Z3582⟩,⟨⟨(R u15 Z707 15),(R (R Z5819 u48 48) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6934,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u53 Z2731 53),Z3808⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4352 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z6206,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,Z7193,Z1982,Z1982⟩,(R u121 Z2974 121)⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R (R Z5165 u48 48) u112 112),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1180,Z6470,Z1180,Z1180⟩,⟨(R u42 Z2245 42),Z7428,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3335⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z5457 u48 48) u91 91) u103 103) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1403,Z6749,Z1403,Z1403⟩,⟨Z2608,(R Z7737 u94 94),Z2608,Z2608⟩,Z3639⟩,⟨⟨(R u15 Z723 15),(R Z5914 u94 94),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1698 65),(R Z6982 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2753,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4596 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z6262,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2095 57),(R Z7238 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,(R Z6533 u94 94),Z1231,Z1231⟩,⟨(R Z2318 u61 61),Z7501,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3415⟩,⟨⟨(R u68 Z589 68),(R Z5507 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1461,(R Z6845 u94 94),Z1461,Z1461⟩,⟨Z2666,Z7787,Z2666,Z2666⟩,Z3719⟩,⟨⟨Z869,Z6010,Z869,Z869⟩,⟨(R Z1814 u103 103),Z7028,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2809 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4669 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,Z6322,Z1114,Z1114⟩,⟨(R u42 Z2154 42),Z7290,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u1 Z392 1),Z5302,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z6570,Z1302,Z1302⟩,⟨Z2401,Z7574,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6907 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2704,Z3776⟩,⟨⟨Z913,Z6070,Z913,Z913⟩,⟨(R u68 Z1854 68),Z7092,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2880 u64 64),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4302,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z6150,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1962 102),Z7173,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R Z6409 u94 94),Z1163,Z1163⟩,⟨Z2232,Z7367,Z2232,Z2232⟩,Z3257⟩,⟨⟨(R u15 Z499 15),(R (R Z5400 u48 48) u112 112),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1344,Z6666,Z1344,Z1344⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7657,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3589⟩,⟨⟨(R u15 Z711 15),(R (R Z5839 u48 48) u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1640 96),Z6938,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u117 Z2737 117),Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4394 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z6218,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1995,Z7199,Z1995,Z1995⟩,(R u57 Z3001 57)⟩,⟨⟨(R u15 Z301 15),(R (R Z5174 u48 48) u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1186,Z6484,Z1186,Z1186⟩,⟨Z2278,(R Z7444 u94 94),Z2278,Z2278⟩,Z3351⟩,⟨⟨(R u4 Z560 4),(R Z5478 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),Z6784,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2623,(R Z7745 u94 94),Z2623,Z2623⟩,Z3647⟩,⟨⟨(R u15 Z731 15),Z5966,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u42 Z1720 42),(R Z6998 u94 94),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u62 (R u53 Z2758 53) 62),Z3862⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4638,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),Z6278,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),(R Z7248 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5261 u48 48) u103 103) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1244 57),(R Z6541 u94 94),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2322,Z7518,Z2322,Z2322⟩,Z3430⟩,⟨⟨Z599,(R Z5539 u103 103),Z599,Z599⟩,⟨(R Z1472 u61 61),Z6853,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2670,Z7794,Z2670,Z2670⟩,Z3729⟩,⟨⟨Z887,Z6022,Z887,Z887⟩,⟨(R u4 Z1825 4),Z7040,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2819 53),Z3886⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4674,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1124 u94 94),Z6338,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2207,Z7298,Z2207,Z2207⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z415 65),(R Z5313 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1313 u58 58),Z6585,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u15 Z2416 15),Z7584,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3538⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1566,Z6911,Z1566,Z1566⟩,Z2714,Z3784⟩,⟨⟨Z917,Z6086,Z917,Z917⟩,⟨(R u68 Z1862 68),(R Z7108 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u128 Z2893 128),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4312,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z6174,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1968 102),Z7179,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u121 Z2938 121)⟩,⟨⟨Z228,Z5111,Z228,Z228⟩,⟨Z1169,Z6422,Z1169,Z1169⟩,⟨Z2236,Z7392,Z2236,Z2236⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z517,Z5405,Z517,Z517⟩,⟨Z1350,Z6702,Z1350,Z1350⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7688 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3595⟩,⟨⟨(R u15 Z715 15),(R (R Z5844 u48 48) u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6949 u94 94),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u117 Z2742 117),Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4524 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z6234,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2052 u38 38) u48 48),Z7212,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z5186,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1210 96),Z6498,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2292 u106 106),Z7457,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3357⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5490 u48 48) u91 91) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1435,Z6803,Z1435,Z1435⟩,⟨Z2645,(R Z7760 u94 94),Z2645,Z2645⟩,Z3684⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5982,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u102 Z1750 102),Z7005,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u117 (R u102 Z2782 102) 117),Z3874⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4656 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1087,Z6294,Z1087,Z1087⟩,⟨(R u42 Z2137 42),Z7260,(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u68 Z371 68),(R Z5265 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R Z6550 u94 94),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2342,(R Z7527 u94 94),Z2342,Z2342⟩,Z3471⟩,⟨⟨(R u78 Z631 78),(R (R Z5566 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1496 u94 94),Z6884,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2680,Z7824,Z2680,Z2680⟩,Z3735⟩,⟨⟨Z895,Z6042,Z895,Z895⟩,⟨(R u4 Z1833 4),Z7050,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2833 117),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4708,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1128 u94 94),Z6354,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2215,Z7305,Z2215,Z2215⟩,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5333 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z6602,Z1328,Z1328⟩,⟨(R u15 Z2420 15),(R Z7594 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3547⟩,⟨⟨(R u78 Z693 78),(R (R Z5796 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u15 Z1570 15),Z6917,(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2718,Z3793⟩,⟨⟨Z941,Z6106,Z941,Z941⟩,⟨(R u53 Z1883 53),Z7125,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u128 Z2905 128),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z6193 u94 94),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1973 102),Z7186,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z262 78),(R Z5142 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1176,(R Z6453 u94 94),Z1176,Z1176⟩,⟨Z2240,Z7408,Z2240,Z2240⟩,Z3319⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z5424 u48 48) u91 91) u112 112),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1367,Z6722,Z1367,Z1367⟩,⟨(R Z2582 u58 58),Z7724,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3613⟩,⟨⟨(R u15 Z719 15),(R (R Z5851 u48 48) u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1659,Z6968,Z1659,Z1659⟩,(R u117 Z2748 117),Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4542 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),Z6250,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R (R Z2081 u103 103) u112 112),Z7224,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z5201 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1217 96),Z6514,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2304,Z7476,Z2304,Z2304⟩,Z3375⟩,⟨⟨(R u68 Z581 68),(R Z5498 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1444 u91 91),Z6823,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2661,Z7772,Z2661,Z2661⟩,Z3696⟩,⟨⟨(R u65 Z845 65),Z5994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z7018,Z1787,Z1787⟩,(R u117 (R u102 Z2789 102) 117),Z3878⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4661 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,(R Z6309 u94 94),Z1093,Z1093⟩,⟨(R u42 Z2145 42),Z7269,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u68 Z378 68),(R (R Z5293 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),(R Z6558 u94 94),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2347,Z7549,Z2347,Z2347⟩,Z3493⟩,⟨⟨(R u78 Z635 78),(R (R Z5571 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1505,Z6901,Z1505,Z1505⟩,⟨Z2693,Z7843,Z2693,Z2693⟩,Z3741⟩,⟨⟨Z903,Z6058,Z903,Z903⟩,⟨(R u4 Z1838 4),(R Z7072 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2845 117),(R (R Z4164 u48 48) u112 112)⟩⟩,⟨⟨⟨Z175,Z5072,Z175,Z175⟩,⟨Z1137,Z6366,Z1137,Z1137⟩,⟨Z2220,Z7340,Z2220,Z2220⟩,Z3211⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5366 u48 48) u103 103) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1335 u94 94),Z6618,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7615,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3566⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5801 u48 48) u112 112),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1581 96),Z6926,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2725 53),Z3800⟩,⟨⟨(R Z964 u91 91),Z6122,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7133 u94 94),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u57 Z2922 57),(R Z4270 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4292,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z6138,Z970,Z970⟩,⟨(R u102 Z1955 102),Z7142,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z206 65),Z5083,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,Z6394,Z1158,Z1158⟩,⟨Z2225,Z7362,Z2225,Z2225⟩,(R Z3237 u61 61)⟩,⟨⟨(R u78 Z472 78),(R (R Z5397 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1340 u94 94),Z6644,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7647 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3583⟩,⟨⟨(R u15 Z708 15),(R (R Z5820 u48 48) u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1637 96),Z6935,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u53 Z2732 53),Z3809⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4354 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z6210,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,Z7194,Z1984,Z1984⟩,(R u121 Z2976 121)⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z5171,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1181,Z6473,Z1181,Z1181⟩,⟨(R u42 Z2256 42),Z7431,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3337⟩,⟨⟨(R u4 Z554 4),(R (R Z5461 u91 91) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1404,Z6755,Z1404,Z1404⟩,⟨Z2609,(R Z7738 u94 94),Z2609,Z2609⟩,Z3641⟩,⟨⟨(R u15 Z724 15),Z5954,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1700 65),Z6983,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2754 53),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4622 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z6266,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),Z7239,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z351 4),(R Z5221 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R Z6534 u94 94),Z1235,Z1235⟩,⟨(R Z2319 u61 61),Z7509,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3417⟩,⟨⟨(R u68 Z590 68),(R Z5534 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1464,Z6848,Z1464,Z1464⟩,⟨Z2667,Z7788,Z2667,Z2667⟩,Z3722⟩,⟨⟨Z875,Z6014,Z875,Z875⟩,⟨Z1815,Z7031,Z1815,Z1815⟩,(R u53 Z2810 53),Z3883⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4670 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,Z6326,Z1115,Z1115⟩,⟨(R (R u42 Z2161 42) u58 58),Z7295,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u1 Z395 1),Z5306,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1305,Z6578,Z1305,Z1305⟩,⟨Z2412,Z7575,Z2412,Z2412⟩,Z3531⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5725 u48 48) u103 103) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,Z6908,Z1553,Z1553⟩,Z2706,Z3778⟩,⟨⟨Z914,Z6074,Z914,Z914⟩,⟨(R u68 Z1857 68),Z7096,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2881 u64 64),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4309,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z6154,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1963 102),Z7176,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z218 65),(R Z5101 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R Z6410 u94 94),Z1165,Z1165⟩,⟨Z2233,Z7368,Z2233,Z2233⟩,Z3263⟩,⟨⟨(R u15 Z500 15),(R (R Z5402 u48 48) u112 112),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1346,Z6682,Z1346,Z1346⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7670,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3591⟩,⟨⟨(R u15 Z712 15),(R (R Z5840 u48 48) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6942,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u117 Z2738 117),Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4396 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z6222,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2002,Z7200,Z2002,Z2002⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z328 u79 79),(R (R Z5175 u48 48) u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),Z6486,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7450 u94 94),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),Z6787,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2634,(R Z7751 u94 94),Z2634,Z2634⟩,Z3649⟩,⟨⟨Z758,Z5970,Z758,Z758⟩,⟨(R u42 Z1726 42),Z7001,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u53 Z2760 53),Z3866⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4651 u48 48) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z6282,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2126 121),(R Z7254 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u68 Z365 68),(R Z5262 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R Z6542 u94 94),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z7519,Z2325,Z2325⟩,Z3462⟩,⟨⟨(R u15 Z612 15),(R Z5541 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1473 u61 61),Z6866,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2671,Z7812,Z2671,Z2671⟩,Z3730⟩,⟨⟨Z888,Z6030,Z888,Z888⟩,⟨(R u4 Z1827 4),Z7042,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2820 53),(R (R Z3946 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4676,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,Z6340,Z1125,Z1125⟩,⟨Z2210,Z7301,Z2210,Z2210⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,Z6590,Z1316,Z1316⟩,⟨(R u15 Z2417 15),Z7585,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3540⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5735 u48 48) u103 103) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u15 Z1567 15),Z6913,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2715,Z3786⟩,⟨⟨Z935,Z6092,Z935,Z935⟩,⟨(R u68 Z1863 68),Z7115,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u128 Z2902 128),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4314 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z6178,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1969 102),Z7182,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z249 u14 14),Z5114,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1172,Z6426,Z1172,Z1172⟩,⟨Z2237,Z7395,Z2237,Z2237⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z523,Z5407,Z523,Z523⟩,⟨Z1355,Z6714,Z1355,Z1355⟩,⟨Z2560,(R Z7693 u94 94),Z2560,Z2560⟩,Z3596⟩,⟨⟨(R u15 Z716 15),(R (R Z5846 u48 48) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6950,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u117 Z2744 117),Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4526 u48 48) u103 103) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z6238,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2053 u38 38),Z7215,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z3012 57)⟩,⟨⟨Z334,(R Z5193 u91 91),Z334,Z334⟩,⟨Z1212,Z6502,Z1212,Z1212⟩,⟨(R Z2293 u112 112),Z7458,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3359⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1436,Z6809,Z1436,Z1436⟩,⟨Z2649,(R Z7763 u94 94),Z2649,Z2649⟩,Z3686⟩,⟨⟨(R u1 Z814 1),Z5986,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),Z7006,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2783 117),Z3875⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4658 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,Z6298,Z1088,Z1088⟩,⟨(R u42 Z2138 42),Z7261,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3086⟩,⟨⟨(R u68 Z372 68),(R (R Z5278 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z6553 u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2344,(R Z7528 u94 94),Z2344,Z2344⟩,Z3472⟩,⟨⟨(R u78 Z632 78),(R (R Z5567 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1497 u94 94),Z6886,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2689,Z7827,Z2689,Z2689⟩,Z3737⟩,⟨⟨Z897,Z6046,Z897,Z897⟩,⟨(R u4 Z1834 4),Z7065,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2834 117),Z4134⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4719,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,Z6358,Z1129,Z1129⟩,⟨Z2216,Z7317,Z2216,Z2216⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z427 65),Z5336,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,Z6606,Z1329,Z1329⟩,⟨(R u15 Z2421 15),(R Z7595 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3548⟩,⟨⟨(R u78 Z696 78),(R (R Z5797 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1571,Z6920,Z1571,Z1571⟩,(R u53 Z2721 53),Z3794⟩,⟨⟨Z944,Z6110,Z944,Z944⟩,⟨(R u53 Z1885 53),(R Z7128 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2908,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4343 u48 48) u91 91) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z6194 u94 94),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1974 102),Z7190,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z5143 u103 103),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1177,(R Z6454 u94 94),Z1177,Z1177⟩,⟨Z2241,Z7411,Z2241,Z2241⟩,Z3321⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5425 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1394,Z6728,Z1394,Z1394⟩,⟨(R Z2585 u58 58),Z7727,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3620⟩,⟨⟨(R u15 Z720 15),Z5854,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u1 Z1663 1),Z6973,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2750 117),Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4549 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z6253 u94 94),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2083,Z7229,Z2083,Z2083⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z341 4),Z5207,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),Z6522,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2310,Z7480,Z2310,Z2310⟩,Z3380⟩,⟨⟨(R u68 Z583 68),(R Z5500 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z6826,Z1447,Z1447⟩,⟨Z2662,Z7773,Z2662,Z2662⟩,Z3713⟩,⟨⟨(R u65 Z849 65),Z5998,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z7019,Z1789,Z1789⟩,Z2806,Z3879⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4662 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R Z6310 u94 94),Z1098,Z1098⟩,⟨(R u42 Z2147 42),Z7275,(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3092⟩,⟨⟨(R u68 Z379 68),(R (R Z5294 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R Z6560 u94 94),Z1288,Z1288⟩,⟨Z2348,Z7558,Z2348,Z2348⟩,Z3495⟩,⟨⟨Z644,Z5576,Z644,Z644⟩,⟨(R u62 Z1507 62),Z6902,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2694,Z7849,Z2694,Z2694⟩,Z3756⟩,⟨⟨Z905,(R Z6061 u94 94),Z905,Z905⟩,⟨(R u68 Z1848 68),Z7079,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2847 117),Z4167⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5073 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,Z6370,Z1146,Z1146⟩,⟨Z2221,Z7344,Z2221,Z2221⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z436,(R Z5372 u103 103),Z436,Z436⟩,⟨(R Z1336 u94 94),Z6622,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7624,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3574⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5802,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1583 96),Z6928,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u53 Z2726 53),Z3801⟩,⟨⟨Z966,Z6126,Z966,Z966⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z7134 u94 94),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u57 Z2926 57),Z4282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4295,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z6142,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1957 102),Z7149,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z212 65),Z5087,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,Z6402,Z1160,Z1160⟩,⟨Z2226,Z7364,Z2226,Z2226⟩,(R u128 Z3245 128)⟩,⟨⟨(R u78 Z478 78),(R (R Z5398 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1342,Z6646,Z1342,Z1342⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7649 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3585⟩,⟨⟨(R u15 Z709 15),(R (R Z5822 u48 48) u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1638 96),(R Z6936 u94 94),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u53 Z2735 53),Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4358 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z6213,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1986,Z7196,Z1986,Z1986⟩,(R u121 Z2981 121)⟩,⟨⟨Z281,(R (R Z5172 u48 48) u112 112),Z281,Z281⟩,⟨Z1182,Z6474,Z1182,Z1182⟩,⟨(R Z2267 u48 48),(R Z7434 u94 94),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3339⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),Z6761,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2611,(R Z7743 u94 94),Z2611,Z2611⟩,Z3642⟩,⟨⟨(R u15 Z725 15),Z5958,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1706,Z6989,Z1706,Z1706⟩,(R u62 (R u53 Z2755 53) 62),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4624 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z6270,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2121 121),Z7244,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3052⟩,⟨⟨(R u4 Z352 4),(R (R Z5228 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R Z6537 u94 94),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u61 61),Z7510,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3418⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5535 u48 48) u103 103) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1469 u61 61),Z6851,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2668,Z7791,Z2668,Z2668⟩,Z3725⟩,⟨⟨Z882,Z6018,Z882,Z882⟩,⟨Z1818,Z7034,Z1818,Z1818⟩,(R u53 Z2817 53),Z3884⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4671 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,Z6330,Z1118,Z1118⟩,⟨Z2189,Z7296,Z2189,Z2189⟩,Z3098⟩,⟨⟨(R u1 Z396 1),Z5309,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1310 u58 58),Z6581,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2413,Z7576,Z2413,Z2413⟩,Z3534⟩,⟨⟨(R u78 Z682 78),(R Z5729 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1564,Z6909,Z1564,Z1564⟩,Z2707,Z3780⟩,⟨⟨Z915,Z6078,Z915,Z915⟩,⟨(R u68 Z1859 68),Z7098,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2883 u64 64),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4310,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z6162,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1965 102),Z7177,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z219 65),(R Z5104 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1166,Z6414,Z1166,Z1166⟩,⟨Z2234,Z7385,Z2234,Z2234⟩,(R u128 Z3295 128)⟩,⟨⟨(R u15 Z506 15),Z5403,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1347,Z6690,Z1347,Z1347⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7679,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3593⟩,⟨⟨(R u15 Z713 15),(R (R Z5842 u48 48) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6943,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u117 Z2740 117),Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4410,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,Z6224,Z1018,Z1018⟩,⟨Z2003,Z7204,Z2003,Z2003⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5177 u48 48) u112 112),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1205,(R Z6493 u94 94),Z1205,Z1205⟩,⟨(R (R Z2290 u106 106) u112 112),Z7453,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3353⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),Z6790,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2635,(R Z7756 u94 94),Z2635,Z2635⟩,Z3651⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5974,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1735 u38 38),Z7003,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u62 (R u53 Z2762 53) 62),Z3868⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4654 u48 48) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1070,Z6284,Z1070,Z1070⟩,⟨(R u121 Z2128 121),Z7257,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z5263 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),(R Z6545 u94 94),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2334,Z7520,Z2334,Z2334⟩,Z3465⟩,⟨⟨(R u15 Z614 15),(R (R Z5552 u48 48) u112 112),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1487,Z6875,Z1487,Z1487⟩,⟨Z2673,Z7819,Z2673,Z2673⟩,Z3732⟩,⟨⟨Z892,Z6034,Z892,Z892⟩,⟨(R u4 Z1828 4),(R Z7043 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2821 53),Z4122⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4678,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1126 u94 94),Z6342,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,Z7303,Z2212,Z2212⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z421 65),(R Z5326 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,Z6592,Z1317,Z1317⟩,⟨Z2418,Z7586,Z2418,Z2418⟩,Z3543⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5737 u48 48) u103 103) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1568,Z6914,Z1568,Z1568⟩,Z2716,Z3787⟩,⟨⟨Z938,Z6094,Z938,Z938⟩,⟨(R u68 Z1864 68),Z7119,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u128 Z2903 128),(R (R Z4226 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4326 u91 91) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z6182,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1971 102),Z7184,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z5140 u103 103),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1174,Z6442,Z1174,Z1174⟩,⟨Z2238,Z7400,Z2238,Z2238⟩,(R u128 (R (R Z3311 u112 112) u126 126) 128)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5408,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1358,Z6716,Z1358,Z1358⟩,⟨Z2576,Z7701,Z2576,Z2576⟩,Z3599⟩,⟨⟨(R u15 Z717 15),(R (R Z5847 u48 48) u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6956,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u117 Z2745 117),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4528 u48 48) u103 103) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),Z6242,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z7217 u94 94),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z335 4),Z5194,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),Z6506,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z7465,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3372⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1438 96),Z6815,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2658,(R Z7766 u94 94),Z2658,Z2658⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z5989 u94 94),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z7007,Z1765,Z1765⟩,(R u117 (R u102 Z2785 102) 117),Z3876⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4659 u48 48) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1090,Z6302,Z1090,Z1090⟩,⟨(R u42 Z2140 42),Z7262,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3087⟩,⟨⟨(R u68 Z373 68),(R (R Z5285 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z6554 u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,Z7535,Z2345,Z2345⟩,Z3489⟩,⟨⟨(R u78 Z633 78),(R (R Z5568 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1498 u94 94),(R Z6891 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2690,Z7834,Z2690,Z2690⟩,Z3738⟩,⟨⟨Z899,Z6050,Z899,Z899⟩,⟨(R u4 Z1836 4),Z7068,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2836 117),Z4158⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5059,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R Z6361 u94 94),Z1134,Z1134⟩,⟨Z2217,Z7329,Z2217,Z2217⟩,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z428 65),Z5339,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,Z6610,Z1330,Z1330⟩,⟨Z2439,Z7601,Z2439,Z2439⟩,Z3550⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5798 u48 48) u112 112),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u15 Z1572 15),Z6921,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2722 53),Z3797⟩,⟨⟨Z950,Z6114,Z950,Z950⟩,⟨(R u53 Z1887 53),(R Z7129 u94 94),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z2920 57),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z6198,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1975 102),Z7191,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u102 Z264 102),(R Z5147 u103 103),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1178,Z6458,Z1178,Z1178⟩,⟨Z2242,Z7414,Z2242,Z2242⟩,Z3323⟩,⟨⟨Z546,(R Z5428 u91 91),Z546,Z546⟩,⟨Z1396,Z6739,Z1396,Z1396⟩,⟨Z2602,Z7730,Z2602,Z2602⟩,Z3632⟩,⟨⟨(R u15 Z721 15),Z5856,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1689 65),Z6978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2751 117),Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4551 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z6254 u94 94),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7233,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z5211 u91 91) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),Z6524,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2313,Z7483,Z2313,Z2313⟩,Z3412⟩,⟨⟨(R u68 Z586 68),(R Z5502 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,Z6836,Z1450,Z1450⟩,⟨Z2663,Z7779,Z2663,Z2663⟩,Z3716⟩,⟨⟨(R u65 Z851 65),Z6002,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z7023,Z1805,Z1805⟩,(R u53 Z2807 53),Z3880⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4663 u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,Z6314,Z1100,Z1100⟩,⟨(R u42 Z2149 42),Z7280,(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3093⟩,⟨⟨Z387,(R (R Z5295 u48 48) u112 112),Z387,Z387⟩,⟨Z1299,(R Z6561 u94 94),Z1299,Z1299⟩,⟨(R u62 (R u42 Z2354 42) 62),Z7561,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,Z3498⟩,⟨⟨Z645,Z5583,Z645,Z645⟩,⟨(R u62 Z1509 62),Z6905,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2700,Z3763⟩,⟨⟨Z908,(R Z6062 u94 94),Z908,Z908⟩,⟨(R u68 Z1851 68),Z7086,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2859,Z4175⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5077 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,Z6382,Z1151,Z1151⟩,⟨Z2222,Z7350,Z2222,Z2222⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z440,(R (R Z5383 u48 48) u112 112),Z440,Z440⟩,⟨(R Z1337 u94 94),Z6630,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z7640,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3575⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5817 u48 48) u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1588 96),Z6929,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u53 Z2728 53),Z3803⟩,⟨⟨(R Z967 u91 91),(R Z6129 u94 94),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),Z7137,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2927 57),(R (R Z4287 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4296,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z976 4),Z6146,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1961 102),Z7167,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z213 65),(R Z5088 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,Z6406,Z1161,Z1161⟩,⟨Z2230,Z7366,Z2230,Z2230⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z490 u106 106),(R (R Z5399 u48 48) u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1343,Z6654,Z1343,Z1343⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7656,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3586⟩,⟨⟨(R u15 Z710 15),(R (R Z5838 u48 48) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6937,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R (R u53 Z2736 53) u61 61),Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4368 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z6214,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1990,Z7198,Z1990,Z1990⟩,(R u57 Z3000 57)⟩,⟨⟨(R u15 Z289 15),(R (R Z5173 u48 48) u112 112),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1185,Z6478,Z1185,Z1185⟩,⟨Z2276,Z7441,Z2276,Z2276⟩,Z3341⟩,⟨⟨(R u4 Z557 4),(R Z5476 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),Z6781,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2613,(R Z7744 u94 94),Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u15 Z728 15),Z5962,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R Z6992 u94 94),Z1712,Z1712⟩,(R u53 Z2757 53),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4634,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z6274,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2123 121),Z7245,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3072⟩,⟨⟨(R u4 Z353 4),Z5234,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R Z6538 u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u61 61),Z7513,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3422⟩,⟨⟨Z595,(R Z5536 u103 103),Z595,Z595⟩,⟨(R Z1471 u61 61),Z6852,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2669,Z7792,Z2669,Z2669⟩,Z3727⟩,⟨⟨Z885,Z6020,Z885,Z885⟩,⟨(R u4 Z1822 4),Z7038,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2818 53),Z3885⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4672 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1123 u94 94),Z6334,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,(R Z7297 u94 94),Z2198,Z2198⟩,Z3102⟩,⟨⟨(R u1 Z398 1),Z5311,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1311 u58 58),Z6582,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2415,(R Z7578 u94 94),Z2415,Z2415⟩,Z3536⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5733 u48 48) u103 103) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u15 Z1565 15),Z6910,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2713,Z3782⟩,⟨⟨Z916,Z6082,Z916,Z916⟩,⟨(R u68 Z1860 68),Z7104,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2885 u64 64),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4311,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z6170,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1967 102),(R Z7178 u94 94),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u121 Z2937 121)⟩,⟨⟨Z225,(R (R Z5108 u48 48) u112 112),Z225,Z225⟩,⟨Z1167,Z6418,Z1167,Z1167⟩,⟨Z2235,Z7389,Z2235,Z2235⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u15 Z512 15),Z5404,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1349,Z6694,Z1349,Z1349⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7682,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3594⟩,⟨⟨(R u15 Z714 15),(R (R Z5843 u48 48) u112 112),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1649 96),Z6944,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 Z2741 117),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4520 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z6226,Z1023,Z1023⟩,⟨Z2030,(R Z7205 u94 94),Z2030,Z2030⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z5179,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),(R Z6494 u94 94),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2291 u106 106) u112 112),Z7456,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3355⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1433 96),Z6795,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2639,(R Z7759 u94 94),Z2639,Z2639⟩,Z3683⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5978,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u102 Z1744 102),Z7004,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u117 Z2780 117),Z3873⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4655 u48 48) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1076,Z6286,Z1076,Z1076⟩,⟨(R Z2131 u106 106),Z7259,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u68 Z367 68),(R Z5264 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z6549 u94 94),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,(R Z7522 u94 94),Z2336,Z2336⟩,Z3470⟩,⟨⟨(R u15 Z615 15),(R (R Z5559 u48 48) u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1495 u94 94),Z6878,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2677,Z7820,Z2677,Z2677⟩,Z3733⟩,⟨⟨Z894,Z6038,Z894,Z894⟩,⟨(R u4 Z1831 4),Z7044,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2822 53),Z4126⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4706,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1127 u94 94),Z6350,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2213,Z7304,Z2213,Z2213⟩,(R u62 Z3178 62)⟩,⟨⟨(R u65 Z422 65),(R Z5329 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z6594,Z1322,Z1322⟩,⟨(R u15 Z2419 15),(R Z7588 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3546⟩,⟨⟨(R u78 Z691 78),(R (R Z5789 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u15 Z1569 15),Z6915,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2717,Z3789⟩,⟨⟨Z940,Z6102,Z940,Z940⟩,⟨Z1871,Z7124,Z1871,Z1871⟩,Z2904,(R (R Z4228 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4338 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z6190,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1972 102),Z7185,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z5141 u48 48) u103 103) u112 112),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1175,Z6450,Z1175,Z1175⟩,⟨Z2239,(R Z7401 u94 94),Z2239,Z2239⟩,Z3317⟩,⟨⟨(R Z543 u91 91),Z5411,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,Z6719,Z1363,Z1363⟩,⟨(R Z2581 u58 58),Z7702,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3601⟩,⟨⟨(R u15 Z718 15),(R (R Z5849 u48 48) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6967,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u117 Z2747 117),Z3835⟩⟩,⟨⟨⟨Z88,(R Z4536 u103 103),Z88,Z88⟩,⟨(R u53 Z1038 53),Z6246,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z2072 102),Z7223,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z339 4),Z5200,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),Z6510,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2295,Z7471,Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u68 Z580 68),(R Z5494 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),Z6818,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2660,Z7771,Z2660,Z2660⟩,Z3692⟩,⟨⟨(R u65 Z843 65),(R Z5990 u94 94),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z7013,Z1782,Z1782⟩,(R u117 Z2786 117),Z3877⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4660 u48 48) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1091,Z6306,Z1091,Z1091⟩,⟨(R u42 Z2141 42),Z7263,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u68 Z377 68),(R (R Z5292 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z6557 u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,Z7536,Z2346,Z2346⟩,Z3491⟩,⟨⟨(R u78 Z634 78),(R (R Z5569 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1499,Z6898,Z1499,Z1499⟩,⟨Z2691,Z7837,Z2691,Z2691⟩,Z3739⟩,⟨⟨Z901,Z6054,Z901,Z901⟩,⟨(R u4 Z1837 4),Z7071,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2843 117),(R (R Z4162 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5066 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z6362 u94 94),Z1135,Z1135⟩,⟨Z2219,Z7334,Z2219,Z2219⟩,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R u65 Z430 65),(R Z5365 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1334,Z6614,Z1334,Z1334⟩,⟨(R (R Z2448 u103 103) u112 112),Z7602,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3563⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5799 u48 48) u112 112),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1573 15),Z6923,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2724 53),Z3799⟩,⟨⟨Z956,Z6118,Z956,Z956⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z7132 u94 94),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u57 Z2921 57),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4346 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z6202,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1976 102),(R Z7192 u94 94),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z268 78),(R (R Z5158 u48 48) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1179,Z6462,Z1179,Z1179⟩,⟨(R u42 Z2244 42),Z7420,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3331⟩,⟨⟨(R u4 Z548 4),(R Z5430 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1398,Z6745,Z1398,Z1398⟩,⟨Z2607,(R Z7736 u94 94),Z2607,Z2607⟩,Z3635⟩,⟨⟨(R u15 Z722 15),Z5867,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1694 65),Z6979,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2752 117),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4594 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z6258,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7235,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z346 4),(R Z5214 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1223 96),Z6526,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2316 u61 61),Z7486,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3413⟩,⟨⟨(R u68 Z587 68),(R Z5505 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1453,(R Z6839 u94 94),Z1453,Z1453⟩,⟨Z2665,Z7784,Z2665,Z2665⟩,Z3718⟩,⟨⟨Z864,Z6006,Z864,Z864⟩,⟨(R Z1813 u103 103),Z7024,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2808 53),Z3881⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4664 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,Z6318,Z1101,Z1101⟩,⟨(R u42 Z2151 42),Z7287,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u1 Z389 1),(R (R Z5297 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R Z6562 u94 94),Z1300,Z1300⟩,⟨(R u102 (R u78 Z2383 78) 102),Z7567,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3500⟩,⟨⟨(R Z651 u79 79),Z5585,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u62 Z1518 62),Z6906,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2701,Z3775⟩,⟨⟨Z911,Z6066,Z911,Z911⟩,⟨(R u68 Z1853 68),Z7091,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2878,Z4178⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5081 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,Z6386,Z1153,Z1153⟩,⟨Z2223,(R Z7353 u94 94),Z2223,Z2223⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u42 Z456 42),(R (R Z5390 u48 48) u112 112),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1338,Z6634,Z1338,Z1338⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z7641,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3577⟩,⟨⟨(R u15 Z706 15),(R (R Z5818 u48 48) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1594,Z6930,Z1594,Z1594⟩,(R u53 Z2729 53),Z3806⟩,⟨⟨(R Z968 u91 91),(R Z6130 u94 94),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),Z7140,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2928 57),(R (R Z4288 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23884 ok23884)
