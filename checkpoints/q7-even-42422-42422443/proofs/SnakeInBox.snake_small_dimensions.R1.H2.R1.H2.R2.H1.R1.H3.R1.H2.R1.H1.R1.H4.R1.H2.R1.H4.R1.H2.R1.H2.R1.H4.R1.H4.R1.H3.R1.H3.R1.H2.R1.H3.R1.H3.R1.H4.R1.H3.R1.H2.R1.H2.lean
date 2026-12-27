import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s30623 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473779) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 1035923578652573742) (lf 15637881001) (lf 15637881001)) (node (lf 1728659) (lf 1022413883174158368) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 999895884366217238) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812062219) (lf 1026916381612605486) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914660876304) (lf 1144039658134208570) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 1044959920871243838) (lf 1794139) (lf 1794139)) (node (lf 136905775325369) (lf 8560081971703559094304) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1243006692703223812) (lf 1080983766396960858) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8389107757) (lf 9371972930014716657754) (lf 8389107757) (lf 8389107757)) (node (lf 9003074085041039229124) (lf 5682272792713718054926) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326217) (lf 7010591507102250238000) (lf 3326217) (lf 3326217))) (node (node (lf 1288047087359016974) (lf 9150368781461153497132) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 7047094345) (lf 1022399588314824718) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 1044957168870948878) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260741) (lf 1044949469739319376) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9298167915131978907694) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070428668052) (lf 1022421580024102948) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007219) (lf 8560145016600784257046) (lf 2007219) (lf 2007219))) (node (node (lf 11610988683) (lf 125353386082362) (lf 11610988683) (lf 11610988683)) (node (lf 1466515) (lf 1080983764853276750) (lf 1466515) (lf 1466515)) (node (lf 1567320846489067610) (lf 124809469689944) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056411) (lf 7969849211738563002400) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 1135030260326170720) (lf 3825410071) (lf 3825410071)) (node (lf 1564849) (lf 9150621011627589025888) (lf 1564849) (lf 1564849)) (node (lf 9076870068535266394278) (lf 6051252710184853962766) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326229) (lf 972874282710007856) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 1080958476085739564) (lf 12013838499) (lf 12013838499)) (node (lf 6107521091) (lf 138003608616974) (lf 6107521091) (lf 6107521091)) (node (lf 1941613) (lf 738671706776043540) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 319495) (lf 94561892663301) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 117653516173370) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441649815) (lf 124806381404208) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 999890387076431898) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731791) (lf 123151745400837) (lf 2214731791) (lf 2214731791)) (node (lf 12819259559) (lf 1117024657037197390) (lf 12819259559) (lf 12819259559)) (node (lf 1585320401323098192) (lf 7305586270103599759372) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17114783935) (lf 999917875270189088) (lf 17114783935) (lf 17114783935))) (node (node (lf 12416458905) (lf 1080990363332509798) (lf 12416458905) (lf 12416458905)) (node (lf 13490495683) (lf 9372063007504822370404) (lf 13490495683) (lf 13490495683)) (node (lf 66527500738633) (lf 999890386271125518) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260711) (lf 1044939574134423612) (lf 3260711) (lf 3260711))) (node (node (lf 10846892702916925472774) (lf 8486511174787770613804) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 129756332376204) (lf 124809469132820) (lf 129756332376204) (lf 129756332376204)) (node (lf 1957999) (lf 1044916484390223892) (lf 1957999) (lf 1957999)) (lf 3244381))) (node (node (node (lf 1384583) (lf 1080958476085460999) (lf 1384583) (lf 1384583)) (node (lf 131403384938639) (lf 1008926169741606970) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769369) (lf 124809469427768) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 7010501426313609642016) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027071633) (lf 1026938371710943318) (lf 14027071633) (lf 14027071633)) (node (lf 1405189058262794264) (lf 9150666042126304673878) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 827491) (lf 999895883695128588) (lf 827491) (lf 827491)) (node (lf 2072801) (lf 972867685371576356) (lf 2072801) (lf 2072801))) (node (node (lf 87971266199692) (lf 1135043453861691397) (lf 87971266199692) (lf 87971266199692)) (node (lf 127008023060679) (lf 1022405085738827788) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 7969849201842958352398) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522869) (lf 999907981678657598) (lf 3522869) (lf 3522869))) (node (node (lf 7046766631) (lf 9298276000423524368428) (lf 7046766631) (lf 7046766631)) (node (lf 12396716465226540187664) (lf 138003608682518) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 7674566193072293806102) (lf 1974385) (lf 1974385)) (lf 3506535)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 8855401021365870575662) (lf 3959791659) (lf 3959791659)) (node (lf 14698569923) (lf 1022424878290599968) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 855766396733718550) (lf 958515) (lf 958515))) (node (node (lf 11476787339) (lf 1116988373152940039) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 1144040757645852730) (lf 11879702673) (lf 11879702673)) (node (lf 12765696388745191309338) (lf 124809469526084) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905641107641) (lf 999900283083882528) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1253525) (lf 1135026961925505114) (lf 1253525) (lf 1253525)) (node (lf 69823216705583) (lf 9150666044325327929434) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 675618013457858574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 882802288551755824) (lf 3260685) (lf 3260685))) (node (node (lf 6509830169) (lf 963864884029112364) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 1022408384407977998) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 7674521155976508391444) (lf 1941707) (lf 1941707)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 9298185929530488422446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106587207) (lf 124805576359972) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 999907978994302998) (lf 2023603) (lf 2023603))) (node (node (lf 1417357) (lf 126452897726522) (lf 1417357) (lf 1417357)) (node (lf 4094107669) (lf 1026943867054456910) (lf 4094107669) (lf 4094107669)) (node (lf 140202699612375) (lf 16846143580) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050675347516) (lf 7305793446681575456800) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893717) (lf 1144037459715145824) (lf 5972893717) (lf 5972893717)) (node (lf 1515681) (lf 9298240000213807661152) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 7010483402019495477262) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 936849882932019256) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 8412679162496524402732) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 1022405086275698708) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 6789194534027151147028) (lf 8389501029) (lf 8389501029)) (lf 3211609))) (node (node (node (lf 1368199) (lf 94566926106668) (lf 1368199) (lf 1368199)) (node (lf 91277957880799342247591950) (lf 126450682937402) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122609976533143) (lf 1022431476434206768) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 999900282681229338) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473613) (lf 125353386082382) (lf 3288473613) (lf 3288473613)) (node (lf 16577454247) (lf 1144050653250650190) (lf 16577454247) (lf 16577454247)) (node (lf 12986944727638820388896) (lf 6051252709085342334988) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 9408965512754617893054) (lf 1044957170078908448) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 1135033558861054054) (lf 1269787) (lf 1269787)) (node (lf 1646789) (lf 9372026979807314968678) (lf 1646789) (lf 1646789)) (node (lf 108807751456828358694338600) (lf 7674638246268285353998) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 1044943972181000252) (lf 3457325) (lf 3457325))) (node (node (lf 11745435815) (lf 9371954890327439704108) (lf 11745435815) (lf 11745435815)) (node (lf 12322920481182758551622) (lf 1022407285433204758) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584210991) (lf 8560262109091584475156) (lf 7584210991) (lf 7584210991)) (lf 3440993))) (node (node (node (lf 1384581) (lf 1135001673023848492) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 1135026961187029050) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101272279) (lf 124807857881148) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 7305658338692754096160) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812111379) (lf 1080981567373705302) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 9372062999808240975958) (lf 16711622825) (lf 16711622825)) (node (lf 1859779) (lf 972854491232043020) (lf 1859779) (lf 1859779)) (node (lf 1974497) (lf 7674728330355460833316) (lf 1974497) (lf 1974497))) (node (node (lf 10335977612) (lf 1144050653250650117) (lf 10335977612) (lf 10335977612)) (node (lf 8486466154191170060422) (lf 1022418279878557708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 999906878945787918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309881) (lf 8560226103384309628990) (lf 3309881) (lf 3309881))) (node (node (lf 3825606697) (lf 963865983540740142) (lf 3825606697) (lf 3825606697)) (node (lf 16175079633) (lf 1022413882771505178) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992432) (lf 8560009908611962896406) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 8855419035764380090414) (lf 11611234467) (lf 11611234467)) (node (lf 14161584277) (lf 124805307924512) (lf 14161584277) (lf 14161584277)) (node (lf 811091) (lf 972859988790181910) (lf 811091) (lf 811091))) (node (node (lf 7453250302387237781643) (lf 1144009971319816197) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686381) (lf 1135043453861691450) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868874) (lf 124809469542470) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136904835801273) (lf 936836688792485920) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268893331) (lf 1026943869269082208) (lf 10268893331) (lf 10268893331)) (node (lf 1564847) (lf 9372063002007264231514) (lf 1564847) (lf 1564847)) (node (lf 108203214782563847118798886) (lf 675618015605342222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 96763197751344) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 1035922479140782124) (lf 1319057) (lf 1319057)) (node (lf 15638012101) (lf 1022421578547707918) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 6493974571253223391252) (lf 1958091) (lf 1958091)) (lf 3408207))) (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (node (lf 792728653582860428) (lf 9298194936729743179822) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104419557713788950) (lf 1022418281623388198) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859795) (lf 8560262110191096102934) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723237347941498886) (lf 138546787074053) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363716799950966112276) (lf 1144037459110920270) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 139653010940122) (lf 5903597691702104670220) (lf 139653010940122) (lf 139653010940122)) (node (lf 139105000128748) (lf 7674737335355692335136) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 84628054252200188107210772) (lf 1080989262411497479) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13356277955) (lf 9372081019704308629600) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 720654011879129102) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244321) (lf 999903583229427768) (lf 3244321) (lf 3244321))) (node (node (lf 125905692565667) (lf 9371909854331165917228) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 1022418280415428628) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 7674674278363839266836) (lf 1974509) (lf 1974509)) (lf 3342681))) (node (node (node (lf 335889) (lf 981879285692973100) (lf 335889) (lf 335889)) (node (lf 105015240155307) (lf 139646433083450) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076770979996205891734) (lf 138003608895536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007269) (lf 7674701303260138422298) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 136348368306254) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270054) (lf 9298140915524447191126) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101321425) (lf 999887087601975308) (lf 15101321425) (lf 15101321425)) (node (lf 2089213) (lf 7969786163542802956324) (lf 2089213) (lf 2089213))) (node (node (lf 50031738707987) (lf 1135039055815114757) (lf 50031738707987) (lf 50031738707987)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 999900281875922958) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506479) (lf 118753430536252) (lf 3506479) (lf 3506479))) (node (node (lf 127005338427555) (lf 9298185928430976794668) (lf 127005338427555) (lf 127005338427555)) (node (lf 1712209) (lf 124804636573718) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 7010456384819777716246) (lf 8523735087) (lf 8523735087)) (lf 3375461))) (node (node (node (lf 1646737) (lf 1144008871808172039) (lf 1646737) (lf 1646737)) (node (lf 26941189365801) (lf 1080987063388209210) (lf 26941189365801) (lf 26941189365801)) (node (lf 136903762043081) (lf 14898978876) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023639) (lf 6789194540624220913696) (lf 2023639) (lf 2023639))) (node (node (lf 14161191059) (lf 1135024762768031830) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 8855446081551400173658) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280644) (lf 5534689832924518449166) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 792724800056721446) (lf 3416479) (lf 3416479))) (node (node (lf 4228128795) (lf 1144052852273938437) (lf 4228128795) (lf 4228128795)) (node (lf 4899528773) (lf 1022425976460066828) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 8560181040999756775438) (lf 909421) (lf 909421)) (node (lf 3473723) (lf 122058542121022) (lf 3473723) (lf 3473723))) (node (node (lf 11879653543) (lf 1035923578652409902) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 1022425977399590938) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 8560027923010472411158) (lf 16175194321) (lf 16175194321)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 8412724199592309817390) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16443285653) (lf 1022408385884373028) (lf 16443285653) (lf 16443285653)) (node (lf 2023669) (lf 7674701301061115166742) (lf 2023669) (lf 2023669))) (node (node (lf 1206988890263601156) (lf 9060335674) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466419) (lf 1117010363385823310) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 124809469624400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 1044923081459990560) (lf 1007707) (lf 1007707))) (node (node (lf 963853893275631750) (lf 1080987063388209159) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819308721) (lf 9150612004428334268512) (lf 12819308721) (lf 12819308721)) (node (lf 135805324288199) (lf 693632411967373326) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195157) (lf 855780692398161968) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1144008871808286764) (lf 2617548835) (lf 2617548835)) (node (lf 8560262142083443769540) (lf 1022435872199081998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056395) (lf 7674566191972782178324) (lf 2056395) (lf 2056395)) (lf 3211601))) (node (node (node (lf 1613957) (lf 119855827861509) (lf 1613957) (lf 1613957)) (node (lf 1062944631225090188) (lf 9372026949020989390894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 1022435873809694758) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 7010483408616565243930) (lf 2007157) (lf 2007157))) (node (node (lf 95667176464518) (lf 139647037456442) (lf 95667176464518) (lf 95667176464518)) (node (lf 12819308711) (lf 1144039658134208590) (lf 12819308711) (lf 12819308711)) (node (lf 53332555800657) (lf 666609714691473420) (lf 53332555800657) (lf 53332555800657)) (node (lf 1720444884832141374) (lf 7969930276531855818784) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14563877015) (lf 1135032459349426276) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 9371981942711529554020) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 7674584203072756809742) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326245) (lf 936853181466918972) (lf 3326245) (lf 3326245))) (node (node (lf 1026913085091496068) (lf 9150566939844758159404) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906414733) (lf 1022425976996937748) (lf 15906414733) (lf 15906414733)) (node (lf 15906676909) (lf 936830091722719252) (lf 15906676909) (lf 15906676909)) (lf 3473755))) (node (node (node (lf 598057) (lf 1026915279751708679) (lf 598057) (lf 598057)) (node (lf 105015240155279) (lf 1080981565829988410) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769431) (lf 1022425979412856888) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 122056126201882) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940559) (lf 139646903238734) (lf 14026940559) (lf 14026940559)) (node (lf 1107989973884518550) (lf 9298167937122211463254) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622460577) (lf 7969732107153134878732) (lf 123709622460577) (lf 123709622460577)) (node (lf 2089185) (lf 7674674287159932289060) (lf 2089185) (lf 2089185))) (node (node (lf 10805797013) (lf 1144046255204073477) (lf 10805797013) (lf 10805797013)) (node (lf 98530627489893313900199942) (lf 1022395190134030348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 78071500079118) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309873) (lf 127550328897596) (lf 3309873) (lf 3309873))) (node (node (lf 1384489) (lf 9371981911925203976236) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1022431474689376278) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 6493974572352735019030) (lf 16175194287) (lf 16175194287)) (lf 3359079))) (node (node (node (lf 7379454317793767374980) (lf 963865986829303854) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688721) (lf 1035953265466703930) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101272217) (lf 1022425979815510078) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 7674638256163890004000) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 1008926172358901850) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 8486529214475047567450) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 130307766132901) (lf 7674512145478718750734) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211529) (lf 855775194840023078) (lf 3211529) (lf 3211529))) (node (node (lf 1812127759) (lf 783720897055146028) (lf 1812127759) (lf 1812127759)) (node (lf 5436416069) (lf 124809469067276) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 8560226076996030562318) (lf 909355) (lf 909355)) (node (lf 3244351) (lf 122059078991942) (lf 3244351) (lf 3244351))) (node (node (lf 12416524453) (lf 1144009971319914542) (lf 12416524453) (lf 12416524453)) (node (lf 6107586579) (lf 138003608715290) (lf 6107586579) (lf 6107586579)) (node (lf 16175145169) (lf 8560036930209727168534) (lf 16175145169) (lf 16175145169)) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (node (lf 8560118009301034123428) (lf 1116988373153202222) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698602707) (lf 1022418281220735008) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 8560081966206000955414) (lf 974965) (lf 974965))) (node (node (lf 9597722763) (lf 1035923580867362862) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 1080990361923141690) (lf 11879702701) (lf 11879702701)) (node (lf 51133398278171) (lf 1022425980218163268) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712114409) (lf 828750296393383968) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268876947) (lf 1117012563281772634) (lf 10268876947) (lf 10268876947)) (node (lf 1423205656064114732) (lf 8855473103149164445786) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9003074085041039229092) (lf 5903633721598635327502) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178765) (lf 999900284157624368) (lf 3178765) (lf 3178765))) (node (node (lf 1288063580436119566) (lf 9297942734051098345516) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 7047159881) (lf 1022401787338113038) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 6789077440436839301140) (lf 1958125) (lf 1958125)) (node (lf 3293509) (lf 122060286951512) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 9371954891426951331886) (lf 33538393350157) (lf 33538393350157)) (node (lf 134154513055892) (lf 1022425978070679588) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056439) (lf 999906879482658838) (lf 2056439) (lf 2056439))) (node (node (lf 11611021453) (lf 126450682773509) (lf 11611021453) (lf 11611021453)) (node (lf 4094107699) (lf 1117012562409111630) (lf 4094107699) (lf 4094107699)) (node (lf 123710025195735) (lf 138003609223256) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 855771896305139744) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 1135030260460388448) (lf 5972893719) (lf 5972893719)) (node (lf 1564833) (lf 9298194964217533874272) (lf 1564833) (lf 1564833)) (node (lf 8781695141208057757862) (lf 6125039686479826386958) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 999917876343930928) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 1116987273641574444) (lf 11476983971) (lf 11476983971)) (node (lf 1663171) (lf 1044959917650018318) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 7674584206371291693076) (lf 7584194661) (lf 7584194661)) (lf 3424599))) (node (node (node (lf 581639) (lf 94566925942828) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 119852807864378) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 138000520937520) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024117) (lf 792718200839471130) (lf 1024117) (lf 1024117))) (node (node (lf 3288473615) (lf 123154228576334) (lf 3288473615) (lf 3288473615)) (node (lf 12819259543) (lf 1135039055815114830) (lf 12819259543) (lf 12819259543)) (node (lf 1585320401323098144) (lf 999881590043754508) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 17114718431) (lf 8560262115688654241824) (lf 17114718431) (lf 17114718431))) (node (node (lf 14563942553) (lf 1080990361923141639) (lf 14563942553) (lf 14563942553)) (node (lf 1614019) (lf 9372081021903331885156) (lf 1614019) (lf 1614019)) (node (lf 66527500738601) (lf 6789194530728616263694) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309863) (lf 1044942872669356092) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 8855446056262632734764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129755929673868) (lf 138003608666132) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211047) (lf 999903580813508628) (lf 7584211047) (lf 7584211047)) (lf 3318163))) (node (node (node (lf 1646727) (lf 1080958477629521964) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 1035947767908483130) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691792317210438467608) (lf 138003608961080) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130775) (lf 7305649331493499338784) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027202705) (lf 1026938371845161046) (lf 14027202705) (lf 14027202705)) (node (lf 1515689) (lf 9298239994716249522262) (lf 1515689) (lf 1515689)) (node (lf 843875) (lf 999900281741705228) (lf 843875) (lf 843875)) (node (lf 16712081633) (lf 90166127984676) (lf 16712081633) (lf 16712081633))) (node (node (lf 87971266199692) (lf 1135043454465704056) (lf 87971266199692) (lf 87971266199692)) (node (lf 127008023044291) (lf 1022407284762116108) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899561) (lf 855762000700489742) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 7969930293024530235454) (lf 3211577) (lf 3211577))) (node (node (lf 3288670245) (lf 9372062976718496792620) (lf 3288670245) (lf 3288670245)) (node (lf 12396716473473078722576) (lf 1044959918186889238) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722499121) (lf 7969714098252183502870) (lf 62129722499121) (lf 62129722499121)) (lf 3211625)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 9150548926545760272430) (lf 3959808043) (lf 3959808043)) (node (lf 14698569875) (lf 1022425977802244128) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 882787994900594710) (lf 974947) (lf 974947))) (node (node (lf 13624270987) (lf 1116988374160179246) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 1117024657037197370) (lf 16174686383) (lf 16174686383)) (node (lf 104576584816600607743361050) (lf 1022431477910601798) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712016089) (lf 8560118000500578123808) (lf 16712016089) (lf 16712016089))) (node (node (lf 1237015) (lf 1144034161046044762) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 9298239996915272777818) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 7010438366023221690382) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 891809487940714544) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 981879282807029804) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 1022413881966198798) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 999881590580625428) (lf 1941675) (lf 1941675)) (lf 3227975))) (node (node (node (lf 106501) (lf 3441023) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 9371972905825460846638) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106488855) (lf 124809469263908) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 936831192039817238) (lf 2056419) (lf 2056419))) (node (node (lf 1171471) (lf 131950321729594) (lf 1171471) (lf 1171471)) (node (lf 3825508373) (lf 1080987063388209230) (lf 3825508373) (lf 3825508373)) (node (lf 1144037465621479638) (lf 127558583386204) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675216444) (lf 7674728328156437577760) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825475609) (lf 1035953267547095140) (lf 3825475609) (lf 3825475609)) (node (lf 1450145) (lf 9372026976508780085344) (lf 1450145) (lf 1450145)) (node (lf 62129454243941) (lf 7231844330904412749838) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408159) (lf 101161244262456) (lf 3408159) (lf 3408159))) (node (node (lf 3020234789) (lf 8855401020266358947884) (lf 3020234789) (lf 3020234789)) (node (lf 14698504331) (lf 1022407285298987028) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 792714902304587796) (lf 7315693613) (lf 7315693613)) (lf 3227993))) (node (node (node (lf 1630343) (lf 94567060324396) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 131948912164922) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571270) (lf 1022435874480783408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040053) (lf 855768595756974106) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 126452763508814) (lf 5435957261) (lf 5435957261)) (node (lf 16577454231) (lf 1144052852273938510) (lf 16577454231) (lf 16577454231)) (node (lf 123710025179345) (lf 6125039685380314759180) (lf 123710025179345) (lf 123710025179345)) (node (lf 17114833145) (lf 6789194542823244169252) (lf 17114833145) (lf 17114833145))) (node (node (lf 6107127827) (lf 1135033558995271782) (lf 6107127827) (lf 6107127827)) (node (lf 15369576645) (lf 9298276032309361573990) (lf 15369576645) (lf 15369576645)) (node (lf 108807751488355205487591464) (lf 792711605917188110) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522861) (lf 972891874627551292) (lf 3522861) (lf 3522861))) (node (node (lf 127005338443943) (lf 8486529189186280128556) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920481182758551566) (lf 1022408384944848918) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735143) (lf 122055723548692) (lf 8523735143) (lf 8523735143)) (lf 3490145))) (node (node (node (lf 1646725) (lf 1135001673158066220) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 1144034160575987770) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384969) (lf 124808529051708) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 7674593220167616217120) (lf 2089207) (lf 2089207))) (node (node (lf 10134659219) (lf 1117010363385823237) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 9372081014206750490710) (lf 16711622809) (lf 16711622809)) (node (lf 1859747) (lf 1044912086343712780) (lf 1859747) (lf 1859747)) (node (lf 1144052860462170336) (lf 8560226089090658467876) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 10738630796) (lf 1144050653720461432) (lf 10738630796) (lf 10738630796)) (node (lf 1035945575462789254) (lf 124803965485068) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150634525732254580904) (lf 8560172033800502018062) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359035) (lf 972881979291402302) (lf 3359035) (lf 3359035))) (node (node (lf 7046832169) (lf 981880382318657582) (lf 7046832169) (lf 7046832169)) (node (lf 15101206673) (lf 1022418280818081818) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510795824) (lf 738672806287671318) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 9150566940944269787182) (lf 11611234443) (lf 11611234443)) (node (lf 16443449541) (lf 124809469231136) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 82469546590230) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 1144009971790233646) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 1144050653250650170) (lf 16174686377) (lf 16174686377)) (node (lf 1126021967331868826) (lf 1044959921408114758) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9187586568371679461560) (lf 972865486348320800) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 118207768879251) (lf 1026943869403299936) (lf 118207768879251) (lf 118207768879251)) (node (lf 2089151) (lf 9372081016405773746266) (lf 2089151) (lf 2089151)) (node (lf 108203214782563297027211302) (lf 999881590177972238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 122057602334768) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 1080958476085575724) (lf 15100813457) (lf 15100813457)) (node (lf 14564335817) (lf 1022424877082640398) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 6789122476433113088020) (lf 1958059) (lf 1958059)) (lf 3440975))) (node (node (node (lf 1155205) (lf 94567060045829) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907620) (lf 9371981913024715604014) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104419007622332438) (lf 1022421580158320678) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 122055857766422) (lf 1859763) (lf 1859763))) (node (node (lf 96216999387275) (lf 138547391594554) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363716799950563344404) (lf 1035953265466703950) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 139653010940118) (lf 639588116927201292) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089087) (lf 891800693324169248) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 1080989263955099748) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 8855473108646722584676) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 999887087736193038) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277089) (lf 8560262128882793775160) (lf 3277089) (lf 3277089))) (node (node (lf 125905692598437) (lf 8265123224305089069100) (lf 125905692598437) (lf 125905692598437)) (node (lf 15906513093) (lf 124804502355988) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 828743701471100948) (lf 16175177901) (lf 16175177901)) (lf 3359067))) (node (node (node (lf 598033) (lf 1008900883457245228) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 981902372551442490) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798002144061472918) (lf 1044959919931719728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 7969849208440028119066) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 136348502523982) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974287270038) (lf 9371927891819419615318) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123710025113761) (lf 8560009903114404757516) (lf 123710025113761) (lf 123710025113761)) (node (lf 17114800369) (lf 999895885305741348) (lf 17114800369) (lf 17114800369))) (node (node (lf 14698111123) (lf 1135039056419192944) (lf 14698111123) (lf 14698111123)) (node (lf 56630151028807) (lf 9372063014101892137072) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608659625) (lf 855761998687207438) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211569) (lf 122060286918716) (lf 3211569) (lf 3211569))) (node (node (lf 15503515811) (lf 9371972904725949218860) (lf 15503515811) (lf 15503515811)) (node (lf 53331750412361) (lf 137998776107030) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 7969687076654419230742) (lf 7449731119) (lf 7449731119)) (lf 3391845))) (node (node (node (lf 1384601) (lf 1144008872412823596) (lf 1384601) (lf 1384601)) (node (lf 26941189365777) (lf 1117015860944044090) (lf 26941189365777) (lf 26941189365777)) (node (lf 136903762043033) (lf 15235530812) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 792721499374354464) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 1135024762902249558) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 9150593986731289870426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280612) (lf 5903624714399380570126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 8560081975002093977638) (lf 3514795) (lf 3514795))) (node (node (lf 2214780943) (lf 1144052852743716988) (lf 2214780943) (lf 2214780943)) (node (lf 5436416071) (lf 1022431474018287628) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 7969930266636251168782) (lf 893003) (lf 893003)) (node (lf 3506491) (lf 122058944774212) (lf 3506491) (lf 3506491))) (node (node (lf 12416524455) (lf 1080959575597203502) (lf 12416524455) (lf 12416524455)) (node (lf 6107619411) (lf 1022431474957811738) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 747680005542428694) (lf 16175194289) (lf 16175194289)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8486511175887282241582) (lf 1417261) (lf 1417261)) (node (lf 134154915823812) (lf 1022413883442593828) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056437) (lf 7969849206241004863510) (lf 2056437) (lf 2056437))) (node (node (lf 1206988890464952324) (lf 117656804573242) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 483379) (lf 1135024762163740750) (lf 483379) (lf 483379)) (node (lf 68725987057755) (lf 138003609157712) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007675) (lf 7231979448788838760480) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 1080987064931844192) (lf 1253401) (lf 1253401)) (node (lf 12819308705) (lf 9298185957018279116896) (lf 12819308705) (lf 12819308705)) (node (lf 128108608413863) (lf 7010456380421731205134) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 999903582692556848) (lf 3227925) (lf 3227925))) (node (node (lf 3422871587) (lf 981879282807193644) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 124804099964942) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 999887088138846228) (lf 2056363) (lf 2056363)) (lf 3244369))) (node (node (node (lf 1105927) (lf 131950455947269) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 9298276001523035996206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653084887) (lf 124805710577702) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 7969714100451206758426) (lf 8389599349) (lf 8389599349))) (node (node (lf 95667109314694) (lf 117656804573262) (lf 95667109314694) (lf 95667109314694)) (node (lf 12819308695) (lf 1080990361923141710) (lf 12819308695) (lf 12819308695)) (node (lf 53332555800609) (lf 999880490532110348) (lf 53332555800609) (lf 53332555800609)) (node (lf 1720444884832075838) (lf 936836689597956128) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805780629) (lf 1135032459483644004) (lf 10805780629) (lf 10805780629)) (node (lf 1459205866317692932) (lf 9298240002412830916708) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642341) (lf 738668410388643854) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 972881979022753852) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 9298140892434703007788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129756332376260) (lf 1022431474555158548) (lf 129756332376260) (lf 129756332376260)) (node (lf 2072813) (lf 972858889278554132) (lf 2072813) (lf 2072813)) (lf 3490139))) (node (node (node (lf 79791760605869320014184452) (lf 1026915282100977708) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105904807) (lf 1117010363385823290) (lf 105015105904807) (lf 105015105904807)) (node (lf 66526426882121) (lf 1022431476971077688) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800679) (lf 6125057710773940551712) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 139647037456462) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 8855464093750886432854) (lf 1515577) (lf 1515577)) (node (lf 15101272225) (lf 999889286625263628) (lf 15101272225) (lf 15101272225)) (node (lf 16980582641) (lf 828752497564123172) (lf 16980582641) (lf 16980582641))) (node (node (lf 10805797005) (lf 1144046255673950320) (lf 10805797005) (lf 10805797005)) (node (lf 98531217785703672605851654) (lf 1022398488668962828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 122055320633358) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375413) (lf 127558247841852) (lf 3375413) (lf 3375413))) (node (node (lf 2751782949) (lf 9150666019036560490540) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 1022435872735952918) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 720658407778156566) (lf 17114718439) (lf 17114718439)) (lf 3408231))) (node (node (node (lf 1138699) (lf 981880385338818606) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 1080989262411497530) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711885001) (lf 1022431477373730878) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 7969786161343779700768) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161240211) (lf 1026940570734198874) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 8855464095949909688410) (lf 4094124077) (lf 4094124077)) (node (lf 134705812644037) (lf 666610816350584846) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227913) (lf 7969930279830390702118) (lf 3227913) (lf 3227913))) (node (node (lf 4228079639) (lf 8264925065921484406828) (lf 4228079639) (lf 4228079639)) (node (lf 5973286981) (lf 138003608600588) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 972855591012335630) (lf 811083) (lf 811083)) (node (lf 3350935) (lf 999917878491414608) (lf 3350935) (lf 3350935))) (node (node (lf 15637749925) (lf 981880382318821422) (lf 15637749925) (lf 15637749925)) (node (lf 1761491) (lf 1044959918455324698) (lf 1761491) (lf 1761491)) (node (lf 16175145137) (lf 6789194535126662774806) (lf 16175145137) (lf 16175145137)) (lf 3359091))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 1135002771931119662) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 124805307662368) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 828744798835245078) (lf 958563) (lf 958563))) (node (node (lf 10403029131) (lf 1080959577006932014) (lf 10403029131) (lf 10403029131)) (node (lf 132503030849709) (lf 1117019159478976570) (lf 132503030849709) (lf 132503030849709)) (node (lf 12765696388745191374922) (lf 1022431477776384068) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712114393) (lf 7010591498306157215776) (lf 16712114393) (lf 16712114393))) (node (node (lf 10268876947) (lf 1117012562409111559) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 9150621008329054142554) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 6124994650483552600078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195149) (lf 8560118009296671146032) (lf 3195149) (lf 3195149))) (node (node (lf 1288063580436086798) (lf 9371729710346070769708) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 13490512069) (lf 1022405085873045518) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 675621311992741908) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 1044953867785830488) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 8486529190285791756334) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154915709076) (lf 1022431475628900388) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023651) (lf 7674737329858134196246) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 126452763508794) (lf 1187981) (lf 1187981)) (node (lf 3825623077) (lf 1135026961187029070) (lf 3825623077) (lf 3825623077)) (node (lf 140202833862875) (lf 1044959922616074328) (lf 140202833862875) (lf 140202833862875)) (node (lf 68727329366109) (lf 999903581618815008) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214797333) (lf 1144037459580928096) (lf 2214797333) (lf 2214797333)) (node (lf 12416589985) (lf 9371981940512506298464) (lf 12416589985) (lf 12416589985)) (node (lf 9076843046387410583718) (lf 6493974567954688507918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277079) (lf 122057602596912) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 1135001672419491884) (lf 12013887651) (lf 12013887651)) (node (lf 1794251) (lf 1022399588717477908) (lf 1794251) (lf 1794251)) (node (lf 8389533805) (lf 738671708923527188) (lf 8389533805) (lf 8389533805)) (lf 3473751))) (node (node (node (lf 1171591) (lf 94561892663303) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 123151745400890) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609976631447) (lf 1022421580829409328) (lf 122609976631447) (lf 122609976631447)) (node (lf 958565) (lf 999895884634652698) (lf 958565) (lf 958565))) (node (node (lf 5435957263) (lf 123154362794062) (lf 5435957263) (lf 5435957263)) (node (lf 12013854871) (lf 1144046255204073550) (lf 12013854871) (lf 12013854871)) (node (lf 1585320401323032608) (lf 8559964867118130970636) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 17114718399) (lf 122056528855072) (lf 17114718399) (lf 17114718399))) (node (node (lf 14564139161) (lf 1080990363466727526) (lf 14564139161) (lf 14564139161)) (node (lf 15369543875) (lf 9150666050922397696102) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642313) (lf 792711603769704462) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 936857579513495612) (lf 3375405) (lf 3375405))) (node (node (lf 10847144904496058220550) (lf 9150593961442522431532) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 129756332327052) (lf 1044959918052671508) (lf 129756332327052) (lf 129756332327052)) (node (lf 8523751535) (lf 999907978860085268) (lf 8523751535) (lf 8523751535)) (lf 3375457))) (node (node (node (lf 1187973) (lf 1116987274514333740) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 1080983764853276730) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495359512) (lf 1044959920468590648) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040055) (lf 7674584212968361459744) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 1035945570965700694) (lf 1204243) (lf 1204243)) (node (lf 1515673) (lf 9372026971011221946454) (lf 1515673) (lf 1515673)) (node (lf 1876195) (lf 855760899175579660) (lf 1876195) (lf 1876195)) (node (lf 2040049) (lf 122056797028388) (lf 2040049) (lf 2040049))) (node (node (lf 10738679956) (lf 1135043453861691399) (lf 10738679956) (lf 10738679956)) (node (lf 963880284776317062) (lf 1022408384273760268) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579048063176) (lf 999903580410855438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227961) (lf 936853182272372798) (lf 3227961) (lf 3227961))) (node (node (lf 3825541157) (lf 9372080991117006307372) (lf 3825541157) (lf 3825541157)) (node (lf 15101206729) (lf 1022405086678351898) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 720658409925640214) (lf 62129454063665) (lf 62129454063665)) (lf 3309929)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 3959775243) (lf 9298122879135705120814) (lf 3959775243) (lf 3959775243)) (node (lf 14564352197) (lf 1022431475360464928) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 891795194289553430) (lf 974931) (lf 974931))) (node (node (lf 11476885643) (lf 1135002772535476270) (lf 11476885643) (lf 11476885643)) (node (lf 11879686313) (lf 1135039055815114810) (lf 11879686313) (lf 11879686313)) (node (lf 12765696388194831515674) (lf 1022435875957178438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712016057) (lf 855771894291857440) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838675991) (lf 1144034160575987719) (lf 5838675991) (lf 5838675991)) (node (lf 8523341871) (lf 9372026973210245202010) (lf 8523341871) (lf 8523341871)) (node (lf 57731273252903) (lf 7674521152677973508110) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 936845484885508144) (lf 3326221) (lf 3326221))) (node (node (lf 1297089471455625232) (lf 1008900880973905964) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399365) (lf 1022418280012775438) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 999883789603913748) (lf 1958115) (lf 1958115)) (lf 3342663))) (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 8855473078959908634670) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 1044959919126413348) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056403) (lf 999913476552523798) (lf 2056403) (lf 2056403))) (node (node (lf 5301739535) (lf 131950455947322) (lf 5301739535) (lf 5301739535)) (node (lf 4093943829) (lf 1117015860944044110) (lf 4093943829) (lf 4093943829)) (node (lf 123160269373654) (lf 127558584352872) (lf 123160269373654) (lf 123160269373654)) (node (lf 14020088513050138345532) (lf 999906880153747488) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972959257) (lf 1035953267681312868) (lf 5972959257) (lf 5972959257)) (node (lf 104465954111648) (lf 9298276029010826690656) (lf 104465954111648) (lf 104465954111648)) (node (lf 66527500755045) (lf 7674566188674247294990) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490079) (lf 122058139205688) (lf 3490079) (lf 3490079))) (node (node (lf 6778363941) (lf 9150548925446248644652) (lf 6778363941) (lf 6778363941)) (node (lf 14027415749) (lf 1022408384810631188) (lf 14027415749) (lf 14027415749)) (node (lf 8389500973) (lf 7969786154746709934100) (lf 8389500973) (lf 8389500973)) (lf 3277145))) (node (node (node (lf 335879) (lf 963864887183458348) (lf 335879) (lf 335879)) (node (lf 91277957943849737030778894) (lf 136347495546938) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191327264458147414166) (lf 124806381666352) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 936833390257602586) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288604689) (lf 126452897726542) (lf 3288604689) (lf 3288604689)) (node (lf 16577257623) (lf 8855419057754612645974) (lf 16577257623) (lf 16577257623)) (node (lf 15101321433) (lf 720652910220017676) (lf 15101321433) (lf 15101321433)) (node (lf 17114833137) (lf 792723698397610020) (lf 17114833137) (lf 17114833137))) (node (node (lf 6107127819) (lf 1144040758115811430) (lf 6107127819) (lf 6107127819)) (node (lf 15369576645) (lf 9372063008604333998182) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404901) (lf 999895883829346318) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408175) (lf 114355383959612) (lf 3408175) (lf 3408175))) (node (node (lf 15503532199) (lf 8855464070661142249516) (lf 15503532199) (lf 15503532199)) (node (lf 12322920481182758518798) (lf 1022413882503069718) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449927759) (lf 5903651740395191353366) (lf 7449927759) (lf 7449927759)) (lf 3514795))) (node (node (node (lf 1253521) (lf 1144008871808172037) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 1026943867054456890) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885015) (lf 124809065988156) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 7969741125347505913888) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1117010363385823239) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 8412724223781565628506) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876069) (lf 999917873928011788) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 6789194543922755797030) (lf 3195139) (lf 3195139))) (node (node (lf 2214813719) (lf 1144050653250650119) (lf 2214813719) (lf 2214813719)) (node (lf 1035945575395639430) (lf 1022421578413490188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579047833768) (lf 7674737325460087685134) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391803) (lf 999917877283455038) (lf 3391803) (lf 3391803))) (node (node (lf 7046897705) (lf 1008901980485533742) (lf 7046897705) (lf 7046897705)) (node (lf 16174948497) (lf 124804905009178) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488242360368) (lf 7674584207470803320854) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 9298140893534214635566) (lf 11745452195) (lf 11745452195)) (node (lf 14564237461) (lf 138003608764448) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 122055857504278) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 1144009971319816199) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 1144052852273938490) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331803290) (lf 1022435876628267088) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1024123) (lf 87967104729120) (lf 1024123) (lf 1024123))) (node (node (lf 14429659287) (lf 1035951066443415559) (lf 14429659287) (lf 14429659287)) (node (lf 17114325167) (lf 8486529217773582450784) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 8559964868217642598414) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293455) (lf 1044931877553012784) (lf 3293455) (lf 3293455))) (node (node (lf 1843361) (lf 1116987273641410604) (lf 1843361) (lf 1843361)) (node (lf 15638077641) (lf 1022425976594284558) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 720657308266528788) (lf 1859787) (lf 1859787)) (lf 3457359))) (node (node (node (lf 1220741) (lf 9060335621) (lf 1220741) (lf 1220741)) (node (lf 8707655931444491223180) (lf 9150666020136072118318) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110882003) (lf 1022425978204897318) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 1044957169407819798) (lf 1728691) (lf 1728691))) (node (node (lf 783705509597364358) (lf 138546787074055) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416606375) (lf 1117018059967332430) (lf 12416606375) (lf 12416606375)) (node (lf 139652943790294) (lf 7010402336126691033100) (lf 139652943790294) (lf 139652943790294)) (node (lf 1720444884832141422) (lf 999907979665391648) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780631) (lf 1117018060839911524) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 9150621013826612281444) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 8560009904213916385294) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326241) (lf 122058139467832) (lf 3326241) (lf 3326241))) (node (node (lf 774711505958748292) (lf 8412697176895033917484) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027366541) (lf 1022421578950361108) (lf 14027366541) (lf 14027366541)) (node (lf 16980484325) (lf 999900282278576148) (lf 16980484325) (lf 16980484325)) (lf 3391835))) (node (node (node (lf 335897) (lf 1008900883591462956) (lf 335897) (lf 335897)) (node (lf 105015240155303) (lf 1026938369496236090) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076798001593970114710) (lf 124806918275128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 999903581216161818) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715087) (lf 138547391594574) (lf 10805715087) (lf 10805715087)) (node (lf 1107986675349635222) (lf 8855446079352376918102) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101321377) (lf 7231862344203410636812) (lf 15101321377) (lf 15101321377)) (node (lf 2089209) (lf 8560081973902582349860) (lf 2089209) (lf 2089209))) (node (node (lf 14698111115) (lf 1135039055815114759) (lf 14698111115) (lf 14698111115)) (node (lf 56630687899719) (lf 9372081028500401651824) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 936826793187835918) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 1044953867785797692) (lf 3244337) (lf 3244337))) (node (node (lf 15503581351) (lf 8855473077860397006892) (lf 15503581351) (lf 15503581351)) (node (lf 62127843434569) (lf 1022424877619511318) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 999883789738131478) (lf 16175194343) (lf 16175194343)) (lf 3424613))) (node (node (node (lf 1646745) (lf 95666437734446) (lf 1646745) (lf 1646745)) (node (lf 62125695688749) (lf 1135030259721961530) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272265) (lf 16846143548) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 7010555469509138186272) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 1144031962022789206) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 9298167939321234718810) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076771388835266596) (lf 7010429358823966933006) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 8560118003799113007142) (lf 3383707) (lf 3383707))) (node (node (lf 4228128791) (lf 1144052852273938439) (lf 4228128791) (lf 4228128791)) (node (lf 5973286983) (lf 1022435872064864268) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 936826793993306126) (lf 892971) (lf 892971)) (node (lf 3522875) (lf 999913479773749318) (lf 3522875) (lf 3522875))) (node (node (lf 15637749927) (lf 1116988373153038382) (lf 15637749927) (lf 15637749927)) (node (lf 5839151123) (lf 1022435873004388378) (lf 5839151123) (lf 5839151123)) (node (lf 16175177937) (lf 7305658333195195957270) (lf 16175177937) (lf 16175177937)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 8855446057362144362542) (lf 33538393350187) (lf 33538393350187)) (node (lf 118761350267028) (lf 1022418281489170468) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007267) (lf 855766398747000854) (lf 2007267) (lf 2007267))) (node (node (lf 11610988683) (lf 119855827861562) (lf 11610988683) (lf 11610988683)) (node (lf 3959840803) (lf 1026940568519524430) (lf 3959840803) (lf 3959840803)) (node (lf 191321466445914) (lf 1044959922079203408) (lf 191321466445914) (lf 191321466445914)) (node (lf 2072827) (lf 7305766425083811184672) (lf 2072827) (lf 2072827))) (node (node (lf 1677910037) (lf 1117015861816655968) (lf 1677910037) (lf 1677910037)) (node (lf 1564857) (lf 9371972933313251541088) (lf 1564857) (lf 1564857)) (node (lf 131407143297191) (lf 999883789201260558) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 7969930285327948841008) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 1026915279751987244) (lf 11208532131) (lf 11208532131)) (node (lf 5302214723) (lf 122055320952846) (lf 5302214723) (lf 5302214723)) (node (lf 1663147) (lf 8560009907512451268628) (lf 1663147) (lf 1663147)) (lf 3293521))) (node (node (node (lf 122887) (lf 136348502523909) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 9372062977818008420398) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 1044959919260631078) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 999887088541499418) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 119855693643854) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 1117019159478976590) (lf 12416508055) (lf 12416508055)) (node (lf 53332555735073) (lf 675616913946230796) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902529086) (lf 999913477223612448) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 1144039658604183652) (lf 12416393365) (lf 12416393365)) (node (lf 11953940559313576148996) (lf 9372026978707803340900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 747675607495917582) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211559) (lf 104459779162172) (lf 3211559) (lf 3211559))) (node (node (lf 1026915284316102788) (lf 9371927868729675431980) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114362766885004) (lf 1022435872601735188) (lf 114362766885004) (lf 114362766885004)) (node (lf 16980484269) (lf 81370034962452) (lf 16980484269) (lf 16980484269)) (lf 3539291))) (node (node (node (lf 1187975) (lf 1035922481221517356) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 1135024762163740730) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882073) (lf 1022435875017654328) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 6789140497428692369440) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 981902375571374166) (lf 11879456909) (lf 11879456909)) (node (lf 8120639529) (lf 9150611998930776129622) (lf 8120639529) (lf 8120639529)) (node (lf 15101206689) (lf 792710504258076684) (lf 15101206689) (lf 15101206689)) (node (lf 2072825) (lf 8560118002699601379364) (lf 2072825) (lf 2072825))) (node (node (lf 10403094669) (lf 1144046255204073479) (lf 10403094669) (lf 10403094669)) (node (lf 98531217821732469624815622) (lf 1022399588180606988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 1044913185855340558) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424565) (lf 7674737351848366751806) (lf 3424565) (lf 3424565))) (node (node (lf 3288670247) (lf 9298239971626505338924) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192777) (lf 124804636835862) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 7010483406417541988374) (lf 16040911023) (lf 16040911023)) (lf 3424615))) (node (node (node (lf 1006739467) (lf 1008901980485435399) (lf 1006739467) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 1117018059967332410) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711884953) (lf 1022435875420307518) (lf 16711884953) (lf 16711884953)) (node (lf 16712130777) (lf 792721501521838112) (lf 16712130777) (lf 16712130777))) (node (node (lf 7748434236364146507923) (lf 1035947770123173978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107771) (lf 9150612001129799385178) (lf 8389107771) (lf 8389107771)) (node (lf 134705812644005) (lf 999880490666328078) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260681) (lf 8560226090190170095654) (lf 3260681) (lf 3260681))) (node (node (lf 4228079631) (lf 8486285994806401679404) (lf 4228079631) (lf 4228079631)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 999917874062229518) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567))) (node (node (lf 12416589993) (lf 1008901980485697582) (lf 12416589993) (lf 12416589993)) (node (lf 1794259) (lf 1022407286104293408) (lf 1794259) (lf 1794259)) (node (lf 132506789224625) (lf 792716001816215574) (lf 132506789224625) (lf 132506789224625)) (lf 3391859))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 1144009971320078382) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 1022421579755667488) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 999900282412793878) (lf 958547) (lf 958547))) (node (node (lf 10403045515) (lf 1080959577141149742) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 1135033558256894010) (lf 11879702697) (lf 11879702697)) (node (lf 12765696388745191374874) (lf 1022435875822960708) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905641238745) (lf 7674674284960909033504) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220755) (lf 1117012563415990362) (lf 1220755) (lf 1220755)) (node (lf 4228341807) (lf 9371981937213971415130) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 6493929531958414721038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 855780690384879664) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 94563234955308) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 1022407284896333838) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 7010438369321756573716) (lf 2056429) (lf 2056429)) (node (lf 3162439) (lf 127558247841884) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 9150611976940543574062) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 1022435873675477028) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 891795195766030358) (lf 2023635) (lf 2023635))) (node (node (lf 11611021453) (lf 126450682773511) (lf 11611021453) (lf 11611021453)) (node (lf 4094107685) (lf 1144034160575987790) (lf 4094107685) (lf 4094107685)) (node (lf 140202833862871) (lf 15235530844) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675347548) (lf 8560145022098342395936) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410069) (lf 1144037459110920199) (lf 3825410069) (lf 3825410069)) (node (lf 1515697) (lf 9150666047623862812768) (lf 1515697) (lf 1515697)) (node (lf 9076870067985174806694) (lf 720654009731645454) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522841) (lf 855785088431390776) (lf 3522841) (lf 3522841))) (node (node (lf 8338730055520019054755) (lf 1144008871808450604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663115) (lf 1022401787740766228) (lf 1663115) (lf 1663115)) (node (lf 7584194605) (lf 8560027921910960783380) (lf 7584194605) (lf 7584194605)) (lf 3490135))) (node (node (node (lf 1237127) (lf 94567060160556) (lf 1237127) (lf 1237127)) (node (lf 34637770711055) (lf 125351037091898) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804653068487) (lf 1022425978875985968) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980582645) (lf 828746997858500634) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214731789) (lf 125353251864654) (lf 2214731789) (lf 2214731789)) (node (lf 12819161239) (lf 1135043453861691470) (lf 12819161239) (lf 12819161239)) (node (lf 1585320401054597152) (lf 7231817308207136849932) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17114587327) (lf 1044923081460252704) (lf 17114587327) (lf 17114587327))) (node (node (lf 7969822190145161576596) (lf 1117019160485757030) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15369543875) (lf 9298240003512342544486) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642281) (lf 7010555459613533536270) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440941) (lf 122059078811708) (lf 3440941) (lf 3440941))) (node (node (lf 10847144907794660253702) (lf 9298167914032467279916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535523106831) (lf 1022405086409916438) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 999913476418306068) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 1253509) (lf 1116987274648551468) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 1117012562409111610) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900407449987383320) (lf 124807320944700) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783975) (lf 8560027928508030550048) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 1035945571099918422) (lf 1543675923) (lf 1543675923)) (node (lf 2039993) (lf 9298276023513268551766) (lf 2039993) (lf 2039993)) (node (lf 1892579) (lf 936825693676208140) (lf 1892579) (lf 1892579)) (node (lf 2040033) (lf 1044925280483246116) (lf 2040033) (lf 2040033))) (node (node (lf 10738679948) (lf 1135043454599921784) (lf 10738679948) (lf 10738679948)) (node (lf 1035937878814244998) (lf 1022413881831981068) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063144) (lf 8560145012202737745934) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277113) (lf 999913479236878398) (lf 3277113) (lf 3277113))) (node (node (lf 7046766629) (lf 95662746583086) (lf 7046766629) (lf 7046766629)) (node (lf 16174948553) (lf 1022407285701640218) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 999887088273063958) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 8265123225404600696878) (lf 11745468587) (lf 11745468587)) (node (lf 14564352149) (lf 1022435873407041568) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 936831191234347030) (lf 974899) (lf 974899))) (node (node (lf 13624369291) (lf 1135002772669693998) (lf 13624369291) (lf 13624369291)) (node (lf 11879686289) (lf 1144046255204073530) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 124807858061382) (lf 122610245001371) (lf 122610245001371)) (node (lf 16711884985) (lf 891800691847692320) (lf 16711884985) (lf 16711884985))) (node (node (lf 10256777027746147745798) (lf 1144034161180262490) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1432213954964701230) (lf 9298276025712291807322) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 108203214782563847118798918) (lf 7969669057857863204878) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 972874282441343024) (lf 3162383) (lf 3162383))) (node (node (lf 1319065) (lf 1026915279751823404) (lf 1319065) (lf 1319065)) (node (lf 14564270277) (lf 124804099702798) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 6051252713483388846100) (lf 2056431) (lf 2056431)) (lf 3359055))) (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 9150620984139798331438) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419557713788998) (lf 1022413883576811558) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056371) (lf 999917874599100438) (lf 2056371) (lf 2056371))) (node (node (lf 5301985295) (lf 136348502523962) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966112292) (lf 1135030259721961550) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1144037465621479638) (lf 138004280361064) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852565098911132447113276) (lf 8560172043696106668064) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155865) (lf 1080989263820882020) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 9372063005305799114848) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 7969714093854136991758) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211553) (lf 1044936275599523896) (lf 3211553) (lf 3211553))) (node (node (lf 88255274378863047984037892) (lf 9298122878036193493036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027415693) (lf 1022413882368851988) (lf 14027415693) (lf 14027415693)) (node (lf 16175177957) (lf 999895884231999508) (lf 16175177957) (lf 16175177957)) (lf 3293529))) (node (node (node (lf 598023) (lf 963864887317676076) (lf 598023) (lf 598023)) (node (lf 97318524510375) (lf 138546787237946) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571222) (lf 124809469362224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072821) (lf 122056125939738) (lf 2072821) (lf 2072821))) (node (node (lf 5436088337) (lf 131950455947342) (lf 5436088337) (lf 5436088337)) (node (lf 855785096216887446) (lf 9150566962934502342742) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123710025179297) (lf 7010483400919983849484) (lf 123710025179297) (lf 123710025179297)) (node (lf 17114833121) (lf 7010555471708161441828) (lf 17114833121) (lf 17114833121))) (node (node (lf 6107389979) (lf 1144040758250029158) (lf 6107389979) (lf 6107389979)) (node (lf 1876165) (lf 9372081023002843512934) (lf 1876165) (lf 1876165)) (node (lf 136904835916005) (lf 828740400788733966) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457327) (lf 122059749982268) (lf 3457327) (lf 3457327))) (node (node (lf 11745419427) (lf 9150611975841031946284) (lf 11745419427) (lf 11745419427)) (node (lf 12322920480632667160590) (lf 1022418280549646358) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 693636810013884438) (lf 8523735119) (lf 8523735119)) (lf 3539297))) (node (node (node (lf 1384593) (lf 1144008872278605868) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 1035951066443415610) (lf 1450033) (lf 1450033)) (node (lf 14564384921) (lf 15234465852) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 8560036935707285307424) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 1117010364392734806) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487963) (lf 8486511200076538052698) (lf 33539064487963) (lf 33539064487963)) (node (lf 57731139018789) (lf 122055186677772) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293443) (lf 792724797909237798) (lf 3293443) (lf 3293443))) (node (node (lf 2214813711) (lf 1144050653854679160) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 1022424876948422668) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 999907978457432078) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440955) (lf 8560262132181328658494) (lf 3440955) (lf 3440955))) (node (node (lf 11342766245) (lf 1026916379263451182) (lf 11342766245) (lf 11342766245)) (node (lf 1080987069898621072) (lf 1022424877887946778) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312604388730732592) (lf 999889287296352278) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 9371927869829187059758) (lf 11745452171) (lf 11745452171)) (node (lf 16443449493) (lf 1044959918857977888) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 1044917583901851670) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1206973497100812292) (lf 1144009971924451374) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8855234388183685070992) (lf 1080981565829988430) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1126020317460381850) (lf 124808529150032) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1040507) (lf 122056528592928) (lf 1040507) (lf 1040507))) (node (node (lf 14429642899) (lf 1035951068658057312) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 8855464099248444571744) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 5903651735997144842254) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178773) (lf 7674701315354766327856) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 1135001672419328044) (lf 1335331) (lf 1335331)) (node (lf 15638143177) (lf 1022431474152505358) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 7305631310497920057364) (lf 1859755) (lf 1859755)) (lf 3490127))) (node (node (node (lf 1351813) (lf 117656804573189) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907596) (lf 9298239972726016966702) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748119) (lf 1022431475763118118) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 720660606801412122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 79174434898054) (lf 138547525812282) (lf 79174434898054) (lf 79174434898054)) (node (lf 12416606359) (lf 1135032458745249870) (lf 12416606359) (lf 12416606359)) (node (lf 1843297) (lf 999877191997177868) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 8560181050895361425440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393367) (lf 1117018060974129252) (lf 12416393367) (lf 12416393367)) (node (lf 8338874188302428700867) (lf 9298194966416557129828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243881) (lf 738668408241160206) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227941) (lf 891817184522125372) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 8855419034664868462636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906513037) (lf 1022424877485293588) (lf 15906513037) (lf 15906513037)) (node (lf 1941733) (lf 8560117993903508357140) (lf 1941733) (lf 1941733)) (lf 3440987))) (node (node (node (lf 598041) (lf 1026915281966759980) (lf 598041) (lf 598041)) (node (lf 97318524477583) (lf 1035945568885194810) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777753) (lf 1022421581366280248) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 999917874867535898) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456911) (lf 138547525812302) (lf 11879456911) (lf 11879456911)) (node (lf 1107989974287171734) (lf 9150593984532266614870) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272273) (lf 7674584201973245181964) (lf 15101272273) (lf 15101272273)) (node (lf 2089201) (lf 828752495416639524) (lf 2089201) (lf 2089201))) (node (node (lf 119857170497674) (lf 1135039056553410672) (lf 119857170497674) (lf 119857170497674)) (node (lf 56630687948871) (lf 9372081032898448162936) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 972855590743670798) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260721) (lf 14898921532) (lf 3260721) (lf 3260721))) (node (node (lf 8486285992611741450374) (lf 9298194935630231552044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 1022425977131155478) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 8559982887014198624278) (lf 17114734831) (lf 17114734831)) (lf 3457381))) (node (node (node (lf 1646761) (lf 95666571952174) (lf 1646761) (lf 1646761)) (node (lf 62125695688745) (lf 1144037459110920250) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950553) (lf 127558583386172) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 7231916398394055458848) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161207443) (lf 1144031962157006934) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 9371954915616207143002) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 130307766132933) (lf 7231790287708884205582) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178761) (lf 855775192826740774) (lf 3178761) (lf 3178761))) (node (node (lf 4228128783) (lf 1144052852877934716) (lf 4228128783) (lf 4228128783)) (node (lf 7047028807) (lf 124803965747212) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 999913476015652878) (lf 909387) (lf 909387)) (node (lf 3244349) (lf 999917877820325958) (lf 3244349) (lf 3244349))) (node (node (lf 11879653541) (lf 1135002771930955822) (lf 11879653541) (lf 11879653541)) (node (lf 6107586627) (lf 124804905271322) (lf 6107586627) (lf 6107586627)) (node (lf 16175177905) (lf 999890386807996438) (lf 16175177905) (lf 16175177905)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 9150593962542034059310) (lf 33538393350181) (lf 33538393350181)) (node (lf 134154915823764) (lf 124805576097828) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007251) (lf 999903580947726358) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 123154362794042) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 1035947767908483150) (lf 1466531) (lf 1466531)) (node (lf 1567320846489067610) (lf 124809066020952) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2089211) (lf 7674701306558673305632) (lf 2089211) (lf 2089211))) (node (node (lf 2214797335) (lf 1117015861950873696) (lf 2214797335) (lf 2214797335)) (node (lf 12819243169) (lf 8855473106447699329120) (lf 12819243169) (lf 12819243169)) (node (lf 9076870068535266394310) (lf 8559982882616152113166) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 936845485690978352) (lf 3293461) (lf 3293461))) (node (node (lf 11476967587) (lf 1035922479140945964) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 124809469083662) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 6493992585651732906004) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342673))) (node (node (node (lf 188423) (lf 139647037456389) (lf 188423) (lf 188423)) (node (lf 26941189349391) (lf 9372080992216517935150) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 991349) (lf 8560027925209495666714) (lf 991349) (lf 991349))) (node (node (lf 1140973581) (lf 119855827861582) (lf 1140973581) (lf 1140973581)) (node (lf 16577405079) (lf 1135033558256894030) (lf 16577405079) (lf 16577405079)) (node (lf 53332287299617) (lf 7231799293808627335180) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783967) (lf 8560226086891635212320) (lf 17114783967) (lf 17114783967))) (node (node (lf 14563877013) (lf 1144039658738401380) (lf 14563877013) (lf 14563877013)) (node (lf 1459221259681832964) (lf 9298276031209849946212) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 62129454227497) (lf 747675609643401230) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227943) (lf 122058541875260) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 1062963874826322060) (lf 124804502618132) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941677) (lf 122055723286548) (lf 1941677) (lf 1941677)) (lf 3195229))) (node (node (node (lf 1253511) (lf 1080958477495304236) (lf 1253511) (lf 1253511)) (node (lf 105015105904783) (lf 1144031961552699450) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769417) (lf 124806918537272) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 738678303845810208) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 1008923973335646294) (lf 14026940557) (lf 14026940557)) (node (lf 8120639513) (lf 9150621006130030886998) (lf 8120639513) (lf 8120639513)) (node (lf 1013431976446263456) (lf 7969786150348663422988) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2072817) (lf 936838887815741476) (lf 2072817) (lf 2072817))) (node (node (lf 10805747853) (lf 1144046255808168048) (lf 10805747853) (lf 10805747853)) (node (lf 98531217821735768226848774) (lf 1022401787203895308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388457) (lf 7674701296663068655630) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473717) (lf 891817185998585918) (lf 3473717) (lf 3473717))) (node (node (lf 3825541159) (lf 9372026947921477763116) (lf 3825541159) (lf 3825541159)) (node (lf 12396644407632502259728) (lf 124809469149206) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718383) (lf 7305631311597431685142) (lf 17114718383) (lf 17114718383)) (lf 3457383))) (node (node (node (lf 1812045835) (lf 1008901983103090734) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 1135032458745249850) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9150593986187843141784) (lf 138003609010238) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 999895885037305888) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 1080983764853276679) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 9298185953719744233562) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 8559955861018387841038) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293449) (lf 828759092486406192) (lf 3293449) (lf 3293449))) (node (node (lf 4228046863) (lf 8855220876281263800364) (lf 4228046863) (lf 4228046863)) (node (lf 5973352521) (lf 1022398488803180558) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 122055320895502) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 122059750080592) (lf 3195205) (lf 3195205))) (node (node (lf 15637815465) (lf 1026916379263615022) (lf 15637815465) (lf 15637815465)) (node (lf 1728707) (lf 1022408385615937568) (lf 1728707) (lf 1728707)) (node (lf 16174948529) (lf 7010555464011580047382) (lf 16174948529) (lf 16174948529)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p30623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7440687928a0319242ad85008b3316641e1509988da112a84bc7f70fad42562e5850e8df7201437d805aa0df41bc02d50938faa203440e425584aa075a391c8130e45424624d901ea11f0f1c21588baa11b0bf445446fd8dfa016a845c7a90e33205438c508985fa2632843c2fd1331421683e86f88e0b1cc40c640f181e21c12841c04700920b62840c6450fff20343ff86168f5720143d5470f90261c3a3d2c65f085e1e94287507f8f3241f640a8704a0f7038403c50799222244c03c50778fbe1d7a37ec6fd02021fb438e507588ce3fa602d8fe90f5941be83786faa0e70dfc09684bf08ce0f8c838c7ab20df20143cd4737900a1cda836c0d900f141ae0a28078a0d30a541498078a0cf082417f82f4a0cb0a14831c5d904d13e4634e8f90a0b30bd482c848ca0c3100c19a8364884b0b6416880f3026e046220ec41d0c3e109282fd045092e167c2058409042641761088028a0b70cd4198841aa0b31dd43be87bc8f4720343d1505787fa12423cbc7cd0f2d41563be8774a0a70a0c1324825850609a23efc7f70fbd1ade412876b0d2e1adc30782f0a0a33efc40b504f8bd209bc132504d87e61212825c69b029e1222824c81b0f8d1e3e40b88270f1d3ff62718ffca08f196c2e586b4a08b16543188496a0870d5c28750138f96404a820c0d7016d40fe22482d8a07b0e4403c503b9fd2016a3b2c8050ec940e60fd856c8f5f1ebc3b4c7c30ed110c61f98430a06f146c2b547eb8b8a1ad22c0c7eb0b0140d62ec82648de31bc440c46f58dea205c3545033869e0eea7d2c5bf1f491ece41387b2a0271a6424484870aee404a35dc6970d7540c62e786baa05f02bc6b247cb8d2a209441486f50de2205c3da902e8de71bcc3e5502f8912121c2b986070d4d40b616d826f0659409e2d690270d69114e1ff8401005111362298627089940ae34b86a7200240a634b865b0b961ada289c4e30a25409e80086aca04b07d40f78502a047139c27581d68fcf1bd43f385808f771bcc3dd502188f201e280fc69720361a9c80ec8170dea1ecc4128fb2a0370e7c2e786970c06181c35a8fbd0909406640d87b4a02f0e9c1d180289f7b3ef43da50159ffe20aa809c60d0d69404627484eb0051403e32e86b4a01b17a4805c81910361fc2804cf930fdd401e2e290058d2e1ada801c0a9046940067f988249fff20343ee47e98fd216027fec3570a251e963ef87f70f493fee2c087b90fee1faa7fcc291046508fe2ba857f0bd608fc1e546b58d2e1ad27fbc5930b063e927fac7b31fe7209c40b474f8fee1d3a35ec69704160c2412686bd0e9e1fdc4164ff1817602e400e806d02313fbe3328fed85ce1a4a7f5c2e100b61d9c7f4c7ed0df93f9e150863701ee0b4a7f2c33106cd3f8e01b81ef033a06e2078c8150e5d03be07880ef0c6d3e2e3388118887719bc7c54435886a10ec31b4fe19fc239c40f68e809fc307a40f58e8a9fbf00d409e80789fbb139c28e859e9fb706740da4fd9833a06da7ebc04b1fad1db617f876c9d5f07c40f782329d573aac75783791d7d3aa67548eb706e23aba754c37706fa3aa27ebc33306c93aae1c0837d1d553f561c283870775396e72d8e6f03b6399a72dc1e103ce396a7e9c04903e601e26cac15d1b293f46247859e9f9f083c2df8fcd874a167a7e5c38707dd3f26025838b00f13f1e273869f0cce18da7e2c3950d1a17e42b6478790261e1a7e1c3e500f13f0634a876b0ee61bd437988170f76121c24486070ae61aba175c307015e060a174c2e905d601e27dfc8270ed52cce59984c09f7b1bc44144fbb830e0b6c1964a2d89c219142d58a2c9f7313942804fb78ce218da7dac3fd1f531a847d44fb38d2e173c1cf86b50c1a12127cbc69d1f2d3e360a782f896673e4c3e247fd8ffa2d145a48b330dba2d1a599c69715063e3437a88170c862ccc17e86aa9667126c58182fd16653e361858697104a3e327d8c6430b5a0c043544b338d5216842d485ad16662754054834f074a0f0a7d5c6971f611db634b8fab0dea205c7d0876d0de220a47d8c6b90d76180c2b886a89f430bcc3048fa09f5f20a47d6c81b0ed93eae34b876b104a0bcc30786b89f1b3e3435d4f8f85360bc23fecf8f168e1ff431e8b330b6a18e435847fd8ffa2a0a358c69d0d613e9e2708a2d835a13d23fecb490caa1a5c18586b910521bc43b687fd145a052414d82f2945b2d2432a869706161ae441486f10eda3e3c5a38fa71c960bd4105831114593e9e34e814f16063e5e7d58f968ffb2d2432a869706161ae441486f10ffa3e3c5a3869d1f4e0524177814f16063eac35885890b6a125c59983f109c2185a7d5c69d0c3e3ea61d284969f4f2d2432a869706161ae441486f10eda3e3c5a3829b05f60be44ea8205041616f451682831f4b02a411b4fa38d3a3e5a7c7cb490caa1a5c31d8f8f09362c0c35083a507fa125c0a48a8306161ae441288290dea1bc440b876d05fa3e8617a85750d513e3e5a486550d2e3e8440b86f5104a3e3a7d0c63b16921a5c35582fd15053e7e1c8856c9f3b1a5c3d987b50dea1bc440b88290d4e15c435a4f9b968e3e6634e85bb1f213e5e2dd86b08fd3206c3f44f958d32053c17a4f93904e20927c8c64f0d613e3e35a8f8d8b9e2aea7c5c4e70bba07542934f8986660db22b3c66b0d9115962b280770acd) (ReplayFast.packedGroup 6 0x450e18a86c8a28316e4284513f874a44c289ec20905360bda89dc46d096541be2df80a907890f8683783e0a27316a432086a6a26f022405d5135874a415a899c54f20cd44c62df80a9078144be7ce84850ae615dc35390010d6944b67d786b8a2571f1c3e286f11f2644a635385710d69449e29483510a3d132e1d285b7069e43b426583baa24b115c33b512387fa106a890d0010d51447e2788339083544760d081b4a2370364134511986620d9288bc3fd21da419c1a7839708fe04fc2115115a152208230bc7a70c2d444e2ed866707120e5c28f51118bb6199c293851f221f07d42b7510d87f6106a059c217016609a2885c8210d4d442680c8484a20f0cec3bd805aa20b202c33b91038f42201a880c5290ced43fe2db834b1f7143f604380b4a1f71bc440450f9840215a287bc63d0a5a19e23f0c39f07e61f6c3f090190f2e1e9c24683cf02f210ca87ac7590df13dbe185877521b138c67618e3102ea3dba879c0870175419e2db9066a1e31be43ac827ea1df07b40ef8802a1db0ff41a7841aa1d719447dc50e988064382873c34f07f611a4328841aa06716dc81950e5810e4102871c087016d0a26144828700f143861d28490a1bf0a6c17c50738b6e41ca86ec0d90171436e3b587b8a1ab05bc26250cf887211fa854c6f3098142560ff8568a10b0e7c2425083851e0a3403c50738ca2419e1a78fb8a0bf1be43ac8280a0b30d3c3288508a09b116433b504384160be23c9c793204f1e8c2174ff181ae02e27edc2070b013e8619883689f1f14b433b4f8d805642126cbc6a120bd365634d9058847f174c11f48278d2a409a40dc04521a91e9627187a4884b420c2124815806e3f6a409c6951f41203606790729017197c82146bd8ba21af2402c69b1f19200e27190ce90031a846cb47fb8d363e3a3fbc4e321291fd62d990a884ab012412a47ed8d36419a3f2c69920991f660238ff08fa7056c6ca42f58d360bd2278c4e109e1143e271850e835f00bc0d7433b80620cea19ec031067902660158098812b00ac04a40978056025a04dc02b0135043e01f810e816300f405841c38082070a0e2c0410389070602081c0867f00c419f41c78082071a080c02d02010d6e021835a86bb010c1ae435980860d621afc04306bd1ae634b86b88a23138c28847cd90361f4a37fc8270dfd1e8641387d88f17209c3d04729904e1ca23c0c7ed0f011d063f687408e131fb438447578fda1d5a39fc8050e7d1c6e402871a8efb20143c541318efa04c23b0c77d0ec11d2e3be874a8f4f1f343d3472d8f9a1cb22c0c7f70b011f563fb87f48f872034405475d901a1d723c2c80d0fa91dee3bd87848f631dec3d8479f8ef61e7a3c6c77b0f191efe3e187e48eb31f0c3ac47438f861d0a376c8150dd91dfe40a87be8e7720543bf472790261cea30bc8030c2d1c0640086168dff1fec30b41318e4e04c202dc70100b51be637f805a8def1be402d46ef8dee016a007c6ef001d1bb6376800e8eeb1dd43be883120094366185814f05e6185434b82f50afe183c2bc90050f6b20a440d87b5091940c634b903085e31a6c17842f98d360be2179c69b05e50bde34d82f68d4f1a5435346af8d2a1aba356c6950d59122634c8488891b1a6424644858d321212243c699090d122e34c848a89e7138427944f589c213d2865c04b2195432602290c8a0830114820509b89ce426a856c5b1215941860259060a0cb083c8324f8b808e3e2a812c4e520493f960258fe4a1af173c8074fd983de3f627e2c2011f89075e02481d686d3012c1b4436d80960db21b3c04b06cd0d96025836486d7012c1b54f8980963e22364c69f0d91159e34f8566836f00dc0db44958d421252249c6a109251266350849889231a8424844978d42125a82bc6a120ad069e27581a6866f13a419b40bb808a02ea293c4e70a4d046602381188173011405c40b5808a02d205bc045016d140e27285028a0f1394283452589ce1492291c4e70a45148627385208a3f139c28f41b5806e06d20dec037037906e601b81b8837700dc0dd4fb18d2a3ec2282c4e50a0914262728508a19b011486650c58d2a4312860c6952181371e01b8dc68a0316bc28050a78b66429a822c6a12089408e0249022a143428412650d5816a0224869c08b0b3d101e31b80fd21a110162028407005143462cb859501224042867c5cb0a21433606c90c8a1970ccc1b350c9811602da863c0450092099a7f9c4e703aa3fca862c6990d3629a2861c5ab035a089a860c6990d2e2c4a85fc04b089942f627084e3166d42ee236844c9b2f192c1fe863699e7366467983c71b2d371e0308019037137166e38cfd078e37127b0cd651ece0f1c7b04e9d9d3a34a41e38e9e8deb1a5437a50b99f261f4285ac20b20930c2485a4819a092206285bc591078542d62e886b78d2a1ada859c1271fd542be01a8039215d42c632085a90d531a5435447498fee1d22857c477083942b6019803907d20f12355c6950d553e3e1058f8e9fe71554330909a8f2b07b47f546b78d523fcc35b476b8fee1e5237ac6f50ed542ae2ce83c2a1530a4411d47d7855e1d7e3eb87f70ebd429e0198037050a083c11a50a585f622ca851c7d5101a1d1a850c74f0ee1427e0d68c1ea13b076c61e508580b6421404d509b8baa14823eec3fd0845140627285008ab7)) (q (ReplayFast.packedGroup 6 0x2d2971c03106f640ea970c7cd0fb54b7e0439010a5b3165c96c52dd808e01248e64bb39766307462a82ad17614b6e0608b96a5b308e48e28236a5af179460652d58b7a4b4e30e86b0a59f032c04d509da59e42746164bbd825a04945de52c981a64b228e2c4e509d64712968c0d101862e5a5d9d2d117660a9c5d552d185520aac60f4c6d98d612fc63652cf83ce078460c52cd818e033c5b952cb808200f45c452c9810602d2963d2c518a6077461e52c583d6078461752a787124a9a961c5810ee20bda960c2431745489e2d19226a57f1394275929aa57b317c33a8c9ea5774ae458a853b163d4ae62968533162d4ade7df875aa56b13bc60447258f021c92959c043007e2f5a82fc0cd20bd4ac660184bb18bd4abe312863109ce13a41b38450a55b4ab425f84bd193d4ab664b84bb19294aae27284eb03f606e2954c3f3090d1efe3df86f8a54f139c274843906d14a5601a9294a54b30b45e282ab18c94a8e02d877b067d4a8627284e700c601842b450f5a1ea09f294fcfe304c94a7639386eea53707e40dc529998062ff41558ba899433244650842b17bd4a5e0f881d6a52b03b40429010a5270e542fe929181c60fba947c64d0d614a360aa815300514a2e2e28655200940de1c590369fd33fa423147af85c21ebc23252898b06162c13452879fc620548eec5b91f7140de0fa90369f173e2c8ee5285848e3bba8e0c3f323814a0e28481fb1f714a062db83450a1148f631e923ca4ff17fc196527d87e61232919d233100d49ee0fc81bca4f319741f9912ea4ef448435a527187e649c2897c49b225d202e271880aa4eb05fc6935273826a0462938c49b1feb1a9c7fa9084a4df196424d845924db1a9c87d8676a1ab0f5c1cf85c70b4a126c353881f102e20843b587b30de60f2c86a8488a4d712a436451058b8e138c29991048f431e8440b5269903e1f542f347058df61c12933c53b0ced499615384f2a4c720ac3e18676a4c3075c168525f894643823a9c0c904fa025483e8752a4bb19dc881850ea4b740142bc82f0a4b319e492bc7c30fe54956336851e8e0316043805253a35a4012928c1fb0379493e2a78692a49b0d5c86b882d0ed60f22925c20905e14926294826f0bd1491e1a78500a48b14a483952278b8a195429d92272009490e1a18336a46b48d441652418f9a1fc28e1d1c3105548ee29d84f3247619e2833c34f20ce10742118397247f0fec23f523d8a7613c291dc7cd101148e62db83bb07863ee406f85630ac201e291bc52b09e148d63ea85e8a4673e4c35a52318c860bf4354522fa0121ad2916c29902920be2915c34f084548a62018fa8a44f40242f347fd8ffa2c7a912c0f501ee19fe343867f0c6d488e07b80f50c6d1df606280970e0e1df41e38358a44308540e8921f8bba099290bd2170ddd0f162c18591077d0ef61e28589077948763b4871ea3f70dc4197810123f60cea90dc50d038548662dc8502a42f1c9c0e0823d0169485628a8366887f146421f8368a427031c015803f01ce1bf2908c58b0b3a0f02907c32f06754836021803f1c51482e2ed86c8a4130cec3bd870ca40f0df47c6520580da11fa901c0df07dd48061c5836aa3ff1864313841ea3fb160c2c883c0a2ef16fc8bb51fb8ef61c828fcc14308fd47de03b806f07dd47d6348856c8c530ddc37d43b78cde17740ea8520875f0ebc1db859e85af012409981c900f10b3e16b8629059d47ce10083970d2215ba8f8c12901ce10ac08751ef88fe192c3308636a3db10342098636a3d703e431b51e981ce04028f3c1a1037147960fd802301de478e27e81b8a3c313fc2b751df857e0adc31b51dd858a18da8edc0e902011cf60298059048601f40e1809520fa1cf28ecc44906c9475e38c8100a3ab13ec32583e90add474e03e80b0a3a341f404b51cf8106034c05b51cd8c66189416a51cba00a47267d782f0a38f08dc11c91c583ee06e28aec49b22b940f601c903c9b4336ac6d082211971470e3e18678a383196422c842ea37f1bfc40351bda12613c28ddc60f05e146e606180c11cf146de06780c51a4946d61bf8c9ca367076c1f051b1991a30e42868ca49cfb39f479084bf1e3d46be202844e9f430e147d051ad8f8620aa116c22d036d46ae5e282ad185946a601c8033077d34de0d68d36a34f035405c51a58ba240128d1c1791a51468631d86aaa33f1c2438e519ba076466a8cec6550d71466e3d68464a333075416c519781e604628cac60d0aee12128c9c20722b1464635d86b90ae2180c3534f9584163e528c4c7bd0f7641544179188a31f06b432284f2a31b15fc17c518b861a1ae28c4c30b0d761ae42bc860f05f1461e1869182a30b0bf43fd51838ba21aea8c0c6570ffd45fe14f81d6a2fb0c1c1058804a2f7083c11b5179841e09a28bbc20f0b3d45d6063809aa2e7053c17b5171835a0aba8b7c0af06ae0f3a8b6c5a90b5a27328b5c39f0ba60f3a8b4c4ed0679459e2ed8526a2cb190c8b05163810600a28a1c5df228545862d686a6a2bf19842934f9d9f3a404a8aec7cb0d713f6e2e98fdaa2b7053c17c857f2095456605785d30495455e05485bf041e0a0c11b515582da05c470d5153832201e28a8c59d046d453e1cf80af0ba60f2a8a6cfc105e5452e7fa8488a2930d0c20d514789ae451471781731af9451626e84d71d81) (ReplayFast.packedGroup 6 0x3512164c0db015a3c546d582bf022239cc067837700860b22340c6c70961071e28681c6867f1a1433e92228223036c6d580170026050c0888f0b22a603941c791fb1e110b2607286fc822304446fe8143002e004c0128c4118860e2403c80d51a8a05e472180fb01f23c4c0c9c389028610e426791ef06d104460a18017002600946208c4301ee03d40888f0b0712110403c8369032647ba088c0f31c8602b478a814301b636ac01682bf002e004c0888f09071e4bf403c8cdd017a01fc98a8707012d044607992f91c85036e6d5811b00ae049408e8129024e39cc6fe8f0f1dfe03cc72180db19ba01fc1648f09067e3c2c19781111e1a0e4c9a6433f9882310c1c4844104764d0498f42c981ea3104621838f23da08ee3408443263d0446904933281b736ac08e8dfd024e3bfc0948f0f024a39cc02b811b015a3c5400e801701b64bf41c4838f07263c2c7848f0d065e043c39d9303057a3bba087c3c7267502b66d58017015a043c09281291ce608ec787410f815a04447668dab002e004c1648f0f072e08ec739810f00f2034c99b410f828a043a164c687015a36ac15f80e502021c5c38e87270f020b24784837b241e0cfc19d8f0b09da00341c590370ad63bbc28581c48593039408087210f620b2415f8017076a3c44786930506fe12e405e80cf08c640f47398427026a37f421592e71e151a1e088868d0d0736ac27dcecd021f0aac77f40ad815a1a0c6d582c919ba02b43438f0f02521c8c07282bf004a13ec08791d90dfa0dd498c4723857e03941b7839523ca1bf2087c42719ba03946d580ad0d0e3c3c09481010e2e1c8c27d93130226043c6fe44fb81ca04a4080871d05920afc05e930525c63c3478484fb07da15ba343c2c9057e039400b8013072e1a1c2098f090efa37f408e921300f24c7c05e86fd06e23c2c21c8f12a427047415f8143269239cc785837124251df61cb82c9057e039400b8013027201e405e877d0dfa0dc47858441263d1df60798e4300fe004c1cb8017027201e402b8125024e39cc77f934d01aa4d147868d45084e1104785832f0ef902b66d58c41188602b408e8129024e37f47878eff244a4d4c91140ad99ba02b405e91d9817e351400e80b6815b33746d582c901ca0afc37e836f02021c74384801d004a31046218097001601fc03e8e431a8a03cc07d80f91bfa18dc0568f0f087e3c2c1b98f0d22d3036405b40ad81ca0afc37e836f020200b401280ad1e16146628c8366859300fc8ec8dfc84770e5c9a740ad86ea02b2118c2310b1608ea088cdab059237f499c91d9022239cc09a9169057e039400987250dfa3c2405e8fc923f63c2a99ccc41188604a40938f0f1dfe489499c935388864d128ecc025008601047858eef022e0e2c28d836882230b246fe8017002647649a98f0d072a044403c5353a3b245a46d59351819e049415f80e5003a4c4637e803d267547666d582c91bfa04948b482bf01ca009403880bd0dfa010c78591d91e2545a61648dfd004a0dbc8b48f0b0e4a3c241bd84f99e1e11041b242c9804a0b2478587251e1213e41bd83791e1e3c349888f12a69b050c0709312a6930e2c987c025261e3c4a27ccdab023a00fc15f80e5003a008c9a484f9036a4d3437e80a919ba08dc05f820f016a35129a6c11d007e0afc07280bd0df947960658f0c815b10ac01f82bf003a1c5c38e878720760d6405e80ad26750b26164916986e21c9478442c99b56047401f802d057e0b2478783970e4a3c2419791e500b61dec8b49349804606e28f2c01d002e004c05e8079028639cc060933a8e4b008c39242c980460b24784872589fe06e2164c72509da06e215fd3491dfe07b478a81e51d9a077c77782bf1bfa3104621934d01da479472182c902f63c1a8f8c1791a891c9619791f10e4a0cf29a7c14325f94d3600b80130046007422993491dfe07b478a81e51d9a07640dc91e309fe108a28bc51703ae17642b647a988ca475c3d4534b89fe15aa9a4c2bf1bfa0ca47398175063a3c1a9a3c42706c94cf600e933ca68b05141cb931fa63e11fa994c01d02ea05fc9948e72a6873c341c3836489fb06d48ee81b8859b0e2c1b242bf83b2310462182cd1dfe0af415f8eef03c2076c78a93391d990b366208c4303be07940f68eef1d9a3c5416684fd24454d063449222a67f0ca4739533da66a4cee05b8d44a673008c8f19222a66f351499ac17302de37f40798e42a65f19d499753338196025a998c07f012d4cbe1948efea65b0ff424b532b86463c1a994cd45264f035405b5325a39e3512991d22302314c860a28fd2a63f1334789531d8e5e063298dc0eb02314c661b28f0aa62f0e4c26c847ea62b010c31453138026005c03c40118022005403c531187264c3e21c8364a61b010c1979106a61704948ed5309887a4c02983c02d031a1cbc398871900071bec0018100902b07bc40a46fd805a1bf2982c02d02520dfc37e5303865e14341ad53018272465a97fc3fb08a94bf601980db00f11cee19d873b0f114bee31d86a8a5f303a48fd52f780e601d428d856ca5eb0e2c28d90ca89fb13f47f152f3827210f408c52f180820ddc28686f925df1d0c0e2508b825204048458462888b111407b8118a5db0fec236864b08414bae1f792e98b620f0a129c08904a602d2973c38522314b9612b81d7003e))) (q (q (ReplayFast.packedGroup 6 0x14e0298e0b06f638441bc8e0f09ae094c0298e0b06e238341bd8e1106de037c28a847e81bf014c705837b1c2211bc03680df06e238341bc8e0f06de3f5c97540df80a6382c1bc8e0f01be0df40cb8e16875b41f408840f181e20632129c0531c160df470b837b0d1638420cbc36f028317e41f74059a2221592029c0531c1a0ddc70b83751c2210546c280591bd6050410082ab1c0905061a780531c1a0dd470883771c2e0dcc707836f00ad03be3ab873280b3014c70683771c2e0dcc70783751c220dbc27f81fb00af17e4345856e80a740dc02b80530282373c02c8e17070638441da8cbd00fe025c383871b23b610546c24059a06e03bc1b78fe50a3637cc2858059032e007c19890370766485421f8deb17a62f44785859f042208548eb8dfd04421cf468480d90169016681b805901df0ed465e405986de0cc481b83b3242a05046e7843f1bd600e4029805917a62f4403f8f0b0b3e094c04b8d850e0e1cfc7f2850b0a3637cc0cc81c3047a03bc6fe91531a12036440d40efa2323f943368331009600e40ff91d72526084c8ea80ef005105060a083ad1b09023e047808d0b3d0eb61b78331206e2f445e984151c220e0c70b83b3242a03b40258039075a167c0468029034a106420885190c6d05060a08e1707061c920a0d16901fe40dc21f8deb00960aac7029059040240f40a0816aa3af038c0ff85fd052d3c2e1d6903684a7012c02b80531e161c7438481110136342411080d904a637f28b4c3b5206d454e02c836f0486070c2858366a06f383c1bf87259c220cc41b783650a2b10e470a443f8662012c01c836f17a62f4481b85151c1e0dfc1c08e111c2e13fc0fd843f23da068439291fd242206dc80b85bf0b3d14561b791191fca19b41d98bd317a20eb41a785151c2e0e0c708846923da3f8c8f3909b23ed14560fd85150b3e41ee0cf81b8a0b303840b55037a06e0ed470750378662012c01c836f17a62f441bf83811c22385c27f81fb087e1c948f681a1036e02840144f0ba3b604046e780e5011a00a2784c5b10b3d3bbe09a907a9c87035c40d4dab870e0d9a66ec1f9046109ae038920484c709ac2c982629887172412547b189c6170c3f347a98a9e0eda3c4c9f908762a223c3c5b5251d1e0631086b08efb083c1419289046d1da641886ba8e4f125424b840309651c8e6be842b1add1bb609a86ed0232102c24846878d0e060a38fc5a3246d1bbe06a90e28ddb04d42229197092d1a2620184a909211a1e396882e8cff188416944fb8656180227cc5a524610b2631d9276857f35f47bd83c71eed043e1ab852d0f4902b608e91e8801b112408c40059882310c002807700e602b46fe800d084e043c787833f263d08ee0678704821f08ec1ba810f1e1508ee11d80ad1bfa03ac6d58005057e03941648f0b0086040437e871f0d0e1da473982e31dfe0b8499782ab1e2a07ec76642c9804a001403b9347001b02b46fe80eb1b56001437682c91e1e0034785810f047602b46fe80eb1b5600b400282bf01ca009408087a90e3a19d477f81f31dde010481d877d1e250d7e2d7850285930034164410f815a37f40028077004a043c78a838309f1043e0568dfd01d636ac27d8004801b02b46fe80f501ee001403980771882310c006837506e20ddc7878f091e2a19fc209931f0886488a006c0ad1bfa03ac6d58005001a3bbc0f98eff03de0aac766400d800a01bc00e933b000a01bc00e800d021e3c34789835f266a39ca1afc0ad1bfa03dc079800509a647dc7d483598dae12c2006c0ad1bfa08ec0758dab01ca0d7c006835923ae1e221afc0ad1bfa03ac6d580050d120d7c28686ed9e2a13ee0fd820109f51a260568dfd01e6390c0408043047603ac6d5802d057e03943c487870dda1bbc19780c5017e3c2478683b519b908ee0568dfd01d636ac002807300ee31046218129024e3c3c77f823b24461a2498f843d1e251c8607d91ea822301f40884717817e337219dc565038f16dc82c40ad815a39cc994932a8227091c0e34111817e025a06dc5b70a0502b6002806f2679004e0cc81c0800b001407680eb1c8637f4009816d1ce5004e002813b00264c4c0768e4301d637f406a91f0802700140758dfd00e203b4721801d02f24cea002c7170e4204d408980ad1e2a0444787838301b636ac15f80e5002e004c37e8101008600f4002871d1e1635143c080d500f20e1419d8f088e43044c0568f1502223c3c1c180db1b560afc73987211e1a12fc98347218e2e03cc0b08dab022602b478a81111e1e0e0c06d82bf01ca007406f9310822702f438b80170026044c03c81351ce61a1e06080c70e45044e0568f1502223c3c1c180db1b5603940898f0d019e39cc78884b902021c843d8932f08cd044e1c68f091b56036c0888f0f015a3c540898f0b065e0394011810107061c743c0833d09da13bc0dc8ecc822702f438b801d0e4e044c98983871e1a02dc3434727817a02b478a81111e1e0e0c6d580250e4e39cc9a893428e4f1c5c05e81350e4e4c4a3bec4490ef91c5e0568f1502223c3c1c180db1b560afc07280251bfa00fc37e8717084e10ac785877d86ca1c9e1c38f0d01960314391d32519b91c5e08087210f620e0c3d484630cea062c99f8efe8d0f03146a2411182220b267858389261d04460888e7305923c3400e933522d2) (ReplayFast.packedGroup 6 0x473c20883c0a7d314cc28753e78caa1faa9f2cfbd201d4f8e2e2900ea7c30c1c3fd50a38b4609d48c790a321851d7e0d6918f0ebe0aca95bc29b041206b417b92b705654f7e18591e2a7bb0a6c32a91cb8612174410591ca854b13cc1528678a1ef14b487b82a509e54f6e8ab8a18a7b302ac13653d785ee4f567df87d0a7a749ac2c88688a6cb0e7c9b253d18516098a813d02710554f3e2c98236a79b16bc7dc53cb8b6608d29e4c1cf05a1126631a9349075212629e3c5cf0b5a0b2291bd157131948d61a28336892348d491b8490a78b06fc9dd53c382aa0eac24c53c1839e41029dfca45277b173c35a53bb8a5a200a9dcc5b3046d45e61418237239e45e29dbc1491f511f9e27187e6a76b14b48c745138b96144a824c2ff041216b482453b3861246929b5c07305c64daa58ac53b1629175e2eb8d96a763083c2ef828304d209948e781c9039e08dc11885b903714ebe299935b205a17a29d6c307015e35829d5c20f0506487a9d4c5a30b014e9e2569332a74b05940b593a3810a055a8dcc1f123714e8618391e4a73f07c414b539d9fca1a9a9cdc209060e09d48ac4f95860e3e529a4c29f26914e663348636a72f177c935c66924d54e560a79189090d4e4e7c9928aa72319bc84d538d8ba24e329c7c3ed1fa54e362e789fca4131764904538b8152059a9c4c3a50d114e1e34f85df1f9d4d567d490450812102c9aa859ea35301ac01c803300ca4bac8d453859ac638740b98ea29e3b12f478e5383836a0a7c16c5381a67a0f0a9bfc5db0a3d4df601c80370a114dee334844aa6f30fa489f53778cea3a620cec20f22f241048e7819d04694dd61d283c0a6e7138c2e6839f0b014dc62a683b6a303138c8c047618ec2208a9b7c71b0f354db61e884dea4930744924433d89de0cf29b5c11905a54da6330851ea6cf16dc27f41c58e7e07129b2c5d30b014d8e024804b0a4d4c662e19318a6c301dc0eb507fa0fe0f7a9afc19d05a914462e185330cae14429aec3d122614d6e29986570cf14d668cc8366a6af171c2f4533f89c64cfa007c743001d069e14f81a6a6ab085c10a8028a6a702a49088fa4a6a3138c2e68580a69f100c31b47e78b9a1f9a9a6c02726970d1492f5349854200a29a3c1d505a149661db925908754d1615c8268a47701d4039856e8c1f169c0d6853b247613cc30787d6a687168c29d85e6a48349042f353418af61ffa99fc65f0ffd1ef62ed86670a411ede16d928e8afb1a6c3db87bd0ffe41542be82f88fc30d5c3f0880aa67b16242ce8238a677473c0b35339806e00cc11853379e16159299ac15701da05aa999c5df062e159a997c02502ad4cae39081569f9b16c47e653298cda426a992c0af1aa14c7e70a81731ab537f67448dfd1c0d4c6e054816aa63314cc2f44b4796a22cec2968b46a62f14ec5a5531187620ee42cf530f830e05aa91dc5a324754c362c1859107754c1e2e485e8a607016c3cf83dea5f3012c1b18028a5e307cc0eb52e58a562d3a971c1390231487e0ea921ea33319bc8cc52d98a662ce2820c265208209b2961c1cf04c54a3e32b85c30a6614448818678a04b0ef41e08039202d3e7e81285031f3e142292fc509250606d2884d00f07e64424414525984020e2c2b7524d83aa481416c82d1004a04dc08c524b83aa19bc1db82d10a520b6c33c52498bba09949248520a0c314a42f441a7842a073c0d34fd7876e10ec1c590611fae125a91ec5a90c8213ca91cd235251a124c24a840b246f0eac014523588120ea42485225874a02a42df83c29f870fac7e1521ba3864a2a90ac69b2585484e2e285a3251614ec91a504f8bba0edc0ea8529209d483e2ec820f050a16cc132920b9fc608ca6f9c8170af237ca904c20f0b66167a6cac14f0d761ae42bc85770c1a3652902c43b059a0eda8facfb12002461a8f8c5d1015e1a1c80251ef8806497a8e3c5bf238d47b692c85e8a3d70c0410382751f62430c8f4c74b104544868909004a3cf16943218655251614ec416882b1052425c3e186f109e619e415386a8a3cb48c48289184a3c70a6c17d924aa3b7049498347af825e1eba8ecc6492471064e9538192a3af0dc498651d583c24bc2882c65f2209419e3289066a28f13448a3437b87060dea089c1e102250b2632a82c8a3a7173c92642d7806a0b5a88bc651222d2f4e3348bd2832f0e0c0cb4057872e015a777c0471ddd33760fe8cdc8a2f07d428b51b981ae4b928dbc125020145b60f0921aa2d308048fa514589a2451287bc65721ed1c960fd8724a2a707ec8f1513382864c5a88cc133263543be2d1923ca1db161496c480b8b9a202a835c0bf23a508b60fb822ca0bb03148dc505981a246da81fc65b21dd40de32491329fcb16948b64fd98ca243b2401c65b10051fde32d87f684ab07c412a4f0b8cce482a706c3851fc9382e01b8fd89bfb05cc6a84d97815213941d28d970786167c0a98155068a41726f9cfbf05e137ae2b885752395373e3378526997b02bc2e9830d200a20b43a7876b049a15fc1e74bd38bb6482c2248526903710ec0ea903e8eaf07f4835473d8bba148a399c6510a0d1c961c8934a8a3319b42924515807e048c37d41af83c213bc0cc81ae89ff19242814467801602c221fc21704c2434a208c0d921c50dee0f68253825e1bea0cbc12f0cea119a06fc0d721f9)) (q (ReplayFast.packedGroup 6 0x1ee49a353b98c2a1232395c189015e174c1cf830704161a6c270874f0ed63e9c7ed9159049a453c2d181dd07a6417a175c14f073e0bac39590191f5a4d1e24686152085497632c83570b9a4972826c65920993f6e2708fdaa65716c41f4930f874a0eea982c59d07754976296925ca4cf08ac0648226a387135c26d8ebc9fb716ac7ed4cbd8baa4ca428f81bf197946ee2e785d113cd46b632a93e7235a499a65ec3511979442e185910aa003400435d42f5860e0bd28a5c3090d75442e35d86b90af246ea809c14922953e9e10593648afb15f42464c43905a461a559d055106240c2544d15713592a1e2e286ba950b081c13a8c42950714ac40547e18cbe1f8253cc52b285129be2ec8fcc94c70e2c0fd856e94af188430c93469493010c020851293e31764145860093230f5c55948a987264a42453c65523864f9a452c5c70b92281a3dfc5330a562cfa329c20522b9152e3df854a8c730e241b4414b9492194c3258a85114a2a2432a814b14c63ed40a4864f150e194453c85a90c72173c93b83011322455c91280a913e21064186930f23e122960a58a630ca644d43278a87280e29bc3258a850ca229e42548a5708b21964452880910221bc43798fb1132244fc91280a907a2106498784c6914b499c36b8a828ca7052c53183fd114a22a43298991114e08442ce8497251a33be1a19224914f194c4c88cef0296298ca03913f244a3e941a4828f07dd194e0a58a6307fa1a8445288a91f6a05540a9901119de2a0c2d38f99150e3e9c31b86530296298c1fe86431f62205ca098f93150a1fac4534fa78296298c7da83a507fa0a643218fb10602207c40e90970eba3e9c21180ff02ba0acc1e181ad0b6e29e2677c6df150e33bc4f886d71512442c809915d85223e92885c14b14c63ed445288a92216489410883432519442e36f8a870dae2a2467789f1202747d44c84f2585224ee2677c14b14c6229445485d907fa3ed41d285b102a605548088fcd042a4a341a183c302ba108a453c6d51511228e32190d48ef3023c995430f8f96404c8ae86bb0f76180c2b8910a829b007408c414ba80e29bc7cc8a870936229c451945b289a205c41087b30de651840c3832306520cac0c884c3098a3dc479a8f2506fe07a409780d10df61c1c3bc94631afe0c3c72c814d0296025c9828cef02be372a187c14921fa404c11e830ea8c705f40888e5902b633baa30d40714de3e64543849b28b6513440b87b31d8a51846bf816f02ee404c7b8831315115186a038a6f1f322a1ca2d849b1d8a513440b87b328c239640b3817125920c447b85461890205240439013090e055c54483f301da295c0b5866922864b22a2fc0f328bb021c0ab545ba80e29bc24d944d102e1ecc7c9945b0c0e180c31d8485150a15dc36a86b51511516ea038a6f09020d6454190d514915166084841ca89b44e453c9073069e190c35391610b4a264454180a90bf20ef2a03c8a7114612dc37086d90dce1ba45438a89150a2a0c2d285c50caa18ec9f3882d10561f543e18195280e51342f386770cf217a49b6837f03d204bc06894531fd1501e3708a870dd22a0c3738a850db22a249f388290de23ec44c894072269515e1a4841ca8ab190c3545453884e12d2a28c1ed0e093e9e19c834f1f4e29e2a27c651069e0ef49418fc2a89b14a429d907314f1512e1eb85a5098220643535413903e207484b87c32825512632a86b4a88f14a48c745038ca2140aa22c49b2271504ea09912514f1510e1c78039008a035c3ab5441874a46a221ad13509ca445c21a8fd8a87f0fcc842543d867203fc211543b81ce1bf26cac30b1b294ed62d593b4867b0df419e534d8b6e4d327e6c6a11f99445e88b84cb8ca2132aa1cc65d281946a685691a8a7570c449d545138cb6144a8c7c5ab231d45a61cb9168a537068494d52178082485a86cc28321b11f5e2d5918f035a1f5a2dec5bd1f2150de2a69072a6ff199c9bf543585f62792a19c4a521c150c680c87e48b6b16d49be4d97a6721a846cb542f8faa50aaa16c5a324af14ec93392572857171c1eb85e6a853170c2f347518f2e1d428dfc4e1237e499aa13c20b05e14d0e2e383d7268546367d690192319509632891dca8470f5c2f554218b8a179a7e7c6a109ce17747e7541f869e4892a0ec7c3224b1944839834f0a52449420d50ab852202a41a790ab1f49506e0a48166a83302a40b45227a51620ac3e192270972499a810c6510846107c1a69020a82f0ddc382518da31a1232265c4cb2269505634d82090b4e1602a09d0ef24ce0ce422b841aa4cf18f493350d9841e08ca6cad0d91f5e3652142c20f0bb20a141325411a0aa20c43b987bb07e640142bb848ca81f14cc405540d8b9e4012a04c5d12811502e33685dd0a4150262e78a048aaf175429143618aae19b42ea83610a3d501e268913ea6db19dc2f3845726d9464e13a9192a80b027c1d383c0a80716dc80b940300514ebe2e193ae8fef14cc3fb5403868a0eea8b5c0af22d550066f59120a4ab177492a53ff8baa19b42a6851e9fef0e943934d979fee365a8d4c5b123514ff67d8898ca7f74be429353f78b064fda412c5df10494fe62d286a6a7ef47f41e1838d07dd4fd60fe8fdea7e701b414b53f1807200cc1e15179841e45e29f7c52d0b561d7a924c21524914fb61809120a7d7) (ReplayFast.packedGroup 6 0x155c457814b0c7a1954593852d24c5146645086410096012422b86cb1172204456088af0caa2c9c41587c30cee14a429685190295204626684b28d97228402e84cd00c614941f783d10da62c240a58641099a227c02f806308ae22bc23f86570a5a12a433b889d1022126c85445259142133444f84570d9622dc3208525115e2c8440e88170f863e4c59388b91612052c596c6571f1d2c9e2e794489643228489c849b113a44fc7d888468a4b14943698ac1899a44ea292c8a10d9622dc266889f0096012445686d511721e940a586610d1614923d2c5a9208e14aca17882c8d9713343d288b908ae227c4508b0902961b3436588ad289a22ba3d2c8a108ae1b7445791ad0dbe22b2087c3f3158222e4584814b06ae173408787a5248a2282584c5db0cce4d8a560c63b0cb20fcc02580490b9e403c41587a30f8610bc33b83570a52052c2ab9073115a46b44504a8b82e63acc1e38eba94e70f1c68845558aaa4da251ac047009611524edc671053e18da409c30b23163ebc82143a1874212323c6c30d23e11256332880085e716742c593f085df2a2c24a82f316a60c2c17744958f1a2c241798b5316a20c2c53988291f5a1bc47da814905fa204a179cb2713b628d417984950d8e43cc5608307015e1b445a882fd1aa5125617989db06261252570c3131e1512565608a3521e60c1c81742f3892a276c51a878d16120bcc25b84a90d8e2b0418380af1a36437405c8e5101aa09ac71c84bf1ca512563c68b09074a1e3424a8b0893b72c843688b2d0d8e1afc3c68b0909522d4459789db04120bfc7d88ae11582207c40b87df1f7e0bdc14c8425249a06fc2eb8b44965f1e34584848f0d8e083c41285bf27d52cb63c6913516112c9e0a48b218f1a3ed45844a1f837e4f6209bc137232d1e363c6864f1f461e365a8878d13b6287c17e8a8a943f2a2c179849b0536053c8a68307143d1e365a882f30936459440b8fbf0f660c045458209090d0bce590840905e62c24545878d16a216f44ed82fb1b291e36590840905e62c24233c2fd1b290d6e095870480b7016c37d878d0e26119c1ad4b2188121b645a94b198ba21ada579c5ad27d90bce17986e116a10bce54582fd0db22d4c89a84a315c2197456085cf151637cc4148fad06160ff49db829b05e52b5e1cf943f21b60f3a556c16f1ac90bbe3688b53053629cc4148fad23c6276c8ab8a350416509c177904294e740c456042ef94e60bbc4149157230628d2177c2ef029229cc7d68aad05fa2d42556cf97100a2c22539c309143f455c51a49c587e650448c682f9105215e4802491fa0524054401491d8cba40122ebc65f1ff910265978af30d42247c48e90b5165a42ac20485a10b5216b42d28b19138a175c5934409965e2bcc85a8b2d21560e943448ad714e610245908aad143e271417f9117163242c440f87df10161b5c2958b26943f247448f8b2f15e63f3c7d4815502a6404485a8b2d2156287c5394fcf965e0ff45794a1fa70e4e8450f4409a16a2cb48558b2f15e629cc14d864305fa48c49d0881d102e287c7df8fcf138a08248f182f708124eda85aca7322f242d42de89c4a16b29cc85a91e2a2f31b4499f5053a08a1a84249849707520eac25993490cd618da597d179165a51cca3a946f165e17148bc8b2d14e61a6c7d1864d16320bec27085a3138a455c50f90530d7620b47d38aaca8eb29cca378d95165d51ce36f8b26a75313849d4546fa2f251baa38c09f078545e6539947122ae287c1839178a8e327142d68a7305fe082414d864328e61bd637a82f685eb082c17a546589ce13942b55179a1560c4ca38505394e60c141848b2f20a62ab285ad055106242d43688b2ea16b29cc1859464a15745e42d689c50b522c642d090b521562c9a8bcd17905fa29ca8bccb2f28ea45e2905c81f2393425c8c75179965e482c5978a730d6e082c1048a1f138a45e440b8f93205251da8bcd23114e542d659790b528f2271235bc6b722f218248e4547994e651e441486f109f151e653982ff041217142d2947522f3401430186b6a16b2cbc2d28a7309f20bf43218817216a3e4c8bc8a1ea8ef4eac5905475861629caa36c5a50d51482e2e78aaca2f34eac590830b20510cce293852106660b32829c6d7164e51c4a36881f0fbe1b44596881d0b7e45e4a3a9052a2f3176ca3b9179143d414ea389477143e083c141920b20a551de1838a72a8eb071c590875d0c8629cc17e829b035206cc15980ff0ca241cc1a785290ada0e5c405842107f62b5aa38d46f14e651c44e291e320aa208c7d85473829e29caa38ca730dae2c9c2d291e52762287aa37c6d11659414e1079052a8db29cc36884f9165951ae0fd81b6a8d3354c74681731c11519e1a283c2a8cb40c45564ffd8b9a3ff2829c5df20a5518e0428028a69f1a849a7477586220994144811505ca0b3a306c6150c1a0c243ba90429be70c2c8024deb9bd650046f986a8a67f0c2c5974409860a4e5c56b869b07e2102499f9205164151867058a638a4e298c2905051a0a2509aa2dcd2f02fe378a087c5cd021d4ee634d93b8a89b195ca1654298a5a202a243c14f22e6185424353818b7e4e0291ed0972479504e1f9814f0919400e2df9002a80f0bfc3f6905121614ee60a7839f1f4e1dc43dc9347a77245f2395c307029e0e7c175872b0ee2)))) (q (q (q (ReplayFast.packedGroup 6 0x3ff45e24489873e1222140c1e9019a0a02158c2ed0dca0ac2210cc8f097a322a1b4c4e709d211041b442b188420ac485a92dd05da1ba4272893d1f9e139458e8b010962126c653442185620bb421086250c660a4c14590232175108615890b505da1ba426484208a5f2534296896a899318c430e84c9007200d421144c988ae14a42c282ed0b1a18041e892dd160e14b4298852f12d225b4855909f2272317c62688210de644042644b0787a2139c5928b07222a44e2210c2ed0a5216142c686e90c024b742108039076a327c29692bd160f139c7e78b06993f139c5a6896912da42ac298852f193e427e24d8fcf1621327e62f8b77193e313409780c91fd51086318861d08350ac685a83270562447c2c2859709ca139c27582e3037208cc2108301213d10864f1852d13b10ba601c82e885630bb437282b085d30e341f682e885630c9c85a84e709ca2ce45a086570c7614a42c282ed0b1a180416d86310b2e13ac30e82e3037208cc54089d305fa0a6c7d88c1f18822074110875d0f862dac158867b076a03fc22b8420a23f1b9417650b585da13945a184e7169e14b43728b569f6f189431984e709d60b4c12a91cc9f234ad45fe495982be056486842ed89ca139c4ac90b505da3edc36e92e516850bb617684e509d63e44632911f25aa06ec8c6cc2d054e31da88fd0b5152a42d44b982ed1f22319496e86250c66139427584e918ee0aa415382fb178a30b44f28fe321da0b5404e8ffc9f230bb485a86250b2e18cc27285852556447c1688f910642460e54a823322f30c644f2914d85f6307a88fd2ab05da139c272856525ba1a2c88f8bb285db139c27282e70aca25647db92bf185a42d42c2861d18ee46ac17686b106332d0c0d689e485db31dc2cb858525aa08cc11c8977152a0c6494a8c8105da2fea85ac9590b2e13942c284e70b4a42d416d82e7257e15947db864318ee0bf4180814b152626642e18657046609bc8f650b58b2e139427590b5238a3e940dd50b5a16a2eca880c12b019a3faa86dc68b083d42ee19082d0a16b42ec85a84e525ba25642d286250c66139c2b2868b223e0b44182831121b542d601a92dd12b21694312863309ca16142738107202242ec29485650d1642d488f82d1062244042f383d12809447e80f81090c6218740fa903d083542ee01a92dd020e404435190bb18ca447c37584b7032a305c095807b013e2df4063913b81e2025a88fc03525ba041c808861d1fde1054884c5950b0a51c2583cb2509362c1a85dc03525ba041c80885950b0a42ec20a94709f9f13ac2748fcea20317242e18a32a1b728ac8f28a80a177256430e85291fde3eda85ac7f30f0a18c430e8641223d42a60698078855f0a6c17e82aea1471614969506d83ea408a80fc4e509ce4016038806f0ad13ff607580289f6f139c7db4fcfa51a41127dbcfb70a7614ac5a64fb789ca139c96c8b409f671894319825904ae0b427cbc1f7036d3ace60b92d718013abe16382689ca30e341e04df3800e46da4acc4e5167a139c5a485970b0a13ac7288a8f1d5e3e5c4ac82e31f6606e46f9495989ca2cf44ac895d09ce2d247598c55180a310463b81ed02560334296852f1fd53e5e7db83211f2d3ede54784e5167a13ac1438283036e277c17d909e9f2f2a3c2728b3d09ce2d24312863309d63e5c4ef8fb3252e0b427d9c2db05ce0bbc31e852d05f60a6c3eb4f979d5e2a3c2728b3d09ce2d24312863325aa0a345aa902305a20b9c17782fd0a5a31da757ca8f1ca2189431984e509ce15941738eaf1f2e0b4419681f50506408a7cbc4e709ca15941738597151e3abc1908fa49d7703cc96f4eaf8a52139459e84eb13be51ac2d5864517660a6c17d80ff0ebd39460c38e511d760bbc54784e5167a189431986dd06460cac5aa82d11d5e277c7058f8f85fe427a757c59709ca161427582331d5e06e275dca8f09ca2cf42738b490ce614b42b28c771d673acc96a82fb13bd3ace17e8b549ca3139459e84e71692165c2c282e70aca0bbc95f852d185a305c0d683251be708cc4ef4c3da58230f25a9c2a905563b8a5a8c39307dd2d1610390a296430e54a32451388a20d442894ac1872641b2289d047202a144a44fc02703a60d9a28cd3491f6d043e08785190dc2227a087c519113e11a444c88b708ae226c560889d1642043c4574b2f9efe35fc1e38f789643146423b889e8a3314647cc88b68a33146444e8ac180ae44d2408c669080628d228cc899093612dc02b804b008e115c1cf851909820f5c45686cd1172173c884901f2036226c2d488a127fe052c823865b10561f0c85d9073220222ba366c05f00c61b4c23f86cb8cd20fec51a4519873e012c02387c70f8a40647c990850fca3ecc1f8889b117219a422a405780ae2262217d0470295015e02b84cd113e115c28c8b21116e1b34303860308da204444d8ac109821f243e287a31f2610bc86b83570d952c8636e85188d9b146402b84cd0d9a2b062db889f00ba018c24d889d074a491c1a783ef07751b3622b84cd113e146402b86cd10421bcc260881187ae491c45646cd8d4e169437288ac8d9722e4584814a8a3322bc31f88af00ae115c83985290a3222e4292c65524c62c9a28cc06100c62c2436b856c80af133402e804b009201840318457114214941f78519116e1b3402b86db1172) (ReplayFast.packedGroup 6 0x434407280eb16b61bf40938b691fa607e45b28b6304860664058916d0e861c522fec3910bfa02fc0618b73076a266c5b345fd89ca0e4431885970b0a13ac30e85fd0e0e1c4c0888b73076a266c5b38c07016202043884c07847a090c8368b648bfb139431885970b0a13ac30e8c2f0bfa01f40408b73076a1c465af8159083e08dc100946b176517f62fe803d01621c4483e809716e60ed42fc84e50722139c2b490f903b207ec5b48b63005e0aac1298b5b082a2dd25b9cb730b2a1394275913102be51ac6034c2f89ca0e44275899b153a057c1168c0798d62eec1568c248bfb08f483685fd186e090c1238c49063e31ea2fec23d20da0e441da899b0bfa00ac5b2824316cd266e27284e7133517f62fe823d20da00f4617824518660c6c61881e904a630e420a8bad05564aac60c45fd807a090c1238c070bfa3114633831b187d319e272859709d6077c1298c4b082a2ebc155915d28d6306a129c37504a5301e272839109ce42541918c4486f713942738c0d071a0ed45b0802b00fa02fc04b87070e061c3c058823d06f641b45ff82431802266e2fe909486f71c6c01e8c1706ee044c6078415175202b45e3837b1806049c0f686fa86f70af45ff82470576301a089c3770e7e00f41bd8c03257e2ff40f38515178e0aec15e8c0702262ffa250c4a1182212844cd46af85fe1aba4cdc3d1153a16540af8c6f177e44c427284eb03760ab461444a18b2a0d441e883730e1a139427584a113362a740ad815f17da2e9c89881bb055a2f9a5b7c10712b1266e5f2899b07a22a762ca85850781266e01c858509d613a430e8bd5178e1ac44cd88d7251a05fc6098c070c4a18c436384b1096a1334228499b97aa2f1c0ae8ba907a2031427584e9153a4a344cd849b015a4dbc1ef4a9d89ca139c031806100922dbc4668b070d1615aa4cdcc0505fa290a250c59507a218c40a484970942319c24d91311336139454e84eb148606ec7c74c678c6216540a484970b0a187463386b11549319e0a790a3149d1e6621e84ac894318c42ca8149092e0f441b980c50072161427584e90c3a0f7c3cc877f02fa319c35884a1190e22645229405032a00a40838164990f053c17f913113351286250814f149d319e602832318cd32162738e0c9907172c93b4c0999320f1c6484bef826a465a5eac04701e646da5dbc68b0ac92e4e318861d083d2dbe6068c0f008e012c96b8bc7211e302a386cc89231a2fbc5b78b930e1a3f542679309181205cc5ea4b6f99062f540229183176e3fe45b74c83a3062edc38691f119112dbe5f792b502da3022386c70d1faa1344644470d990e4ad46048fd5096e460c5db84e709d2321426f837f019e46345f791cd02ba2e4c5b781110e1a1e7c1ef83c7248e320c8bc8bd4a31b4ad4604918d0292059c95ac1951fab460c5db8fd501d64b0495a92d725a53f5696092b50c4a1654318858508a23f5495752d78c4a18c496ac0470096114295ad2c1191210f45ea9183176e4ad42ca858525754b4e01a9109202142ee85d8408a583460c5db911917aa4b04822815925694b062568c88a57b23f448b849b12954aee0af83c2a56b491c6045163808a458a94bc13f252b0e4c23f5247a3062edc0b6817317de47345c950bb89ca139c95d476781d640423a0c12121760b843a08766a3e303ac97951cd808a3fe28dbc4eb09d200cca3151b583e2095c81151ab83d64c528c6d1cf02de2e4a8c1c0ff164318c430e8422840308043488b20a2f311241b6510182b203ac880514d8b2a16141dd511f83fe17ec2b45101808e434285dc1df038142d68c68c649d5f16342cb8eaf20d92e2e06080cd1715256601a8958a15714b429582ee9ffb3ff40b6816f1701427e1108752a10f17a4805946c9fd704ac1ee8fea9ffb2f1c0bc8b849ff300d427584e9010e03b40144f978b4a16a459e4c9f9ff250d454a4c1f983e322a583cb07181531de63b83830702325263bd1b5194931b61bb83751949307e64e850d186d2c1e5ff850d182d0bb67c88c1684670bb436f82328633463c9ea91e2856313942758f96846708cc158820105da139427382e70ad62c8495f8397193e0c647fc92bf183e327c27286e9065230146368b1d035a272218cc233257e0bb42728c9f160d0ac611982b105da139463b92bf185a327c18c8ff98602421a64fc5970b0a3fe262ac4e509ce08041c8856a9883429c437496996c230041108bfc929b08dc0db44c9a31e1e1440e8fb084670bb44b4894d046613242cb84e50b0a460a583d179152925363128633160e0c7c168423392d2132496e86250c6625341698c9f0b0a165c11984e51332274c4378bb305fa16a4075815f183e315462093a120222dac0f2807b0ea525364b484c90b2e13942c28305062208cc4a68c9f97660c040af8c1f188208845b54b2583ca07a460d4b0789ce13ac149828b03ad25a626492dd05620bb4318861d160e3edc1498291052a25a44f2886f13322ecc17e813318ee41a481e8397083525a6319862505da2c1c145829320460b441828291099225a2583c597099213942c28233065a0c14188894d12d313944b48a95063245324b4c4e51f620c0440b8c1f1f7e06b48f18a80929b274c4f28985133216a48f244c9a5ba0ac4312863309ca13ac274803703763f8c95582d518ca43b463b82a9013a)) (q (ReplayFast.packedGroup 6 0xf041bf80d3010600a40758105178e40f4955812303b207d40ff8bfd17fe3004017819901a2485a04cc4e500fe1054607839109ce0ed42fc8e0d1f8a266c5b085691816300c60080fd03b2010c1ba812f032d01fe02284cf071a036403f84a127ea105460784e71c1a01fc8da8b07080e2ff460b862509ca187460186930cea02640d68b3480ff0ed42038bfd0c6218744b4807f0226107a03fc3b516c23004064840712d2305c2738e0d071a03645fe81e7007210548e6809917ca300c03f813d012e3f4c3838bff160e1cfc0cc81c3047a4372267cc17080e2ff40f3802f008a00e460683810942105460784cf18023acc06884d90a2a2f1c07590110b0a501226cc0d1082a303c3cd8c1109720f8a267c4a1181a011401c84eb09d2133c0658b61010600a407583271f6d133e2038bfd236a2ffc0cc80d70942105460791cd182e30341c081e7005e011401c84eb09d2133c5b08083005203ac5e38123242d133e5ff804117ca305c606838117fa079c017807f099e474437b44cf882a303c0978327180512862038bfd17520ab46024407982e011401c858d0b2a13942c284e709d613a42038c0d0702128460181ed09b22ea48e2802d024e30047598601078203440698083005203942988c0f099e19cc37e8943215624c2267c38f181a30040688eb3182e0e0401c84e7099e11b423e8fa100f2302c0f78043160e152a298cc03182e189430e84570cea1a4c26744d98942300c60b84070c4a1394275861d082a473460786930cea133c1168166899f16342c28eb30c020bba250cc17080e139427581f9036e16548984465808a00e42ca8585071e051485483c0880f4afc1da8b61080e086c1588c0104463012203cc0303da139c7068c0b06ee010c1da8b61013210545d491c5024e30040cbc0c91f1902661da8b610c621874607841f070604bc33a91cd17ca3ed403f80990e0e1eac0cb8465096e109c2568c1286f71c243d64113882a2ea45b0803902261c74384809b0192300415594431805044e5d48045015a2f1c75d816281fb1394275821b28d625a203ec5950c62161430e807d083d02fe05b80b900f608f436b84b116f230ac84f8c4e8163139c0228049172a2e8c5cd8b890a1a4af203ec15f0781016e386805b00fa1c3405883250c62187420f84e71c1a302401c85950b0a0f040ad86310c66133c2ca84970f3203f42c284eb09d250141bd802881631c3405886310c3a107c05f838d01c2044c1bdc32900c2139427581b91765044e318861d083e050c01c80790c4a18cc171832305a502fe1c683b500723bbc0b4930905c62f0463082a918e502c638683b5015600e4880870d082a139c70683b501623284318862508a202ac27284eb16de018447190ed0372213c0d68c2a816310542738e0d0c621894228859509a6056424b84ac80fb139c7068c0b078e303460983b516c20444383871b0c62187403e8ba9083e058c0569309178d01f63d583b516c202fc015838d09ca13ac20a8c0f06ea01f45e3842b0a2a048c0ec8465037219cc5fe946503ce305a03ec73f16c202fc01580ab09ca13ac87681bb02262ff460b899b1d5e30045ff81e30486004a02dc70d09ce016c03e8e0d181501f6386837b071a0ed46428b71017e01f408887030e1e02c405586310c3a101c5eb804716de2ee420f84d918f20c6c62c82a918d1101e08887070e3605e40568bf102b22ee21f0c04b0c4a18c4319862b0c3a4344083841f06d2101a1bdc70d09ce3834386837b0b2a1394275832522622ee4a358c23055a31a21bdc32506f6165431884e509ce32146498bb9153a056c05490a3092e31a425083e1157e052c17f899e89432adc4ce82ff148d0f860168381018a00f4295853107c204740948bd7191a3244267879886f7139c040ce0d1915016e38684a106f617f4040805b064b057c54e405b8bfa02041a8858d0156165c273832318f6016c1928c1f186e09b41238a00864b0af40bf8bd880b731ec5dd802d193a0ddc2c680ab007a165c2728c5b03da049c1928c4904d24b44122805b21e214ac4ff432598b62eec8e2825385563092040c6310c3a0e3404081110e061c3c835871304a6107c26c8325064631145da8c57238a0aac61044d981c2136418682330dae0fba129c71304a605f40ac832b17d1094e38982530e2a0c96192831b18891c5661f831f18ad094e20a8c6d010213941c681110e061c3c835823d20fa1c1c05f802b007a00e427587151dde408c0dc909d0dee094c0908bda8e2b00f4055806103b21bdc129812117b603ac4ac471381020444381870f20d608f4383907d017e00ac01e80ab09ce13ac12282430e2630f40eb81f303de07646328c2d04a60aac652841517891c4e137838d076a00e42cb858509ce13ac1bb81eb0dee1c4c07f8711024e08dc38a8bcb25e22f3a38ac4eb09ca06ec77782e317651c4e1da80390e2a2dac02390d101d61c4a5b5c3b500722dac20a810721a2012461c812317951c5638a815916d7139c2758bad174a075c0f9812117611c560ac8713975a0b1c5da4081871a0ed401e803916fa0ddc1958b67018607ac04087131dde1c540ac8b5a8e2b0b8c5b582a916d11c4e1da8b5d02b22d6c388c11d287502061c683b500722d7c040817916b902065af808103d6030c1bb80e1007a02ac0238eef026a) (ReplayFast.packedGroup 6 0x139c30e807f0722107c08492ab01660ed40ae80a5064a01f4a3285691f92011c022803b009219cc2f081c3013203ac64a8c27191a2e6461c8373005e0f1c8d940eb901a2fcc0b68bd8816701fc318870d0c3a107c1c8805b0b2a16141e0899b016603ac6258c4d025a12ec955870d0722161427285950782266c60d8597046a139c07790f9032e0fa448981ad10a903be38683910b0a13a42ca83c11336016c1d68107007213ac96e802900f644ea075c0b300b601fc38683910b0a13a42ca83c113360eb431892ab0c3a107c0838109007213ac07780eb008e00a403d80970e0e1c2c83e87650eb21cbc0cb813d255603f42fc8112832f0e4427284e721f20ba462a411389ca139c2b28673030e063417092b081fb13942738c27044203f462e828105c21784339856481d71c3401c807f072218c430e841f02124aac2c28595078203bc059805b13360eb408984e7255e070c7d080eb17b6309c110809b0e161d6407e8c5d050209f42f0817302da08f480f8b9921fa2fd207ec4e71f8903be4cd84e509ce076459281e303ba15a460e938f183103ae95980ef044230a45e48c23097603aa077d2b31f1a026c1ba907d191e1cbc25d818c8167016c03f85850b2a0f045ba8b77097602ca075c37501d502ce386839113362d9c9558b6303c6044c05940bf831a03bc13e40b380b604b4386839113360eb42738e0d16e2010c1ba870480ff016c38680390c62187403f838d076a107c08480fd008e02cc05f80bd019a031c03c8b5916ce07f47d990dc817f1c3401c807f076a18c430e841f020e03f427484eb008e00a403d805b09ce02fc02a812d027a2dd495f82bd1c1a025c6138c3923621c1c0cc81c4817f1c3401c807f076a18c430e841f0212041c07e80b309d213ac023802900f6016c05f8197239a2e8c5cc8b9b16b244641c184bb012e109c1bd8462832f1c3401c8047071a18c430e841f076a18942c685970c66434406c807921ba0b5c16881fd04c902fe023870d071a041c1da80390b1a165c15d82c7017e434488c877521b902fe8e68ba317322d645c692cb070600ac33a879481671c3403f838d0c62187420f810709d213ac01c80fd008e00a42728109076a016c27390ed0376446421380b3017e383411c40bf8226030401e819702221c1c37d812d027a0aec0bb8c7c8167011c2c681d9213a02fc03c82c701c602ca0cbc11316fa2dd45bb8b63025a12ec1f040fd8e1a01fc318861d083e041c08484e5076a165c27580fd032e471c0dd419780b60304273870d071a4abc7d0823903864acc1da8113032e2df45ba8b7716ba2dc45b184bb08560f860f38fe8832f1c341da811300b60304274838d0072163427581110e0e1bec0ec909d017e0124014807901c602cc0b98b2505722f3a07ec4e70e1a01fc1c692af1f4218c430e841f020e04241da805b09ca13ac0cb91cd01fa43b40dd419780b61c341da838d0c62187420f84e7255e3e8411c83e1007213940cb80fd1b8e43420cbc05b018e00ac273870d071a4abc7d092b309d20ed401c84eb008a0364014807900f607640cb43e196b22d748e6813a875b03340638b66832f070c0cb423998da32341c18c92838704b408f8bda832f1bdc83e809716ba04ee0b68b5e81fb044c9598ba317322e6c5c38b5917022e541c1812d0976079c06380eb88563fa203fc05b0e1a4ab463b83250472065c04c83ad00fe2e645c381c3027501fe02d870d0072161427584e900fe04b45de811f17b603ac0239405005101fe1d6805b0e1a0c9411c8197013201fc63b80fd07c2079c0f5832718350f86386832504720f8401e805b255a1c121f0c02f0106044c0ae8be6875b016c0cb807f174605cc0bb8be30576320209dc12d005e04ea1acc043008230d20cbc5950b0a473c1e0407f8e1a0c9411c807f032d0c96030807c8473165427284eb226206da0cbc05b013204f463b92ad0e1a065c5d18b8d170e07b40178705038700ec03e41979726016c04c813d18ee03f40cb81c317ce0a9c5f641c398ee016c09e809917264ab407e8197007a057485a811328a1065e01e8c6517d630740f3815d005e1bdc1d68b68827b04b40958c5c8277079c3824113805e00ac5b140fd82de016a05fc1d92046427204cc0cf25b5020e016802f175501fe386804500fb00e431885850c3a107ca0281072021016e386807f0132016c194804501aa020c07e813b02be04f42c2861d0c4a165427284eb0d2606ec1958e51064606542c2861d0d62057c09d8039008a3f3c06a86250b1a01f403c811303b21b2405f86ea827b00e42ca85970b0a08dc11c81f71ca201e2089c35907dd03f65c9808381aa105404180b681632f8c1bb8bd68107020c043816880b7026403f805b0e1a02c45bf8329171e0aa45c640b18072161430e832502b241140af838d09ba1ac45b783e10161026603f809901fa0c945b785f9254103f6386805b01322e4c0828b8d082a2dfc1548b8e81331c341c880fd00fe16342ca85970b0a011406a8113027a050c1e0903d010607d404c80b4827b01fc03e811380fe0354386839109ba050204cc32304c901fe02d870d170a01fc04c81058d1a315207ec4e509ce447a04cc70d00b62e1404c807f072218c430e80fd21b6519207ec1fb25310266274807f008a00e42ca858509d610546078099181a))) (q (q (ReplayFast.packedGroup 6 0x3f4021930b0e3a041425e8162820b1c3403e805500b60ed40788bd501fa4c2c38e8003071e0da421080430272011c092802d0072325c1b9816f20762e6c0ec90a881e31c341da800300b60154092802d000e01f4078871d032e325c6268bdd007e329c953842106e640ec0f581e91956041462f41978e1a0ed4078871d0006016c02a807d097a2f6464c803f254e10840b1c19702c6316a0cbc05b00aa0494016870d020a327412981c282c70aa463540f18006015402d80f1097a02b45ec40f180aa02b45ee40818e1a015402d87192616000c04080ad01e20ed407e8bd517b212f45ee40fd8006016c5f984bd17ed03c603e8b5f16ba4c245bc400380b60154092802d000e1c3400183b5075a03f40f980f10e5e1cc40408b6723562dc2078c05b0e1a000c1da8007075a03c207ec05b0e1a000c1da8007075a0154092816301fa065c98e42018bf22eda0cbc05b000e0eb402a808116d20aac9558b6281fb016c3868003076a001c1d68055024a03f20b1c05b0e1a01f400183b5000e0eb402a8125040203f65be931d010341f438c8df3012d000e00385950b0a0f0407780fd0006020464e8c5302c607a463240818006001c040819703da07ac61f40818e1a139c1c083770101065e077805523b6016a001c58501fa03bc2ca83c1032e094c00181638472010c1b9816284a7001c03e870d0b1a165c27384eb03b24b1c232934503ad058e02d8055024a03a43888bfb17aa2f8a001c19702c60dcc021807d028a161400380fd01de1c342ca83c100b60154092838f007202947e9813d01d21c440018be917aa2f320b1c19702c601f40a2858d0b0a001c07e860101de1c342ca83c100b60154092838f0072139c11c80a51fa642ec962800308d23e84623423980fa324c9538cac800700b41c085e507c61e6c38d8002832f058c03e81450b1a161400380fd0c021c342ca83c1071e00e42738c49193a07ac0528fd3186e01040cb837719163e8423490ba832f016c07785850b2a0f0402a812501d21c445f98bd517b1058e347807c81fb01f438680fd0d22315207ec0ef00b60154092802d0e1a01f41c784e509ce1a2c392856b03b207d4706835901fa1bec0b1837304a6316a0b1c05518460aac62c40fd8e6203bc02d80f180aa04940c640ef800e016c06780cd1891020e066818c80ab1c342738e0d0e1a01f420a805b000e2ebc0668bb901062eec1b98bbf097a03bc1f1879f0e6a1e743ac85850b2a0f040c68055023e09fc5d2823d17aa2e9c0b792c916fd03be003870d00fa10545d784e509ce17842f28bb71789020e02d80070e1a01f420a8baf019a139427583b516b6020c5e28201176204ac077818d0e5e41f404d821b044251ac5d540ef8e1a01f407e838f096e0502041c70d00fa10541da8b5b0056016c0218007175e03341c780390b1a165c27381eb06ee03c45d8814501de020c5d680d907d614341338b7f0222090c3838a1b03121bea078c0070e1a01f420a8baf03d60ed45ad802b00b6033409593150e0e04449988b7f08222e9a041c377000e1c3403e8415175e07ac1da8b5b00b6010c0668187007205140418b7f008a2b040fc8bab04423e340b1811f1d762e92041c70d00fa10541c7814500723f4c5d6850d16b6001c5d7858d0b2e139c05581110486099c38388830e7e01e48b681f903322eaa003c70d00fa10541c780390b2a161404183c101c6266c0038bc503e62ee407881ed03c22ec49908bac81e3016c003870d00fa10540788bb10256020c5ad80c700560e3c2c285950782266c5e281970086505a078c05b01061c3403e8415000e2d6c063802b071e16142ca83c113362f14071803928861d5c5bf80470076012c0888ba517721c1c08f8628800f1c3403e808300b6001c06380c116b2510c8e28b6905562d8a003c00701e2016a003c70d0106139c11c8007056238345b842b18472001c02d85850b2a020c1e081c502220a0603e870d09ce0a04706841117e10a065ca92a7173d08e6386807d071e16142ca80830782266c02d8b7d038a04440fecbfb08222e8a003c04300b604942c2870d00fa165404183c101c60e3c01c837703fa1c4437e8007012e2d748e2804716c61d5c1558b6883fb1614386807d0b2a020c1e080e3071e00e40f681e703c207f45b4932116c907f6386807d071e16142ca80830782266c02d811122ea086c158909d236a2e1a078c125032e03c20f9cc850e1902660718098838b031c985919f2661065e25b85850e1a01f42ca80830782038c1c780998bfe0fba041c0dd09d61394116870d076a01f41c7805b0072020c0e294430eae026402381f3032e2f241568bd0832f016c0928197015907ce02580490076011c02d8099084207cc5cb817317b107ce02d84bd06e630a45ee8c3b03b61c420e2c70d00fa105427584e5045a2eca0e1c3772075065e38c931c81071c3403e841509d61394116808301ba0ed41c7805b00722efc5dd84bd019e065c023813906d21d5c03c8bb917620764021837306b5065e386807d082a2e947db805b0e1a01f420a944302e62dfa09ec4e509d64b1c116909c8227165c272858509d6253460d40e981d21bf207ec3ed203d03be2c6859709ce13ac0f981d71fa60ae4071911a81d7011c3b340b38c8a1d7a03fc37f07be41c4231407d80b61c3401c863109ca) (ReplayFast.packedGroup 6 0xda4401425584ae08cc82386b5129217147f9895282270eb412b83590c9609542d2803904ae00d4976835906f6044ca2a43ad86b2095c01c803525da16a41bd90b10227044c17e884286f708cc40f88170faa3e4c823837b075a17149f18a87109a0c14107904e875b095c7f993ab10bd0dee119885d11ca429c9f1894086b3095c01c803525da08cc1ac835b208e239486b88ca86d306fc137831104c90d6612b82331fe61ea41db852906b20d6e41486f11f610d66264892f27c6238219ec039127214044a9425584ae00dc01c82550a0214242dc885e864b00fc38842f38dba095a12ac25510ad0ae649c853b12a5095e15882330d6601940198037007201ac0e380670dd60a2c2ec90a70b6206bc15c85290c020bcc488893904ae23ec1d292ea85e714a48538037038e08cc29682ed02c60bcc465885d0b9e0b2417f814a85e714a41db42ed876e252216bc5cf24ed095e11988c72122169412b41af80ce258c01b81c7126a16a42048065006600e403588d1212206bc48142b980ce00dc0e382d702c60ae446188530b9e0ba618082c8857300dc0e3806700720b5c0b1863b0caa00d415c867708ae107215cc63b1012201c3788f930d4e126c15c82f30c3a3f3459388bc85af24e443488d5164e09868e4882c847301ac0328197806600e40cb4233847209841198067058f1bac158c035006600e420e84d70779019e0338035006600e4035864f083a108c1de83fb09ae11fa13fcdb7055a3cba119c2390bb20b1c3278973056208cc13f90ad1216126c49242c784c20ae60338035007201ac20e8423215a48fa158c23904c20a0449e8c4122ca207c84b918f0a520edc2974281806e00e432885af0a1109fe1798fcc84c300d401c864b0fba08e401b81c7127a242c857826112e616a44928645007200d497688f524e22362130c065006600e403583bd0db60fba12ec4e1210109661118ed284af058c12ad0a7125d094e2d286ac847300e4032803300d61b6436b8196846b412c2bf8486845f05e46f3422d9cba0ab474142018c6a108a0fec6190c4e108a0f9ce39234637720d7c3a5035d07163249140838716fc11a41afa5d60ef20cbc3ef0779058e2d485ad10ad04ee31d926e82270a0c99c41058b4a40aa07ec64d0b6903be185829b05fa500204ac049008a16742c8826c809b04441e3907e8017032411081af0e721cdc3bd8707067a002c04a4001808200f49068df71a2603f400081051986044c2d885b71c1601346f78e3502763804110886110b203bc2778e2d0766388a09dc0d7273d044e2df80fc820b000401e92c91a2501360fa838b0a3615a2000ce15008237dc01e8d1304ae380400080fd008237dc10d821f1bde16dc7054001807a344c0208df704ae380411e8001009a1d4c8e78cc281fb00f468980411bee48345f08bdf01fa01c4082825d04c2167c97a83b72195041601e8d1301fa01bc03880411bee48345f08105007a44dc6894105913e075c7ee808b811602ea07ec03d1a2601046fb920d17c203f408240ef81de17947004105816a008400f808901163f749b0836681fb00f468980411bee2f845ef843f016d03be2f080411bee00f4689825703e2035c14b80ef064e381a077c03d1a2601046fb920d17c22f7c077822f1c2a0a9c6f740ef84ae46e428e8e428163103c20b863681030aac6e040558a7617142d4865500aa1faa02dc82d054e48f202ac82d0592229c84b9264800f000c19c85950b0a0eec003808101e2057c058815d01de13ac272822d00060ce40af805505da30142c2861d0d62139c8da805b160e052c17e8b3681630204078800702be30040618b85020e02c2078c00306722c82077cffd17c902c601984eb09d2458a040c003067201462ca85850785001e06380c100a24b345ac800716ba104409d4007818e014400392cd00aa2df40608b59236a2d9402d8b710a1a02c40228ebb010102c600184e509ce00dc49584ef16c50206063805116be0144063800701822d64966808102e22db2040c25921b90146028807d80060ce48a6405189d6001c06084e7239e014412a8b9100fa2f540b88b8280fb2e440ba8b8080a303048e7805100b62e54001800700aa2e8c27584e5045a2e1c2778b890a1a0c9c5cc8ba30c4a1394273861d0d262e3433a8b3480a303048e7805b172a000c0038055174613ac272822d170e13bc01980bd09ce0e4c028808117121434496807c80a30e4c00180c1239e016c5ca832f000e01545d184eb09ca08b45c38033017a011c09c807903e22e2428680510f060cf2028c19900a24bba040c04900fb1d5c7db405b89ce13a46d54055872a266a003c3ad239e2e2a001c70d00b6001c00183ad076a03ba001c70d00fa105400185850b2a0f0402a800709ca13ac058808103b203c408287070e3602b40dc80fd213a4a9415e8be281e307640f581e7022502c6001805500fa016c05881c516f24a9c5b840b180b6000c2c2859507820a040b9870d00fa0e3c0588c9106d22f7a058d2a717ae4c245f8408180b601f400180810b0a16541e08055024a00b402183510dee0ddc07881c5020a1c1c38d80ad01fa2fec65693090161041602d807d00aa16142ca83c101e2071408881fd01fb1394273820081e31394273820116f9000e001805b00aa1c3403e838f076a03c41b48bd50842)) (q (ReplayFast.packedGroup 6 0x141c27a83e30a020f5c7cc83a50e4e141429883d307b212f40c4817302ea40c441486f10a9616c49ba8049008a34fc01d801900c244fc0db8d3b005e076c81d871d02ba02b467d454b92ae44e449945318a6212f42a545058292056c89f93750b62255c49988ad0a0a218a2a5c04b008a011c68183c71bbd14c60258045008e29cc71342b1856234c227ac5010a0e14c42a583e3074a1c9c89f81491f32011c26e86eb0b624dd41dd815b0672155427a893b10b61db445044f5a06220b484b84f5145a21aa2aac17702fe378227ac5a90c8240c44168829212e1bc427a82ad2161152e1f183a50e4e3e642a593750b621bac26ec3fd21c21374259454b80960114023815d02b636240b98cf28a6314041f180451aee12cc2018f991f52137437585b126ea057467c80450032018489f81b71aaa0ab469c452f823a47ea28ec6190c3e1142283c50107c623242838f9911ad141e7da8149227e226442585058616501a158c04b1516012c02280470a0a0f1c1588e268a0b012c02280471c560ac60bf8323056114061f183a52065015e1f1913500ae12ca26ec04b008e11b4331845089b304b4095867a80af100c025804700ae13263388450890f05749ba405780be018402e8063074a40cc83c845708da015c20491ad1235015e1d28fb5226a017c02e806100c616c49ba83bb069e104c83c80a90292215402b8fa30616501c491446588560afa1f1c4b107c611944628487080e1324025804702e6133e71483c71c59132600b8015008a011c689816d02ae3472245c17702ea344a243c04b0092011419583231ec2098c186887e88cb121c024804708ca011402388bf11ae126c6bf8e3302e605fc76283231ee1121e36f86dd090e122c3c388d30caa233c0308063119215bc913853b1f0d12860248045008e0c44167832704c5122e1858898890f0124023846587c21194203832306520b3a232c045008e12f4210cd7702e638b2203c04b008a3af469983c71d690fae25c8ebc87c712c4494890f11b60f8424d8f9912ed0f860258045165d0f7e16186368113433405c80b707de02242ec8f08877f078c1208012875b1994349437b87f6198c84c43598ce212c4225433d86ae4702179c07100de15b2163c50f0ab60f2215cc2cf22fe0b4a158cf5f1ac60f1c7b242af8c96107a140c5a30cb2116492b427f848a090c77c41c39a9634fc1208d62832f169c1038275044d03a617d8209053606b432285ab103e207440b90970e921d747df8a2d044e499c15782b305ee0df40f4812701d1044e3b990550f76208c24585730d5903f6118907b046d01ae69a82431cdd01a605783071acd01962c190b6806700cc032806b0562065a01cc64327f100de2d293a0806b05dc0bf8dd880671b5c01980370fea00e44378039006a25cc1808281127a06b401a803912e600dc8569441124a3b8c24d890a806b1b4401a40678c8a45c201ac0fd007224f436e896b0c7a1b7c4ad853b0b46044c44985c900d201ac2b7803500ce21bc99c826f064e17a43f9878509e60206040827e80cf044c032803700d2086c13a81ad052e3b5201cc0390b7a00e403382b906b20dec0e1803900ce09d436e82ee8387019c01c81c305731b7443241c386b20dec01c8067038601940898069052e00d401b81ad1b3e3b341548ecb063a0eb20e1c0fd0dba24d2033c0390ce6019a0b1c2a91b4d00e61bd86b3058e01941bd811300d200e414b8163006600dc99e81c28073058c01c8035006e367c76682a905ce3b2a0b1c16306f6254c1ac826f05e500e60b1837b12a60d640898065006600dc01c8069057209bc14b933d0386258c32a863f067a24e42dc85050a5222cc18483b3054e486a19ec16324260c2445941c382c60dec4a983590ba200cc01c81c312720f842d187ef0bd60f442df83be8573058c1bd895306b20ae4179c27507c50ae60b1835907be258c32a82b9067a1fba15cc3eb02c60dec4a983590ba217a417982b887d7058c1bd89530b4e0f8e99c886885e717a429482f287bf058c1bd895306b2174437383e10fde0f7c49c8649006e00e49be85070b4241821f0c3591f26461a1efc5a3124217ac1eb88d486f71b940b186df06b20dec4b18655076622ca1bdc6df06f6058c85243b38536472a1d6c30d1d9d0dee0b186df006600dc3fa886886b3044c0b18f9911190206153808085e700dc01c873285db0bf411cc30905e5058e15881630bc208e20d7c6550cf5058e0d782ed06f6212414090ad2882058c1ac437b806600dc99e91a886d317542aa42ed835e217c01b81c7125e16a427082ec86b32144848885285e7082c58c425785fe1ada0d7c2f30c8606bc12b433d9f26462a0d7d0ad1f62205c7c981af164e19547d888171f26044c8c5887485e7190c372825685db044c44285d10d2e00cc01c85bf1156082c18491850ee216041cd83c284af044c4429049115509567df8f93221508ce41687d5284107162e285e8838700dc01c81c48227095c119803500720bcc976811311e2197412a882d0faa0cf41ac8869041e429c4a985c50b46070c294852b05d9070e01980370bd209bc0e14359905a425c12b918f0a520edc4a4852b0dca254a19ec113046600e412b803525da23c432e8255105a1f543ef864b006e24e419e87330a12153c2e285290b06162c2d089490bd2) (ReplayFast.packedGroup 6 0x3ee227dc16d17f111061c48441027211fa037c06f182a326c25e8ca881ab04bc27a406f80de326c65184b9195102d6018910680df219464d84b7065613ec8fc868b195e050c2cd858f0b0e314430085e5064631fc34e80d500de02d40e48264816b1a7c51c830b13e501be0378c7f0c5e188c11e8245174202d400e936a8d3b166c2c7810f218e0c1c44340d598ea31fc628859b0b1e161c97e807916f608dc06a8223174209a4122897e89f71a7c2c785870d3a11ec1cb84fb0dd5219663a88650652318c1548bc290cb231c64d8187096e219419588c311920ca4317862305a21a7c2c785870c361a7446586010dd611b41d648cb83222142464c69f0c46163c2c3861b0d3a232430086eb065211c434948c98c5a188c1cb838b0895231e19183290c5e188c16948c38c5a188c09a8143089d22f60a78bf891671a7c35084ae90cb22cc432832318260b2c16180b091670c8c60a48658646219476241e1808200f469141df83be07840f581dd1de907860ef8eed03c23c120efc1df03da07a477948ab9d4235840b98e1a914b19b422848a18a760c6244fcdd11c7205cc68d4437886e05f40b8817b1a0510de0f9816f02da342a1efc43707bd08be449822f02da344a449ce3d045e34ca005cd251a4234d4691800b1a55223609386fc910b0d0c01448838b5a081c34a839f0ba6220c2c087b9103e42143039160910718443028ff48f1f0f5c2e3839f09360f243c793f890eb03046aa486f841e13942dc859e84af082412b48699f62207c3ef90970c86463c29480e910d2249c8248a4910fa0edc48a40e9903e425c074918e90d33ec440f9097231e1b5c36a84090a762464074486589723b023ccc0450f3121860cf81b490bf188431a841a90bb021c046826882830e540a0485ba44649ca117c16f045d216603993f290af34b473582431cf1214e0238049059d214602481f500f1212e0d081ba8e231c44425425984b2087c1128ce084b3096466d484d844a13bc408484b9dbe08846734849844233a2421c031005e00ac66a4825902a06f41438264904737540b98d1c8d4b0c344bc44858ae6181c35284849023263c7cc89d11022274c185881b233a2a1c4e786e51399206e1788828861f0c2c0a7830e90330ea41d580289023204436c89be90230c4c36b86d113a21b544e7863b10324e7440f87d51fca273440889a9133a50ac29989cb0bb649ac86a89b490231b5c36889d10daa273c31d8819139a11644084819931e1b444e886d5139e18ec36b8fe5139a126c4da83a5226a267434486c71352196422c84f90b8e0f5c40f881d10421f543e186f30bd619ec263826f1f752046a25899c8ffb07a438247e1898a206435647818c6e106c19c80028eab14ac8c744298cb23ffc3e191810a1e10a433b473f8536097213ec46d08d21022004c241018e07743a9827d00121d5439f81c085e30bf417846bb89ca192431b4647839a1ae435d87bb232916ee2dc84fe839b20bc35c882f0d761974417919d150e1f840e682ef096e40a435987fd0b9e19842738ac3152e1a7432385bb07f61e0431b47e1905e208424d9190839b20bc81887e10dbe20bc8148abf1fe607323f0c6df105e46743f086bb0b9e2b1a3f0c82f233a208424d87e0901b264c8c78a7a8fc340c435c86bb0c0615c43538ac68ab329f48c78994839b502435d4013839a15649c8400f8082003c00947dd84ea4c1a3ebc0a9267a44c23d6c3b5013e1dca3cfc1b10142106a3cec80b202a435a3cdc3fd28651e4e9d0814a877f00bc020929d077d03ae32f83570b9a0e7c1f98793079100ce01980ea8f3300cc5604519806614623cac03320a51e0e019944e8ef700cc810477580664fea3b9c03328051db60199348892300cc2484499806612623b3c03326a91d9601992f88ebf00cc7e14759806648e23abc03325191d0601991d88e7300cc8d7440580661012144c03305111cde01990828e6b00cc83447258066405a229c03308a51c6e01990108e2b00cc7e94029806600a203cc03300f11c4e48488f311ae0fdc4a547118446087c66b470f8d3e4e62386c5d7202a50e2385c5750af240043534703a00251b237bc5df0bb6075a36dc1df0e811ade32e89c485d70c1c17546b18c7a497221ac65108691abe34c8fa6816716ac05946918b5a1aba199c5910665183627589da8a63174430643f78b9a1f820edc2fb0a61004e0ed801287430fdc1d0468d8b8a229226ec31509b9000601f80008d0f12a4408464f86220a1c0e482628c9b182487b4629862a4ec20cec01f0339183e2db8d968bfb18fc9f745b58b224fda2b5c63f0c1d15a6337924c8ab719143eb454b861a40ba298c645256d141e34c93648a0b195490d45018cde206a27ac03123ad1376107882485e31bc47d6829b246215d417840a180660d3c2008453202e02841e14487a7ce42e487743e387f611b4157405780ae13741f1405780ae0f8c1d28487206624fa243c2b100ae3e644bb83e3009201141d2913f0e4e21cc0a488b9280e0c1418393d1112d0ac67cc86ea80af015c283850107c6012c024801900c213d41ec83d707a60e947cc87270a0a14c42a582b10972156c1e38e69227e06dc73181db07c60e94393804b0076011426e87110dd633cc2d884868ab705240228d2f021e0c2c343903085630114158454b80ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc20b81070c1a0ad4392804105b20cdc3b6807b001600d40048173084100267018e17198a37c47108df9044a002201ac53f129207d40c486fb0e0e025c4df895b09ea3302005c0411d52396c00583650462210c4a483bf098e00d40bf87cf02620de2005c00b19610efe7468e61199e213474d43798df61c1c04b8cc919960efc66742b5856a18dc2cb83788bdf12f46b1453d82ea05cc6af4535872e15bc02c80730a5d103e2548156881b00c4021840d081d10de5a883bc881f01942b3440d863a0ee636c83b887bb26d44d443b98bc20c4c19288a906590ebe010932e864b00c4160c16b03e710541de41258f7a0b047e34043882a05aa018c6d50bc2010c36c80310d8e1afc361812503e60806100929b1fc60b62100c14503f24afc32883250bda08041fd82b50e1d0c9632891dd07724e0a0f9c6d50db200c409281450a5e178420683270d7e010c34f80a5013e071c8f9843700921c541b782b503e6105c2078107133507ce3638325239e0d9443285ef119207cc07389c486cb34d41d78de8864b473c9bf853f0d8e0d9412d88650bde0c942f283dc86cb08b41b288c6886f178409286d90062010c363840d0fa60c9c36186bf04ca4b2421b815d01b914be1c490ce886f014c16c442182ea359a1eec98f055a383a1d7c17f1d4d0de61349022840305148b485ed0872149a0f9c8c903e507d629e85450a6a2cd20f9cd151ae214bc6b5412580621b1c09286bf0086057402982d283c34b2406e4125a39e00c436380dd913e07ca018c6d90086178421b815d03fa00c418e840d261a1b22018c043086e05740fe86d90bc200c419686c901ba160c2c88b510775014e31082008063010c21b815d03fa450c042869f0d8a1004211861d00620ebc054913512820862018c5e10db21b4436a83210d3a014c21b815d0086100421186510152021489a8157004606ec07285e10db21b4436a83210d3a41646fe81e1024a18bc2f281e910ea0e5c2b781f506f200c41ee84bd0dfa23646bf405388423af2018c0530062236467b487591c233fc49c8052880310041fe93a4886f21d418e843690eb21d4189832c90eb0c8421bd1cf086d1f4e2c593048aab19ac15c4437913e224a206c393240507860ae81e080a706343978719015a014a1dcc815284a3f8a1bcc03f12c5097e68685551c31094606783810e0900c601880cf06f1010601f804080871a7c19c8415081a0e3c20980030152029404f83b10772010c36386bf0d8618dc98881a5043209440a28715064e098c9f5816484a302a404f833900061a7c02186c32622104c20686bf0c6e069410c86c707720ec4196824f04a1096e066892480870e3c20686d500860514189892f0db211fa021c6d90085046e0678874808710540218125226a0d0c04f83b5069e104c1c7840d0daa178408d847f00e615bc1898f0b239e21949d280e502021c64397825b031a24e40b981771c3d096e06780c1031625246bc411b8672000c08d4043813e1a7c19c80030826103402186bf0c6e1b0c98886c7099a0d0c1dc838f0daa096c23f93d30ef2473c0f9425b834a105402f802901f205920f9c1f3086e345c0bf8dcc80871b641a1809f0672000c209840d0086046e334870f146a1db2021c343013e0294054834f08260e3c20684150daa178423f807300be046c0a2856f037a010c1969333052d08b647d892483c308b43e9404386423f8419c80030d3e1b1436093110c6e069410c825b0052097c02181e101ca25cc4a990590df9014e154805323b524c60b681751ca902fe06680be925f19a47858930824b049449749c59a1a179468a49319c1a1152317c9311c010d963178eb11bc236641b28ebe8c5f179431748fb81a223ea4dfccbf02da331c208895a936b07ac0f181e9133a3b72463cd911cee37644638e80935326740f2462f8c5e0dcc75b499f811e00a24cec1d9250e077a0f2c1e503da3b521bcc3790e09266e38d8636931f37b477588c71dd125ce6c885e51b3925ae73885e51d1525a618b82ce89df00bc277837d2545094634f859f04a20b3a021c3b51b323a1c1558e648083010c0208df492c7010401e8d0492b705d40b98cb50d8e32da4accd21054e349a4a9c3d11d560e041b992e71d6d08b611682a90556397a3e9c7d31b260a9c6c7469d8d3a4b222f7c5ef1a0e24c40ba86c71a8d25366e981751ca5252649084089287007c4a0c02302ad004600881568a7f151c29f85371669227e21b889f02ee05d4680493d83220fba49dc191032a2d4249ac9351a5924e66bb84bd1afd24d62aa8e9e926305cc6a6492f8256047c6c1492b8d3e0464478866b1fcd249682e90591a9124862998b1491a3234478e8f2091a312fc25d8f1e90cb23444328cf08bdf00d40b98dfe8bdb0e5c23f45718bde15c42f649158b4a18ec84349118b4a169c435490b8eca0cda3f0c49b0fc1240e85886412379099e10b90d304cd23ee0618d2c91eb15b45848078870b012c1c2807891e31a7c08c86c12445026e111809a91cb239425e84bf1f0923967c084bb1ef90d961bb8324866b4b9c1b28335084523860b98e3491b305cc6c548d582e6330a468c17302ee361a465c1751a2923260b981771c41231e1be8324918717841f7433f867e0462432c17519e91a7619683150dd518be6ce83251bd1166e2dc858f8c92) (ReplayFast.packedGroup 6 0x3d5a4e7cea51eda12ec7b842218442397a4e6c21514dd27167a88e95097e3d321f6c9c51d890f9e1f683e700f1267e4cf84bb097a3d2a4e5c211005127167bf84bf1f0526fe1fe84938966124a4dad1df075926a6325914887d726a41f58ec0935312ec25e8f7a8f6b0e7c3da940c933f3a4c25c8e90933b3a5c25d8f52933712f46af81731c3117d6699817f1bcd17c62f885f4932312f47b8498f86162acc8f144ef800613bc27a8c22913f0c2c44f497d8b6e497a4b9c003067202a4028496b8616256a4b1ca2d287a0aca4add1e31f5e4672044c0d9011117d62fa859e92a7250c1d780f3133d24be598892f139124962d68924928329d44c693c7148924e635c88291f5a1bc449c82f123c6271a49cd3fd14e924be31d892b8b5a0a6c492c2090de9240e481817502e6358a481ce1d02ee3442063c0cd018e33821efc38f07bd23ee0e482ce8ed341543b444858d5a121435548f18936232a470d1fd0c01232e80d901d0d55231e2d48810913f0c344f94893951a0c2451b4875951e0c1c51c48658b4a403412948619d8a38cc0b98d7e904717848fb41e7845e208c44941df83ce07b40ef8fe31d9512669e18498909b09d44cc48438eda0b4a381c5c50e0501361b9804c90334c7c74b422f829208ba3eec69926e51f4e2d48902861f126c18747cf8b4e1f723dfc5a5285510d6350843483cb07a40f2477d819a23ea3bac3a32469110e2b184428cdb19b465e42c78c7a46fa065c5cd058d0136065804c81df190c07740558c7e01523b3c66d0ee91bde0a5852b14fd1b6e1b288c9119516662c385988a9318eca3641bd933a06f21c0c3810a9113ce92084f28d3b19449154689a00e40240e246838256047c703462f902a447416845ed9d9239fc2f28ebc824b06cc09245bb92d63a1a067c0cf018235da2cbc0cd018235322c6cf131eb617947a745838182031c659453f9b7a36cc1538da48a6b1a14375452f90324cb2221c1b30b75110601690b2884748bc2f544218b46169c40844178352065a209c1b10a110cee19d8ec8881b18bc73f428d851e0a3400843df87260ef21eec14b12fa47944eb41f583ea1a0a1dfc8610b3d0ee688c80dc83eb07d46d482a71b3d07ce94b81f284b70bf44c6849b131508b62df82368333096c116400f8332003a101c2430db5070e0fd911c833f067c0e182031e310e260ba81771a110de66f2817f1a610cee4708d80864b35741e38f488557071c8198815066509fe3928885077d080e1238ef083eb1a0c15682a91d9506f61ee89b51d96079c782419f84fe070a05ec58922a1027e2c193ce81230e241b5408184124852018c19f037500260048329001200c40af841509b617840c884368087098c13480490b3a085410b83be806306f4236800909b6050c2f083230062419c29a93368063002426d81bd08d6010c1918091010200c440a82ce806317840c883ef0061020600480430122020440a8323059d02060de80090286136c021846d08d60c8c04880bd010205a4334809f00a70b3c02482d30eda0d0c029408183220c8c368832b02b6438c2f083ef010102f605e937e81034f4c1d7866906ce4bfc3618081242209a2040d06706f20ee40408ee71b820aac7974011a6260042048c00909b6010c0de832301225062092c651243102462f0846b03220fbc0ad90e30efa0ef41fd8413024a02420dec6d5037907c67078d5502fe3ce20dec00909b60c8c8fc838f2266010c0de81d782be0ef20ded1f9071e014c0fe82d2832717947ac4125a6fe049405ec4391e1502462aa82cf03e207bc11840438daa00240a184db008610f40fa92f301ea111434f802503264dfc35f86c705a2007401186c304d647e403b832b03ae02dc21e9309008e09a4944859d0ece12b2021c69f0012136c36a8441064602f40c88443228602e436485930b2216340488f0b008e050c23580790bc20fbc1958043037a0cea048c3fb008e105c20a815902be0cdc0488518808702f422186c90b22160c23581430bc2080c209804284071b242c6859107f61a7c91184230e1e3e2c1019131069e212a15dc9e1056f0bf44ca40bda3f249cc03b866b0ace008c07a86f705a100260048325017a002434f82b70cd60aec2b385910b1a02c40b280f3026e1a249d243bf8052114c19b43b9929214ec299899086f310241eb8ac71346280c8f58ab4817b002405e8325887a4c2415ad11902c907d634585ec837b1a2c00540bd862602f400485e10db206f423584430d92160c2c88042837b00240fa810725c500c60de80311b720aac76f41f58db202f40fe86c90b22160c00485e103ea11ac02142018e6e0cb20fad30102c906f601882a9054e368a040c081129204c41eb816385fa0c044c340818102058c76e40bd801202f419c80030826105409c869f1256110c9e99223274905162d29269008104c63df9317166d02f619c8003082604e434f86c107be23c2021c3c324060eea020c64328d900d60a58a5d149e03ac53440319db236c41568f288013178436a803100120ee433586d9062600d43618043040100d60fc8313064e010c2b38f0b0b06164c8b4823721d606f2005c3972071002601886d50d3e115c2f0840d099a1b1c35f86c307720b6c0a2852f064e0c941e8839308fe071c1fd804323e644441f791f71086017405e80d902d6)) (q (ReplayFast.packedGroup 6 0x18c030946496eb2dd46018121178d2dd608f812b179d2cd631d8b34919304ac4644b7388a6107a5b8c6a11fa12dbe25892290965022e045859e96db16bc92f48c9824204bc6f140e181c23f2a12ccd6711923a9a0cfc259033d2dae10b921e826b04d407a411982323c4259bcd531c1205e4725414788de051a0f1c1e903c63b5a0c9c67105a904660c98f4c81eb046401180f524c12b5e2af88148483090459b484d8caa494c33d473b909a27e21b8c5d104950d76331846d15ad0cbe19783710e760d724bec3fb08a10906120897c96d33bdc78382431aa52d9e33882b896cb030c0688d5490a3049c0908d848e73113402587388a3700841b340d981b23f2a179c8510a360bca5b1ceb90cea3afa5b0ce7b0cea3a025afcf3b1e4e19d47a04b5d9a4a179469a4b5b88e611c403c403f807e00f46844221999a0884739497d848a34f2425c84b034225f2512c5330a7628925acc37f1fd12d1e7a9842b1c292cde9428d44825304a46c240fd8b7e03f21dfd25103f616dc1df47e784121a6c3f34b358a664fe480587be8277413409d88090ae650c2592c52906a24dfc0a549f1898219dc1e8852913e12c861848769284d0db6048836c943f14a450f426184c24f9a58cd07310212c560e38a808ac319242b090fe8b3719242b0859b071e1a4a279c5a309e50fb61f983ec95af192c349436da0b60db250fd073146923661ab876b0fbe0f3c50f85d68d331a642e688d8958311dc26f479f8c9611dc0e3834f0f3d1c7e19c871e955b17741344a978c76190c5ab42298b4e09d410382289493440c9ad4a3582622d1a4a0c63b0ced23661ab84e307e6421456b89410f7202ac10287df11b209b24e7c1c7224a06c4050450f8b4a18ec299865728da245440f881d0fbe1f543e185110a1e179c9ad867703ba0d4c1ed812f1fd126760e98332929b052440940a18b7e0282152c7c30c7e168c29d82a504b9105e3a48416927316dc49c4941873e3feca1f4939869e194492f49318a76463a04ac3ab07520254014492f86ae032a470c29b0d6d23660df85d691ab42c435485ad102123463308649249d1d0606293028c630d3c3a041e59f5e2aca0efc1e503be3b740f18f0486df0dbc3188ea49087214c421485187164bdc42841df83d6077a0fcce4d1e7205ec707402d83f20b3a015c02d005632e2437c1f90369096e03a825a8c5718ac71d8ea102f6378a2afc86f041e4a7a2aec55f0aba01e22c4c5890b2218021b7c63106dd21866b28e5502f2387a42bc5b111c121261c88850849f03240618cb48347068c12782188f5f2924a2d47819cae12ec72c46338c6605c455646339caa05dc68e46318c6224c46ea463182e205b470f462ba2aa2532312c8d919f9020e04185f18c661874318862b0c4a1e02041cf9901050a3622991490051040666888d5196d02366b28e1f02e63a92041c4b3011a3a5c0418e4f051a0592046c101011a188a146d11902da3852080d38b0107023414684b313b6188c74b8c710292020c0808a7715ee2cac4e48ab1073e171c2d3840185360202080c6231d2e0524080864b080203b488c945d263d040631184090be20c2c4a040838c463d4c09685b1010643cc3d78d5b156202bc511408398ea0a2c2ec8f13011e020c0ab872f01ca041c38c81011b7d1ebe3d786e508110a364ed8943015216fc0b580ed02121c944429025152e0a32130c53b04c10de6481837927091ebe32a87af1271104e2dc84128bef17dc19646f5865a0b9c37545f18c4610242f886f48f5f0c3418589ec8ec30acc3b086a88deb24bc53b46238c460c048444623938e0bec53a45f18caa24e21c3c64305361bd212dc06d07dd02367cc808c843f087c77088491e1d023612d808d056908961128d7a84b702340b391cf04b50dbe71e817b1bcd096e0468ac103cd09664688857097a12e469782431cd908966ba84bf1a6102364ed8ac1011a089488c8a9c844b0fac2088860811b2c540b59119162a2b041f5899d044a276c04689cf0c46096c11182590bfe0c9c94992910dd60dbc1c38673146a12ec7448de71d6a3b2421581ed0f5d096e0a4825b193d096679184bb1cfd02365608b1513b608944ce816b16320c841f580ed0292250c0ab8725011a17c464f91f7036a096412dc25b1376265c4d789a507e60e7c8c4848c962b2b0458a4b19994612ec60a4b15876a0faa54ec0f32749188e66884bb19d908964ed80a922ae05ac3118ac10642037c88c89cf044a17d2311c0a902d603b454e8fa48c37186c31186929583276c2554abf8c4e106a559c309208522162df80bd1f4a0f0c109821111091fd614885b30fea08dc66e821103711006200841e953b084c0ab4a97871a0f0a468c8d11cfa2a5c73c485790ae234425d8efb048635ca54bc4b91cf52a2e1fe82ae846708cc5434a738616265a4ffc3011325227e0ea82ce90eb227c43a49d393fe274c25c84bb1d3d23964728ebf1d8e12e47614225920612ec524421f843e337c1128ed0843f088c10f8cd8949305d40bb8d0e946b3b040ba8e2e876b0ed4500c15d08390cde1c68387066d231e2d688c693ff274c7b184bd1d41276e25991348d4b274418583010d49274e7b58f65097e3a8a4e8c30b061a27da4e2c655246619e21f6c5c527ca12321f5c3eb07d91cfe34d873e933f267c4e2499d933a) (ReplayFast.packedGroup 6 0x3ec440f90971262132c49f42bf8cb2435c41486f11f52052415f88471f6222da15fc29b09f2204c086c4a1111d033e06786d90219047e474853311dd0436067810d023e22640238045057e0c4c04642bf860e4ccc43b411f86460ca4429410d819e043408f8b090096011415f8d6f1aee0f5c36b8bb506ae251215fc0450096011c267817302fe101c1918f60823f2c24025804511f2245c34388df06ae35bc057933310fd04360678f99009601141f0810d057e0024366804b008e11a4474410d9f32033c1f0811f008a012c0238457089a043447943e1823e01140258047099e0f841eb800908ca3dd21f0c11f1612012c02283e10936252c4ab83570d9a3dd425c82be823f1b2c08f88de88d319a497f411f9612245c022804b008e133c1cf83571ade05e493e87b90fbe202c294811f20e6244a08fcb09122e202c2768a8316f21b4c48d410d89362cba067c0571f32043426d8bb708d22ecc25b804b0076011402388f7106e133c0ca840709be2b04067811f08ae23bc31d8655164e20ac3e1867b0cee07b4294907311c6150438244699f3204345db804b008a011c26784690dd23e6408684db176e01140258047099e257c32184b7009200640308063032a1b9c20384df12de033c08f8457031a4414397894f0e3202b46e28415077a4c340548523127215ba26dc0450096011c5db8977099e015c5d988f308d30e7c0258045008e435c1f9882920321234117817909b61c8a086cf99021a44d4484442d86ae252a086c10d16ee11a402b410d80ae3e645db8695009601240228047226a243c41c88dd21ae197441584cf021a065426f840708ae11dc0678173120e2e746a08d6f0c76149421691d503361ffa5dec30b20612eee2db9374976f235c5db88c511b61ba44678bb9176622ea5dcd3e310521bc427c8898976f12dc02b4bb591d21a1c4804bb388d22dda5d8c5d51b9d2ebe88a86ac975b171ca1146bb88061a8433186ba8b1f16dc2c74bab8caa498c9454b819702052a5d4c16d10410efe1df81c6974f16a42968aa0974b2a3417d89dc9517020c0ac8a8a87b7173c05783da8a9702ec2a543b9877205922cac0af0ba645642ca824c926b44fc912838d015247dc948860f01f914f623c945885973ab46b481731c4502c616580b0819b04ac06687fc84bf24d429e825e97474cb4554c159083917a60f481ed0bd1252633892d50a3101a62b28949155229b40348a18973f41443544b9b81d248c25ccc671209e075421d85dd2492085c1b187670eda045c8cc4b6d8ca200a41a38b6c957f186455f4b9786ea422a37cc37f025e1be2393c727096102c616180b08abf08c404f80bd0abd2e562a382dd23d92e4e1c68088899f133c6894b9186920ef25c7c7371109051e0848146971b2ca422c82ee97170524199932c971311e423a8734970f053c1cf93468ea31d441e54b85815e261a5c1d11713dd2e06299852b14f92dfe5bf830105fa262a5bfca6905f626ea113c5ad16ea47a41134b77808e42fa1edc3cb0ed6310a1eac3db07aa41d213ec27d0e030d3c88644838b9a138c1cf869b0b5a082404087e70e02205c241869086bf153484d881506bd1dd61fd86510d3a0d3c2db907325060424886839700f210e405287750b320f0c1d385188f4f0c2c17e825505e2205c4148faa846b126c11a408ba26e022a261c6630c960fec31243f78a660fda0b6c7bb0de61e9c95484c302da10c25bac5ad0d512dc632e900f07e6409a5a3c77d26052c867d8909312612c1e7da815319de272e10989ca954318ec93644fb97c213ec60a4a6f8c420b42524c739219a4192520d0d7154127365a38f46936b0fec9bd49a9a7261fba4b9c65f125d000e0018b708117000c04543bf80060efa4a9c0031399216e0018a6e9097000c4a9482580064c8a19fc003067d099e00182669003000c42d408980060222387c0030e1d02c600180b0892b000c24a4519800614623cfc003269d1de60018778811f000c047478380063f3239cc003241110fe001843e8e43000c390471b8006488a347c0031f1518e600191768c6f000c400463380063f9a2cfc0030b3d189600186368c3b082c86f460389b21c122f8c1170e7116560ee905e8b0b180c9fc44f586160c344fa44eb9492195c27544ef8c4a366a275c5c327d113a61db814a89cf28f41838a9289cb000c4da44998caa19e21c3c3870c6638f40be8d32870f18cc7524257837e247a0dec30b148106de17e8386827b16fc3cf40f18ba22c8203ec63509310146310884a80670ffc4d4403180622092017c5b70f05003e2d68256800f00bc0074003800e000c19c85950b0a4aec07840078066000c19c84e509ce13ac0de80610092012c5bb8007160e305c4968f9112e606da003c1bd008e001c0198b770096012401d806100fa000c19c84e509ce13ac2748b7900a225cc09e81b5031213ba274c033037a2ddc023804517c605cc5d141bd80060ce4884871b020e03c203ec07d09ae17c20ddc05d00c60fba06ac0c901a9038e18088108067165400183390b0a0f0c019815f01e100ce2f886e7006601f407185ff16a100ce27284eb0376000c19c80f10be21a3c30e868b037a44240198b75000e000c27384e908da13d431c8c93256613ba0ddc97303751a3e34785f096fb197c6414b798812244c296891696ef))) (q (q (ReplayFast.packedGroup 6 0x6ec00c83d10096012400a8045008e23cc26886e90dce451c47488ef0b8a16949f388bb105a1f542f385290cea047c6fe88e7063a1cf42a5887880bb00641f4801080371b84008c19f008a011c00b80cf03761acc257810f0616018402f806300ba004443081e706360c7c075801b0dba19cc024830f029e23cc68e86b71c8237547228e49053a080a0cfc1bb021e033c00d86dd00320afc48488fd208e20a437884f912021b9400d410f81d6033c00d86dd002e06ec35984af043a227445b810f033d087600b889a833f126c10e40eb802e237c07581ba821b168c53c401b802e06ec35989db0376005c00d88ef0caa3e64479863b11be1acc00c83d111ba126c8958f9d098a05240c384ab07a9006e0dd801b01d7033c47c801907a2017403183ef118a0e7c8e98297122d006e067801b1f32259c0dd865d002e067c4838643225d033e00b81bb0d66276a00dc1bb002e1acc4ed84590376197400c83d1003613041b487c70f8a15dc2e885c520323e4c3f286b910f6240418282468037006c22c801700be006494a805d00c60fbc00b81bb0d66006402584ab1eee0a5c086401b88b200641e8849b1f32033c46b80eb052e252a00bc04b008e005c33892fe802f006402e8063002e0fbc36f83c7029206ec00d88d7116e2ef418588291f5a1b944b3895b21be194c435401b802e06ec35984b100361e9c087401b88061a8402580150036011c28e8948802f0f1c00b80150946055a1e3c019078e06ec359922909610f56022804703cd0f1e26b84d116ed0da659986b4857f01740258063057d0d56025804922bd0d4e21688d6843b012c0238e331ef210ac7c141bb8376087400c84d709a2012c023844d11ee1b844bb89cd05fa22e210ec21d0dca033a15fc36907dd08760dd801900ba018c10e894f07de0a5e02580490bf2155a10ec1bb12de24a410e86df12ee00642fc81bb20e624fc14b845708b223dc1fd867125a90a5e29685a90c76195c55089410936203c404890f212e1bc427890b111720ce417f922510e5087615881bb8db21b5c067419f920e0fcc477419982b24cb2086c8fd06ae22fa067c1bb003101fe188824680d30d3c837893880af12e43d74019821a01fc0678019043a015c0cc86c70daa102403489071146234a034cb09128e012c02280470952234c47783d706ae3d74712817f1ad9015e17786d500ad0066086807f019e087435186730dd61afc00c84ad033e246c0048068833f0064256842700be017403080630ce61a8c37588f51612067c22b8009128a2ed4839865709362e9c499419f895a19cc35186eb0d7e01a61fd92d480330e9499684a100be19cc03186a30dd612a423f913f0d8e1b0c00a80190432000c2db806100ba0a5c02f80630ce61bac47a8b09008a011c2aa82db0652067c48d862300d215ac42a419f809201140cf88e5144a221a123c049008a4f4210ec07f06a9043603f80cf057e0d4c1aa89230ce6017c02e8049008a018403189570dd62c2436388f5129608742998d791dfa3da4123810c86ab1b5c02b42bf857e0d4e03f86d100ad0afe4b386d5033108761eb88d68333015c03fc07f03321b843748956833301fc06782bf03321b9c26683e10dc214cc823882d0fbe012402388d7281e18fc47988a705b6064c338863525a901fe06782bf0332101c03f86e7043a1694823882b0f8620b43ea87df09aa133425b803b008a011c1a9863b281e1fdc9ad8533263220d41aa88c9207e2d1ca104353884e1b9c823882d0fbe234c4838a83222e24da10ed04710561e8c41687df0b96196c25b803b07e62ee41cf879d06ae503c8e9853716e210cc41e812307a901fe06782bf03321b9c20384d5099a01fc03082bf0a16033c0cc86e700c6101c2f0856d0b4a411c41587c3105a1f543ef865b09aa133425b803b008a011c22e863b0fee4d6c2999319119219dca10826f0efa08741ba84a3117620dc1e387fd16b9087601d8045107222fc1a987fd078e34d203fd047105a425c25b807f0c8623bc02580470a3a0fec873841b0e3e24da03fd0470b4a20ac3e1882d0faa1f7c2e5865b00760114023863b26b614cc98c82c9119240fc33b942104de1df403f935316b21f7410e8832880f0afc0cc86e9080d117648384a311dd101e2e5865b01de22b20ccc6e7019e0afc374819908ca142c36784a5094e259c4ab85330e25066636c80cf099a012c023819911ee0fec2644199819e0afc374896f0c76257c29986570b4a170c41f80610a16018c2b684d5099a12dc01d8045008e101c16d831d064e4a3c27591ed1c620d940cc81dd06aa117438244078942214c44b830523ca22e215fc6e90dce0afc4668b09080e236a232c6e112ed101e20386e111ad101e46988cf0b8a169416482fd11310afe37486e7019e0afc23284cd08d2101c3708486880f012c023894f080e23da243c469099e120425a804b008e14741fd910d114a0ce44a3848721ce24b2267c04b008e133c25183fb114a23f2267c5c711e623bc46e85a505920c0489f884e88d32c2425388e688cb1334025804711d22514203c3fb11490afe36c82bf12be435c41486f10dc2255c7d8886301521f5c1de834f1b8d0afe36c82bf12de435c41486f1080e16f44b384f9115d101e4338fb107c31b844b342bf819e1b64a2986e107fa44fc15f897710e6) (ReplayFast.packedGroup 6 0x19c42f84225a0e60d3c2db903307860e54901401b8036089221ac31b0869148640a852080a30fec328834f038e0144387416d9042196422c816c8adf082417f814f1f8208d417b87bb0c122084348456b829e468423ecfc1102e1ecc11a445b8c8e20a47d681cd0f76116a18dc3a5063611f47ec4567a232465c0b045218a4e0b34290455d8aba030c38b455d9a8a032465944a78b6e129a13ec65104f90a5e0548296869b19441a644fd80ee13f22abc63d1659134e1d1924281c3134c07042a58f0a0a922a5c47b08fa01121ddc5b1077514de5858a8d05d62b0a1a6c34d057e4f32297c30b061a00ea27ec651069a13f439945238c3e18b431a862707f6200416944f58c3229ba273c4f509cd147670a8e4f02f63cfa28cc3130acd08c605482310fae4e041c6805e878f02a41e341ffa0fa1f8a03cc1ff00f111566e18d8d02f6362a227c3fb089e115423583668a1f1e845ba44f3903e20b42c287ea89e314ac49744eb8a7606b427944db860e0e7c0a793b90c22181430586130af9135e19c8a2c8037006c6b984bd1a5d135678386c71e25133e9ef830b0ed1132634c814a86d317349a8820511b100ee26489ef00760f844f6836913f212944f484590cb2279ca1686d713e5132626489eb094a00ec339911689930da44fc84a513d200ec1f089ed08b2196436889f7027614a4264907313dd132624d8ba928890da601d863f094a27a41f089ed08b20da44f5927913ee1b7c4f991ad0f0e27ba1b4c4c906d227ca264c3e113da12944f4803b08b219cc8d68b8286d31b7c1b489f6890b126c242447588ea0112253c0eb261e4dd41a584a1814a01121f0c6d90dd21b844fc89f713e6169401d863f094a27a432c93e700aa171441589ef05921f0c1f0830112f110ce4f389f3007612844f68b27105a1f549a189ef08661e1c4fb44a588663e644fb44a188661b844fb4433894227b421989f30b4a00ec31d84a513d6126c353881f102e1f547c993e713f2279c24d863b0f1e2cd459287be894b0fec25089ed007610cc4f9863b271227e44f3865527ce20b441587d50f864d0c89289ee894300ec250843313e6439c02a89ee89431b644fc443388661ba44f6443388661b5c4fc43d987b243c2219c03b0c7619541b489eb225e0fc425089ef0866507441544a186d227ac2d4909113cd0da621988290de23ec41b48978886700ec59389e686d30da48ae403b93ea1b9c4fa86dd13ee1b544fc89ed086627cc01d8a8710521bc47d8803912f2126c20289ea80771b544fc82e70cca0c1432586dd13ee16942e289ed13ce0f5c84889eb0d4218dc319829f0c8612840a5865b0f4a49dc01d89ef0d4a09bc0dd44a187fa1b5413f810f02aa01fc2598363048d10ce37289f483cb079421944918c3219fa243c3d126a511fe99a816688d3178420244659ece2644752402d83de00b222ec65b01dd003e185800e813f063c04f445ba72a1854185915a88a70c2c6f5444d8c7e195457940c7818e39fc0648cd0867f04e419f44338ba2452a1d9c2fb076510b638d868e8277126c31d813a8847082c0db4407825a466a008c01115151016008893487df00445cc43e980221dd21f3c01117110f8600889ce87ab00445b643c780222e3a1b4c011160d0d5600889ca86a700445b9431f80222d6a09ec01102790c6e0088630857f00442ae428d80220a32041c01101050a7600883e6852f004444242898022212a03ec01100f909fe008852e848f004413f420180220802121c0110f59028600880a0845f004428c421d80221e52017c011005d080e008877a83770044307419f80221dca08fc0110ed9043e008849081d700443af40cf80221d6204fc01125f901fe008875680f3004481e406380221012030c0110511017e008873680bb004439a404b80221c92024c01108a5011e0088fde805300440144045802201e200dc4bb097234b200ccf6d097e3d9a00bd26925f500562e3850e8023006c00a8019002201fc4ab40118032005400881950376012402280470096091c13180dd115a0a0c0a4830b10c61fb482a8831002d012e1888014802f06ec00b865d0d7100660dd80170cba00641e8805d007609bc025405d802a006c8ab89108097005402480450622098a01dc5c50845005600d81bb002a223ca04801b00ba255c0318019002e235c0dd830d287220b43b5874f07a2012c0248061116e082c8c9914f015e45644358909079a09bc054922506a608c404f852306aa478200ac01100320fa40dd80170cba00440ca8019002a0114023805f1076221c46784d10dce435c177882b0c761f0c2a59147045e02bc18e832108b635346a8878d0376005c32e8011096e00ec02284d90b2e1ff202fc1bb0b4a171400c83d1002e19743f5882d0faa179c2f580110dce017c46988770a6609d406788cc80bf0044373801909a206ec2d285c507a2005c32e87eb105a1f542f587df00be09d406780eb128e423416440eb802e012c02283570bae090c6b740cf80221b9c00c81bb0b4a17141e880170cba1fac41687d50bce14a42f5826f009601242918593019e3e9443340cf837616942e2801907a2005c32e87eb105a1f542f385290bd609bc29d8fa51631017e00886e7003206ec2d285c507a2005c32e87eb105a1f542f38529111614ec8398880802f006c0088195002e)) (q (ReplayFast.packedGroup 6 0x89c3ea81a9175a071c55a4423860e478c3b8874f273620ca1f6c5c5001d0c26418830907da2ba452d800f07da2ba42e78a98861326b41f68ae9090a296c418830905de169427c8239102e282c7c993ab208e2b7a184ca5b07da2ba44188643090a0c2456e85a90472282c188920e86130fb45748a5b08460c248ab8a0a8847296c1f68ae910620a6c2428deb0cb650dc56f43ed94b620c41f681490dae0bbc2d286cb1512108c50546cb90621b5c17785a507da052452d8507841206da242ca5b05fa20c21f6ca5b106223b44758fb5159e0f8424d86d705de1694918881f102e20843b587d50f661bcc0f58a9887c31b64204435f8ca20d7a174d0190de2121215fc04b0785016e02d89c484ff0a8413f4125831e06441a682bf024a0112166c0a31e490a96891834700fd038e37386e90db20f940718a9313321dcc5478fb11642207c54087df0faa439c3289073269a297c2948a51059a1f3ca07878881c70f9437386e901c6264c17787351f62195440b8f93277a292a130cb271495038e37380e30ffe0f944ca8fb1102e3e4c40f909727c6296c8738a7d0ab247ac3aa852907c1038e1f286e90db20654071870504c21c142d3863f0caa17149f3882d1056425c3ea87c312621b2c09442618996098409440e3854a0f9437482e9111e132c02a80e285d316942e282c8854b0f9415282e887cb0654054931b0212041c1e383e517210ba61f682e900aa20421f6d0e705d22622152c4810c76169432a85c50db2065421393e307e620b441587d50f860fb405482a50a0e41ca152c5c50b4a0b2432a8697054a038a1f6d3e310560fcc32a8697032a05ac0b38109029200bc1f6839f054a291a21bd24502510ba62d285c505d1105639282fd14d5045e012801d022e210a0f9c191032a07cc0af84150dca10da2b7c49b0add07ce0af81f280f301e4424826284cf17642d78266913b4324871932c913710540414741807a1d0244cc17f02fa375a2decf990b7914de7cc85368a6b3e6429a48979f322e92449cf991719223e7cc8b7e91173e6454b48879f3228d2442cf99143d22067cc89d090ff3e6453946f59f321bd2311cf990c4521ee7cc88928def3e6437b43dd9f320f7201acf99006904c67cc813085773e6415d48799f32327a43bcf99217921ce7cc90c490d73e6486048679f322582431cf9912c921867cc8b1a90ab3e644ba48539f322542427cf991685212e7cc8970908f3e6450a483f9f3228c241ecf99141920ee7cc8a4e90733e6454d48379f322cfa41acf9913c120ce7cc8ac690633e6457347ff9f322a423fecf9916511fde7cc8af48fdb3e6452e47eb9f3222d23f2cf9911611f767cc8b0e8faf3e6453447c79f322b423e2cf9916451eee7cc8b308f5b3e6453a47a59f322b623d0cf9916951e767cc8a3a8f2b3e645ab478f9f322aba3c3cf9914411df67cc8a048ef73e6451f47759f322baa3b9cf9915291db67cc8b4e8ed33e6457147659f322cea3afcf9915851d667cc8a368eaf3e64565473d9f322d5239bcf9913c91cd67cc8a8c8e673e6455247259f322c4a391cf9916151c7e7cc89548e373e644c147199f3226ea38bcf99135d1c4e7cc89a48e1f3e644e347059f32265a375cf9913ad1b867cc89dc8dbf3e6457f46dd9f3228a2369cf99156d04a67cc8a7e8247048c708811d1b75048e09181288da34cec1c3453f853e4d7a19fc43d067d0ab6156853e8d9f44d41f491168d9b126c31d865908b22ea49fc46cba0e6439c283c529096a4db211fc49b27f2207c3ea876b0b4a0f5c7fa823f0c22141a290c6510a411ade38d92e28cff177c133440b82923fda08fc59d0b220eac1d493c1023e02542058624827304e433f46b386363e5a356c49505420a7c13f444188820c620e1c1c720e610d4a0f81c28d4b0f5c11946a3835a425c3a4918f032e14a41db803a8d3348741704691823e1252322c155023d11060d685ab0c8a082417d829b0ee21dbc84b87490eba28b4861926700ce0acc1be81e90881015e12f89d300ae0de230bc3f30cb2138c30b833c8a43071c9a6852089d314a429684e88d1f06b43c2875d12c5150e2a1854111191a1e18b933280b30e4402c467f8cca2092329c5c51352179a2c9c5931d0518de294853307c118c6a05925503a21d921f0c4e907c118b608480ea89970e9426582248c4f0c2c30fc14f11c1182654192e10ea9181e32c83f32682504a087c635053e03e40874475a8263ef448e42038152059c0b4832b020e0a5a024c049040604240838651005201241a3841b250611d2031c02900c6242a089c6ab0d5a181c304857502260bda30cc6710f3d184e5b18e868c1f3cb43638f268af71ecc1f994130af61bfa120c24116d10d96a34836502ee3572305d33b0771005e2d280168c0b178488745f181fe076a262c0af1495130614d893104120bec9eb43178cce1a7c18b843b03aa0edc92c896909ea48ec319800c880f443404141eb8b4a0e7c2e387bf07ae2eb4a1f83cb0792130426281eb01860ddc20345d787f61c3a21fc81d105644a212dc5e104b5099e10b8267087e09a22e6c29f279116f651f80af1595161e8e782628abf083c11b85870abd0ab65a98edb055a3caa2cbcf571b960aa479a4593a6ee3a4a2c2c46f08d6017200cc0191d4915f679e8e1302fe35622bbc01d0046) (ReplayFast.packedGroup 6 0x4ca024c75f0db21cf437382ef0caa069439193bd10523eb480c882d0fbe1cd46ca8b870eb2225c9d582830abe01247cd8587278a1d92099c5310265069602e81e1094606940d98758834b01740ff81a50e7a07843af85cf09461cd40a384cf0dc1051e1888283028e157a0ffc05d03c2128c0d28ff683c343a402e41b38e6a0a6c0d2873d081607920d2d38900b9058614d869b0c7e181a099c7b50ebd01760d2873d02661d643b4865d0e6a05840df805d0d790696099875906261d7c05786d90ed21b5444987fd0e6a07fc183809b04d62d4405c822682c3058439e83130cd6069416c82d1084a44641948164834b1cd431083130db21ff43b4875f0daa224c34f81330eb207fc0578307013609ac5a8838f017234a44cd890282c305843b481330eb21cd443d865d27660a6c4098149105a1dac2e8861f0e464cb41cd916f0ebd05867cd866f0e6a04cc3ac830d0ed2197414d861f10262e2c39141338ed20c44099873d0cba1cd41858161034a3e6c9d586e1225a4f7a0d2c30b205220a47d693df0dc20a0c0d1c5870abd0586099873d0e6a0c2c3b481bf03aa3e6c386875e828f056c37a413386221da433586d50db20bbc44986590c7e1cd434d829b02661c8c2bd88070cf619dc16d85290b9a0edc4439157127104ce18886d90daa177c31481331f3610ec0ea92050d0e15a4013d2e70042009c310925f0b164102099c75f0ed2224c17786b10d9e1d9206fc149137d0176057875e808f3a5c6ad81771e7d006632a865d0611000e14582930642037c00c836100060c9c5b34003864e0c8437485fb065649fc00c800301be1b5c2c2828b02ce4b241c3844907320ec4393401980060cac02e80190266059200cc05d05260a5400c804700060c84145832b03c2058200cc0df0656051a001c28b052a43f419383590dd20c8406f86d70b0a0a44145832b24fe0f9c0aa81b3064217ec2f9832b0bee49fc148828b0dca102431185930032111c0018219034606941684019803205dc6ad43e7864217cc19585f70dd21b5c14883e70962188c20b881887cf1ba436b84b106420cac93f80df0b0a0faa1acc6d70bfe0d641f341b393a606cc4cf435981be16142fd86e907f6042402e839908320d041ac86450c310f9e06f858507ce25f406f8585083a0d2408a805c87cf037c2c291fe81bf0c841fa86d707ce0a44145832b056a104c06f84b3103206cc046441386560fd419086d707ce26fc20942b5a6020ad220bc623070e31d414440198032188c79f441389561b421fac32b0dae1ba404142f995660be4104871a87db20646fe82a909dd0f7e2958860877705641f14337866e4a421aac35504590e4e2f082b0871f19ac35b4385825604bc760431ba1e61b42170ce151e7e05d474b41cb9c1a072c1c241f3918e1a9a0ecc84f035a1cda0bdc5ad02730b5c52541358386235208ec31b0955032658f8aab0ffa270c57886570c760a6c24140ad94d6126c3b9409b832a04d4259819502860e3c8fc8329032201140ec864b0ce607cc1c98139013636fc7968e1510a21a64056409b832a07cc1c791f90286064402281d90ce60c8c1958329019236d46d78d8b023a0b843b1907d013632ec0ad845481930c8c195832905523cc47038f03015a1c74384809b19c6056c0bd8e488137032404d4393978631d41548c62871f04d40ca847b05620e3c1c98397065616241dd4135826a065436a91f8826b04d40ad83de826b0ca419181f3071e444c03b81fd07da177c09a855487db065419181f3071e3ed40fe84ad0d9109f638b82fd131108de3f682fb0e2d0476090811d1b6906ce2978878814719bc28f409d8f2a1ba41778a93013a00dc51e409d95261e5437482ef09f2205c17e829b0c86169434a896d22ae278c10480e9124a2d0404e87b1169a19bc2ee84b704fa148204ec14907364cb4588839f15910126141820f0b72436411b81b10366028c04e804885ff0bfc49241ed87ea499c0f640118022124a1dfc18f032201121c0c4cd23850df6250802e85434884925921f03aa0a8410b8766857701fc7d4425189b209420a6c381057502de0a680b686e305b48d042a3882e1dc2124c69f0c721a1c1df83b6845338243638e14844f34a42f78d5e83ff08f49d687d921e6469c31541dda16243ec2ab40a7814e0112082c651069e104c050841a81a3169434a86570a66170c31f928b123e041434486530a0a2eac41581dd0972034416f82a308522d620f6c1ad0f0a1d748c78a2d00ce0acc0f6837d111906ae12483ed0b4e06ac3ca93a1152506ae0d5830d230e20b43a79193106506ae1868301040e172413a85a71f62190c8f5881f2242089c3a4874f0faa196c0d5822906e21f3c0ff85ea87db00ec1248a3d07da1e72124c5a70db21024124879d0602010440f88170ed61ecc7df803b0412478c0db8149046a05f45098a030b8e0f5c1e5839b26590926124838185f60c043ff4249840e172413a85a7090a142c36581ad0356108c020881f0e921d3c3ea82290f9e17ac29483810f7a1f8c0df907d02220922211c4230ffd07fe08881ff07011b2e36c82750812169c0cb87490e96207c3fc8fb1175a20ca242c48504ea1b6420485a70ffe010440f87d5175a2932242c6d908121784242830723c61dc43ea88850f9d121610382750b4e13e432191eb103e)))) (q (q (q (ReplayFast.packedGroup 6 0xb9c24a864b0d5a11b47f782af053e217c08785290212056403f83390722123c37a8347066e08040d2899f0fa62c5a064d389009206cc5478643028e032441486f1080a069409a4147a71219c420186a100920b9c32586ad08da0abc2e6811f028e056403f81a5133e0cdc37a41b3a712012409f864305360ac43568149028e0bfc4ef417b947210cc02487a7147104160828a65161a04fe3d38048820b012453282fd027e205c7df88ff27c2284431489b701d20412017c02f03662b340248a6505fa05ec09f88171f7e07749f08a1083bb1b6457880490c860bbc17e813f103a1f0c826852908b20edc58181dd020905ee0248a6505fa2b340bd8b0c83672b3402486d5161a299417e817b827e205c7c98a40827f0124858810580162bea048c00b162d00be01780490dce0bbc04880c910521bc408283e503490416024863b07ca012400588d481930bbc8ce830b04c10246024879b0dce03245628a3901c60c4454782fd0122002c5728b4906ae012454782fd167a15948558f4881232d241b68f891c1a48041b580910ca24cb40388075083a2cf444e919702b242ac1b240e3862210ec1db802724b2295c44f838b22320cd2064c23d0f36012437382ef0c7621d40648655234a20a4378804900160f940d288d48193012407193a100163e5a017c049005e29c406487a7165503260248ad507fa29c417e829b0c86246433586d505de2aac0648a1d0c52270c4928fb101d2052458b8651043903260248307041602bc2e991850ee21d3c3b5824d037e032458f85db0a4e0d449d08573079d03263ef880b0a5241cc95c402f805e032401786d505de1164024866b020a292c7da800b14f61ac40a585db0d0e00ec87984c5080a06944c994611a6d041601786d505de012431d8105027b0a6c0248fb50016052417f8405009225fc46393a0820b012417e829b005e0c4c36a82ef0c761a542ef86291f6a0e9400582490292235446382ff036e207c4ea89a10afe0da2064c0490daa0bbc31d8a590536032450480491f6a455c0a482ff1355032602493a10b52002c56d402f805e012443a80c9151e28e48f286b30d9e3e5a064c0490f4e00ec053d1f5014310144c9402f809200bc57287a714b100be0248643137e05240a381a5005e2a3c49589de805f01240d286430f4e19740bd8992804f4eac902843b03aa15a42ee8026801700bc005805d838e06c4050869c801700bc09981c720e607ec1a7805d03fa107423b8479001603ac155405da0e6071c0fd802f069e017420e83970016152c05283bd127a05aa02ec133005e01742c8822480bb0d3c0fe8520805f41cc064802f072e0412017c1c7019206c483981fb069e194402e80a1083604fc053802e80bb0174064c133027a071c83981fb102a06cc064856d0cde0ccc11240c9836641cc099813d222e0bbc1a78049072e0e542a883bd02be06944cf80c914e106ce0e39073009204f4177863b01fe04cc29481a903c201d42a8802f012606940d985ad16ea207c40b87490fbe3e4c115820914b21b6410c41b3809206940d9899283c3071c83981fb069e15b40f08abf027e0df20f0c1c720e607ec31682aa827b078409e805d820e071c0d8805c8433012410c8ac516fa2aea10cc80b21ae2d220f0d037026641cc2948049034a07840a58a591326292c40586430a1d078681b80ff026641cc29481c7035201240d985ad01fe071c0d4864305361d820d9c04913aa26844d5864305360acc83b880a834b0bf44ff41438ca211b4380405d80960892024c05d009204ce1fd86510b6e071c839834f0e0207ec1cb846f008a02941e18599074e0e8c11740498eca1cd402487fd034a1c8c429871f02861cf409987590e561d7a099c3150265050e0a18759062204ca0a1c1a50e461cd40a7829b03c904ce39a814306160c1c39e8759026618a444b4133834a1c8c02e873502860c2c39e8671060e1d648a1814f02664ec414d86e104120bdc3b8909707d21d9418b8887231d050e02487fd034a0174429871f0366050c10c8f3f03c21d7c49d843d08720ca40c3832b0452183c29b8f371e723c1c0f4812106e60f6210cc735034a1c8c6ca873c83c306cc0a181e1034a1c8c39a814f239e392c043847e83c3017479f843d28d1050e0d980490286086412788a900ba01243fe81e10ebd093e10c814321ca4cea10cc143036601243fe81a500ba1d7c10c81e1044f473c23f808702cd086602481a516a2029423f801d052e225a0f0c465087a10e412f8379097a3a720a1c1b3028601241948187034a04cc02e8191056219a429b846b0eb201148a1843d11f506ce0d287230e6a053c09982ef00921ff4429871f056206cc0c3832b065214dc3ac81e122ae225a0f0ce4b1e761354307815b0dde118422f81e9049e43c20d9c0490ffa06cc79d8e8d09763cf20d9c1a50e46012409982b10ebe0e7c17787350ffa214c38f81b308c2117c44b821b27621d641058537015e174c25f87510b2906ce0248133056206943918735029e394c1d781b3034a1c8c39a814f1ca6017433481e128ba438ca2f80fb01f201c40ffd35908a1078626e889683671d7c39a875921e64eb2099c6d50e7a1cd40d2872300ba3654236864b07c6443444b810702120d241e340498db21cf437382ef0e6a19540d2872300920c141888759029e) (ReplayFast.packedGroup 6 0x1b0c04742138b8e0e7c2d084db0f0e20fc1eb85330bce1fbc2df87e70e3506c61ca82ee819719a48a180b9075e113c0798157010a032c00489b4819738346d583c50a3102e61fd86d90cd2002422583510196347405c80bb00e2146a065c0af045a20fc1eb85330cae032a045c6d9095a2b840bd814f0db212b4086869f04264ccc0d8830709b602bc72a85a11a3a1b1404542138db212b4999810d02f61b6425680090d3e06c4879830709b60bac05785a1030e35f46b286c50d82084c3bc82890cea1944135833a836320f41fb883e82f70024086817b029e21cc0d8877d0c521c4c260810f0da506c60a785c9060e082c30e87710faa043c36985a311424ea429d85e7057e1c4a0bdc8390012043436c878f095a0c4c22c93331eda0c1c3be414587ae171c3b587d50792449ca15410d87c20d8c0868a6711462932086c36304a605ec33483630b4a241455185c707ae48c417e8037028a207c50985290faa177c8398bad15fa09bc074810d13722c1410781b1200505ee1b184070826102420b849b0612169418f88170f6605ec954441786c6169453384172742284a20bd157080d104e1f2840786c6101c209899507c2094e0a7849b05fa094a209c309080e0d8c2d281ab0bbe104c36c840909360c542568a4d1e161322209c5a5029e141a203c9b903561b649d3436386c61f743ff88330db210248ab840686c7104c1b186d90cce450c25683630cce450c1f4842488271b6420991570fba1e841ec84090ffe20d42d38833073e50ac3f387ee882710243ee87ff1066101e3ce836310c6219c395805d106d101651e91e515250e2632186aa863f190c35342878f5e22aa06ec67d080a1892046c0dd01190126261864b009109662bf870b097a0f6a116c787015e1e3a109c31d264902c605886831d11037624585f481af084c36880d7067e10f445940d78da203747f880d70daa12cc143831e8427084c236930084270024872846d09660232108c2110daa0e22108c0a9065608b41018211042609621c4c3e50c9602a40b58109020e0f1c23d8349080d0e161f283fd1f52054c04c42bf87364d720d8cfe3082d017605485bf00ba071c1a7810703620afa095c5c30a66005a093c94310dd0486a348389082502c60958121070a049c60a8de70162366a215cf3f1c2a05fc6ad4413a4ea376a044c395011105e67028e4702f2353a1f5c4450859094e23e8252833b000c188819c81cf039c21584b9172d0d8e0d58834866b1cdc13a877a824b000c092832c85270d8c03f4099a27e48941c68099052d027e22185b90b360a0c196809f22f5067610786a1066a0aac1cb829307d6097c8e7819d023e454c20943318cca1ab4236910d00fe0cc44be41fd8cca06fc40185130a520af430d84e481c717840fe400b8bc2038a001c0030015099e133800a86bf0d7c0054125824a002a166c2cd001510ce5d8800a80b3178402c44258bc21a1a211c5e1099508962f08224882f178453143178bc20c5a050c0a10015104e9e5800a880b178429a43ffa6f2002a1eac3d500150fd681a800a87d7292400540e18bc2038206cc5e101b10f9e4f8800a87b3178444242f38bc20bca1e7c85700150ec64a9800a874f216c00543a3a5d2002a1cbd06300150e3e3fa800a853b0a7400543878bc22d421bcc5e11f3d0dce2f0885886e3178480240138026002a1b6d39100150da6336800a86cb4cac0054361a2ba002a1acd20f00150d5e994800a86a717842da4285850a002a1a6c6d700150d1e9b8800a866f1e0c00543358e72002a199c5e122210bbe2f0856c85b3153400542d18dca002a158c6e300150abe2fc800a8557176400542958baa002a149c5b300150a462d8800a851716bc005426b8bc21592130c6e90015097e300800a84b3192c0ac83e301360d4a127c3d713f5092624d864684531c6c49c918f0db9086650083bc83fb13dc02c41e19e7a384c2be81750dde3a520eec6db04b106967808dfb02fe350a0a3c3d7079504fe0ac889a827b0c2c23a4139893615aa08bc30b08b500be10a802e821f194438041058d3e19fa064c671022d01f6087807c814301d41a6409187fe134a024c63509c900be00f93c0801704e4082802f001604f454788171f7e3e5451c8105151e257402480a122ae03a44ef400b805e0124048813f0122002c0648147102e1ecc40f9097005e012436a8a4b05de12240a482031326203444184e90075051e09c804921620322048c139005e01240a3849b034a42c436c8090834b1b6409c802f102e3efc7ca8049028e126c48c8a1d0016455c58b80e91385051e017814f0272012408988170f663efc24482350db22aaa09cc04905fa04145478049005e04e409fc49b0db229c209cc0490272455c0d24139807600bc0248a4b073e220c06489932272404c1014105827e00bc0248643027229c424d927914b204140a384a50367461c3e5817b8292080a0a3d157020b00bc024813f027229c40829091149504e6024813f0c861b9c177865507ca04140d28138827b012485880a0820b012400588c68193002c53d40a789360bf41b840a180162cf2017c02f020a47bc9c4804901420c440bd80a70c8604f2053c049014e2a3a050d389009206cc0a382ef0c86032443a813d151e46ec22680a08367012459587a714e1051e02493890806)) (q (ReplayFast.packedGroup 6 0x6440c78195030e1a7c8d390c9264e08f410b8105003a01ec132801f09520434010810b087a00341f58ad703aa0724022808907a219441358349073102268e780891e1a3ca467381e90e221d4a044d1cf015602245c985b703be022c0988f2f1e2a3d0c7aa8f4901aa33aa045c5490256207c40b814b0faa1ca40c0814f153e2bbc034d34315f10086010801f0322012c87186bf031e065400d806903f2208c3cc80d908a101a600f832b00961b0c8d39327042e09948e781910d7e063c1e8800912fa072c1de402187f6007e993801f0042064402586bf0652063c0ca80b7095a0aec31a82d280970c8c0c881950096057c1a985188097006c1948f0b0daa0cac0c781950d3e012c33593330a3201a4412927301ea13d401180771046145c2c640699e1600244da8e0d0839012e00d842b0dde147200dc01b00961e6c234404b80361a7c012c3e5015216fc012832b051e0d4c101808f08fd0096054805d01fa208c9a9401b8162006c02586d5004a006c0a68051890212dc334817b0b8e0f5c045800700a201a2045c63f0e0a13ac0288128804b006c012804ba712223a012c0c70c7643540b1401b811a02c436a814d08b2012c045801b24e6009401180f70d9a0aec447408b8116006e04680b10daa053422c804b2232006c54e80be8037446425b800900ae05940b58313232e473c12d801b13a605dc75c404b8162012c063c6d50299012e18980e5018e0ca404680090d3e19ac24882d30a461b34319841f053e223c0258198818f03940468009050e18ac08086cd018e223a072c009011618ac14384b701ca0406999831a811702340ca86230daa053422c865901161c1431f832306520cac0c380090d3e19ac0808873111e0fcc09f810b2232200421884f50f461e2c40a87c9100e07d426385e5209904fe382849105a60b3c3198299053e2054163821f025216dc121850882030e9437682d3059e18d440a8fa902b6087a045c66b0daa05341918329032a188c04682fb01160e94376849105a60b3c31a829f102a0402045c6d50116223a080c21d00fe1c4c94082811021039606384ac811b023411b40c78822084a05fc3130c1502c636c8622811b0c0413e400582b605640ab855d0056039400281e30dfa368487a40879e7638440bf8d5680df2cdc0bc867511323572000c0090552000426684ae8003026c1578087063a0c84058800118c631d46288c1517c213ec0f481731742473c879841116f608f40378223017d000604d8087063a0aa400482af01620c8422b822700020e4c8a382c103ce05741f64001813637f420681e903ce1b9c33e86850d161c8419d93a3103210340f38001018e04040b58223027e481c1654087855e0aa404d836f011a021c8e7847e855f026c15a42ad8a7e06d2154c00913b6133489a42a58c6e1eb2146d00f0fd90a2641d87ed0f5a052c1eb865f09e210dc4b94285a4f6494434941fb8ac2071c839834f03f614f41be427f9f6a00cc0aa869084db16949f182c90611097e3b880ff212e135c20e4113829e126c23e811284a70c3c217424f8c32183413f40a185ca0c441078285059a028438a422d87f61944350815302aa18341ea41458bba0512013c311004d047e338811e8453192420186a10c1a11b415286ac841b0c7434941a58d420cfc03e417b907605ec399419f855e0e5430241378006097a073d3bf14ed038e823814b06162ef48ce8abc81231c3c3c38b4510c101d600c93bc80af4e241fe9135069a0f441d2913f1f52015c0ad83c1077a0cac03a92e70dde05645f7800906521b1c36a80e3012212e416788150559024604885e5034a3c3c1548dac81233d5479982a91b9101d61a683d1227e015c7d4815b077a4b9c5dd83a5078205645f780090daa038c204937f1242188c7a48dc11eaa3d640738e1680af3ea40aa815307a244fc89a834d0d7e1b1c02b8137232e01d436a820d0b9a0aec0cf831706d6024202bd1350d8e3ea41e8913f069a002410980570c460482109c6c70d8605540a9834d001243cc8e7802f077a05ac20c828c841b083409b80030659083609b919706e60cb20eec2e70659032e31f8b9481770a540a540b9849e283a040c3df0f8901a62ed814f0b8e0e7c439842109b602041048069091a1ee49d4814510c10206212871a80d31854308814f0101001e04586d902f6053c0868873019601a42ef8315001218a4087823d0b8e0e7c098887704d600c42108e3f000e50ac31184010e1d001e3f987f11ffe40643f483a1091a083410483f90dd6001c28840698196022c36c817b029e0e7c086869f0172053c2e3839f00d202bc41f84e30536080c38d85a701030bec040406987f6053c034801f01761a0468d8307107e1834299865104d6347a034c5c7073e07743c883cb028e0f443c3820300d2108426d41dda0323eb43e68b8704060f6411440cb811605ec0a7839f021a0ebc4a181dd019608b410984391c1a00a4083841c83bb250c1d7808b02f6053c1cf810d019608b418a8439089238341b380710716438c27e813115520772116c943075e04340bd839f029e022c06586690b8e21cc34f822d0bbe0c54004897d28be0a2426e858b0b424a24136826f037e0b142eb8651026221dc9ab87f30fe23ffc3f4851104121baa116c669042600a4079800912f9084e36c82130d3e) (ReplayFast.packedGroup 6 0x42021c04307c60034276846d0d42130c42f86630c963fb41c883a5265a0564294833902120b44173829f06620b0c0ee820100c2188c3e9809080870014015800d070a010c49387bb1392011e2d48b9a8087188c00684090c7a19541858043053637aa021c78f131e1c3a01fd135007b0014259402b800a1eb453b802b0076174401e84090a5e11341c2898c807b00343d682d1003611a44c6402b8056001400687ad0c8229dc276840909d200f431188d52416263201ec40906220034276805506b100ae3d6800d05a248dc00dc3011f62207c84b86a30eaa052a006c00d00360b442d2803d0c8600fc31186a9102e3e4c021802b131a011c3d4814b0cb64efa023c2d10b4a190c354881f0faa1d2401d87cf032e14a40d493668057003400d82d10b4a190c01e803f0c461aa440b8fbf05da00ac9ef897a8057006c021800d05a200f401f85c50f5200ac22e89c08057006c00682d10b4a190c01e803f0055010e006801b05a21694321803d007e188c35488171f7e29b49ef8810807f017401f800d007a29b42338aec807f003400d82d1007a169401f8a6d05da4f6a01fc01b0cca0b9c2cd8443007e23440dd800506420cac02f828305720454041403f8cca0b9c2cd82d10376017c23982a8807b001400d8b1d0cca0b9c01e8a230622173404f8938807b001400d8a77001a00dc168401b800a006c53b829b163a194400682fd081218ec01e8a23062200744e48fb104120bfc40b81491f7e45cc57b86a107fa125c08f89be807b001400d8b1d007a01744e4403d800a006c53b800d0b5a4e8200fd3df231600ea00dc00d003616b4204863b0436188c35488171f26195400f93be8057188c35488171f7e4f7a00dc02b0812006c02e898d0c464f744bd401b8056001400e898d072600241a389b31382172c00d401d800a0e4c188801c805729b400fc29b001a102432a863b05fa114a008c3fd05520042006c861000a003400f87ad0f76171426791570e1d007e00287870f5a0a6c3dd801f0fee00960a781e4803f003400287870f5a0a6c3dd80f108d2188a006c0050f7600343fb82d108121eb432a829b003e1e1c010c14f1025007e00287ad001a1fdc3dd8311068e1f142e5801b003b0284092401b85a2102432a86231edd003600286a10f760b4420487ad07fa194432a829b00121e1c00683ab075208bc06f8812801b00143dd894d2659002632886a10516000c1888267001216741078215265a4d2c03f4009800a0aac1fe86a10b3e0fd41d481cf045e01fc4df4007829e1ecc7df848d0c2a45ca002c34d06261b6436a8009000a006c00e800708120084012800d02ee05bc79d8e4b025a0634397873120fa1eac00f8f39076a0444672401f80ae0dfc256842708c50036010800d000a006c09086d9000e0074746817d1c6e03cc00f8e9100ae12b40ab8449010a3a3c0268ccc803f0034002801b02420084746817d1c6e03cc36a86d9000e102400e86c30012096c1da801f232e0cb473982970952103c122812710ba08844bd4025818a03040618e91003e39ca010c00d000a006c09080070012354c6938d5702e204b468c80f30042046c1da85828043349c0c6872f20fa1dfc6ac849d09024e940ab815d00f6025c659401f864e4a4c2c940078012001400d899f0daa007400d800500121b64006801f0952043409084491046043c0038bd3033e4dfa003c1b1004214ec29980071701008674c8d5d02ee3d0200fc1210772267c12d9196803b0034002801b008d0036006801d01a6438a00ec00d0db2002487990e3082201c4036801d28be0ebca2e80fb01f2007c33481fe803f1b64002801b095a0b8200ec0050036015c9cb8f391d22159c0ba8e0e801b4cec002c04b0d8e0012003c13102262be2002c01b0096063c0ca800d000a00242568057000e355479c81f102fa465c726400783220654461838d074a2e8a002c6d50096065434f84a9021a0014003843d003a05ec012810f0b8e18fc00f80510e3213ac36f401f8e1e13ac430401d8daa00140258007089210f4254810d084e003400d8329032a152409588171f7e007400f8b5f26fe052c5778307029e44f450d84dd1381007e2a4881f0faa0ca40c881950a52050400b85711aaa3d2c7948f450b8e2d9401e81e9025e0dd44608fe8803b012c254810d0036152440f87d50256169435f81870fc2043c00e916726fe0ccc0cf805903ae515a00ec069153d001e002804b001a1afc00d8191032a07c41c380e112f9001636a804b0952043400686bf00360ca41958009000e00fc043897d06fe007411e84dd04c64a241798815020a01bc0ac81230009007636a800900961afc003897d09520434213800d00361a7c087808706fe00fc194832b003a09041798fe300de077c0ad815903c21574015812309723fa200ec195007600942be84b900421e1a003c6d50012012c254810d001a0cac0ca801b0d3e112400e801f17a6090401d80b9004a043c0038139004325ec4348a18803f00241e8800d00961afc00d86d506520cac0c781950d3e0fac328801f16be4dfc0108f151eaa35741928119048a12e44fe40219702289401b8130803f0f4402c81d7083900760258449001a1b0c194832b0322063c944810504d2085413181c90192011402183410051003602586bf0d86006c36a83290656))) (q (q (ReplayFast.packedGroup 6 0x456441d40f9a7ce20ac3e186550b8a065425b832d05b6213424c83830a8e18dc0798e751e3609442688f1681e7151c0ca84b704f217943018e9f09a23a92066c30511020a0c0d193ab065a06fc0a5863f0f6d02f609784b70b4e02f4185830d054a4f9c416882b0faa0714a1087c304f604bc25b80bd061a0c2c152863f0caa19dc24c82df05ba1fac3f2888106fe1be43a193e7105a20ac84b87df126204a47f480f3019a009c0a540cd8b8a1a5c28884290336070205ec12f017a4a2c41587c3105a1f542d386550b8a065425b80f90c7e133c3f287eb00760a941888689284212645d5936d03d209ec1bf82df019a1bec75187c1093e120405f40f9a51603ce097882d212e1714267893121ce04a2076c4cf0fad02f6945882d0e9e464c32a83b31075026e3ee896b0e3101de074805080e703d40448087029e1302011c0a9004601dc0398cdd046207bc1e380998152041c0b5816901f203cc0c982d5013647fa011c0a90132008c07e80bd02d603b40b340bd8b7e02a40c8832b008a02f41a583c281fb063c08140238132008c05480fd03720cac1188103820605aa04cc3e5015204e4195816b02ce017404c81090462250c0dc41398b7e02a405e835528ce03f206ec7811c79001600280dc826b00142024131800a0cd2097c00507250476002811c825b00144df412b800a076204ec0050139049e0028414824b00142de4123800a139a08fc0051115046e0028b6e8233001439d4111800a21e2086c0050d190416002890c8203001443640fb800a266207bc00510a903d6002884e81cf001442540e5800a28ca070c0051129037e002889081b3001452f40d5800a281a069c00514a1031e0028a3c818b00145a040c3800a2a4a060c005162102fe00284b48173001425840b7800a29aa058c005142d02b60028ad2814300143ca409f800a1dea04bc0050ee902460028772811f00143b6408b800a1d5a044c0050e6d021e0028724810b00144f14083800a2612040c005134d01ee00289bc80e300144d8406f800a2762036c00510e101a60028a8080cb001455c405b800a28aa028c005160100ae0028b38804b0134008401b8c860094180802b0f4e3ec440b8f93208e052c02382d10e064f8c18285c51f62207c3ea85ad0035011e7d888171f26411c0a5881f0faa425c18085ad062200bc2e283ef04d900be10d83b7068e14a48c78559164e291a00dc01b07de1ea452a402b800a0094321800d005629442b7829b05fe102c553402b800a00947d8881f0faa16b4321800d0056011c2b7829b05fe05247fb8005121a205c7df91e3060a086c0748b01069e24e401792c3239e0192023c005004a3ec440e87c3103e425c18085ad0c86003402880ad1fee0ff44ed81c302aa054c540918f0a5218c40a58047276a1a3c3258a9280a3001400680251f62207c2d688210de620743e190970602190c0288baf28960f4415582d1052204dc549852907ce463c32b8a8100ab0d1c0a54051800a00947d8881f212e01445168a81000a0d3c0e184b11ee5014600284571f62205c3d9881d0f861d7440f9097060216b4321833900a2107407f82b3035206b458a4051800a18548428a6b13b60014188829921d214040a5804703862a02023c0050c9a1d541688a92804b0c448ab8025008e01442d288c7055600bc49c4051800a21e42e7800d05fa190c848898b0386276c408804d132a2c9c274805a809b11b413f4047800a00348ab8025008e266447885cf1316013440f88170faa3e4c59390d7208e26544c4814b05a216941f7404d8c8604d2023c005001a455c3d38047118e044c0e189bc808f001414d800d0f4e455c0129231103e205c02687d5008e02ac01582052512098c5568397102a27643df83d70a5604ac294881109fe278a026c005001a207c40b876b0f663efc0238235040a15e42bf89bd028e0e9a023c005001a1ecc7df823505ee102c4de402b84de2eb40014025800a261c3d389a6801b0014023802514ee01542048655001a01442d48641009a00ac43584e1148a039c1cf85cf105a49dc2c08623040a0d8202ac04d05a1014601287ac809b00140128a770f5a003402680250f5a003400d898c809b084402a84088087001402140478056009453040438002020a012c043000a011c3c3829b00561fdc01287ba808f0014188802b0fee1eec00684ed1b2a0c2c311828327560d640d187c50102095a021c04700860c44026404385fa003485885a9047221f4074897b001a16a49c682c90085013617e800d2162205c7df93df05fa00ac00684ed1b2a26cc9d5835915de171422e4047800a249c02389c9042200140158af705fa00342d484ed09c20e4c858881f009a0d6451186af1561013600282fd053600342d48641060a0c445cf8a22808f011c006404384221022015c00500560a6c1c2804d05a2188c1fe8409008601443dd87a50e1e00649ee878700d220ac86b878e80d30c44006863d0f0a1f0c34793b50c42492c3e24059835a08242d5829b103e20743a481ed0e7d014600283850056188c00685a928aa014449380e91391014600685a9070a00ac02682d10c46515440b8fbf1f260a6c02180190616496a026c04d000a0e1401580510f761c3c02bc5c5099d01460028385001a1024590805513910136021801080970c441ac4011800a) (ReplayFast.packedGroup 6 0x11a4324881080c31c64399915707b6211a024d229245a1e7a00ac0110052001454388291f5a003c1e883d70e6644fc00a401180520014543882d0e9e12dc00787d7002200ec41d919308d21c12008c0110b4e455c38240118016003c3eb80110d7600a4002883b0d4a14a491493670b1e0d140d0807e802300a40028a87105a1f5409485a300221bdca15883a8023003c3eb800b005200142ee883b0d4a14a4a059369245207441494005860a0c2c44080110fda00142e2800b0fe620ac823814b27560edc2a7842107dd00160198305001e0c2c3eb8881001619942e680110fda032404a84030d4200a425b87851ffe018408a800500e208a4325804908364cb41b890e300f101c618588810066002c46893ab076e04a4a23887e800b100c350800b034a0012030c403001623ec44f82cf0922052c0fe847108e60efc03081dc802300a4213800b001e0c2c00887d680db00a40058011896e004201cc015107500ce173800a8053016c005400f8072003c41d830b001e00e4543882900463eb400ad3df0e25003e00a806b001a0f5c1cf83db0076455c035800d07ae0e7c1ed80150076003c24080b90016198c325846d07f60dec01983e30836043c0848107069238341428311034e01845b58028802b003c035800d07ae120405c839f0b8a002c18581cd0f2e0f241a8837a801f0e7c2e28023001e365409e808c801f00e41cf806b001a0f5c1ed8023007600540074039801600e402dc6e7001900e602d918710521bc424d803880d71b9c005405b802e1e9c01d401780161b9c00d4015801a002c41d8705073e169c14486610289003e2e2882d051a126c279400b80b6455c00a800f0caa171400580ef00d6002c097801500b6003c9f3882b0f8620b43ea85a5047a065431b8311038a40b424c400f80d6016c00a85c500161694036800f029a51b440f88170faa3e4c9f1801706120c141f7842e80db005400589950616206c00b406b8c86002a02dc00b0c86008c00585a500da016c1378015061a005c41687d510521bc4a36814d242607142e28529061a01aa036c015001601b400b88290de251b400582fd007501b6185803a80d7113458c405b80d6008c02d406b802a002c186835b002d016e0058015061a005c41486f128da016c417872d10561f0c41687d50b4a04bc0ca84b72742479c4228841102203441ee806d04ee01ac2948553284214145d582df06fe19bc11d8071170a0b6c0c2895902160ab2038c0ab2592506c0c1406b861a01b413b82790caa065425b8071284214145d582df054e0dfc11d86fb1cce1c1c40a92cf00d64b24669407184ee09e425b85450bca180c1c08071063a03ca038c1950c2613448a286751d1101b632a85c5032a12dc34485eb019614a41e882511cea0c7409f405b8356002c01182b6802f2a1c00ac00b0b4a005400b80c32742031a00bc00b002a169400b85290a7641cc02b4017825e002c00a80bd002e065402d85b70ca2439c1a79283017e000429e80eb09bd016e088810d00b6046448a405b8c7651b440b8fbf103e425c2d280732742020a00bc63b022251b440f90970b4a47bc086800108463ed402b853b21de005c19c83d10431015e02d93a100d1009e3c980e4802b002c09781950622027431d801527560a0c0d1832d037e0b6c15e928f0abe052c17e8056802b04bc04e800b0222190ca36881f212e009c00a80fb126201a200ac12f001602741888643022251b440f90970faa205c7df8027002a00043d9881d00da01cc005864328da205c7df8fb5029244f2036c7c300e2204432c81610a7643bc39f867900f60ce41f882db074a125c891853d232e124200ac1110622169425b842723de01cc040810100da171c00a83ef00dd01ce104829b126245cc0284027825e439c0134057a39e0482013c12f062216dc01380cd00ae01ca066c001032a0b8c17284a701d602fc26f407389220b3c40a837880af0c4402b85cd1271015e88c800123fd002e097800b0142015c03990e70116025c013808f07ee108c0434073a2ae022404880f500e613048f781490116025c7eb8609011d015e005809f024a0244183802301122a143a68fad23c5002e011800b106a015c3ff400b801602f61f2812e80170334185928b10523eb441687df017a04bc0ca863f053603e438c91ef0e261c5ca0786eb074a002c996814905f103e6185928b10523eb441587c3105a1f542e2917d100a1c6c10285750622413c9d786ea819b04bc05e863f032a1c1406693e710561f0c41687d50e9e1fac3f286550b8a12dc07c8321062200ec08185290a8e04e407e831d0aea17ac1e88251027f17b42dd84cd16c104e62a285470a521c1407c8311007618fc9f3882f0e5a20ac3e187eb0fca19540ca84b704f21794301838102720c0c3bb86fb027e0b7c0d7413f8fca14540c280af107504e618e859282071c140ca80cd01f20c4401d83210c7e4f9c41687d50e9e1f9432a84b70a0a2eac16e82df020604e42439420827315cc2f183db1075040e2e286890ae215d409c40f98c7e4f9c41687d50e9e1fac3f286550b8a12dc07c826f050600ec08186890a0a2eac2b8857505ba0b7c09cc37f049645643a0410384de4f9c41587c3105a1f543a787eb0fca19542e28195096e151c07e85750bd6094475284cd064e3a8433a8e8481fb)) (q (ReplayFast.packedGroup 6 0x18fc0108033001a045c32a8003003e10fc3e18041230e0924129803b060a0a54150404190521bc409981f2805f008400a863f0066195421f8785060247d4413803b0b9600bc0a5401f804200cc0068117002a109c382801f008a04cc094402f80020c4415580150c7e00cc32a82d100060a844038f93005d007e00080150c7e0084019800d022e19541688003003d0086000801500661954006842705a2000c020849b004618fc09980210e0a04a4022801f8ee2203c4168007208e512400f8305029617041504045a12e1dac8c78a2d276a13a4197803b22d620ea010c001001a010400a80330936008c32a81330c7e0b44001814f061625ac14d800710220084416882b10521c6c3ef87c31f5a0aac18882a121be1bac10293bb037e0fd2020c1330081010e00082d100850106011800100660b44020804381361f5a020c88f002a18fc01986550f4e231c16b8a428067001401980b7020a008c03d813300ee3ec2019c033000a003424d80150082044407d8389103e425c0998069231e13a401d888301a50106002800d093600de000800302660a5c054838f020e02e42cb4033800a0034016c2fd02250076000801305a2007200ac00105a2004c00a801d8fba1e9c533401580020b44009801d0ffe00546ca401d80020b4400680130f4e126c016814d002206cc01d401180020b4400e8010805b0004006849b05a2232c526401380020b4400680050182030c00981128053195431d849b1f3900960e189b8802b008c0a6401385fa030a005c44123c5001e002919d206220ca002c0f701221a6c00380970536004c04383f3000a028432c863f004602240888209002a03d409584e104ba16ac37f87470ede1f443ad92670016463c03382b302a2150a00ac00100460054047866f06bd00560008261001a0014050863f0026021c048829b000e025c34d86170115004e0458001000e00540508013011e00941d2932d029200a421992e706c900a604881bf03aa027c092820b0ba60c1c850861c804b001c01f40178cde033c4ce9056802b00041588495007a01f2009c001000e025c0e180f528521f6c3e693b501120ffc01f400b81220224088913c800f000413083fb0122001c237846b002a002c32881c307d224e40438943117a1832005c00708de11ac00a8089022204ac07a85ab0016024400b8012801702441048093014a473c11580450c9e002a00bc29b0ce214a492883190166156c772830501fe02e408d843d02aa0b6c0294013800211bc16880a1000602441e7829d0026023c29683191eb63b9c182843d00590056000805d015208c41e3838f1fc60262008c0010095001e00080110006001c0888297017215da003c08b0022021c1cf800700460222003c001021e03d4148809105360b4405080070672107407f81090bfa02cc0478529052a004c14e8136800f082451680070fa1004604881c31f6a0e1407a8149011204440ed825f227900161688001800a00440008087004a01b2005c09f0e8a3efc9f040018022001400580170022001404880150016192c012829b05f600a43c2875d231e019c29482db00020eb2014c2fb04120a6c3b79172804b004400280910066021c0a78011000a0244005864b002a084423683fb083e17c404440178422022200ac0250016199400a83270642004400280f50ac2192400b868b08e6036c02f81f70c5d005e0088005002e009600586e7002a0cac0214017821e03d200ac005002203d40e38011000a00548ab800b01ea005c88e81b503f60044002800b01ea050c00680250022001404880f50016000421a811d010e250c0a780dc802f001400880f5002e002a012c011000a03d40058561077e005e2b19072802b004400280f5001615840488649013e00541df84430ac60c1c044811101b60a8c3fd401580160b9c008800501ea017400880050112169c098800b0dce00341968305013e172404880f701ce19cc08891e31ce63bfc3b8818b0faa17ac2f48fea8023001400880150c8601ac0068017004a08fc03240258046001400b80110c8601ac006823f23d6020200bc00b00b600140118017002a190c07080df00160044339849b03e6207c40b88210ed61f543d986f303d6035200ac011002e008c002800b002a020c32186e7001a08fc0404015801640dc0128017000a00a40728015103e13e2014c2750b92008c00281110022002c373800d093649144324025800a004400b800b00761b9c321800d047e034a00ac5c309c6002ca0a839b03f60892008c00b0dce005c0028011016200dc05b4011804a002a007c0d327420352002c023002a2a1c41486f1001e0044002888f00810056024852e802300a4008801506420c140058663000a1694543882d0faa00cc325846d041a14a4a1083d126a600a4007888f0646267a019c04d0015005602480150016192c23683fb083e106c084810706920f1c002800f0a5e223c3218702802b001401480330029012600b8004806712dc00d4015800a169401484b70b8a002c2978a87105a1f54019801504de17ac1e880d713a500ce201800b07763ea200ac1dd00150016002800f00461c642e280ec800b00140364011896e00fa002c0050066002c00a8011046614a41ae4011802a004400586630052001454388291f5a12dc00785750ae6168c2d380610092) (q (ReplayFast.packedGroup 5 0x3a4513400f8002001c16886430006005400c814d05ae003c02389a28037000400385cb0ba20b44145850305b228bc0048b04802b0004003800d05a2190c001830924f216a42d68015004a231a00ac00105a20e1402e8afc8027008c0008007001a0b443218003061249e400c814d24ee51542e085d1102e3e4c35c8305001e00ec53380090061003e3d3800780020b44061829b000a047c0018013025a052417f80230109000e00a838500020b4400380030036048c00a814d0056009c4638817026a3e4c12a90311499001e00a8021003e000c00a802b118e001c0b18027102e3e4c007852f233900ae00084030d421944116824e804f190c09988d4800f190c00a8403000e14bc59388291f5204cc378814903e60bc4000800d164e20ac3e1882d0ed61d3c2e7852f0caa00ec057878d04b212ec25e824d12820f340df85290a1a0db40a540078002190c00a840302223ea41d28133029205540a988c711aa015c40f8817212e3efc00380fb231e4ed45168529004e0ce403181d306ad001e17a913d0105000e00a802f005620ec00183850e09000e002800d164e20ac3e1882d0e9e425c3f586550d2e001c00a84030006220401d820722b209c41398fa902660524094878d145a3f6c0c4839d0169000e000863f000a195400a800305560c4400482a102524ed40a5402b805e001400a830b233a20a47d6801f0072008400285cf002a100c01584cf0e3500ae002830b005500be00082d10ce2005420180050ffe20cc1858bbd0b9e20a42678fad106a06743ce802ba76e1872010c00108063ea41d290e1076205540a982bb048e0d0c21c8a010745007e1c28014800f001c002801f001a117c015802110121bc400a863b070a04cc08888d4805700bc00a8007000a007c31d804f02960e14099806f022200ac0748b74805f000400a8295066e08142018fa90292001c002801f0c760e140998111118e1aa440f9097005e01a407d8541231d00be0db80048043195c29c8940803f00041688007002a030c002804f070a04cc08880850c86031446380e90d51001e006800708be18fc00f801508063ea40a480230042173c59383d30a4a20a441785410a720ddc7d686f3098e1e5c00083c9079a15fc0bb80af21be04a402a803a80431c4c4b5883a800f000400f801508060b443ff830b000e20a47d693df106a3ea41b08149040a437a00fc001003e0b443d3801b007647d40118994803f000432a800d08be1e9c00d91bb007614bc35a844d10561f0c4a085290a72052c0118369130d00560198015003e1e9c0218021006d007e00a80210fae00bc01b898a802b008401b8001002a) (ReplayFast.packedGroup 4 0x300020982001c003007e00240028003001a001c06c802d0159001e00080070cb2003422c82d10012001408f800b024e041405b802300f63ec440e80590f8601449228940801700240028007001a126c09d80a702da14a4a22907300d1002600480010016000c1688019000e2c9c35c830b107500260008003007e0a44003863f001e002c006882b10521e8c7d68023008600e4313833d01760022007c0010016000c00382d10fda20e44b580750e2e20a480c8fad002220f45c3803f0f8d002e3d38003001a190c0059279001e20a4378803f1f62008c4c5400f8002000c01e82d10032001c59386b901c60c2c00b8a428017000400182d10032001c0058829164e06f435c400b801a000c003803f001600a4174814904060232005c0030f4e294a004c001000e003400187ed08b21f5c41587a30f86470482683510a5204dc05183d10069001e00082d1001e1ffc14d80030612001c00480110f3a07940a4812d0c4e0072004c00105a2003c3ff829b10c6000c1848007029a20d4078879d0616189c00e800b001220da007c023000200540098007001a0b443218003061249e400c814d24ee006c0078001000e000c1688643002a00640a692770ba251544c0803b1112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30623 : (runProg 6 (evenMask 217) (s30623,get4 s30623 0) p30623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h93 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30623 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3839,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R Z5263 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6302,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2908,(R Z7235 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z186 1),Z4232,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1208 u32 32),(R Z5576 u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,Z6594,Z2295,Z2295⟩,⟨Z3088,Z7432,Z3088,Z3088⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4636,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u26 Z1518 26),Z5827,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2607,Z6901,Z2607,Z2607⟩,⟨Z3359,Z7634,Z3359,Z3359⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z5070,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u4 Z1837 4),Z6034,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z7034 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3637,(R Z7838 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5296,Z1088,Z1088⟩,⟨(R u106 Z2186 106),Z6366,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2934 121),Z7263,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4400 u93 93),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5728 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2372 u14 14) u38 38),(R Z6678 u47 47),(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7456,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4666,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5844,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2661,Z6932,Z2661,Z2661⟩,⟨Z3420,(R Z7678 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R Z5144 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1888 53),(R Z6092 u47 47),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2753,(R Z7085 u94 94),Z2753,Z2753⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4133 u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R Z5533 u93 93) u103 103),Z1134,Z1134⟩,⟨Z2224,(R Z6454 u94 94),Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R Z7329 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4525 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1378 91),(R Z5747 u103 103),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6757,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u128 Z3244 128),(R Z7480 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4694,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1740 106),Z5861,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2680,(R Z6968 u47 47),Z2680,Z2680⟩,⟨Z3503,(R Z7739 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R Z938 u27 27),Z5173,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6158 u47 47),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2806,(R Z7135 u94 94),Z2806,Z2806⟩,Z3745⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4175,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1174,(R Z5559 u93 93),Z1174,Z1174⟩,⟨Z2261,(R Z6522 u47 47),Z2261,Z2261⟩,⟨(R u121 Z3027 121),Z7402,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4598,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5811,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6826 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7526 u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4721,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1799,Z5970,Z1799,Z1799⟩,⟨Z2706,Z7004,Z2706,Z2706⟩,⟨Z3570,(R Z7779 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z980 4),Z5190,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2053 u38 38),(R Z6224 u47 47),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2859,Z7196,Z2859,Z2859⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),Z5281,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2126 121),Z6318,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R Z7248 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4243,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1216 96),(R Z5580 u93 93),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2319 u47 47),(R Z6618 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3094,(R Z7441 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4644,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1568,Z5832,Z1568,Z1568⟩,⟨Z2611,(R Z6907 u94 94),Z2611,Z2611⟩,⟨Z3376,(R Z7644 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z765 15),(R Z5106 u93 93),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1853 68),Z6050,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z7047,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z5301,Z1100,Z1100⟩,⟨Z2191,(R Z6386 u110 110),Z2191,Z2191⟩,⟨(R u121 Z2938 121),(R Z7275 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z4404 u93 93),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u26 Z1300 26),(R Z5732 u103 103),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2439,(R (R Z6692 u47 47) u110 110),Z2439,Z2439⟩,⟨(R Z3180 u64 64),Z7461,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4672,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5848,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2666,Z6937,Z2666,Z2666⟩,⟨Z3460,(R Z7691 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z864,Z5159,Z864,Z864⟩,⟨(R u117 Z1914 117),Z6110,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),Z7107,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4146 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1152,(R (R Z5537 u93 93) u103 103),Z1152,Z1152⟩,⟨Z2233,Z6470,Z2233,Z2233⟩,⟨(R u121 Z2974 121),(R Z7350 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4532 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1385 91),(R Z5751 u103 103),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2480 u64 64),Z6779,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3263,(R Z7486 u47 47),Z3263,Z3263⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5865,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2690,Z6976,Z2690,Z2690⟩,⟨Z3531,(R Z7752 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u91 Z948 91),Z5177,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1998 u47 47),Z6178,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2810 53),Z7165,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4182,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,(R Z5564 u93 93),Z1179,Z1179⟩,⟨(R u106 Z2269 106),(R Z6542 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3037 121),Z7416,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4608,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1438 96),Z5815,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6843 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7540,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4725,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1815,Z5986,Z1815,Z1815⟩,⟨Z2715,(R Z7013 u47 47),Z2715,Z2715⟩,⟨Z3586,Z7785,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z987 4),(R Z5226 u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z2070 102),Z6246,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2881 u64 64),Z7200,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),Z5288,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2171 106),(R Z6334 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2926 57),(R Z7252 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z225,Z4249,Z225,Z225⟩,⟨(R u96 Z1223 96),(R Z5584 u93 93),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2342 u110 110),(R Z6642 u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3098,(R Z7447 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u91 Z522 91),Z4650,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5836,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2635,(R Z6913 u110 110),Z2635,Z2635⟩,⟨Z3384,(R (R Z7648 u94 94) u110 110),Z3384,Z3384⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5110 u93 93),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1860 68),Z6066,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z7070,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1123 u94 94),Z5305,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2212 u47 47),Z6406,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2942 121),Z7285,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z304,(R Z4413 u93 93),Z304,Z304⟩,⟨(R u26 Z1311 26),(R Z5737 u103 103),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6716,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7468,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z569,Z4679,Z569,Z569⟩,⟨(R u65 Z1689 65),Z5852,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R Z6942 u110 110),Z2670,Z2670⟩,⟨Z3471,(R Z7702 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z897,Z5164,Z897,Z897⟩,⟨(R u102 Z1957 102),Z6126,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7122,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4158,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1157,(R (R Z5541 u93 93) u103 103),Z1157,Z1157⟩,⟨Z2239,(R Z6484 u47 47),Z2239,Z2239⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7364,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4542 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1389 91),Z5794,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u128 Z2488 128),(R Z6790 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7507,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z618,Z4713,Z618,Z618⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨Z2695,(R Z6989 u47 47),Z2695,Z2695⟩,⟨Z3542,(R (R Z7759 u94 94) u110 110),Z3542,Z3542⟩⟩,⟨⟨Z956,Z5181,Z956,Z956⟩,⟨Z2030,(R Z6194 u94 94),Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z7179,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4187,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1183,(R Z5568 u93 93),Z1183,Z1183⟩,⟨Z2276,(R (R Z6557 u47 47) u94 94),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7423,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4614,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,Z5819,Z1469,Z1469⟩,⟨Z2581,Z6884,Z2581,Z2581⟩,⟨Z3331,(R Z7574 u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z708 15),Z4729,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1822 4),Z6002,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z7020,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3594,(R (R Z7791 u47 47) u110 110),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5230 u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R u128 Z2893 128),Z7213,(R u128 Z2893 128),(R u128 Z2893 128)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u93 93),Z5292,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u106 Z2182 106),Z6350,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2930 121),Z7259,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z4380 u93 93) u103 103),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1235,(R Z5722 u103 103),Z1235,Z1235⟩,⟨Z2347,(R Z6662 u47 47),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7451 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4659,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1637 96),Z5840,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2647,(R Z6922 u94 94),Z2647,Z2647⟩,⟨Z3413,(R Z7656 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z5114 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1865,Z6082,Z1865,Z1865⟩,⟨(R u117 Z2749 117),Z7076,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3942,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1127 u94 94),Z5309,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,Z6430,Z2220,Z2220⟩,⟨Z2946,Z7298,Z2946,Z2946⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4420 u93 93),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u91 Z1372 91),(R Z5742 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2465,(R Z6738 u94 94),Z2465,Z2465⟩,⟨(R (R Z3234 u47 47) u64 64),Z7474,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4686,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨Z2674,Z6953,Z2674,Z2674⟩,⟨Z3496,(R Z7735 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R Z914 u90 90),Z5169,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1969 102),Z6142,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2786 117),(R Z7131 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4167,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1163,(R Z5555 u93 93),Z1163,Z1163⟩,⟨Z2248,Z6506,Z2248,Z2248⟩,⟨(R u57 Z3002 57),(R (R Z7392 u47 47) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4550 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1393 91),Z5800,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2498,Z6801,Z2498,Z2498⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7516,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4717,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1787,Z5954,Z1787,Z1787⟩,⟨Z2699,(R (R Z6997 u94 94) u110 110),Z2699,Z2699⟩,⟨Z3550,(R (R Z7764 u94 94) u110 110),Z3550,Z3550⟩⟩,⟨⟨Z970,Z5186,Z970,Z970⟩,⟨Z2039,Z6210,Z2039,Z2039⟩,⟨(R u117 Z2836 117),Z7190,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4220,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1192,(R Z5572 u93 93),Z1192,Z1192⟩,⟨(R u106 Z2281 106),Z6574,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3074 u64 64),Z7428,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,Z5823,Z1473,Z1473⟩,⟨Z2599,Z6895,Z2599,Z2599⟩,⟨Z3352,(R Z7601 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z716 15),(R Z5059 u93 93),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1831 4),(R Z6018 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z7025,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3609,(R (R Z7827 u47 47) u110 110),Z3609,Z3609⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5234 u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2102 57),(R Z6284 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2902 128),Z7225,(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R Z5265 u103 103),Z1018,Z1018⟩,⟨(R u121 Z2121 121),Z6306,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),Z7236,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4236,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1210 96),(R Z5577 u93 93),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2302,Z6602,Z2302,Z2302⟩,⟨(R u128 Z3089 128),(R Z7434 u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u78 Z467 78),Z4638,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5828,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2608,Z6902,Z2608,Z2608⟩,⟨Z3372,(R Z7640 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5071,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1838 4),Z6038,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7042,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3639,(R (R Z7843 u47 47) u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z5297,Z1090,Z1090⟩,⟨(R (R u106 Z2187 106) u110 110),Z6374,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2935 121),(R Z7269 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4401 u93 93),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u26 Z1289 26),(R Z5729 u103 103),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2428,(R Z6680 u47 47),Z2428,Z2428⟩,⟨Z3158,(R Z7457 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),Z4668,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5845,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2662,Z6933,Z2662,Z2662⟩,⟨Z3422,(R Z7679 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R Z5145 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6094,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2754 53),Z7089,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4134 u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R Z5534 u93 93) u103 103),Z1135,Z1135⟩,⟨Z2225,(R Z6456 u94 94),Z2225,Z2225⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7333 u94 94),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4526 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1379 91),(R Z5748 u103 103),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6761 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u128 Z3245 128),Z7481,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4695,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5862,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2681,Z6971,Z2681,Z2681⟩,⟨Z3505,(R Z7746 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z940,Z5174,Z940,Z940⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6160 u47 47),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2807 53),(R Z7142 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4176,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,(R Z5561 u93 93),Z1176,Z1176⟩,⟨(R Z2264 u42 42),(R Z6524 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3028 121),Z7404,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4600,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5812,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6836 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 Z3307 128),(R (R Z7527 u94 94) u110 110),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4722,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1805,Z5974,Z1805,Z1805⟩,⟨Z2707,(R Z7005 u110 110),Z2707,Z2707⟩,⟨Z3582,Z7782,Z3582,Z3582⟩⟩,⟨⟨(R u4 Z982 4),Z5191,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2056 u38 38),Z6226,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2875,Z7197,Z2875,Z2875⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),Z5282,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2128 121),Z6322,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z7249 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4244,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1217 96),(R Z5581 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2320,Z6630,Z2320,Z2320⟩,⟨(R u128 Z3095 128),Z7442,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z493,Z4646,Z493,Z493⟩,⟨(R u15 Z1569 15),Z5833,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2613,Z6908,Z2613,Z2613⟩,⟨Z3378,(R Z7645 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),(R Z5107 u93 93),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1854 68),Z6054,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R Z7050 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,Z5302,Z1101,Z1101⟩,⟨Z2198,(R Z6390 u47 47),Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R Z7279 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z281,(R Z4406 u93 93),Z281,Z281⟩,⟨(R u26 Z1302 26),(R Z5734 u103 103),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2448 u103 103),(R Z6694 u110 110),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3181 u64 64),Z7462,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4674,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5849,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2667,Z6938,Z2667,Z2667⟩,⟨Z3462,(R (R Z7693 u94 94) u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u26 Z875 26),Z5161,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u117 Z1917 117),Z6114,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R Z7108 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4148 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,(R (R Z5538 u93 93) u103 103),Z1153,Z1153⟩,⟨Z2236,Z6474,Z2236,Z2236⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7353 u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4534 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1386 91),(R Z5752 u103 103),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2485,Z6780,Z2485,Z2485⟩,⟨(R u128 Z3291 128),Z7501,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u15 Z612 15),Z4704,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u102 Z1750 102),Z5866,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2691,(R Z6978 u110 110),Z2691,Z2691⟩,⟨Z3534,(R Z7754 u94 94),Z3534,Z3534⟩⟩,⟨⟨Z950,Z5178,Z950,Z950⟩,⟨(R Z2001 u47 47),Z6182,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2817 53),(R (R Z7167 u47 47) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4184,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,(R Z5565 u93 93),Z1180,Z1180⟩,⟨(R u106 Z2270 106),(R Z6546 u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7417,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4609,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1439 96),Z5816,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6846 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u128 Z3311 128),Z7555,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4726,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1816 u103 103),(R Z5990 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2716,Z7014,Z2716,Z2716⟩,⟨Z3589,(R Z7787 u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z989 4),(R Z5227 u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z2071 102),Z6250,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2883 u64 64),(R Z7205 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),Z5289,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2176 106),(R Z6338 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),(R (R Z7253 u94 94) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z228,Z4250,Z228,Z228⟩,⟨(R u96 Z1226 96),(R Z5585 u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2344 u110 110),Z6646,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3102,(R Z7448 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z523,Z4652,Z523,Z523⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5837,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2639,(R Z6914 u47 47),Z2639,Z2639⟩,⟨Z3385,(R (R Z7649 u47 47) u94 94),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z799 78),(R Z5111 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1862 68),Z6070,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z7071,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3902,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1124 u94 94),Z5306,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2215 u47 47),Z6414,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2943 121),(R (R Z7287 u47 47) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z310,(R Z4414 u93 93),Z310,Z310⟩,⟨(R u26 Z1313 26),(R Z5738 u103 103),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6721 u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3211,(R Z7470 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z574 68),Z4680,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),Z5853,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R Z6943 u47 47),Z2671,Z2671⟩,⟨Z3472,Z7725,Z3472,Z3472⟩⟩,⟨⟨Z903,Z5165,Z903,Z903⟩,⟨(R u102 Z1962 102),(R Z6130 u94 94),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2783 117),(R Z7124 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4162,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,(R Z5551 u93 93),Z1158,Z1158⟩,⟨Z2240,Z6486,Z2240,Z2240⟩,⟨Z2999,Z7365,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z361 68),(R Z4544 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1390 91),Z5795,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2489,Z6791,Z2489,Z2489⟩,⟨(R u128 Z3295 128),(R Z7509 u47 47),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4714,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1771,Z5870,Z1771,Z1771⟩,⟨Z2696,(R Z6992 u94 94),Z2696,Z2696⟩,⟨Z3546,(R (R Z7760 u47 47) u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z958 91),Z5182,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2035,(R Z6196 u94 94),Z2035,Z2035⟩,⟨(R u53 Z2822 53),Z7183,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4188,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1185,(R Z5569 u93 93),Z1185,Z1185⟩,⟨Z2278,(R (R Z6558 u47 47) u94 94),Z2278,Z2278⟩,⟨Z3052,(R Z7424 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z424 65),Z4616,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,Z5820,Z1470,Z1470⟩,⟨Z2582,Z6886,Z2582,Z2582⟩,⟨Z3337,Z7576,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z710 15),Z4730,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1825 4),Z6006,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z7022,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3595,(R (R Z7812 u47 47) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5231 u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2095 57),Z6270,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2894 128),(R Z7217 u94 94),(R u128 Z2894 128),(R u128 Z2894 128)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨(R (R u106 Z2183 106) u110 110),Z6354,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2931 121),Z7260,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4388 u93 93),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5723 u103 103),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2351,(R Z6664 u47 47),Z2351,Z2351⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7453,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,Z4660,Z546,Z546⟩,⟨(R u96 Z1638 96),Z5841,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2649,Z6923,Z2649,Z2649⟩,⟨Z3415,(R Z7657 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z825 1),(R Z5140 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z6086 u110 110),Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z7079 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3691⟩⟩,⟨⟨⟨Z88,Z3958,Z88,Z88⟩,⟨(R Z1128 u94 94),Z5310,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2221,(R Z6434 u110 110),Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z7302,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4520 u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u91 Z1373 91),(R Z5743 u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2467,(R Z6745 u47 47),Z2467,Z2467⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7475 u110 110),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4688,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5858,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2677,(R Z6955 u110 110),Z2677,Z2677⟩,⟨Z3498,(R Z7736 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R Z915 u90 90),Z5170,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6146,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7132 u94 94),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4168,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1166,(R Z5556 u93 93),Z1166,Z1166⟩,⟨Z2250,Z6510,Z2250,Z2250⟩,⟨(R u57 Z3010 57),Z7398,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4552 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z5803,Z1394,Z1394⟩,⟨(R u128 Z2499 128),(R Z6803 u47 47),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R u128 Z3301 128),(R Z7518 u110 110),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4718,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1788,Z5958,Z1788,Z1788⟩,⟨Z2703,(R (R Z6998 u47 47) u94 94),Z2703,Z2703⟩,⟨Z3563,(R (R Z7766 u47 47) u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z973 4),Z5187,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2040,Z6214,Z2040,Z2040⟩,⟨(R u117 Z2843 117),(R Z7192 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3786⟩⟩,⟨⟨⟨Z175,Z4224,Z175,Z175⟩,⟨Z1198,(R Z5573 u93 93),Z1198,Z1198⟩,⟨(R u106 Z2282 106),Z6578,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3075 u64 64),Z7429,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4626,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u26 Z1505 26),Z5824,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2600,(R Z6897 u110 110),Z2600,Z2600⟩,⟨Z3353,Z7618,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z717 15),Z5066,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1833 4),(R Z6020 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R Z7027 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3613,(R Z7834 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5260 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6286,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z2903 128),Z7227,(R u128 Z2903 128),(R u128 Z2903 128)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1023,(R Z5266 u103 103),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z6310 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),(R Z7238 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4238,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1212,(R Z5578 u93 93),Z1212,Z1212⟩,⟨(R Z2316 u47 47),Z6606,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u128 Z3090 128),Z7435,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u106 Z470 106),Z4639,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1553,Z5829,Z1553,Z1553⟩,⟨Z2609,Z6904,Z2609,Z2609⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5072,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u68 Z1848 68),Z6042,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z7043 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,(R Z7844 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5298,Z1093,Z1093⟩,⟨(R (R u106 Z2188 106) u110 110),Z6378,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2936 121),Z7272,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4402 u93 93),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u26 Z1290 26),(R Z5730 u103 103),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2430,Z6682,Z2430,Z2430⟩,⟨Z3175,(R Z7458 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R u4 Z557 4),Z4670,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1649 96),Z5846,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2663,Z6934,Z2663,Z2663⟩,⟨Z3427,(R (R Z7682 u47 47) u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),(R Z5146 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6102,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2755 53),(R Z7091 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4135 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z5535 u93 93) u103 103),Z1137,Z1137⟩,⟨Z2228,Z6458,Z2228,Z2228⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7340 u47 47),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4528 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1381 91),(R Z5749 u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6762,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u128 Z3246 128),(R (R Z7483 u47 47) u110 110),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4696,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u102 Z1744 102),Z5863,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2683,(R Z6972 u94 94),Z2683,Z2683⟩,⟨Z3527,(R Z7748 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R Z941 u27 27),Z5175,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6162,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2808 53),(R Z7155 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4178,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,(R Z5562 u93 93),Z1177,Z1177⟩,⟨(R Z2266 u42 42),Z6526,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7405,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z387,Z4602,Z387,Z387⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5813,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6839 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R (R Z7528 u47 47) u94 94),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4723,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R Z1813 u103 103),Z5978,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2713,(R Z7006 u47 47),Z2713,Z2713⟩,⟨Z3583,(R Z7783 u110 110),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z984 4),Z5192,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z2067 102),Z6234,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2878,(R Z7198 u110 110),Z2878,Z2878⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1043 53),Z5283,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2164 106),Z6326,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),(R Z7250 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4246,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1219 96),(R Z5582 u93 93),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2321 u47 47),Z6634,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3096 128),(R Z7444 u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u15 Z500 15),Z4647,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u15 Z1573 15),Z5834,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2623,Z6911,Z2623,Z2623⟩,⟨Z3380,(R Z7646 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5108 u93 93),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1857 68),Z6058,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z7065 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,Z5303,Z1114,Z1114⟩,⟨Z2204,Z6394,Z2204,Z2204⟩,⟨(R u121 Z2940 121),(R Z7280 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4408 u93 93),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u26 Z1305 26),(R Z5735 u103 103),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6702 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3182 u64 64),(R Z7465 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4676,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5850,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2668,Z6940,Z2668,Z2668⟩,⟨Z3465,(R (R Z7694 u47 47) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u26 Z882 26),Z5162,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 Z1951 102),Z6118,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2762 53),Z7113,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4154,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1155,(R (R Z5539 u93 93) u103 103),Z1155,Z1155⟩,⟨Z2237,(R Z6478 u110 110),Z2237,Z2237⟩,⟨(R u121 Z2977 121),(R Z7356 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4536 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1387 91),Z5792,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u128 Z2486 128),(R Z6783 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3292 128),(R Z7502 u94 94),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u15 Z614 15),Z4706,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u106 Z1752 106),Z5867,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2693,(R Z6979 u47 47),Z2693,Z2693⟩,⟨Z3538,(R (R Z7755 u94 94) u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u91 Z952 91),Z5179,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z2002 u47 47),Z6186,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2818 53),Z7173,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4185,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,(R Z5566 u93 93),Z1181,Z1181⟩,⟨(R u106 Z2271 106),(R Z6550 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3039 121),Z7418,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4611,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,Z5817,Z1450,Z1450⟩,⟨Z2560,(R Z6875 u47 47),Z2560,Z2560⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z706 15),Z4727,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1817 u103 103),Z5994,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2717,Z7016,Z2717,Z2717⟩,⟨Z3591,(R Z7788 u47 47),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z990 4),(R Z5228 u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z2072 102),(R Z6254 u94 94),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2884 u64 64),Z7209,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),Z5290,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2177 106),(R Z6340 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),(R (R Z7254 u47 47) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4251,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1228 96),(R Z5586 u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2345 u110 110),Z6654,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7449 u94 94) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4655,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1588 96),Z5838,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2645,Z6915,Z2645,Z2645⟩,⟨Z3388,(R Z7650 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5112 u93 93),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1863 68),Z6074,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z7072 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3930 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1125,Z5307,Z1125,Z1125⟩,⟨Z2216,Z6422,Z2216,Z2216⟩,⟨(R u121 Z2944 121),(R Z7290 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4415 u93 93),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1369 91),(R Z5740 u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6722,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7471 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4682,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),Z5854,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,Z6944,Z2672,Z2672⟩,⟨Z3475,(R (R Z7727 u47 47) u110 110),Z3475,Z3475⟩⟩,⟨⟨(R Z911 u90 90),Z5166,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u102 Z1963 102),Z6134,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2784 117),(R Z7125 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4164,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1160,(R Z5553 u93 93),Z1160,Z1160⟩,⟨Z2241,(R Z6494 u94 94),Z2241,Z2241⟩,⟨(R u57 Z3000 57),(R Z7367 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4546 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1391 91),Z5798,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u128 Z2490 128),Z6798,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7510,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u78 Z634 78),Z4715,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1773,Z5871,Z1773,Z1773⟩,⟨Z2697,(R Z6995 u94 94),Z2697,Z2697⟩,⟨Z3547,(R Z7761 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u91 Z961 91),Z5183,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2036,Z6202,Z2036,Z2036⟩,⟨(R u117 Z2833 117),(R Z7185 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4210 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1186,(R Z5570 u93 93),Z1186,Z1186⟩,⟨(R u106 Z2279 106),(R (R Z6560 u47 47) u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3072,Z7425,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z427 65),Z4618,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,Z5821,Z1471,Z1471⟩,⟨Z2585,Z6892,Z2585,Z2585⟩,⟨Z3341,Z7586,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z711 15),Z4731,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1827 4),Z6010,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R Z7023 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3596,(R Z7820 u47 47),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5232 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2099 57),Z6274,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 Z2899 128),Z7220,(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1078,Z5294,Z1078,Z1078⟩,⟨(R (R u106 Z2184 106) u110 110),Z6358,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2932 121),(R Z7261 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4392 u93 93),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1253 57),(R Z5726 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z6666,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7454,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4662,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5842,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2658,(R Z6929 u47 47),Z2658,Z2658⟩,⟨Z3417,Z7673,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R Z5142 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1883 53),(R Z6089 u47 47),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2751 117),Z7080,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3962,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,Z5311,Z1129,Z1129⟩,⟨Z2222,Z6442,Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R Z7304 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4522 u103 103),Z334,Z334⟩,⟨(R u91 Z1375 91),(R Z5744 u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2469,(R Z6754 u94 94),Z2469,Z2469⟩,⟨(R Z3237 u47 47),(R Z7476 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z586 68),Z4690,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1736 u42 42),Z5859,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,(R Z6961 u94 94),Z2678,Z2678⟩,⟨Z3500,(R (R Z7737 u94 94) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R Z916 u90 90),Z5171,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6150,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2788 117),(R (R Z7133 u94 94) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4170,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,(R Z5557 u93 93),Z1167,Z1167⟩,⟨Z2252,Z6514,Z2252,Z2252⟩,⟨(R u57 Z3011 57),Z7400,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4592,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1409 26),Z5804,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u128 Z2500 128),(R Z6819 u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7520,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4719,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1789,Z5962,Z1789,Z1789⟩,⟨Z2704,(R Z6999 u94 94),Z2704,Z2704⟩,⟨Z3566,Z7776,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z976 4),Z5188,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2047,(R Z6218 u110 110),Z2047,Z2047⟩,⟨(R u117 Z2845 117),Z7193,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4227,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1203 u32 32),(R Z5574 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2284 106),Z6582,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 Z3084 128),(R Z7430 u110 110),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z436,Z4632,Z436,Z436⟩,⟨(R u26 Z1507 26),Z5825,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2601,(R Z6898 u47 47),Z2601,Z2601⟩,⟨Z3355,Z7621,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z719 15),Z5068,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),(R Z7028 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,Z7835,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5261 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6294,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2904,(R Z7228 u94 94),Z2904,Z2904⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),(R Z5267 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2125 121),Z6314,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),(R Z7245 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4240,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),(R Z5579 u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2318 u47 47),Z6610,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3092,Z7438,Z3092,Z3092⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4640,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u15 Z1567 15),Z5831,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2610,Z6905,Z2610,Z2610⟩,⟨Z3375,(R Z7643 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z5104 u93 93) u103 103),Z758,Z758⟩,⟨(R u68 Z1851 68),Z6046,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z7044,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3642,(R (R Z7849 u47 47) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z5300,Z1098,Z1098⟩,⟨Z2189,Z6382,Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R Z7274 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4403 u93 93),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u26 Z1299 26),(R Z5731 u103 103),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2433,(R (R Z6690 u47 47) u110 110),Z2433,Z2433⟩,⟨(R Z3179 u64 64),Z7459,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4671,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5847,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2665,(R Z6936 u94 94),Z2665,Z2665⟩,⟨Z3439,(R Z7688 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z859,(R Z5147 u103 103),Z859,Z859⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6106,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2757 53),Z7093,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4136 u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,(R (R Z5536 u93 93) u103 103),Z1146,Z1146⟩,⟨Z2232,Z6466,Z2232,Z2232⟩,⟨(R u121 Z2973 121),(R Z7343 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4530 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1384 91),(R Z5750 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6771,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u128 Z3247 128),(R Z7484 u110 110),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z595,Z4700,Z595,Z595⟩,⟨(R u106 Z1746 106),Z5864,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2684,Z6973,Z2684,Z2684⟩,⟨Z3530,(R (R Z7751 u47 47) u94 94),Z3530,Z3530⟩⟩,⟨⟨(R Z942 u27 27),Z5176,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1984,Z6174,Z1984,Z1984⟩,⟨(R u53 Z2809 53),(R Z7160 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4180,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,(R Z5563 u93 93),Z1178,Z1178⟩,⟨(R Z2268 u42 42),(R Z6534 u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3036 121),Z7409,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4604,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5814,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6842 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7529 u94 94),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4724,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z1814 u103 103),Z5982,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2714,Z7007,Z2714,Z2714⟩,⟨Z3585,(R Z7784 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5224 u93 93) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z2068 102),Z6238,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2880 u64 64),(R Z7199 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),Z5285,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u106 Z2166 106),Z6330,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),(R Z7251 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4248,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1222 96),(R Z5583 u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2336,(R Z6638 u110 110),Z2336,Z2336⟩,⟨(R u128 Z3097 128),(R Z7446 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z517 u27 27),Z4648,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1575 u27 27) u32 32),Z5835,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2634,Z6912,Z2634,Z2634⟩,⟨Z3382,(R Z7647 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5109 u93 93),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1859 68),(R Z6062 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),Z7068,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,Z5304,Z1115,Z1115⟩,⟨(R Z2210 u47 47),Z6402,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2941 121),(R Z7284 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4412 u93 93),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u26 Z1310 26),(R Z5736 u103 103),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2450 u79 79),(R Z6704 u47 47),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3183,Z7466,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z566 4),Z4678,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),Z5851,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6941,Z2669,Z2669⟩,⟨Z3470,(R Z7695 u94 94),Z3470,Z3470⟩⟩,⟨⟨Z887,Z5163,Z887,Z887⟩,⟨(R u102 Z1954 102),Z6122,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2780 117),(R Z7115 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4156,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1156,(R (R Z5540 u93 93) u103 103),Z1156,Z1156⟩,⟨Z2238,(R Z6482 u47 47),Z2238,Z2238⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7359 u47 47) u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4540 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1388 91),Z5793,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2487,Z6784,Z2487,Z2487⟩,⟨(R u128 Z3293 128),Z7503,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4708,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5868,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2694,(R Z6982 u94 94),Z2694,Z2694⟩,⟨Z3540,(R (R Z7756 u47 47) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u91 Z954 91),Z5180,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2003 u47 47),Z6190,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2820 53),(R Z7178 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4186,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R Z5567 u93 93),Z1182,Z1182⟩,⟨(R u106 Z2272 106),(R (R Z6554 u94 94) u110 110),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7421,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4612,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1453,Z5818,Z1453,Z1453⟩,⟨Z2576,(R (R Z6878 u47 47) u110 110),Z2576,Z2576⟩,⟨Z3325,(R Z7568 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z707 15),Z4728,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨Z2718,(R Z7019 u47 47),Z2718,Z2718⟩,⟨Z3593,Z7789,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z999 68),(R Z5229 u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2081 u103 103),Z6262,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2885 u64 64),(R Z7212 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),Z5291,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2178 106),Z6342,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),(R Z7255 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4252,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1231,(R Z5721 u103 103),Z1231,Z1231⟩,⟨(R Z2346 u110 110),(R Z6658 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7450 u47 47) u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4656,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1597 91),Z5839,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2646,Z6917,Z2646,Z2646⟩,⟨Z3412,Z7654,Z3412,Z3412⟩⟩,⟨⟨Z811,(R Z5113 u93 93),Z811,Z811⟩,⟨(R u68 Z1864 68),Z6078,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z7075,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3938,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1126 u94 94),Z5308,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R Z7297 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4416 u93 93),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u91 Z1370 91),(R Z5741 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2454,(R Z6728 u47 47),Z2454,Z2454⟩,⟨(R Z3233 u64 64),Z7472,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4684,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1706,Z5855,Z1706,Z1706⟩,⟨Z2673,(R Z6949 u94 94),Z2673,Z2673⟩,⟨Z3491,(R Z7734 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z913,Z5168,Z913,Z913⟩,⟨(R u102 Z1966 102),Z6138,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7126,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4166,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1161,(R Z5554 u93 93),Z1161,Z1161⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z7389 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4548 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1392 91),Z5799,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u128 Z2497 128),Z6800,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7512 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4716,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1782,Z5872,Z1782,Z1782⟩,⟨Z2698,(R Z6996 u94 94),Z2698,Z2698⟩,⟨Z3548,(R (R (R Z7763 u47 47) u94 94) u110 110),Z3548,Z3548⟩⟩,⟨⟨Z966,Z5185,Z966,Z966⟩,⟨Z2038,Z6206,Z2038,Z2038⟩,⟨(R u117 Z2834 117),Z7186,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4212 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1189,(R Z5571 u93 93),Z1189,Z1189⟩,⟨(R u106 Z2280 106),(R Z6562 u94 94),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3073 u64 64),Z7426,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4620,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,Z5822,Z1472,Z1472⟩,⟨Z2598,Z6893,Z2598,Z2598⟩,⟨Z3351,(R Z7588 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z713 15),Z4732,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1828 4),(R Z6014 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z7024 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3601,(R Z7824 u47 47),Z3601,Z3601⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5233 u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2100 57),(R Z6278 u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2900 128),(R Z7224 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z5295,Z1087,Z1087⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6362 u94 94),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2933 121),(R Z7262 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4396 u93 93),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5727 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z6674 u110 110),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7455,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4664,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1640 96),Z5843,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2660,Z6930,Z2660,Z2660⟩,⟨Z3418,(R Z7674 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z843 65),(R Z5143 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),(R Z6090 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z7083,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3970,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,Z5312,Z1132,Z1132⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7318,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4524 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1377 91),(R Z5745 u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2472,Z6756,Z2472,Z2472⟩,⟨(R u128 Z3243 128),Z7477,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4692,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5860,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2679,(R Z6967 u110 110),Z2679,Z2679⟩,⟨Z3501,(R (R Z7738 u47 47) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z917,Z5172,Z917,Z917⟩,⟨(R u102 Z1973 102),(R Z6154 u110 110),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7134 u47 47) u94 94),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4174,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1169,(R Z5558 u93 93),Z1169,Z1169⟩,⟨Z2259,(R Z6518 u110 110),Z2259,Z2259⟩,⟨(R u57 Z3013 57),(R Z7401 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4596,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u26 Z1410 26),Z5808,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2502 u110 110),Z6824,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7525 u94 94),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4720,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1790,Z5966,Z1790,Z1790⟩,⟨Z2705,Z7003,Z2705,Z2705⟩,⟨Z3568,(R Z7778 u110 110),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z978 4),Z5189,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2052 u38 38),(R Z6222 u47 47),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2847 117),Z7195,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4228,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),(R Z5575 u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2293,(R Z6592 u47 47),Z2293,Z2293⟩,⟨Z3086,(R Z7431 u47 47),Z3086,Z3086⟩⟩,⟨⟨Z440,Z4635,Z440,Z440⟩,⟨Z1509,Z5826,Z1509,Z1509⟩,⟨Z2602,Z6899,Z2602,Z2602⟩,⟨Z3357,(R Z7633 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z722 15),Z5069,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1836 4),Z6030,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R (R Z7031 u47 47) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,(R (R Z7837 u47 47) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5262 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6298,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z2905 128),Z7229,(R u128 Z2905 128),(R u128 Z2905 128)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30623 ok30623)
