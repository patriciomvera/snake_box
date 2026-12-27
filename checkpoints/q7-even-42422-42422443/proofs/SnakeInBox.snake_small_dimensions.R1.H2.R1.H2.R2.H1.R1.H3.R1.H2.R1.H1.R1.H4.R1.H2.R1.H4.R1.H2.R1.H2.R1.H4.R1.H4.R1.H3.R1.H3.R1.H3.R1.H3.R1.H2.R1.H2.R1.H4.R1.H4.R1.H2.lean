import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s21897 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 125351037141044) (lf 286727) (lf 286727)) (node (lf 3959808043) (lf 1022439174492110918) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061472918) (lf 6789122477532624715798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1024097)) (node (node (lf 11476770955) (lf 1117024657037197370) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 7010555458514021908492) (lf 1515577) (lf 1515577)) (node (lf 6510321697) (lf 8191183115727181119514) (lf 6510321697) (lf 6510321697)) (lf 3162439)) (node (node (lf 84023517546404981246148614) (lf 1117015861212676192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 56630687899719) (lf 6051252710184853962766) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 8117360116132747804708) (lf 136904835915977) (lf 136904835915977)) (lf 9060712494)) (node (node (lf 6375530511) (lf 1022405086678351898) (lf 6375530511) (lf 6375530511)) (node (lf 130855843971214) (lf 7010456383720266088468) (lf 130855843971214) (lf 130855843971214)) (lf 958547) (lf 123154363023456))) (node (node (node (lf 1597579) (lf 1008906378532044854) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 7010402336126691033100) (lf 26941189316623) (lf 26941189316623)) (node (lf 136903762043033) (lf 7674638250666331865110) (lf 136903762043033) (lf 136903762043033)) (lf 3293449)) (node (node (lf 79174434898054) (lf 1008918475039309900) (lf 79174434898054) (lf 79174434898054)) (node (lf 1414162721943142426) (lf 8117459182130410602508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1013431976714764448) (lf 8560280126788628873242) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277145)) (node (node (lf 3825410069) (lf 1022421578413490188) (lf 3825410069) (lf 3825410069)) (node (lf 7047028807) (lf 7305658328797149446158) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 8191210143922015158310) (lf 892971) (lf 892971)) (lf 1026920779524898870)) (node (node (lf 2617548835) (lf 1022431475360464928) (lf 2617548835) (lf 2617548835)) (node (lf 15101206673) (lf 8117288049742616723476) (lf 15101206673) (lf 15101206673)) (lf 8121131109) (lf 136348368339064))) (node (node (node (lf 581639) (lf 8486529194683838267446) (lf 581639) (lf 581639)) (node (lf 16174686353) (lf 8117234002149041668108) (lf 16174686353) (lf 16174686353)) (node (lf 14899888282) (lf 8117504223624242528278) (lf 14899888282) (lf 14899888282)) (lf 3522847)) (node (node (lf 10805715085) (lf 1080987063388209236) (lf 10805715085) (lf 10805715085)) (node (lf 1564833) (lf 7231790287708884205582) (lf 1564833) (lf 1564833)) (node (lf 134705812644037) (lf 8560081971703559094304) (lf 134705812644037) (lf 134705812644037)) (lf 3391859)) (node (node (lf 1269787) (lf 1022425976594284558) (lf 1269787) (lf 1269787)) (node (lf 15638143177) (lf 7969849201842958352398) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 8560289146082511536176) (lf 8389501029) (lf 8389501029)) (lf 131950455947322)) (node (node (lf 56628003282983) (lf 1022424878693253158) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728659) (lf 8117396136133673811988) (lf 1728659) (lf 1728659)) (lf 7986798647) (lf 125351036928046))) (node (node (node (lf 1384583) (lf 131948912214074) (lf 1384583) (lf 1384583)) (node (lf 101717107957927) (lf 7969687071156861091852) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321431) (lf 8117288053041151606810) (lf 15101321431) (lf 15101321431)) (lf 3178809)) (node (node (lf 14161207443) (lf 8855464093750886432854) (lf 14161207443) (lf 14161207443)) (node (lf 55530236715075) (lf 7969669057857863204878) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394310) (lf 7969885240535582031904) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441023)) (node (node (lf 2214813711) (lf 1022435872601735188) (lf 2214813711) (lf 2214813711)) (node (lf 1062963875027648652) (lf 5682272796012252938260) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958119) (lf 8560289157077627813956) (lf 1958119) (lf 1958119)) (lf 8926494804)) (node (node (lf 7046766629) (lf 1022435875017654328) (lf 7046766629) (lf 7046766629)) (node (lf 103367511432038939215151126) (lf 8191327227616722354196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905641238745) (lf 125352647884846)))) (node (node (node (node (lf 286739) (lf 1080981565829988404) (lf 286739) (lf 286739)) (node (lf 1450155) (lf 1022439175163199568) (lf 1450155) (lf 1450155)) (node (lf 48934106603593) (lf 7674566193072293806102) (lf 48934106603593) (lf 48934106603593)) (lf 8389599345)) (node (node (lf 765696608578928779) (lf 1008918473160163404) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11511308765289750265880) (lf 8560081960708442816524) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510223393) (lf 7969849208440028119066) (lf 6510223393) (lf 6510223393)) (lf 3490125)) (node (node (lf 118209782145171) (lf 1080990362728530022) (lf 118209782145171) (lf 118209782145171)) (node (lf 98531217821732469624815622) (lf 7010483402019495477262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 6789194543922755797030) (lf 136904835899593) (lf 136904835899593)) (lf 125353251864628)) (node (node (lf 10551960982613844475918) (lf 1022424877887946778) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1712209) (lf 8117261028144852451348) (lf 1712209) (lf 1712209)) (lf 2007267) (lf 1080989263955099748))) (node (node (node (lf 7158066364012550996100) (lf 8265060179407863906358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 8559928838321111941132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008925627905540248) (lf 7010591492808599076886) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244301)) (node (node (lf 3288473615) (lf 1035940072803582028) (lf 3288473615) (lf 3288473615)) (node (lf 4228341815) (lf 8117540246923703418892) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 7010501426313609642016) (lf 827491) (lf 827491)) (lf 3375461)) (node (node (lf 5973155865) (lf 1022435872064864268) (lf 5973155865) (lf 5973155865)) (node (lf 5973352521) (lf 7231916388498450808846) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 7674701315354766327856) (lf 614443) (lf 614443)) (lf 1080963975187660854)) (node (node (lf 12013887651) (lf 1044959918857977888) (lf 12013887651) (lf 12013887651)) (node (lf 132505178579089) (lf 6789149498030877360148) (lf 132505178579089) (lf 132505178579089)) (lf 8389566517) (lf 126450682724398))) (node (node (node (lf 1630343) (lf 9150620988537844842550) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 5903633720499123699724) (lf 12282388643) (lf 12282388643)) (node (lf 6510321741) (lf 8191345243114743496726) (lf 6510321741) (lf 6510321741)) (lf 3260709)) (node (node (lf 14027071633) (lf 1080989262411497556) (lf 14027071633) (lf 14027071633)) (node (lf 1515681) (lf 8117234003248553295886) (lf 1515681) (lf 1515681)) (node (lf 9003074085041039229124) (lf 8191183119025716002848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3187075)) (node (node (lf 2214813709) (lf 1022439170734014478) (lf 2214813709) (lf 2214813709)) (node (lf 51132727140421) (lf 8560172033800502018062) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177933) (lf 8117504242315940200504) (lf 16175177933) (lf 16175177933)) (lf 8926494778)) (node (node (lf 819747502366670982) (lf 1044959919260631078) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 51132995510293) (lf 7969849205141493235732) (lf 51132995510293) (lf 51132995510293)) (lf 16712130743) (lf 8321974318))) (node (node (node (lf 1646725) (lf 1080981565829988410) (lf 1646725) (lf 1646725)) (node (lf 135802102669463) (lf 6125039685380314759180) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 8117306067439661121562) (lf 1843297) (lf 1843297)) (lf 3309881)) (node (node (lf 1220629) (lf 9150621006130030886998) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 5903651735997144842254) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 8117504229121800667168) (lf 1908841) (lf 1908841)) (lf 8925904942)) (node (node (lf 4228128791) (lf 1022405086409916438) (lf 4228128791) (lf 4228128791)) (node (lf 14966988999) (lf 7010438369321756573716) (lf 14966988999) (lf 14966988999)) (node (lf 7584161873) (lf 8560289163674697580624) (lf 7584161873) (lf 7584161873)) (lf 1080981567373705302)) (node (node (lf 11342766245) (lf 1022431477373730878) (lf 11342766245) (lf 11342766245)) (node (lf 122610110881943) (lf 5903651740395191353366) (lf 122610110881943) (lf 122610110881943)) (lf 1121531563521933528) (lf 100059450884148)))) (node (node (node (node (lf 1204357) (lf 1117015860944044084) (lf 1204357) (lf 1204357)) (node (lf 11879620749) (lf 1044959922616074328) (lf 11879620749) (lf 11879620749)) (node (lf 66526963769429) (lf 8560009908611962896406) (lf 66526963769429) (lf 66526963769429)) (lf 3162371)) (node (node (lf 9887797105876965343236) (lf 1117004865827668044) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16711622839) (lf 7231979437793722482700) (lf 16711622839) (lf 16711622839)) (node (lf 123710025179345) (lf 8117450182627737239578) (lf 123710025179345) (lf 123710025179345)) (lf 3375445)) (node (node (lf 963870386017198214) (lf 1022398488668962828) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 14430036163) (lf 8117288046444081840142) (lf 14430036163) (lf 14430036163)) (node (lf 9150666052579048063176) (lf 8560081975002093977638) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 8926494772)) (node (node (lf 270353) (lf 1044959918455324698) (lf 270353) (lf 270353)) (node (lf 12396716473473078722576) (lf 6125039689778361270292) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2023635) (lf 1080990363466727526))) (node (node (node (lf 565253) (lf 1035927976699134006) (lf 565253) (lf 565253)) (node (lf 1369121227842846736) (lf 6124985642184786214924) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1117015867454455960) (lf 8191183113528157863958) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3244303)) (node (node (lf 5435957261) (lf 1008923970718318676) (lf 5435957261) (lf 5435957261)) (node (lf 516155) (lf 8560289126291302236172) (lf 516155) (lf 516155)) (node (lf 1859779) (lf 7010510433512864399392) (lf 1859779) (lf 1859779)) (lf 3506533)) (node (node (lf 14563877015) (lf 1022398488803180558) (lf 14563877015) (lf 14563877015)) (node (lf 14027399367) (lf 8191147080333092323342) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 8560145030894435418160) (lf 1941675) (lf 1941675)) (lf 123154228576314)) (node (node (lf 55528894308389) (lf 1022424878559035428) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728595) (lf 7231916391796985692180) (lf 1728595) (lf 1728595)) (lf 16712114405) (lf 1008906378532012078))) (node (node (node (lf 335889) (lf 112155823800378) (lf 335889) (lf 335889)) (node (lf 11363716797751741530132) (lf 8191029985643268849676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389369941) (lf 6125039693076896153626) (lf 8389369941) (lf 8389369941)) (lf 3457327)) (node (node (lf 1543675923) (lf 126452159529044) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 5903633721598635327502) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7674701306558673305632) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 6241345549) (lf 1022405086275698708) (lf 6241345549) (lf 6241345549)) (node (lf 121510062301381) (lf 7969930266636251168782) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941709) (lf 8117504245614475083838) (lf 1941709) (lf 1941709)) (lf 1117004866700378188)) (node (node (lf 1035927981061849222) (lf 1022431476434206768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726246480931749908) (lf 8117450179329202356244) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2039929) (lf 123151745450030))) (node (node (node (lf 1384601) (lf 1117015860944044090) (lf 1384601) (lf 1384601)) (node (lf 105015642742935) (lf 7305631306099873546252) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338129) (lf 7010555466210603302938) (lf 6510338129) (lf 6510338129)) (lf 3473723)) (node (node (lf 83572884127876) (lf 1117010363654537302) (lf 83572884127876) (lf 83572884127876)) (node (lf 97926681115941660810297348) (lf 7010456380421731205134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 8191327234213792120864) (lf 66528037642343) (lf 66528037642343)) (lf 123154228576302)) (node (node (lf 6375858209) (lf 1022418280549646358) (lf 6375858209) (lf 6375858209)) (node (lf 14966988943) (lf 7969669061156398088212) (lf 14966988943) (lf 14966988943)) (lf 132507192074449) (lf 117656670666838)) (node (node (lf 12416524453) (lf 1022431477776384068) (lf 12416524453) (lf 12416524453)) (node (lf 122609976631447) (lf 7231817313704694988822) (lf 122609976631447) (lf 122609976631447)) (lf 1121531562716496056) (lf 100063880069172)))) (node (node (node (node (lf 1204359) (lf 1117024657037197364) (lf 1204359) (lf 1204359)) (node (lf 1941669) (lf 5682236762817187397644) (lf 1941669) (lf 1941669)) (node (lf 123709622509769) (lf 7010510428015306260502) (lf 123709622509769) (lf 123709622509769)) (lf 3178761)) (node (node (lf 918813498284261508) (lf 8855401037858544992332) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1116994424628641944) (lf 8191210129628363997196) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709890961569) (lf 8560226083593100328986) (lf 123709890961569) (lf 123709890961569)) (lf 3359063)) (node (node (lf 2214797335) (lf 1022407284762116108) (lf 2214797335) (lf 2214797335)) (node (lf 1646665) (lf 7305649321597894688782) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 8560118003799113007142) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 918834388602028086)) (node (node (lf 15100813465) (lf 1022418281220735008) (lf 15100813465) (lf 15100813465)) (node (lf 14027432081) (lf 7231844334202947633172) (lf 14027432081) (lf 14027432081)) (lf 1728691) (lf 131949717749765))) (node (node (node (lf 1613957) (lf 9150548930943806783542) (lf 1613957) (lf 1613957)) (node (lf 1450129) (lf 7231790286609372577804) (lf 1450129) (lf 1450129)) (node (lf 14967005339) (lf 8117423158830949711894) (lf 14967005339) (lf 14967005339)) (lf 3375389)) (node (node (lf 9731956877) (lf 1117010363385823316) (lf 9731956877) (lf 9731956877)) (node (lf 516143) (lf 6124985643284297842702) (lf 516143) (lf 516143)) (node (lf 107598678076773038304280644) (lf 7305703374689027883040) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457387)) (node (node (lf 12416458905) (lf 1022408384407977998) (lf 12416458905) (lf 12416458905)) (node (lf 14564270277) (lf 7674674275065304383502) (lf 14564270277) (lf 14564270277)) (node (lf 130857723248810) (lf 8191246178216592326704) (lf 130857723248810) (lf 130857723248810)) (lf 126452897726522)) (node (node (lf 10773348927599102173188) (lf 1044959919126413348) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1761491) (lf 8191147083631627206676) (lf 1761491) (lf 1761491)) (lf 974951) (lf 112155286781998))) (node (node (node (lf 79791760605869320014184452) (lf 1117004865827602490) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34638441930775) (lf 6789095450437302304780) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 7231844337501482516506) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 12013707411) (lf 8412724221582542372950) (lf 12013707411) (lf 12013707411)) (node (lf 14161600707) (lf 7010438366023221690382) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 8560145022098342395936) (lf 131407277777095) (lf 131407277777095)) (lf 3539325)) (node (node (lf 6241296397) (lf 1022421578950361108) (lf 6241296397) (lf 6241296397)) (node (lf 130306155323533) (lf 8191327224318187470862) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 8191345265104976052286) (lf 7449927727) (lf 7449927727)) (lf 123151745449991)) (node (node (lf 3825541159) (lf 1044959919931719728) (lf 3825541159) (lf 3825541159)) (node (lf 52232775720983) (lf 8117504222524730900500) (lf 52232775720983) (lf 52232775720983)) (lf 8120901689) (lf 1080987063388209198))) (node (node (node (lf 1006739467) (lf 125352647884858) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 8191075021639542636556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321753) (lf 8191147086930162090010) (lf 6510321753) (lf 6510321753)) (lf 3547567)) (node (node (lf 1237015) (lf 8855473106447699329120) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 7969687072256372719630) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835916005) (lf 8560289137286418513952) (lf 136904835916005) (lf 136904835916005)) (lf 131950321729582)) (node (node (lf 4228079631) (lf 1022435872735952918) (lf 4228079631) (lf 4228079631)) (node (lf 16040648847) (lf 5903651739295679725588) (lf 16040648847) (lf 16040648847)) (lf 8892402629997261095088) (lf 1035951068658057312)) (node (node (lf 15637881001) (lf 1044959921273897028) (lf 15637881001) (lf 15637881001)) (node (lf 9076798002144061571270) (lf 8117261029244364079126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 778303) (lf 8321974324))))) (node (node (node (node (node (lf 155659) (lf 131948912214068) (lf 155659) (lf 155659)) (node (lf 3154468875) (lf 1044959921408114758) (lf 3154468875) (lf 3154468875)) (node (lf 9076798001593970114710) (lf 7010483406417541988374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991345)) (node (node (lf 10403045515) (lf 131949717749818) (lf 10403045515) (lf 10403045515)) (node (lf 66524279136309) (lf 7674638245168773726220) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288977) (lf 7231979445490303877146) (lf 6510288977) (lf 6510288977)) (lf 3211591)) (node (node (lf 100615582834835) (lf 1035953266943115364) (lf 100615582834835) (lf 100615582834835)) (node (lf 56630687883331) (lf 6125039686479826386958) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835915945) (lf 8117396144929766834212) (lf 136904835915945) (lf 136904835915945)) (lf 8925954100)) (node (node (lf 6375858199) (lf 1022407285701640218) (lf 6375858199) (lf 6375858199)) (node (lf 130856783577230) (lf 7305604288900155785236) (lf 130856783577230) (lf 130856783577230)) (lf 974899) (lf 1035953267547095140))) (node (node (node (lf 1335443) (lf 1035927976698921014) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 7674485122781442850828) (lf 34637904994319) (lf 34637904994319)) (node (lf 136904298930377) (lf 8117360108436166410262) (lf 136904298930377) (lf 136904298930377)) (lf 3326217)) (node (node (lf 1187857) (lf 8855464088253328293964) (lf 1187857) (lf 1187857)) (node (lf 11584834533905444192282) (lf 8117504218126684389388) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1013431976714698912) (lf 8560289133987883630618) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293529)) (node (node (lf 5972893717) (lf 1022424876948422668) (lf 5972893717) (lf 5972893717)) (node (lf 5436416069) (lf 8117315068041846112270) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 8117504232420335550502) (lf 909411) (lf 909411)) (lf 1080963973643681797)) (node (node (lf 11208532131) (lf 1022435873407041568) (lf 11208532131) (lf 11208532131)) (node (lf 16174948497) (lf 8191075026037589147668) (lf 16174948497) (lf 16174948497)) (lf 8121131093) (lf 136348502556792))) (node (node (node (lf 1171591) (lf 8855464076158700388406) (lf 1171591) (lf 1171591)) (node (lf 3691421747) (lf 8191020978444014092300) (lf 3691421747) (lf 3691421747)) (node (lf 1810525) (lf 8191291199919214952470) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 11879456909) (lf 1117015860944044116) (lf 11879456909) (lf 11879456909)) (node (lf 12819308705) (lf 7305577264003856629774) (lf 12819308705) (lf 12819308705)) (node (lf 134705812644005) (lf 7010591498306157215776) (lf 134705812644005) (lf 134705812644005)) (lf 3424627)) (node (node (lf 483355) (lf 1022431474152505358) (lf 483355) (lf 483355)) (node (lf 1679437) (lf 8117423154432903200782) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 7674701319752812838968) (lf 7315693645) (lf 7315693645)) (lf 136348368306234)) (node (node (lf 56628540203047) (lf 1022425978204897318) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933972369477) (lf 8191183112428646236180) (lf 48933972369477) (lf 48933972369477)) (lf 7986667575) (lf 126450682773550))) (node (node (node (lf 1646727) (lf 8322187322) (lf 1646727) (lf 1646727)) (node (lf 101717107957911) (lf 8117261023746805940236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 8191075029336124031002) (lf 1843423) (lf 1843423)) (lf 3211577)) (node (node (lf 12013756563) (lf 9150611998930776129622) (lf 12013756563) (lf 12013756563)) (node (lf 55530505150531) (lf 8117243010447808053262) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 8117459193125526880288) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473791)) (node (node (lf 4228128795) (lf 1022438071625023508) (lf 4228128795) (lf 4228128795)) (node (lf 1062970472298815628) (lf 5903633724897170210836) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1974385) (lf 8560262136579375169606) (lf 1974385) (lf 1974385)) (lf 1008923973335646294)) (node (node (lf 3825606697) (lf 1022438074040942648) (lf 3825606697) (lf 3825606697)) (node (lf 119311441748167) (lf 8560262109091584475156) (lf 119311441748167) (lf 119311441748167)) (lf 136905641238713) (lf 1117024657037197358)))) (node (node (node (node (lf 548899) (lf 1117010363385823284) (lf 548899) (lf 548899)) (node (lf 1400997) (lf 1044959922079203408) (lf 1400997) (lf 1400997)) (node (lf 66526426882133) (lf 7969714098252183502870) (lf 66526426882133) (lf 66526426882133)) (lf 8389599329)) (node (node (lf 1155085) (lf 1026932871938080844) (lf 1155085) (lf 1155085)) (node (lf 11511308765289616048152) (lf 7010591487311040937996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025212121) (lf 8117423161029972967450) (lf 123710025212121) (lf 123710025212121)) (lf 3244369)) (node (node (lf 819738705199775878) (lf 1117019159747559526) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12027736550504384708614) (lf 7231844330904412749838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 7969786164642314584102) (lf 136904835899561) (lf 136904835899561)) (lf 126452763508788)) (node (node (lf 10551960982613441822734) (lf 1022431474957811738) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12396716473473078755400) (lf 8191048004439824875540) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 2007251) (lf 1117018060839911524))) (node (node (node (lf 106501) (lf 8855355989767643299894) (lf 106501) (lf 106501)) (node (lf 91277957943850287122137102) (lf 5682263784414951669772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1117015867454570648) (lf 7674674279463350894614) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326221)) (node (node (lf 5435957263) (lf 9150666036628746534988) (lf 5435957263) (lf 5435957263)) (node (lf 4228341815) (lf 8191327223218675843084) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 8191093047033168429088) (lf 843875) (lf 843875)) (lf 3391845)) (node (node (lf 10268893333) (lf 1022438071088152588) (lf 10268893333) (lf 10268893333)) (node (lf 7047094345) (lf 7305703364793423233038) (lf 7047094345) (lf 7047094345)) (node (lf 13355938164704931299370) (lf 7969849220534656024624) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 1116992772206690358)) (node (node (lf 8338730055520019054755) (lf 1022408385884373028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132506252353737) (lf 7010510426915794632724) (lf 132506252353737) (lf 132506252353737)) (lf 7852564565) (lf 131948911951918))) (node (node (node (lf 598023) (lf 9150666024534118629430) (lf 598023) (lf 598023)) (node (lf 12282388627) (lf 7010438364923710062604) (lf 12282388627) (lf 12282388627)) (node (lf 8389402717) (lf 8560280124589605617686) (lf 8389402717) (lf 8389402717)) (lf 3162407)) (node (node (lf 14027202705) (lf 1117018059967332436) (lf 14027202705) (lf 14027202705)) (node (lf 1450145) (lf 8191020979543525720078) (lf 1450145) (lf 1450145)) (node (lf 9003074085041039229092) (lf 8560118000500578123808) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3219847)) (node (node (lf 6241394715) (lf 1044959917650018318) (lf 6241394715) (lf 6241394715)) (node (lf 44535388872717) (lf 7969885230639977381902) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974509) (lf 8191291218610912624696) (lf 1974509) (lf 1974509)) (lf 9060712506)) (node (node (lf 1035920284480454790) (lf 1022418282294476848) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102762974726248130400632900) (lf 8117423157731438084116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781975) (lf 112155823800366))) (node (node (node (lf 1253521) (lf 117656066375738) (lf 1253521) (lf 1253521)) (node (lf 105015642841255) (lf 6493974566855176880140) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690018385) (lf 6789149501329412243482) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 3556941843) (lf 1035945570361720918) (lf 3556941843) (lf 3556941843)) (node (lf 55531042086981) (lf 6125012664882062114830) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 8191291205416773091360) (lf 62129454243941) (lf 62129454243941)) (lf 100064484048942)) (node (node (lf 6375612439) (lf 1022407285433204758) (lf 6375612439) (lf 6375612439)) (node (lf 16040730823) (lf 7231799298206673846292) (lf 16040730823) (lf 16040730823)) (lf 7584161841) (lf 1117010363385823237)) (node (node (lf 11879653543) (lf 1022435875420307518) (lf 11879653543) (lf 11879653543)) (node (lf 135804250415303) (lf 6493947550754970746902) (lf 135804250415303) (lf 135804250415303)) (lf 1121531563521933496) (lf 100061195714612)))) (node (node (node (node (lf 1335429) (lf 123153624596532) (lf 1335429) (lf 1335429)) (node (lf 1450125) (lf 1044959922884509788) (lf 1450125) (lf 1450125)) (node (lf 103971162662587912732344344) (lf 7010501420816051503126) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227907)) (node (node (lf 9731940491) (lf 112158508220492) (lf 9731940491) (lf 9731940491)) (node (lf 136901614297257) (lf 7674701295563557027852) (lf 136901614297257) (lf 136901614297257)) (node (lf 123710025179297) (lf 8117459189826991996954) (lf 123710025179297) (lf 123710025179297)) (lf 3424597)) (node (node (lf 963870385950048390) (lf 1022399588180606988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15503777987) (lf 8191075022739054264334) (lf 15503777987) (lf 15503777987)) (node (lf 9150666052579048063144) (lf 7674674288259443916838) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 9060712500)) (node (node (lf 794657) (lf 1022407286104293408) (lf 794657) (lf 794657)) (node (lf 101553901350691461164236816) (lf 6493974571253223391252) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023603) (lf 1117019160485757030))) (node (node (node (lf 1155205) (lf 1080963973643927606) (lf 1155205) (lf 1155205)) (node (lf 11216124826914795094032) (lf 6493920523659648335884) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14967087315) (lf 7305766419586253045782) (lf 14967087315) (lf 14967087315)) (lf 3162391)) (node (node (lf 3288604689) (lf 1026938369496236116) (lf 3288604689) (lf 3288604689)) (node (lf 4228309039) (lf 5534689832924518449166) (lf 4228309039) (lf 4228309039)) (node (lf 1859747) (lf 6789194540624220913696) (lf 1859747) (lf 1859747)) (lf 3408231)) (node (node (lf 10805780629) (lf 1022399588314824718) (lf 10805780629) (lf 10805780629)) (node (lf 14564270279) (lf 8560081961807954444302) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 7305793455477668479024) (lf 1958115) (lf 1958115)) (lf 123154362794042)) (node (node (lf 10773132748219717271556) (lf 1022425978070679588) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5839167571) (lf 7674638249566820237332) (lf 5839167571) (lf 5839167571)) (lf 16645005540) (lf 1080963973643681838))) (node (node (node (lf 598033) (lf 1008918473160097850) (lf 598033) (lf 598033)) (node (lf 11363716796102272647188) (lf 5903651734897633214476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8389369933) (lf 6493974574551758274586) (lf 8389369933) (lf 8389369933)) (lf 3178801)) (node (node (lf 3422740499) (lf 1117024657037197396) (lf 3422740499) (lf 3422740499)) (node (lf 4765294659) (lf 6124994650483552600078) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7969849211738563002400) (lf 57731273252903) (lf 57731273252903)) (lf 3441021)) (node (node (lf 2214764557) (lf 1022407285298987028) (lf 2214764557) (lf 2214764557)) (node (lf 114912724033677) (lf 8117504219226196017166) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 8191291221909447508030) (lf 1957999) (lf 1957999)) (lf 112159112527948)) (node (node (lf 1384489) (lf 1022435874480783408) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400518164) (lf 8191237155624174780436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8121147449) (lf 131948912214062))) (node (node (node (lf 1646745) (lf 123153624596538) (lf 1646745) (lf 1646745)) (node (lf 135802505322647) (lf 7674566187574735667212) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 7674638252865355120666) (lf 53332689952801) (lf 53332689952801)) (lf 3506491)) (node (node (lf 83572884127876) (lf 8486529217773582450784) (lf 83572884127876) (lf 83572884127876)) (node (lf 125907840311491) (lf 7231817309306648477710) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 8560262115688654241824) (lf 66528037642341) (lf 66528037642341)) (lf 123154362794030)) (node (node (lf 1812127759) (lf 1022424877619511318) (lf 1812127759) (lf 1812127759)) (node (lf 16040730767) (lf 8117243013746342936596) (lf 16040730767) (lf 16040730767)) (lf 132506789224625) (lf 117656804884566)) (node (node (lf 15637749925) (lf 1022435875822960708) (lf 15637749925) (lf 15637749925)) (node (lf 118211661586583) (lf 7305604289999667413014) (lf 118211661586583) (lf 118211661586583)) (lf 1121530463204868280) (lf 123151745237044)))) (node (node (node (node (lf 1597575) (lf 131949717749812) (lf 1597575) (lf 1597575)) (node (lf 1941645) (lf 5903597691702104670220) (lf 1941645) (lf 1941645)) (node (lf 136904298930391) (lf 7674593214670058078230) (lf 136904298930391) (lf 136904298930391)) (lf 3211529)) (node (node (lf 1171471) (lf 9150548943038434689100) (lf 1171471) (lf 1171471)) (node (lf 1414164371814629418) (lf 8560145011103226118156) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709890896033) (lf 8117540254620284813338) (lf 123709890896033) (lf 123709890896033)) (lf 3408215)) (node (node (lf 3825410071) (lf 1022408384273760268) (lf 3825410071) (lf 3825410071)) (node (lf 4899528773) (lf 8117306060842591354894) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052578913616040) (lf 7674701309857208188966) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 100064618512438)) (node (node (lf 15100813457) (lf 1022421579755667488) (lf 15100813457) (lf 15100813457)) (node (lf 15101206729) (lf 7305631310497920057364) (lf 15101206729) (lf 15101206729)) (lf 1108019663920054450) (lf 131950321827952))) (node (node (node (lf 122887) (lf 8486511180285328752694) (lf 122887) (lf 122887)) (node (lf 1974449) (lf 7305577262904345001996) (lf 1974449) (lf 1974449)) (node (lf 14899970258) (lf 8191210135125922136086) (lf 14899970258) (lf 14899970258)) (lf 3490077)) (node (node (lf 10805715087) (lf 117656066375764) (lf 10805715087) (lf 10805715087)) (node (lf 1564854) (lf 6493920524759159963662) (lf 1564854) (lf 1564854)) (node (lf 107598678076771388835266596) (lf 7674638256163890004000) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3285391)) (node (node (lf 14563942553) (lf 1022413881966198798) (lf 14563942553) (lf 14563942553)) (node (lf 15638012101) (lf 8117396132835138928654) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 8560181059691454447664) (lf 1941613) (lf 1941613)) (lf 131948912001029)) (node (node (lf 15369281699) (lf 1022413883576811558) (lf 15369281699) (lf 15369281699)) (node (lf 14430134467) (lf 8560081965106489327636) (lf 14430134467) (lf 14430134467)) (lf 974935) (lf 5637619758))) (node (node (node (lf 1106053) (lf 112158508154938) (lf 1106053) (lf 1106053)) (node (lf 31339772698647) (lf 7010456379322219577356) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 7305631313796454940698) (lf 6510338135) (lf 6510338135)) (lf 3375413)) (node (node (lf 14161191059) (lf 8855446079352376918102) (lf 14161191059) (lf 14161191059)) (node (lf 1017928977795809475) (lf 7231799294908138962958) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 131407277777063) (lf 7305793446681575456800) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)) (node (node (lf 1279072873855795220) (lf 1022424877485293588) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 121509793800333) (lf 8191345238716696985614) (lf 121509793800333) (lf 121509793800333)) (node (lf 909359) (lf 8117540277710028996676) (lf 909359) (lf 909359)) (lf 123154362794068)) (node (node (lf 7046766631) (lf 1022421581366280248) (lf 7046766631) (lf 7046766631)) (node (lf 48934106488855) (lf 8191291198819703324692) (lf 48934106488855) (lf 48934106488855)) (lf 66527500640313) (lf 1117015860944044078))) (node (node (node (lf 1812045835) (lf 1080990361923141690) (lf 1812045835) (lf 1812045835)) (node (lf 9076626847213796245654) (lf 8560009903114404757516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555800609) (lf 8560081968405024210970) (lf 53332555800609) (lf 53332555800609)) (lf 3195205)) (node (node (lf 5838675991) (lf 1035951067919859808) (lf 5838675991) (lf 5838675991)) (node (lf 1026932878448541828) (lf 8117261024846317568014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803303) (lf 6789149506826970382372) (lf 136905372803303) (lf 136905372803303)) (lf 136348368306222)) (node (node (lf 6375563279) (lf 1022438071759241238) (lf 6375563279) (lf 6375563279)) (node (lf 16040845455) (lf 6125012668180596998164) (lf 16040845455) (lf 16040845455)) (lf 1085498367919390896) (lf 1080987064797626464)) (node (node (lf 8560118009301034123428) (lf 1022431477910601798) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8191327264458147414166) (lf 8191048005539336503318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1720439936224313406) (lf 1080976068271767604))))) (node (node (node (node (node (lf 286731) (lf 8322187316) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 1022435876628267088) (lf 1400995) (lf 1400995)) (node (lf 1777753) (lf 7231844335302459260950) (lf 1777753) (lf 1777753)) (lf 991329)) (node (node (lf 11476787339) (lf 136347764326458) (lf 11476787339) (lf 11476787339)) (node (lf 11511025036863824265240) (lf 8117360102938608271372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 7305766421785276301338) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 118207768879251) (lf 1080989263216902244) (lf 118207768879251) (lf 118207768879251)) (node (lf 12027664485213765386246) (lf 6493974567954688507918) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803301) (lf 8117423166527531106340) (lf 136905372803301) (lf 136905372803301)) (lf 112159112134708)) (node (node (lf 6375858191) (lf 1022408385213284378) (lf 6375858191) (lf 6375858191)) (node (lf 1071978771065127054) (lf 7674539170375017906196) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 13651122103079349665842) (lf 1035953267681312868))) (node (node (node (lf 1597587) (lf 1080963973643714614) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 8117206980551277395980) (lf 34637770711055) (lf 34637770711055)) (node (lf 136904298930329) (lf 8191147084731138834454) (lf 136904298930329) (lf 136904298930329)) (lf 3178765)) (node (node (lf 1140973581) (lf 8855473095452583051340) (lf 1140973581) (lf 1140973581)) (node (lf 1564735) (lf 8191291194421656813580) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 6493992592248802672672) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3318163)) (node (node (lf 3825475609) (lf 1022425976460066828) (lf 3825475609) (lf 3825475609)) (node (lf 5973286981) (lf 8191102044336818536462) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 8117396151526836600880) (lf 909355) (lf 909355)) (lf 1080963975053443126)) (node (node (lf 12013838499) (lf 1022438072430329888) (lf 12013838499) (lf 12013838499)) (node (lf 132506252353741) (lf 8560009907512451268628) (lf 132506252353741) (lf 132506252353741)) (lf 8389566565) (lf 100059182432302))) (node (node (node (lf 1237127) (lf 9150611981338590085174) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 8559955859918876213260) (lf 3959857203) (lf 3959857203)) (node (lf 68725987057749) (lf 8560226081394077073430) (lf 68725987057749) (lf 68725987057749)) (lf 3195173)) (node (node (lf 14026940557) (lf 123153624596564) (lf 14026940557) (lf 14026940557)) (node (lf 12819243169) (lf 7674512145478718750734) (lf 12819243169) (lf 12819243169)) (node (lf 128108474179749) (lf 7969822190140798730272) (lf 128108474179749) (lf 128108474179749)) (lf 3252619)) (node (node (lf 10403070090) (lf 1022435872199081998) (lf 10403070090) (lf 10403070090)) (node (lf 51132458688581) (lf 8191210130727875624974) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501005) (lf 8117423177522647384120) (lf 8389501005) (lf 8389501005)) (lf 136347495383047)) (node (node (lf 88858040197222780681601030) (lf 1022435873809694758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51133264076869) (lf 7231979442191768993812) (lf 51133264076869) (lf 51133264076869)) (lf 16712130791) (lf 131948912001070))) (node (node (node (lf 1253509) (lf 1008923970718318650) (lf 1253509) (lf 1253509)) (node (lf 101717107859607) (lf 8191048000041778364428) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321431) (lf 8560009910810986151962) (lf 15101321431) (lf 15101321431)) (lf 3227961)) (node (node (lf 14161240211) (lf 1026938371106963542) (lf 14161240211) (lf 14161240211)) (node (lf 46734412161093) (lf 8191029986742780477454) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 8560181050895361425440) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506559)) (node (node (lf 6375612443) (lf 1022439171136667668) (lf 6375612443) (lf 6375612443)) (node (lf 1062970472097415308) (lf 6493929535256949604372) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210993) (lf 8560289158177139441734) (lf 7584210993) (lf 7584210993)) (lf 1026938371845161046)) (node (node (lf 7046832169) (lf 1044959920468590648) (lf 7046832169) (lf 7046832169)) (node (lf 119311441748119) (lf 8191345242015231868948) (lf 119311441748119) (lf 119311441748119)) (lf 136905641107641) (lf 131949717749806)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656066375732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400973) (lf 1022438076188426328) (lf 1400973) (lf 1400973)) (node (lf 66526963769431) (lf 8117288050842128351254) (lf 66526963769431) (lf 66526963769431)) (lf 8389533793)) (node (node (lf 5167489035) (lf 1035940071327039564) (lf 5167489035) (lf 5167489035)) (node (lf 12416639145) (lf 8117396131735627300876) (lf 12416639145) (lf 12416639145)) (node (lf 123710025212113) (lf 8191210137324945391642) (lf 123710025212113) (lf 123710025212113)) (lf 3260753)) (node (node (lf 963853893275631750) (lf 1117024657305698416) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14430052551) (lf 7674566188674247294990) (lf 14430052551) (lf 14430052551)) (node (lf 136905372803273) (lf 8117360117232259432486) (lf 136905372803273) (lf 136905372803273)) (lf 131950321729588)) (node (node (lf 1318945) (lf 1022435873004388378) (lf 1318945) (lf 1318945)) (node (lf 12396644407632368042000) (lf 8559982885914686996500) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007219) (lf 1117018059967332359))) (node (node (node (lf 172037) (lf 963870381587464246) (lf 172037) (lf 172037)) (node (lf 91277957943849737030778894) (lf 5903624713299868942348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1117012018962432152) (lf 7969822184643240591382) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162383)) (node (node (lf 2214731789) (lf 1080976069077368908) (lf 2214731789) (lf 2214731789)) (node (lf 4228341807) (lf 8191345237617185357836) (lf 4228341807) (lf 4228341807)) (node (lf 1876195) (lf 6494001599448057430048) (lf 1876195) (lf 1876195)) (lf 3424613)) (node (node (lf 10805780631) (lf 1022439170599796748) (lf 10805780631) (lf 10805780631)) (node (lf 7047159881) (lf 7674638246268285353998) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 8117423173124600873008) (lf 1958125) (lf 1958125)) (lf 100064618840118)) (node (node (lf 1351717) (lf 1022413883442593828) (lf 1351717) (lf 1351717)) (node (lf 132506252353681) (lf 6789194534027151147028) (lf 132506252353681) (lf 132506252353681)) (lf 7852564533) (lf 100059450884142))) (node (node (node (lf 598021) (lf 1080963974449463350) (lf 598021) (lf 598021)) (node (lf 100067571941522) (lf 7674521151578461880332) (lf 100067571941522) (lf 100067571941522)) (node (lf 68725718556749) (lf 8560289131788860375062) (lf 68725718556749) (lf 68725718556749)) (lf 3211559)) (node (node (lf 7674638256168252850316) (lf 1080990361923141716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416589985) (lf 8559955861018387841038) (lf 12416589985) (lf 12416589985)) (node (lf 8707908163813707907236) (lf 7231979448788838760480) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375485)) (node (node (lf 1812111373) (lf 1022399588717477908) (lf 1812111373) (lf 1812111373)) (node (lf 51132458639373) (lf 8117459183229922230286) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 8117450202418946539582) (lf 15906676941) (lf 15906676941)) (lf 112159112200268)) (node (node (lf 8486322021408760414342) (lf 1022424879364341808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102762089264516544363790356) (lf 8191210134026410508308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781943) (lf 1080976068271767598))) (node (node (node (lf 1384593) (lf 1035951066443415610) (lf 1384593) (lf 1384593)) (node (lf 105015642841239) (lf 6789122472035066576908) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338137) (lf 7010510430214329516058) (lf 6510338137) (lf 6510338137)) (lf 3391803)) (node (node (lf 5704458261) (lf 9150666042126304673878) (lf 5704458261) (lf 5704458261)) (node (lf 97926090784102505085681668) (lf 6493947546356924235790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 8560226086891635212320) (lf 66527500755045) (lf 66527500755045)) (lf 8925954094)) (node (node (lf 4228128783) (lf 1022408384944848918) (lf 4228128783) (lf 4228128783)) (node (lf 14027382927) (lf 7305586274501646270484) (lf 14027382927) (lf 14027382927)) (lf 62129454063665) (lf 1117010364392734806)) (node (node (lf 12416524455) (lf 1022439173955239998) (lf 12416524455) (lf 12416524455)) (node (lf 119311441649815) (lf 6789095455934860443670) (lf 119311441649815) (lf 119311441649815)) (lf 1121531563521802424) (lf 1008906378532012084)))) (node (node (node (node (lf 1597573) (lf 125352647884852) (lf 1597573) (lf 1597573)) (node (lf 1941681) (lf 1044959923018727518) (lf 1941681) (lf 1941681)) (node (lf 103972048137830297584074776) (lf 8117306065240637866006) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3416479)) (node (node (lf 13758472331) (lf 8265105227498765598796) (lf 13758472331) (lf 13758472331)) (node (lf 16711622825) (lf 7969849200743446724620) (lf 16711622825) (lf 16711622825)) (node (lf 123710025113761) (lf 8117504225823265783834) (lf 123710025113761) (lf 123710025113761)) (lf 3473749)) (node (node (lf 1253401) (lf 1022401787203895308) (lf 1253401) (lf 1253401)) (node (lf 15503909063) (lf 8560009904213916385294) (lf 15503909063) (lf 15503909063)) (node (lf 8855486620552901755048) (lf 7969822193439333613606) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 100064484081718)) (node (node (lf 6509830169) (lf 1022408385615937568) (lf 6509830169) (lf 6509830169)) (node (lf 15101206733) (lf 6789122476433113088020) (lf 15101206733) (lf 15101206733)) (lf 1859795) (lf 126452763689062))) (node (node (node (lf 1220741) (lf 8265105215404137693238) (lf 1220741) (lf 1220741)) (node (lf 1369155862660448272) (lf 6789068428839538032652) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14967087259) (lf 7674701301061115166742) (lf 14967087259) (lf 14967087259)) (lf 3277079)) (node (node (lf 5436088337) (lf 1035945568885194836) (lf 5436088337) (lf 5436088337)) (node (lf 4228309039) (lf 5682263785514463297550) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 7010555469509138186272) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 12416393365) (lf 1022405085873045518) (lf 12416393365) (lf 12416393365)) (node (lf 15638012103) (lf 7010591488410552565774) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 8191237171017337569328) (lf 1958059) (lf 1958059)) (lf 125353251864634)) (node (node (lf 10773348921001831055364) (lf 1022435873675477028) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5704933443) (lf 7969786154746709934100) (lf 5704933443) (lf 5704933443)) (lf 991351) (lf 1116992771199516718))) (node (node (node (lf 598041) (lf 1035940071326974010) (lf 598041) (lf 598041)) (node (lf 1499191) (lf 6125012663782550487052) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 6789122479731647971354) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 10134659219) (lf 131949717749844) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 6493929531958414721038) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 8117423164328507850784) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473789)) (node (node (lf 6241394709) (lf 1022408384810631188) (lf 6241394709) (lf 6241394709)) (node (lf 130306960662733) (lf 8191291195521168441358) (lf 130306960662733) (lf 130306960662733)) (node (lf 925807) (lf 8560226103384309628990) (lf 925807) (lf 925807)) (lf 117656804573268)) (node (node (lf 2751782949) (lf 1022438073504071728) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 8117459186528457113620) (lf 1761367) (lf 1761367)) (lf 8121032793) (lf 1008923970718318638))) (node (node (node (lf 1646761) (lf 1035953265466703930) (lf 1646761) (lf 1646761)) (node (lf 7010591510958326464662) (lf 7969714092754625363980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338081) (lf 7969786158045244817434) (lf 6510338081) (lf 6510338081)) (lf 3522875)) (node (node (lf 10000416900) (lf 8855464099248444571744) (lf 10000416900) (lf 10000416900)) (node (lf 918844288368394372) (lf 7305604285601620901902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227497) (lf 8191345248612301635616) (lf 62129454227497) (lf 62129454227497)) (lf 125353251864622)) (node (node (lf 4228079639) (lf 1022425977131155478) (lf 4228079639) (lf 4228079639)) (node (lf 16040845511) (lf 8191029990041315360788) (lf 16040845511) (lf 16040845511)) (lf 1085498367919587536) (lf 1026943869269082208)) (node (node (lf 12416589993) (lf 1022438074846249028) (lf 12416589993) (lf 12416589993)) (node (lf 122609976533143) (lf 7674539171474529533974) (lf 122609976533143) (lf 122609976533143)) (lf 1711436585663037532) (lf 126450682773556)))) (node (node (node (node (lf 1204363) (lf 136347764326452) (lf 1204363) (lf 1204363)) (node (lf 1062946280492531852) (lf 6124958620587021942796) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 123709622509721) (lf 8117315072439892623382) (lf 123709622509721) (lf 123709622509721)) (lf 3227913)) (node (node (lf 3154255887) (lf 963882478765523020) (lf 3154255887) (lf 3154255887)) (node (lf 1414164371814629402) (lf 8117450174931155845132) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622460577) (lf 8191327230915257237530) (lf 123709622460577) (lf 123709622460577)) (lf 3424599)) (node (node (lf 5972893719) (lf 1022413881831981068) (lf 5972893719) (lf 5972893719)) (node (lf 5436416071) (lf 8191093037137563779086) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 7969849215037097885734) (lf 909421) (lf 909421)) (lf 1008906381015384118)) (node (node (lf 123156108083344) (lf 1022424878290599968) (lf 123156108083344) (lf 123156108083344)) (node (lf 16174948553) (lf 7674566191972782178324) (lf 16174948553) (lf 16174948553)) (lf 2007157) (lf 131949717749767))) (node (node (node (lf 188423) (lf 8855446061760190873654) (lf 188423) (lf 188423)) (node (lf 16174686353) (lf 7674512144379207122956) (lf 16174686353) (lf 16174686353)) (node (lf 14899970202) (lf 8560145016600784257046) (lf 14899970202) (lf 14899970202)) (lf 3522845)) (node (node (lf 11879456911) (lf 1026943867054456916) (lf 11879456911) (lf 11879456911)) (node (lf 1564857) (lf 6789068429939049660430) (lf 1564857) (lf 1564857)) (node (lf 134706081112293) (lf 8117360113933724549152) (lf 134706081112293) (lf 134706081112293)) (lf 3482023)) (node (node (lf 14564139161) (lf 1022418280012775438) (lf 14564139161) (lf 14564139161)) (node (lf 14564335817) (lf 8191183109130111352846) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 8191291214212866113584) (lf 8389533805) (lf 8389533805)) (lf 131950321729594)) (node (node (lf 1026913085091496068) (lf 1022418281623388198) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14430134419) (lf 7010591491709087449108) (lf 14430134419) (lf 14430134419)) (lf 974903) (lf 117653516009518))) (node (node (node (lf 1187975) (lf 123151745450042) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 7305604284502109274124) (lf 34638307581975) (lf 34638307581975)) (node (lf 794719) (lf 7674566195271317061658) (lf 794719) (lf 794719)) (lf 3424565)) (node (node (lf 10403111059) (lf 1008923972597448790) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 7305586271203111387150) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 8191237162221244547104) (lf 135805324288199) (lf 135805324288199)) (lf 3383707)) (node (node (lf 1279072873453092876) (lf 1022425976996937748) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1062970472298815684) (lf 8560280120191559106574) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16175194343) (lf 8560262135479863541828) (lf 16175194343) (lf 16175194343)) (lf 131950321729620)) (node (node (lf 3288670245) (lf 1022424879901212728) (lf 3288670245) (lf 3288670245)) (node (lf 52232641372183) (lf 8560226080294565445652) (lf 52232641372183) (lf 52232641372183)) (lf 136905775456473) (lf 123153624596526))) (node (node (node (lf 9597722763) (lf 1117019159478976570) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 8191093036038052151308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321745) (lf 7010591495007622332442) (lf 6510321745) (lf 6510321745)) (lf 3260741)) (node (node (lf 5838659603) (lf 9150666047623862812768) (lf 5838659603) (lf 5838659603)) (node (lf 1026932878649892996) (lf 8191048001141289992206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404873) (lf 8560036937906308562980) (lf 132506789404873) (lf 132506789404873)) (lf 136348502523950)) (node (node (lf 6375858203) (lf 1022439171270885398) (lf 6375858203) (lf 6375858203)) (node (lf 130856783577286) (lf 6493947549655459119124) (lf 130856783577286) (lf 130856783577286)) (lf 1085498367650955440) (lf 1080987064931844192)) (node (node (lf 1400875) (lf 1022435875957178438) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 8559982887014198624278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1024121) (lf 112158508154932))))) (node (node (node (node (node (lf 548875) (lf 1008923970718318644) (lf 548875) (lf 548875)) (node (lf 1400971) (lf 1022438075651555408) (lf 1400971) (lf 1400971)) (node (lf 53332287348821) (lf 7305631311597431685142) (lf 53332287348821) (lf 53332287348821)) (lf 925793)) (node (node (lf 11476885643) (lf 963882476215369804) (lf 11476885643) (lf 11476885643)) (node (lf 94300641405253634983526424) (lf 8191147079233580695564) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510288929) (lf 7674701303260138422298) (lf 6510288929) (lf 6510288929)) (lf 3342663)) (node (node (lf 118209782161559) (lf 1117018060235931748) (lf 118209782161559) (lf 118209782161559)) (node (lf 12027736542807803314182) (lf 6789122473134578204686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388489) (lf 8117504231320823922724) (lf 132506789388489) (lf 132506789388489)) (lf 123154228576308)) (node (node (lf 10551960982613844508694) (lf 1022413882771505178) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 130856783495310) (lf 7969687075554907602964) (lf 130856783495310) (lf 130856783495310)) (lf 2023669) (lf 1080989263820882020))) (node (node (node (lf 1597603) (lf 100063880101942) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 8190993956846249820172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1117015867454570696) (lf 8560081966206000955414) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195149)) (node (node (lf 2214731791) (lf 9150621000632472748108) (lf 2214731791) (lf 2214731791)) (node (lf 34638576148527) (lf 8560226075896518934540) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013430876934635680) (lf 6789140497428692369440) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3514795)) (node (node (lf 5972959257) (lf 1022431474018287628) (lf 5972959257) (lf 5972959257)) (node (lf 7047028805) (lf 7010555459613533536270) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 8560118009296671146032) (lf 811051) (lf 811051)) (lf 1080963973643681799)) (node (node (lf 11476983971) (lf 1022439171941974048) (lf 11476983971) (lf 11476983971)) (node (lf 123709085556881) (lf 7231862348601457147924) (lf 123709085556881) (lf 123709085556881)) (lf 8389566549) (lf 123151745187886))) (node (node (node (lf 1368199) (lf 8855473083357955145782) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 5682272791614206427148) (lf 3959873587) (lf 3959873587)) (node (lf 6510321749) (lf 8191327228716233981974) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 11879587985) (lf 1035953265466703956) (lf 11879587985) (lf 11879587985)) (node (lf 1515697) (lf 7969660050658608447502) (lf 1515697) (lf 1515697)) (node (lf 134705543946405) (lf 8117396142730743578656) (lf 134705543946405) (lf 134705543946405)) (lf 3449251)) (node (node (lf 2214813717) (lf 1022438071222370318) (lf 2214813717) (lf 2214813717)) (node (lf 42336231399437) (lf 7305793436785970806798) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 8191210153817619808312) (lf 16175177957) (lf 16175177957)) (lf 136348502523962)) (node (node (lf 88859811120682653817520134) (lf 1022438072832983078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972254741) (lf 7674701299961603538964) (lf 48933972254741) (lf 48933972254741)) (lf 16712130775) (lf 136347495383086))) (node (node (node (lf 1384581) (lf 1035945568885194810) (lf 1384581) (lf 1384581)) (node (lf 135802102669479) (lf 8559982881516640485388) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 7010501423015074758682) (lf 1827031) (lf 1827031)) (lf 3277113)) (node (node (lf 7748434236364146507923) (lf 8855473100950141190230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530505183301) (lf 8559964868217642598414) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 7969930276531855818784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539327)) (node (node (lf 2214780943) (lf 1044959918052671508) (lf 2214780943) (lf 2214780943)) (node (lf 8707854109071898083468) (lf 6789077440436839301140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194609) (lf 8191327260602071187536) (lf 7584194609) (lf 7584194609)) (lf 1035945571099918422)) (node (node (lf 7046897705) (lf 1022424880303865918) (lf 7046897705) (lf 7046897705)) (node (lf 122610110881991) (lf 8560280123490093989908) (lf 122610110881991) (lf 122610110881991)) (lf 136904835801273) (lf 136347764326446)))) (node (node (node (node (lf 1138821) (lf 1080987063388209204) (lf 1138821) (lf 1138821)) (node (lf 1450149) (lf 1022439175700070488) (lf 1450149) (lf 1450149)) (node (lf 53332287332425) (lf 8191075027137100775446) (lf 53332287332425) (lf 53332287332425)) (lf 8121098337)) (node (node (lf 5167521805) (lf 1080976068271833164) (lf 5167521805) (lf 5167521805)) (node (lf 12416639129) (lf 8191183108030599725068) (lf 12416639129) (lf 12416639129)) (node (lf 123710025212065) (lf 8560145018799807512602) (lf 123710025212065) (lf 123710025212065)) (lf 3342673)) (node (node (lf 7896026202252887867526) (lf 1022395190134030348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15503794375) (lf 7969714093854136991758) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803241) (lf 8191147093527231856678) (lf 136905372803241) (lf 136905372803241)) (lf 136348368306228)) (node (node (lf 270361) (lf 1022438072027676698) (lf 270361) (lf 270361)) (node (lf 12396716473473078755344) (lf 6051252713483388846100) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2023651) (lf 125353252061284))) (node (node (node (lf 303109) (lf 1026920777310175286) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 6051198665889813790732) (lf 1450033) (lf 1450033)) (node (lf 9150593986187843141784) (lf 8117396137233185439766) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3211535)) (node (node (lf 3288473613) (lf 1117004866096398412) (lf 3288473613) (lf 3288473613)) (node (lf 4228341807) (lf 8560280119092047478796) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 6789149504627947126816) (lf 1892579) (lf 1892579)) (lf 3457381)) (node (node (lf 12416393367) (lf 1044959917515800588) (lf 12416393367) (lf 12416393367)) (node (lf 13490512069) (lf 8117360104038119899150) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 8191210149419573297200) (lf 1941731) (lf 1941731)) (lf 123151745236997)) (node (node (lf 55528894275619) (lf 1022418281489170468) (lf 55528894275619) (lf 55528894275619)) (node (lf 8855446076609772716176) (lf 7010555462912068419604) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7852433461) (lf 100061195714606))) (node (node (node (lf 204817) (lf 1116992771468492854) (lf 204817) (lf 204817)) (node (lf 31339638464533) (lf 8117243009348296425484) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820749) (lf 6051252716781923729434) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 1204243) (lf 1117019159478976596) (lf 1204243) (lf 1204243)) (node (lf 104465954111648) (lf 5682272792713718054926) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074083391570215076) (lf 7305766425083811184672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391869)) (node (node (lf 6241345557) (lf 1022401787740766228) (lf 6241345557) (lf 6241345557)) (node (lf 100344827939109294114947140) (lf 8560181040999756775438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941733) (lf 7969930293024530235454) (lf 1941733) (lf 1941733)) (lf 1080976069681348684)) (node (node (lf 1035927981128999046) (lf 1022425978875985968) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102762974726248130400632852) (lf 8560145015501272629268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577650871) (lf 112158508154926))) (node (node (node (lf 1646737) (lf 1080987063388209210) (lf 1646737) (lf 1646737)) (node (lf 100617327796375) (lf 7010483400919983849484) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018337) (lf 8117315074638915878938) (lf 53332690018337) (lf 53332690018337)) (lf 3440955)) (node (node (lf 5704687637) (lf 1080981566635507798) (lf 5704687637) (lf 5704687637)) (node (lf 97926681079912863791333380) (lf 6789095451536813932558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 8117540257918819696672) (lf 57731273498665) (lf 57731273498665)) (lf 112159112134702)) (node (node (lf 6375612431) (lf 1022413882503069718) (lf 6375612431) (lf 6375612431)) (node (lf 16040845521) (lf 7674521155976508391444) (lf 16040845521) (lf 16040845521)) (lf 7583965233) (lf 117656066375685)) (node (node (lf 15637749927) (lf 1022425980218163268) (lf 15637749927) (lf 15637749927)) (node (lf 135804250415255) (lf 7010456384819777716246) (lf 135804250415255) (lf 135804250415255)) (lf 9187586568371679461560) (lf 1080963973643681844)))) (node (node (node (node (lf 1138823) (lf 126452159529012) (lf 1138823) (lf 1138823)) (node (lf 1351821) (lf 5460875833932270125068) (lf 1351821) (lf 1351821)) (node (lf 103972048137830297449857048) (lf 8191093041535610290198) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3383707)) (node (node (lf 13758505101) (lf 8486466156383682871372) (lf 13758505101) (lf 13758505101)) (node (lf 16711622809) (lf 8117423153333391573004) (lf 16711622809) (lf 16711622809)) (node (lf 123709890961617) (lf 8191291202118238208026) (lf 123709890961617) (lf 123709890961617)) (lf 3490133)) (node (node (lf 1677910037) (lf 1022405085738827788) (lf 1677910037) (lf 1677910037)) (node (lf 8486466154191170060422) (lf 7010501416418004992014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 8117396146029278461990) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 918834388467810358)) (node (node (lf 6509830161) (lf 1022413883174158368) (lf 6509830161) (lf 6509830161)) (node (lf 16174948557) (lf 7010483405318030360596) (lf 16174948557) (lf 16174948557)) (lf 1859763) (lf 126452897906790))) (node (node (node (lf 1351813) (lf 8855401025763917086774) (lf 1351813) (lf 1351813)) (node (lf 1450153) (lf 7010429357724455305228) (lf 1450153) (lf 1450153)) (node (lf 14832787611) (lf 7969849206241004863510) (lf 14832787611) (lf 14832787611)) (lf 3326231)) (node (node (lf 5436219409) (lf 1080981565829988436) (lf 5436219409) (lf 5436219409)) (node (lf 516151) (lf 5903624714399380570126) (lf 516151) (lf 516151)) (node (lf 57731139018789) (lf 7231916398394055458848) (lf 57731139018789) (lf 57731139018789)) (lf 3457383)) (node (node (lf 14563877013) (lf 1022407284896333838) (lf 14563877013) (lf 14563877013)) (node (lf 14027399365) (lf 7305739393590442262542) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 8560172052492199690288) (lf 1859755) (lf 1859755)) (lf 126452763508794)) (node (node (lf 88255274414891845003001860) (lf 1022438072698765348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5704933395) (lf 8117360107336654782484) (lf 5704933395) (lf 5704933395)) (lf 8121147447) (lf 100063880069166))) (node (node (node (lf 598057) (lf 1080976068271767610) (lf 598057) (lf 598057)) (node (lf 34638441930791) (lf 6493947545257412608012) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034196172) (lf 7010483408616565243930) (lf 15034196172) (lf 15034196172)) (lf 3260721)) (node (node (lf 10403094675) (lf 136347764326484) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 6789077437138304417806) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 8191210140623480274976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506557)) (node (node (lf 6241394701) (lf 1022413882368851988) (lf 6241394701) (lf 6241394701)) (node (lf 121510062301325) (lf 8560226076996030562318) (lf 121510062301325) (lf 121510062301325)) (node (lf 909415) (lf 8191327250706466537534) (lf 909415) (lf 909415)) (lf 123151745449989)) (node (node (lf 3288670247) (lf 1022439173015715888) (lf 3288670247) (lf 3288670247)) (node (lf 52232775721031) (lf 8191246162823429537812) (lf 52232775721031) (lf 52232775721031)) (lf 8121032761) (lf 1080981565829988398))) (node (node (node (lf 7379454317793767374980) (lf 1080989262411497530) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9076653869361651925158) (lf 8117288045344570212364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555800657) (lf 8117360110635189665818) (lf 53332555800657) (lf 53332555800657)) (lf 3350935)) (node (node (lf 10201768068) (lf 1026943868665102432) (lf 10201768068) (lf 10201768068)) (node (lf 8412634141899923931268) (lf 7674539167076483022862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 8560280130087163756576) (lf 132506789404901) (lf 132506789404901)) (lf 126452763508782)) (node (node (lf 6375563287) (lf 1022431474689376278) (lf 6375563287) (lf 6375563287)) (node (lf 14966907023) (lf 8559964871516177481748) (lf 14966907023) (lf 14966907023)) (lf 1085498367919587504) (lf 1035951068523839584)) (node (node (lf 15637815465) (lf 1022439174357893188) (lf 15637815465) (lf 15637815465)) (node (lf 135804653068439) (lf 7969687076654419230742) (lf 135804653068439) (lf 135804653068439)) (lf 974959) (lf 131948912001076)))) (node (node (node (node (lf 1335435) (lf 918834384642457654) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 6493893502061884063756) (lf 34637904994343) (lf 34637904994343)) (node (lf 136903762043081) (lf 7010555464011580047382) (lf 136903762043081) (lf 136903762043081)) (lf 3260681)) (node (node (lf 9961448974183116652550) (lf 9150593979034708475980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1414164371814563866) (lf 8191237151226128269324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1013431976714764496) (lf 8191345245313766752282) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178841)) (node (node (lf 2214797333) (lf 1022418279878557708) (lf 2214797333) (lf 2214797333)) (node (lf 5973286983) (lf 7010510423617259749390) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 8117423167627042734118) (lf 893027) (lf 893027)) (lf 1008906381149601846)) (node (node (lf 1335331) (lf 1022425977802244128) (lf 1335331) (lf 1335331)) (node (lf 16175079633) (lf 7969714097152671875092) (lf 16175079633) (lf 16175079633)) (lf 8389599349) (lf 131950456045680))) (node (node (node (lf 319495) (lf 1008906380411404342) (lf 319495) (lf 319495)) (node (lf 16174686377) (lf 7969660049559096819724) (lf 16174686377) (lf 16174686377)) (node (lf 14765670554) (lf 8117459187627968741398) (lf 14765670554) (lf 14765670554)) (lf 3490079)) (node (node (lf 14026940559) (lf 1035951066443415636) (lf 14026940559) (lf 14026940559)) (node (lf 1564849) (lf 7010429358823966933006) (lf 1564849) (lf 1564849)) (node (lf 130307766132933) (lf 8191147090228696973344) (lf 130307766132933) (lf 130307766132933)) (lf 3359091)) (node (node (lf 7969822190145161576596) (lf 1022424877082640398) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15638077641) (lf 7674701296663068655630) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 8191345257408394657840) (lf 7584194637) (lf 7584194637)) (lf 131948912001031)) (node (node (lf 1368103) (lf 1022421580158320678) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7969822183543728963604) (lf 1728707) (lf 1728707)) (lf 7986798679) (lf 123151745237038))) (node (node (node (lf 1253511) (lf 126450682986554) (lf 1253511) (lf 1253511)) (node (lf 93696104730988573316399126) (lf 7674539165976971395084) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778327) (lf 7969714100451206758426) (lf 778327) (lf 778327)) (lf 3522871)) (node (node (lf 12013723795) (lf 8486529212276024311894) (lf 12013723795) (lf 12013723795)) (node (lf 42336097181763) (lf 7674521152677973508110) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108608413863) (lf 8560172043696106668064) (lf 128108608413863) (lf 128108608413863)) (lf 3408255)) (node (node (lf 2214813719) (lf 1022431474555158548) (lf 2214813719) (lf 2214813719)) (node (lf 990906280989720716) (lf 8560289127390813863950) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974511) (lf 8191345268403510935620) (lf 1974511) (lf 1974511)) (lf 136348368306260)) (node (node (lf 3825541157) (lf 1022431476971077688) (lf 3825541157) (lf 3825541157)) (node (lf 103367511432038939215151174) (lf 8117540251321749930004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775456441) (lf 1080989262411497518))) (node (node (node (lf 10403029131) (lf 126452159529018) (lf 10403029131) (lf 10403029131)) (node (lf 9076653868811560468630) (lf 7010510422517748121612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555735073) (lf 8117396139432208695322) (lf 53332555735073) (lf 53332555735073)) (lf 3342661)) (node (node (lf 5838921751) (lf 1080987064193646688) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 8559982882616152113166) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 6789194542823244169252) (lf 132506789404841) (lf 132506789404841)) (lf 8926494766)) (node (node (lf 4228046863) (lf 1044959918186889238) (lf 4228046863) (lf 4228046863)) (node (lf 122059750949006) (lf 6789095454835348815892) (lf 122059750949006) (lf 122059750949006)) (lf 1085497268139327664) (lf 123154228805728)) (node (node (lf 3154468899) (lf 1022438074980466758) (lf 3154468899) (lf 3154468899)) (node (lf 9076770979996205891734) (lf 6493974572352735019030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1024113) (lf 123151745450036))))))
set_option maxRecDepth 524288 in
private def p21897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc11d821d0a6a2f3a008c66d06ce00e426480130dea1cd411d8e11055e156c5e284e917221e0c33884ab0b721af435b84d70386004439040138b5200cc02d8013006e019c25485410b82095412181c909c61ba437686f70476384410e82ab0aae13a40fe8535053615ec33586710c021b7435e86f10d521b3435c83a5097217d429583450ddd1ba615a805b00ce004c12a81c909c61c722e0c033006e019c2e086eb047608742e48291178a14d46cb82cf0af609dc2c685ed093a180437845c18572150425485a9006600dc01c855b0476384410e84e903fa17045c8866b0ce21b7435e86a90d9a1ae425c85f50a560d14221836500221c5a2e0c0110e290d9e33680390992016c0098067054a0d9c12a81c909c61cc437487090e061c2c2548201048e0a6c0e185c10ab219c435e86510d6e157c1138caf09ad1cc6336836700b6019c00982550392138c152803909921cc437a87350f062e4411d84ab038617042ac86711c221af427486b709ad1cc612185a9054a00cc01b80390a821cc4376823b043a07f414d866b0dba1b342fa844308a6388a398c05b00ce004c12a81c909c60a9438ec033006e08ec708821d09d214d42bd839f0ab616f4254871d172219c430086bd0eee1adc0e184d68e3b180439847078242368a382c34d0e990d9e1528039099200cc01b83670dd21c2438185410b4a08ec100821d0a6a15ec30081430e0e0a7c1d2866b0e0a1b7438e4367854a00e42648033006e16a411d8e11043a13a40fe87750e2a1c843758b91095215042ad866b0ce21b7435e86a90d9a1ae41b384b88eeb0a94008c291006600dc033823b043a2f1429a8d97002215ea38ec6cd1bb5004601c84c9002218041cf877480231504008800f028a1724032805b1ade09ec086871d0b160f942f64d6f8a82166438ec39f0b521c7436686dd0cd61804706471d8bea110c21f43678bea14ac3008443068a1c741b3871689c712bc2714caf89d208bc2bb4367806600e41d2836698d705344c04c5198a62e4c0a68a6a870b157c1cf8384972308046b74a6998a229a40a68b9089c713ec2e284e2975331ac5d48147195d388e1b286ee9c43082429c4e1f8abe2f3e1cf857a978b13ec2ae857695372f3c54d815319b12a4601a803300722f1466681531521383670682450e61383639886f104020a6a490c3e30b351e564ac892102a6266a3b8c201054e0a6a336c6ff1c1a13ec3ca823b0ab2004400781450b7219b422c845f1ada1dc270ec5350af5386e6d586709c332c1c1278ab69c2f11942524e1583aa2722709c55f073e15d2708c033006e383e2bb85350439138e2ae84e29c1b157c11d85769c17115c6d74e098b8e106c2f444c9895a1322336c033006e1c4410e81fd0e920abc2fd82450cd913262d8850509911abe35e86ae9c0f18043834e058aae135230ec6c50c3a01626f8c3911be20162701c12f00ed031e6fc80c70bd918ce36486329c03109403b40c78272031a360c6d10d821612119c233051237fe33286549bef0eb403b48279bee209a6fec6c70d861612316c6c90c5936e62dc855707060e0422c82ff0bf636e426a4dfb9bba19c2313c6cb0c4d37e609d80c7818e01da6fbc2af0f6d37d619e85e89be7032403b4417882e187e02c861f0d4137c630e86c50d1537be16385768c6318c4323c6c50c8d37b605f80769bd704f403b4de9848208fc03b4de7823604a41f04de584fe09dc06e812f0219378e0ee81b29bc3374c21f853907820efc10382050051097e2e1825e9bbf1b1c34e4db59b6a207233ac6790ce936d62a58db49bbb1af435b4ddb88a617d26ecc31509c1375e6bf86cc9bab165c29c4dd38b2a10fa12fc0ff04bd37460a581551701373e19d80769b9b187c02c46658d8a1992334c6a50cd1372e26f85169b9315242ba4dc78d7214aa367c54b1b85185630a86ce9b8b01bc039819c9b431804408442b80b23684145442781ba044a200c42700e610aa1fdc4010b220fea6e1c55f0a7137062578561062a172c2734dbf83de07a42654dbd895e12cc0e54db99b721b826ddc4b1096600a26dcc6c70d6936de10082269b6b17fc40c4db38262042a6d8c3b307bd36be1dc843a9b5b15bc2b48d408cdb1b7c30a866d053536a62fd8da9045536ae35e86509b53194435e86e29b4f02ec05e82ce9b4b011c0e44da3851201646d0c6670c3f1aec30f4d9f808e136c0e54d9d806e07a40d181bc81b3036c06c859a9b37042c2e7810c81ef00d407b4d99890615bc1c84d8b89be0cd46c54d97808e08140e54d95999e0c8466c4d938a9a152428a4cdb99b6339418d8cde99b70c841938cda9b230cbc198835c9b1f158429c4d8b808e362a078c0d701e1363606b813501e1362e0e68027062d3626024833500ed33b62b5856f19d9191636586449b0f32cc657804703d6073a340c6c90d01361614a829700ed1afe2de82b70bf5185e19f80768a4f169c2dd83b30a3f147c2fa86cd0c2e19ac35f829b0a4e161228fc51f0a42161414d86c30d8e19ba6c1c0d501e93606231843a9aff1b7433545138a2611026bec0ef079d35ee25684c8830f03fc0c34d798772119c21d4d778772119c2204d758c0224226b9c6df1ae31b443364d6f848a0a6a6b6c3b9088135ae16a832f0b620be236dc6dd0db5144e1df83c10051144628880750a25) (ReplayFast.packedGroup 6 0x1ecc39487250eee0ae438a86e30d5e0e841ca80771056151423188330b4e11345a8884305fa0bac25c8d5f09d2125c2f84b518b62142c2f585f10b222ce624b843a953b115421d47778c0220f2398c1e31b451c9e0fb85148d9308e436446cb877211042cd840301c61ad204ec09d0d96116422e883d0772110442685fd1096171c20d872387fa1c2606e810a8d971b2c04e47038c36193c11a43bd87f60fe41de810a8ddf11846d746cb96161ecc15c88470e2a1b7c30a86cb10991b762d885148da30bac25c46cb9066171c30085a7107a106c2f685b108a2210c362c5410be9027604e884c8b7f117c41b409d813a074226ac201054503f60fb8518813b20dc22f809d0f66135427485f1108e20dc30086c5107a0bfc07e44d58f66027415c88470e2a1b8c6ee88370ab216fc26a82ff0c0220f407ec0fd0e521c9405e86c9846e01da363c2d5062d184e3088612813b1ca404e46c58bfe2f3a361c04118091af602187768d7712b4384427f849609fa356c3291b311aae0aa86ee8d4f12ac70246a5805e378a34cc07f028912e625484b889ab12ac26a41b5805e06d20dbc02f036d06ce01781b285df00c417742ed80620bb2178c03105e102460158090820300f4080409f8076027a0e3c03f038d071601f81c4837300bc0dc430780820c1a184c04106110c1602083048617010418546978da21aaa346c6dd0d3119f635d867c8c931aec32446578d76195a33cc6bb0d190036362800c8cbf19e432f46418cf2190231ec6790c791a4e35386968d131a9c344463f8d4e18fa31dc6a70c751a3e35e8dc68cbb1b1c32e46878d8e1a4a33fc6c70d5919de33b867e8cf719dc34746598cee1a1a327c6a50cb1192e352864e8c471b2c33d46118d921842310c6c90c95016631180588c37188402c46198c360162309c61900b10036309800c897712a425d46b78a961c0a35ac0451b651a761cb85c080b7152402d4651808a366a2c2c1e91b49139e2568dbe884f011421344e5806a3632270c1ef1b1503c601a80f08397011c0e541cd808e073218bc049062d073e02381ce813300cc04c41ab896606aa16dc4b105b503d601a80f489af12bc27344cf806a360a086c0450219043e022810e822701140894111808a0442050c043014103ce01a80f28217011408544cb895a132a266c4af09c90ec625784e0837b00dc0de42f780720bda17ac03905e90bee01c82fa85f300e417c42fd80720bf2181c4ad09990c0625684ce8457011c6de40d3807235aa04ec84d013a034a0e0c42d09490276296809c81f719a4144409d908e20dc3d98caf0dc61af435b85590bfa1804425883d013a16fc255858481a7213406981d10ba2211c41b85bf0f66156425581110572117c3008caf107a1b8c37086e50d7a1b1c35386510d6e1a7431f809d09aa1cc417f83010382062c0cd8bd101f608a404d80fd88c60dfa07dc7b30e4e1c8c11080fd01f5062e15d82ce81fb0f6c0c480b3024e2a746d18c2a81f720f4393872301fa03ec1f0818b076205040ffc463088103f617f8c0501fa0dec59c8b511b46124c0598b0c81fb352c1bf8da3014202bc03e8aa4813b211c3d98caf0dc21b1c34e86e30d7a1944300845f057217442df84e90be210145e7832109a60c0c41983b307c203ec07e809d03a607940f381cf1a11027617f883d108e1564393872303fe08ac04d809d02ce0dfc6d184931b0d07fe41e87270e4630140ff8c9081a721340698847106e16fc3d9855909561b0c26b86b50d8e1b84657c2b908be1c52361c7b3108e156425588370d860ae422f87150dc61af43288bd10452026c6dc4bd184022092361c8470f6620dc2df85590956087c22f87150c021b8c41e86bd0d6e161626a82ff045b118c1be41d18bfa212a069c84d17a207443d980d3108e20dc2df85590572117c6d48601013620f4101c4630705034e27487b3108e079465781e509d217c420285d1106e16fc2ac84ab0e4e1c8c15c845f0e2a2f3c37186e106420c0c35e86c70ca21a7436188330b4e0ecc2c283e11bce034c0ffcda3051202a4330822d0d9207fc10186118c220032657c5f1080a211c41b85bf0f661c9c39182b908be1c545e786010dc220f4363869d106632441d98c0501f60f82648c4631a95301605b8a9c83a32f44423884b09da210c2eb85d5085a12b468a81d1034e14e25e8c4e90f6620dc42384d3161617c45e7c2b9080a16fc22f87150dc21b1c34e8db110652c2e42585fd10992a7618e8df08eef0284042853885b30c5c25882d90b351dd65248b63029a2fa23a6c3bb077a00a239ac537011236ea398c55709ad1c862c4858f0bd11c762e3855f095e13ec6ec471780920fea38ac5590e1716e42fd4709896614dc0de821c8e0708f400945f38b8e0ff42c585ec8be317c42c385f28def1bc425346f5952e2f2c0a98cd48de3108c70046ef828e054c53146ed826204bc2f646eb884a12922e0c55f070509fe2e0802301ba072c13f46e98b92170413f82771bca041c14980768d731ae40aa815714851ae65f28153155919b66558ba3049e3322335ca6f172e056466a45c1808a011c13f452b95d2286c0a68ab689932c2c602817318b10d9e57e8acb029a289a1a2cc61181a05cc58841c997a232440a68a9c80b7157c1cb857a8027157c1d1857a802319b40088e070066)) (q (ReplayFast.packedGroup 6 0x38e645c8603116d384671981311806389c09e806b063212d47088e259c4a300c1a98ccd0636364c6674e1180e20e7c212851a8c9b04dc5cb813d198632a412781311806389c038805706320c2c1cf8491084a38e466b85190c9a0f743228ccf036e137c0d08cb0861738cc09b81311806389c0d48b97027a01ac18c830b1c4a0e5c1a98e11199a33541e488bd0c0e2322185c4010bc20c2c1a98359060138e60988c031c4e04f4661807100ae0c641cf8491084a335c28c83dd09a2333c26f8cb11c6f096c0d081c69c6704dc0988c031c4e06a45cb80d1027a330c03580710632364c667831b199a38cc17a82fd1bb2009c25a8ca9049e0b4471b800707ba335c248830b880214141d740078d02001c71a84d1061538de02b8643037138d602a804d009618cc30881010342095471a400780aa015c0028007036e190c340863306160404268825504b638d60e68cb09c67364c667831b199a38c61a8866a9c5b0b5436384f905f1389e6ca8d9386d2364a317c6270c5d06a609e806b083a06a47134de585aa0bd20d4c1371c5a33340d48cd106a20d4c3354d9386da38bc66b41a99c5a333421081311806017c03280710632266c18e832b199e33641f183eb07ce0b5418a8cd71bca364c28c859b0abe1a7429c8085035200a4071817718ad38be0c08b089c5b10840388319064e0c6c1918cd9199e3344715c315072e1462713c3191c52389c7128cd09c4f0c6418e83231c4e333a714c31919b236541938e2786220bd46664e25875e15cc1674e2380f2027a708c35706b633441918ccc9c1b335c24b8351199a0c6c667836d161238340988e049c1b2c2466b83190852381e1f68e058302300a700c5e7059d37fe1918cd106360da466744bf897e0be26f3c0f3172d379626082f89bc7165c2c7827a9bb7172413b4dcf8072373a6ecc4c505f92e9e1dc83fc871f00b4018802f174d0e2e1c58053071d371e1948a0a9b7f27f44e284d314211d363a683fc87a316a41e846c7865e1b1a6dec1a1036536e609b80f69b6704ec214806f033936c609681109b530ae46cdc55b0bf536660b98b089b0f19741284d6b81de094268ac1e11b9932be2d3872287c30ecc1f044bb8a8612ea585c0dd02192aae2b085cb062a0ec2425c6011181211e300886e908709240e548378a420a82419c5210be912ee17584ba9057180440746958ac21a52412c07d00511fbe2e284d68e5316a42fa47258b6217b2391c5450be90f8607f840b07c11b8e095810a8d9717f430088fc8d27057c0b18c368b3f167c2d388d28d2301d403884308d1b091c14e45f7826204422a9c0c106c1139e0368071033913366ff82348953050c14e4219843214e21efc12d02150f2e2a78300831304e403b409d813a34540c483cb08be20dc3488b0a8797213468a87230312162c04e8a9d1056161c2fe884b0b62210c4198541089a0bac254840508360f7c41b85530bee0f2a254c5b1108620cc2c58a9d10560bac22685410fde1674254883707660f42254c5b1108620cc2c58a9d10560bac3f7858707fa0fe406984cf01de2f4a1efc5b1108612a43f788330b3a1c8c20d88370b760ecc3494189813a34540c4845f0d1a20da0c4c84d0e46027468a87290e4a17f442585c50dc61b2c04e85610e4a1ca468a87230b8a20cc2578189106e10144128847105611342a283b30b7617142738843099a0bfc1ef4847872a115425148258b8a1b8c0cd8d6f0de2140c2f544cd8b8a13320c4c3b90836166c1fe81890bd91b2e6c385ec87bf0f7c34d86151ad51a5618a837c8d2315842c58587062a0ec42f083f88d1b172c25783b9062a1b2c1fc44e785d6150c1e5c5ab07660f2c34a86910d5e1a3425c83df09d20bfc1d844cd89f20ec4266852d09ce211a349cd9910490f4607783d10bea1a4c36b48479b4a068c26547b382862d42371c4230a0217a22dfc1ef1b49062606f8c90813b027468a8723031216fc186c073077235b4186841907f20fec328c0dd0ca106265858723013a0e6c68a8423094a062419a8da883131c8c68a809d0736108c24f884d08aa20ac252818d1b3620dc037884706fe026c3d98d8d01420ae4657844100fa1b8c372858b0b221abc6ee863f0bd22aac0c44d9b9a2a02746cd8b0a9b530b242f84aab8a8a16e427485090d4e210c1ed85a50972359c1a58aaa9b3701cc2e3841f061a0ef233bc2ed0cee01626ccc2b1048a17ec36086de9b1b020c0504d8b868217b204ec09d161535f606e8c91825e042a04ec7231a2a02744238d8b106e213439487251b0a35bc3f783a1192216a425184a50dc2110c202868710660ecc6be4d8b8e46345404e87290e4a106c6c3cd851ade360e1d084a49adf066c6c24d5f83f214526a5c64f0c351bae122829c8da3316c1ed8c5e849b093400f8144813b027442641d18a861b4204ec1d1013a1c8c68a8d4b108e109442681990dd612841ca8443105615146af86df0c2a20cc6b5c5a70be9357e64888369a9730145854d1588c61c8a648ccaf0f6530162e38c048e471c8c41e4c0580e210842f886dd0bd92f4606e8144979f0e541be42a3848a0a8a3bbc4b907961a4c35847238c02213204ec09d0eee116422e883d08be20dc39185c716152d461008b508eef1ddc5854b518bea375c14f4723877210ec22084970e451dde426809d108e) (q (ReplayFast.packedGroup 6 0x7dc03b804719620c640dc8cd3008a300c66a8007009610a421885c70bce09f4661825b0e36011c022828104b609f438f84450e59012e0218b09008a18bc601400b801a06e46698007063236540d4800b07ce0f8c21d400d8372334c0038319092e0d4417e842908620ebc2828e2880070c640018a6f001a015c667831b199a0c746688353018a08bc00382f50036012c6e74057800629bc0dc8cd304d20f9c1f68cd7180606d40018a6f001a001c019805684d3000c537800d045e06e466980070632380421641b5817238ba02bcd8903f208bc167400d863233646ca832b064e334466683531bc9000e18c808b001a000c66c8d9506560c9c6688ccd05aa38c417a4003801a000c654808b0632015c6668dd909a20b54667831d1c62334202bc003195207cc01b822f0372334c003831b0646333c6688d89017e2c24700831b199e06e466980070632015c21641a581c6166a02bc1b919a60f9c1f68e0519ad00560d281bc801b000c65481b919a6001c18c899b001a3334193831b19b2333c00a805701e503ae24b842880af07cc01180d9009b130c0de40158bba0fac216400d800632a40dc8cd3000e0c644cd80f3004a0be417a84c5098e33646ca80d906560fac668800b872a10a2001c003172e001c07b40038016000c0458007063203a43358015196206840068ccd1522013458480790442015c6c48077199e006c18e830a80af014c02b81f91986093c0d98631013d01360dc8cd3000e0c640218dcf009a334418e8ccf05aa0be4285826e809b125c1a884310a1e0eba006c31b0646333c668800d07e5012e0fc82ce801b000c005801519620684029804d0096015c03c822107161a940da80eb05c20b9c0068629012100560dc8cd3000e0c6402381ef00ee0054548831b064637fc6678cd119ae137c18b83ed06da033e7178c0280f706e466983230792334424b8cd48017365466c8327199a0b541958cd1035a06e4669800706320be417a854d099616c41ca8430800706b40dc8cd3000e0c640018cd91b2a0cac1938cd1199a0b5417c82f50a9a0e9c26585b10861000e0058b97000633341918cd1017e2c2403c831b199e01b40dc8cd3000e014c18c807b05ce024431486250c8e09a400480d10d4a300c12783ed1986179c216407b800633341918cd1017e2c2403c8053009a012c02b807b036a0b443218647019e184431482df012101ee0018ccd0636333c036807a8717014c321862d1c450b461918cd100a6015c0da86470c52024416f8e248017000c666832319a202fc0058b0884d30c6c667804d00960b84308807b833e068465884df0395002e00380f301aa035c601817318ad00161ea8428800701b400380570632002c001800500f201ec5848c57017e334418e8ccf05aa0be425a81b50c861914319866301e206e4669808b00aa015c5cb866b04d23844137c31905aa0bd40dc8cd3000e115421842698372334c00380550632093c66185e7053210b412a83d507da0404601410f84d2098c2cd400b801606e4669800700aa014c02b831905f20bf401282d50686333c048831d0c52334433283a7086217442f38cc30516093c6f3400b80da014c02b84b50982043c1a180910c5218ac323867b036a067c004800b034232c41378469074e33442b7838a84df06e466980070632266c326842918060f94713410f86320bd416a8ccf021e0c7458480bf19a1043e18c84b505ea0b5c1688027004a1304036808b045e06e466980071336026c0668d93180638940d08cb11c4e043c21683ef0b3609bc6d2410f88361774087826f0b35389e214843107de13e42cd826f0399389604581b919a6001c02a804d0096015c18c81b50c861914308866301e62e5c33580eb092e10c4708c5d10bce0a2c6614d93896a015c6c981b50c86001c026804b06320bd401282d101e618440688b969b2708bc045809b019a01b40dc8cd3033e002400581a119621934317c4910c5d19360dc8cd3000e015402b8319085210c41ea85d10bce13e471a8cc3039a198412a82888c5f060466b44d1898a0be21f9c36d16110c2e668835105e906e618f8ccf00920c94666832919a20cb466c800700a60db458481b906860d4c1cc8a6f1b9e01e40f781f7196232d41108e230c5e02420dcc31f199e0c9466681a986323792003c00719a60ca4668831f199e0da41b68cd7161238140038cd3063e333c1968cd906160c94666832919a20c6403582d5035206e41a8835307e50c2e185800719a60c94666831f199e0b541948cd1065a336403883190d8e0da417a835306a238ac2e383fd07e704ac335430b8616300c0038cd3063e333c1948d9319a10c2e2c88599000e334c1928ccd063e333c1968cd9025e0fcc07086c709be09dc08941b9875e13dc17b41b780fe02620d4c00719a60c94666831f199e0b541948cd106320e5417a400780ae0c64098813d026e300c6618b970352001c668831d06460cac6678ccd19b21b1c18984df09a232c412d82f9096a1314654824f034206dc0e386210c85001e09e8131180601ac18c8e271c66389400381311806389c18c83950922376466b8ccd0636333c1b68e2e800f384409b8131180606a45cb80d1027a330c0388057063232a4127830b0c9a0e541cf8497084a335471c83c9199a0bd416882d5199e06e43218027000d) (ReplayFast.packedGroup 6 0xe02759c1390bd93a8e0968ea3021a3ac61e0843a835706ec0d54eaf86be0d8c2a68ccc9d5b36cc2218d788983111c2604eab896212b403982f89d4704b474fc0e1161610fa260c44b0981364609980f301e2036e06d843e8d4b008401283bf028a10fa260c4430892224c74f843b08ce3a8c16ac5490abe0e5c352835d05aa364418b84c119993a7e1dc8db30b22162c16485ed1d3d3aa614882788113025410380889d4f114c22888889d4b17fc4604ea38c0e2352750c55d07613a7e30288d69d3b16442c585e89d37373435084148d8f0dfc36385610705202e2ed824f1015069607281a4863b0b4c18e41c583420712006c00d013139560628e549d3312640ce428b849e0a2a74bc01d01413a561a08e928c6718cc08041b9820206e41844e93827639ba222c0231b4a072c12584448cfb19f42094e9186760be2747c335062d363e6c781bc872715a41c94e8d827a179c1a0842c9d17030404c4e8985aa0cbc17a431d863a0c12743c1f900ed3a16170810c84e709b4139859a9d0701f405c80989d030d4c04c4e7f81aa043273ec1f31b11003e007801700ed39ee035806f086139e62e385c5062d39de02082d30ced39d60fc85168103020429c4e73867a04c41f4842889a30cec268430785a6134c1834e2b8a9638aa738c131161539be01980c100ed39b61b985389cd70c6c169830505da188c3414e138a8e384a453c1d9114d39a6247819c838f192c0e343f180de01b417c8027037903861f880e102191ad606e86b49ccf04dc07946178396007c05040cb8196185a732c031064a3732731c3db12fd1a5e34b86b2942b28442378a149ca7020c6dd4e51931a12144c54e3f808a011c6f149ed93da11bc4f548c789e2231a453c2570509229625788a51c7e0bac45584eb114d229627984ed114a0bac46649f99ca227e41918a0a9c2b394c70a89b89cc3049c08f89609cbf01f40504e5d826e10c272dc0b70152250a72cc33905f1395e12d87ea9cab0d5c04c4e5383c2076c4d54e5186560c9c4f84e4f815a02d44934e4d86b60bea0cac1951c65392e299837c937726ec4ec81d7139126ee0f281db13750f9e19983e69c932584242895e9c8f26740a38988929b25741ed894c8d1f1a3c33882a092b325641e389e69c8b04cc07b4e43853a056c720c63b0ce538fe25684af11a6233e46584eb119d38f6448888d09da222a47cc0d701e907c625684b303e123ce71e88f309e623e271ec4ed09e223d271dcd7f0cb5277e4ef89dd0696247a71cc01d013138d625b899c9c6702cc38148b5808200f44ba48b3895a12bc45a84ed116538c62c7859507fe0da41fe4e259c4a17542eb89e09c4b27942ec8a109c0f11fc4d28e07134511fe712848508fe2832712ca0708f62812711ce231c49283e2c78597141d38be25684b303e606f23bbc54305d61dda715c23d0af538a624489f09c4f12b425882f89c4b268424189a287cf12bc25883e7062d388e2438489140938461a8833705ed383612d89689c0f11dc4d04dcb806a372a702c9b912ce093c4f24e01826a03da6ffc4ad095e018c03085149beb37d4495815312c537d60aa81571221373e509814b1b9d06a606281a89bcf352c1184de5941615bc4ec4a0f821209ea500c58f0b120cfc6fa41f183e206f24beca01141e0f6c4be4dd983d6072a6e7c991142605540ab8967125e372e06b807f1b75365625684af1b2701cc03885149aeb0cd46ba461f8c3e104a6c7c54f1af535d60f78dca8f1b176c25b878c999b0b5417c467d8cfa1a823f7c1ed03991d3626b85bf07611cb618081f31af51c1609b80f08d63030c06583608aa703242a946a58a920e5c1c082df06c51a2605d8d8c8c9b12940cc819b0c6e1434321c57d059a17c231bcd8500ee143c2f846318b9209e2317c62f0be2108c212857f9bd215f62bf852d0af918be1d68491075636142f8462b81fe303a314c12f022118961dc83f88c230c542e583f889b312bc6c744c7839609da261c4611539130627b855d0ae90d3e25c834f0d121ac217ec33b05f912fe27c85ee888b17342cd43f3872a0d720c3c2b7030d0f8e6ba88f887170e2c098810d0d6a0f941368358874f143c00880768717037c07083598bc217742cd410580460074082874c8617093c0d942e79b1e0c5a170c0e101be166a16fc07d01720282168c01f0176028213ec52d06c109d628a87ef0a3509be09980f284d3125c2bd41b98cb218da0dac24f078e20020d4c357075d01ee296836280af13ac177404b8bce1462006c3590a71002e0ef802f007a046c6e6400784fa164c13a40038632000c65a800b0196334418e8323199e333416a82f50372334c003804b09160032025c319000632d400580cb19a20c8c666832b19b20c7466782d5097e030c1b14007800632d400580cb19a20c7466781b919a6001c18c800d07ce10a2006ccd7000632d400580cb19a20c8c66680bd16120cac66c831d199e06e4669838309b2381c363400b800632d40dc8cd3000e002c666832706360c8c66c8ccf19a207dc6c48033001a0da4706855106c90036003800b199a0c6c667832719b2000c65a81f71b1200d45cb803314de0c8c66885730372334c18c83af092e01ec3828cd48017000c65a80070072002c668831d0656333c66c81f71b11002e01c8003196a001c18c800d0016)))) (q (q (ReplayFast.packedGroup 6 0x3ccc43d8f370e521b3436d845908c2219c2dd8da90f853cde43f85450a82215443a83a504763cd6282857c9e6717fc43f4f3190fe152c797c5ff10f53cb60418bd09e570df4794c333062d3c9e04181449d0f0cfc7434f25852217242f64f238222042c2e382e09e4317941f2859a9e3f29b40ac8b949e3b0e5c1ae4a77864e29da101c39f0405019602f8064897716ac25d4ba788c22e9a775c5491dd507462d581d080970d04025451b80da146a78dc5490aed1ae635c8cf51746056453c4f17874a0d8a623c0ff188d0c0e27b83029b93091c15484a88ee3091c3b845cb8b9637226efce830705094630282510bfa231430185a311a9372618a840284a309443028ed887c3157c6e442518bfa09441f085a38476152c70f425184a2168c155824704aa08ec2af84c308c20e7c6bb8e1f1e0615f41be81410a8e13a417f829d0ce21abc6ee86a71152074478b42518556180c2d1824704a2206a34dc255057516de036806b0531148e30188ee87c3180c15582470b6e168c477845f07660f8434d8ddf0a453c661d2857c9e2f3c0c4814f158b960ff23d9c4510f6538ee10086c0850739dc4074251850603bc71d82509e2735fc73b4f118abe1b92370c54b0aed1b066eb829a8a471b8429186c09baf375c2fa46cb8aba1b2a787c5fd0f0118fe0778be48c13182431f4d879b0e1ca2786c1390339361e6c386d29e17008c0a24f09856e20821f0c45f07c13c0e1dc84671e0635da6e4c3971b913c1e17081129e0b115c6bc451f88a2147a77dc5fd10e51b2e2a38efa8c13174430486ca8a47148c2fd4f038b960c5430886b508053bfe099819c9d1701fc7454e419c82057277ccdf302893b662fe85b50c063be415288730fba08040a18eff11ba117c6d48ed90dbd3bfe47f8eff1af23c0602d84569dff35dc6bc84671d4a1a7422b4ef98bfa21cc2fe860311fe168c1588143102609140778e77047619bc32e825105020b3c0c38ef89dfb08ec02d4efb89ee15da77cc66f0ce6197431d825102b60a040c682ce879f03bc1e74ef78a9608721e7c6d30d0e0f3a347c2f305b5092e255868e849309241254ef5996a307c0b38b269de701e405280909de30cd41fd46e58dca016a71dce3b1ced3bbe1e081449ddb2d0c61c816719a93bae1cb83609dd302ec35e41a383460872773c3a50a9211541b14c75828e31d228fc2470b4e0ecc28f4ba78836171c5d34a77896e0bba4f5c14d14ed25664ac89ea8b870c9474d43b18b8a0ec228fc5c30a3d135e023804909ad3b960358e3881b3036407a4ee388c610f2770c1a502893b7e1dc859a9dbb1184312424b849600a263fc14718fd102e20588ee9db733e458a818118213b666b8829e804b008401281449daf05bc5934ed5975e31c40a68a809da732fc629817717fd3ace5888c0d030233d2618cc31199230040c08b0698633acc618816f15ad3b465b18ba303022ada767ca79143606045244ecd82de2b52765c39507053b264868ec7920a13b448444f389e6242a63bcbb718ee05345424ec581020262761c52d06b91bd67618ec502aa3b140a78c528cd71bd4335815502ae28da762cb7d02962e4a761ccbd176e051c63b4ec1978231fc0a68a8c9d7f07b40e54ebd82620432396ce891af60cd439685191af53aee19783609d7308ec73fc54b0af50efe1df843a8407157c101468f8402156434744c38772130a6fbc3ab1bed39de12284a8918f13cc46344cb83ee132a1d3c50d074d0bb619282ec888b0c6c73b42d980920b62082c22b08890196032810487c3170c1f04c0580e6301235dc52f0d751c560228714860f0c9c1834d9f83de367a185c1df0615012e0fc804a861b118c18646ad816e1ab20dec1f3037901360f9804c9ce704ac73f4dbd892239ca0eac1d51b791a9e2dc86a6999b04cc078432f865e333219cc3391c4d16160d185849d67059c0b58b3c9d5f35fc14d4ead918a14f4460823b0a8a016c4444ea98b9a135a6f5c341086119f60fa8dea88ef11dc33e44cb9bd21462262c5b1099506f626281bc8af3152c2bc4ea5817a3632751c0c903393a760628357036d3a0609d819c9cf3006c17c4e2d8b8e100a065c1f7019537ce04385389bab03241d74bd7818a3a02392c55f0a9214e238ac12d1be519f619183c506920bb633e82ec8dcb152434e84c1817a1af216ac58b0b2217b20c3c4c1030e231422182d51d4d1a362e48ea88c8335c434642d585aa190421d42d588ce0b52320c3b905ab0b5475241878982110c228818708760ee446e845f09823ab422884431b22061c21d864107723a8c46e8dc517c22dd41e2840b07b62f4c4808bd71c5a3a72320c45101de204a0c3c4430982114422788a1030e240423382d50c7f180c47f418788861a940c684430982114422c8ead089e2284757846711ba0b5447f85550dca04e40968dc50c7e0dbc0c3872505f1061e0c6844308a21b9422788a10f021dfc38a83651bc205040c3883f058208346ea8278830f19040c3471588a2113c2a888a08dcb172475c883f0c83190437386be8c7f3ad46e28eaf0272119c73c88dd08b2063417c854d0b620d8c16f83810ac223ec3ee82b90e2a1b9431f8eb31d7316442e4843f107e05040c34e799cf23ad40698e2d0bdd3ade27d85f09d6b15441ae4eaf8f023714273819d1cde02ec0648eaf00f6) (q (ReplayFast.packedGroup 6 0x3042ca852f13ea3d6c1ae8633892a10ea1c8c9f1124603041c8861d139a07b44ee81210b1e165c16089e709ce0674115812d0276270413b897313e6087c12b88a701a21ebc3d88661080e18ca4f8c153133a0b040a6898902b227d44f385f9086a27da4d8c4e704551a2e24d849913e227cc2f6857b0ade1764394461d8426248c0a982cb13390e460f689dd049e085c4d842c3896612c40198f30850f27dc0b5897283db07b4143899c83db07b406482c313ce3c3424a85f913ed0a1e14381ed02a605544918e9d13e90a1e164899d13120a1c0b0893e850f26744c481ed06e205944fb41ed858e27340f689c1005a00fc4fc81d70592267408f89f1050e15bc30e868b1c520e427adc14f02b226240db892293f327c405b80b1139a084c491428786320a1a0f6c1ed04550a1e25684af13e20ca44fc89f30bce39d20d9c2870c9206ca7acc07d0146028279fc0a7016624ea480c5330a5e3cfc48085768f871d043e14f5783de183a433c58f0b12219c2f544eb89da13ac3944f559eaa057c0b0893292e309744b84b398b2a124459c48ab8b1e12b42578589115617aa0e6c4af096607ac0e64dc79b8e26627aac96902e624d2706c035096612c404180d7005137be3098dee9b8f38344ca432d9eaa267a195cdc7065a0cac5024dc79b8e2842708c4ad096238427aac99509a626a23f7c4af09661fba4f7c4af0962119c18b49b587b63a6a4d9c9ef096e26ca4a9c9b5078e254a7a9c92312520f1c4884f51878e259a79ec9931351241e2d58906921b24344e940c783f2163c25684af0b12357c0638f3c98d731ac7a7c1530292253a7a6c1f90c1d3d2e0fb82a69e9314cc29782c70af531ae63589509e8f0d041534f4583d608aa7a1c06f00da0a9a4d6c1df03c626b279fc4af09663cfa7a0c1ef03953cfe11f81ca9e7b14cc297857a9e77163c2c485ec9d8f078c059823485ef0d4c17b4e7d895e12c41f683169ca726ac25b89c09c6b163c2cb823f04560afc13b4def8a6614bc2bb4de38a6614bc6f74dd9895e12cc6ec8de2932738d44c94e419d3a110213ac1f307a20d0413a4e1b81ba1a626f6c4991b17124c21d4b998bda1442486c957078e2732480c1ef045523f625684af11db01bc036851491a726dc25b89f491870d8c17d48ab8bda0d0439348819c4a1ca243bc0dd1ca5219e2c784ad095e162428881ef1b16145240cc561062a3aa2307c33f054d182e30587290c1a13c4485460b8c16183c76347418bfa17fc394473f90ce235a304c609053e181c39446098c0a182239dc6050dbb3b642fe88c48daf0cf46f646d38a5a0e0a309c50d0a1e01da25dc74b097617fc3a044bb89761ccc309804300920e1225dc6130da6010c34e84ba8da7010c309804906fe11a402e8063075e157c1c3467f80c6017c214461388c6017c0318467085112ee3038740876313ec1d8413d827a10a21e8c0371cf90ede560816f17310ed6022804908050c3636e85f0835f11541ca835e811b220c42388831102110c22a845f10d20c346bb814108be21a443085a710ae15143a0873f0e7a1cec22c85f50dae18ec3fb80ef011a056c43b818d0bfa206420d85c70b6212942f683a11b0902360778f330dae18ec0ae808d011e056c36986870daa1abc2d3854505d619fc25d83d107a6078419681af076a0edc0938612910335e4440489f8aa20fca440c45f10d113561588da91ae6135241bc0990a960202371c0d50dc51ed615b82b90f69206622e85268f67078c71947298e52149a119c1e304651ca6300890c8a4f149c14f41c38ab2070a2cfc8370e51149e293890d08aa22ac2a2859f11a61ecc44045278dde243447688d3110211441588527048a2062438c161168920466d882ce8fb7180414f42a1848a03bc72082a0853f0a7c480477186620c5a360c2450b521b0214fc7db10e2050c14f86750db220443b8889e90233ccc408477190e21f6c46185a70e9a14f477e88fc854f12bc2568516844f16ec22f85fa83870a9c3b881c31c36089a79cca8b0292330a79bc5af01de094a799c4530a8a1ca2798c07f00513cbe42682511105241e2a0867e919f050c14fc2ad04020a7a466c549074a231e22a835c90ff13b4353487d89d219fa43dc55f06f921d62088ed890db156c3f1c201055e17ec36f8d710fc5219e30188d490bf15542ad87d290ab1104247843e8187030c0db483385620a7a411c45108a622423f1c143053d192632486668f671f8c3a6c2ad0f6519fe226867f03a10c4e189874c8feb35c430a8833053d1f0e483860312091ce646488d309da233239bc8c7119d13c627884eb120d0e9e43f8f2f10fe1fd41d3887510fe17f443e864d8a0a384a1d3c87f10f621fc300886d074e0e7c32643a790fe15041d3844310be169c3e185f48c9b21fc300886d0e6e1ce422c845f0c9a106c43347c390aa208c2de87c290ab21fc300886d0a820e9c221885f0b4e1cdc39c82911e6218bc274867f10fe180443683a710be074422a88549e6321fc300886d0a821cdc39c8f31073e1932798c87f0c0221b41d3844310be169c20d88670b7617d43e1c7c30d9a1b6c6d443a790fe0e9c43dc5fd10f90e9e43f83a70feb180443643a7874e1fd233fc67f0da617d21d3c7370e723cc4799887b073e3cdc251864d0332066c21183a70afd3cde43f885f08a2) (ReplayFast.packedGroup 6 0x4ae05680a70256393c487819712260dc40b5892c832f02b409581ed1c9e0bdc49780a7121e3d1448d836d124a134c0da804310ee065a0dac0d5095a12bc01b8783096e24620cbc0ad0256029c4878e4f122a0dc40b2892c825713bc0538f59065607b41088937006614cc1c383391b7a00cc7ac81ed095a0844053893706560ce4022894101aa0bdc4a584b700a6028c4a2819705e224e40f58e0d00ee24f409581b512610bc606a82d3096e0c1c3418623071a0bc20cbc1ed07360e7416380a71eb207b417b894b0b1e16242f78197114d0ce6053894101aa07b417b894b096e163c2ca84ad12660ce419e839b128a0ffc1ed819711b10ce6053893301aa0b4c0f682f7129612dc02980a3095a12bc19c89451c620f6c18288df0eca1a0c269862312720bc40e681eb078e376403b813512610ce6053893301aa12dc0f68051014612b4257833912720c1c26986850f0a192c33e8e3712790ce602381cd0cfa3762195c0a71eb20da419580a703da3d6406a82f71296084449b84b706620da44a48e7d128a11bc4a2894b01aa0ce41c6c3c7099e24c219cc4ad095e22f41cf88c90e421cda195c94902d624ca17dc0d505ba26cc2698e5285ef0cfc2b9422b85a60c120f6c0b31e7e2a7405a89d1045607b2132c1550296255c6e58986845705ac1b889d683db25bc4ce8371130e05944eb40d581aa0ce406a84ad09623a4406a82f7095a12c472682fb03da076c13283930a4e0cac17d81d304550cae19589bb12da057c4c281671d4a24e2195ce0d12aa054c48d426585f60e4c29381f1026a385407887ef04ca25d40f88e150fde09940f0896b02be260a17dc39301aa0bdc29384ad09620cac17d8e4d026a24a4078814913190bee19580d505ee12b4258896105f60d6c4a789288657035417b8e110a4e063471180d5095a12c44ad82f701aa384419583931246121429381270502035470884ad0962389c17d807306b6393c23f80590cf60e34493814902a6262223fc02f005611fa242ca031c1a22d20f6c48503da24ba242c0d513e60bda1c9c0d505ee12b4258896711d60e4c726892e8727035417b896711d6163c2c485ef0a4e276c708832b095a12c417d832f06860d6c4928929124e247c02085db090a02d43b584cf122200b41c9476b924a0104494858f0b2a0ffc48983db0ed63a6a4b3c96703ca079c0f089cb041e26ba4b3c9e503c6077c4ec820f137123ae47581ed8a4e03540a9814912ce07b44c848eb91d6149c4ed80d505ee3844195894f0a4e02b401580d5095a05241978e11095a12c471382fb00e60d0c4c48393008222d4267895c8727016433d83929313257c078898a929f054c29348eb8a4e035417b8e1111d6054c724492393ea0352475c52701aa0bdc7088e2700e603c40a48e5085ef03544c482f691873cec153476f875223f223fc91903e2247a17bc0d5095a12c429788c30a4e035417b847f09df02d4059821313a111fe06a8e291c4e018c256832f12460bdc29380391b9e11fc277898f028e258a277c14b02aa253a23fc8b91cc21654195847f0b1e12b4257899d07fe22d472388b31ebe114447288eb0ede13bc2768e9a9c8f22e44a6815513f922e6506815512c122ce2c78589116617a445c4e2981ee3aac06a49239246035254ec0b3015a2472501c041007e270a4fec9fd13fd276e09389bd824a278245fc8bf09da22f24bac99102be25fa4b9ca111cc6280a4b8c9bd12e2276a4adc34305f5149e4ad80d512e62624293497381aa25cc06a8e4712ea165425684b1091e2a7417d4975867212b425889751d2238a24bac0bb1cbe25d27b0c5691bc925d629789749ebf14bc29985750e42281c50988f314193d761608dda907f17fc41f48a7914e0a7a7adc3fd1e6304b40ce4e4793120352714c94b0a5e14cc2ba8721128a250c479c5690baa1ca2393c49511e515ce25684af0ae61c9a706c2650fdd25d61b1897493fb28341ed897a93f3158c28a49f78af61442293c3390a4d27d6256832e93e712b42588e4c93e30b2c4e8497d8a6612b429784af0a223d2c2bd4975895a12c417d42f7895a12c419b82f687af25f44f883d707b225d24f8c9fd07ba25e24e6c12d1615267602280dd0585256e06a895b13130cdc713495192a226940ac891692b70354256832f12b525ce6e28e2692b714cc04d8380924712b42588e908a4f389c19d89a9134626842c785330a5e1624711852683db035c713807301e503564e681ed12b6133c4f8898901aa248c4ce848f13ee05dc4b949f1924626740f68ccd12b5149e2f485750baa15a429349e78b1e165449fc04500920ffa412c04310490a1e19e842881ab07b44ad8923133a04cc14389cd086a26240ce80c10176035449f817312e52776060819c939b07b44ad89231b222672491c1ed12b6133c49149c186ae115a491c97303da256c0af816713121cd449f48f382663a8a453c4ad095e23ca3b8c59508811cd60218e0c8d1712bc25887708c3b1c14220428783da256c143899d0c3a33344c4461d8b2a050422040d5826600d402280d50e6a105605d819c850f27dc143816513110e46209887508290a1e0f6895b006a05ac0b78973127e011443b41ed83da26740aa89f51c8e27c44918699086a037414341ed872218744e681ed13ba163c299852f0b121a2c1c889f11246))) (q (ReplayFast.packedGroup 6 0x303a16ccb1302ee2b42162cc571b32300a143c45b0c5507c65d089eb18c107b62d883ca838f154410e41b98ad62ec20dac125177d06be2d58776814709142d7844d0a8a028a055c033007206ba051cdd70539001616980590cb20014182405383de0cd426f851480a301d418781ca809f088411840098256013c4b4800900a2014c051893300863a0c055896f016e25dc1ab818712f502ae2c784ad095e16240fb82cd04763a545cc40a3809e02ac054897705ee25ba029c0510256013c4b4805312ee02dc4b7897f0b1e12b42578589059a08ec2f5808f8c16229a029c05100122704027897b00a204ac0c3896880a304ac02789690b2a0b640278009025625a4028897f01aa0b742c785330a5e16244bb80ab12663a0c1ae849912f217a42ba88f280a304ac02789690b2a37b4095804f12d2002406a82dd0b1e14cc2ca852f095e12c41838977015624cc741835d091e0ff4747837c809f1654027805305b2013c0518e8100a606d4028804f0012085c718868b0b12163c2cb8d9113623714273827b11860b042f6808e836b014c4e08008832f2754054894680a7013c1658052811f0a1c195833912e1014e00480a31cbe396c49d80ab13a10146164804f82560024028804f0146007410989970152028449a404f82562604004804f1ea90146095800900a224d40548213132d0146095800900a2268474e859506e210ea028c009025602ac7ac8934809f00cc25984b1104900260cb80af036a07b41788e310d1600244e7896f015e274c1ed812b132e028c77f80af01aa0b74486808f1cd5002617881ed1c621a2c09580d505ba12b425782f7058a002412a81cd059a25a44d189a9065a267c1ed88df03e2264a004cf45058a0bc417b81ed1c621a2c095804f00a6014406a82fb059a268c4ca832d133e0b4c1ed830903721a1400481c685f70b1409582cd12d10b1617881ed036a04ac1628dd9039a163c17b85890bde38c4345820f1c4a12b42578845109220e417d8972858b37640e6858f05ee16242f78dc7071a389414f839304b6096416289be872712b4257897f0476182a1c6cdd9039a0b144b8433981aa0b74256825b1386272472983db0bb6238a195c9e104b62712143c0d50b12163c2f784ad095e0ce44a9832b1b7e0a1c5084339895a12bc41788310fd60bec702432b81aa0f1c43a894d10710bc60cb80af0162274409582cb134107b60cb80b103da04ac4d080af13e10a1e25b884083db06d40518e81067a065c05780a50256028c06a82dd095a12bc49a899700860db417b8f45132a0cb40f6867d006e3cf43c141ed935225a42c784af0b1226646ec85eb04b6175c42441b5832e02bc05280b10256035416e852f095e06d40f68287093a1a2c24b849112d2265c4cf89a5134e0bdc7a283dd069a0cb41b28896850f02bc058812b134227442498a090bf20b144f441ed81aa0b74297828706c207b2143c58f0b2a1274248893506da100a0f6c4190836035429984ad0a5e27447a5857505e2282a0dac58f0b2a06d423283fc836b065c057812b01aa06d41438339071a0cac4b4849509360f5c0f6897a871b035425789a313a6125424d82f71e8a0f5c5068dbf069a225a19cc0d505ba14bc22a8364865711a4057812b009e014c06a84ad095e0c1c4cb899f05ee3d1416983db065a0c2444b88df0d020bac34f8412860f165416cc495093610ea143c1b5032e02c409580d505ba14cc2978361134225dc4fd8a0507b60a1c247837c850f281406a8a0703db0d341e28886836b065c05280b101aa12bc258868b1d1e25dc4a18a0514160ddc50483d902ee262c39a895f078e22ca0cbc12b122e065c49281b5050e249c05581ed121d0a1e24e828683db065c49281b503da035416e8533095a14bc25784b106da0d8449380b7123a0b64199831708363d2c497857505e322943e142d981aa0b7449689130b1e165425784b112520ff41ec8e8f125e05dc48a87351ea622ca0f6c12b122e12540f642879c621a2a0dac197124a06d449682870d1607b2143c197124a06d449683e71c6207b61bb89270156243a0dac197124a04ac48b80a30b1e165422c81b51d020ff20dac58f0b2e12bc2c48dc505b1065e4898197036a07b40c0890e83db04ac3448916836b05dc48a4197832e035416989130256245c02782dd125a06d449380b7123a3d1448d828703da11a4247849312563d4c494834907b60bb2143c9111226035416e81390276083c48f8dd91ea624641278e5683db04ac48b80a3033906d649681b506e2243a0dac92d032e244406a89130256245c16e852f015602a4493891d092a0bdc49781b5050e07b41b2892b05e212dc107891885e303541e484ad117a1124445428785ee24bc488858f0b1204e409d8e31041e247c2f78929101624620f6c12b122e028c73441b58156249c496812b122e12541ea83db125204ec1434197922604ac48b8133032e0f541ee83db125a24a424981b5121e02ac1438926836b04ac48b80a30b2a1cd40da843e832f0354169891305ba14bc0cb8361124e02ac4878735122a07b40bb892c83db02dc48e8f45123604ac48b8913009e028c06a81b5125611dc1a4892909260b3448f8dd908fa096c41441b5826639a20cbc12b122e06d40cb82ff0a6611641c341b58256245c4898735122a05dc0cbc7271259) (q (ReplayFast.packedGroup 6 0x2bc50d48df82de059c62648d982de059c5ba48cd82ce2942464c123022e302a461c119024e2dc245ec16702da2da2459cacd00f22912453c169157d229610f82231571225e2b78aa689df181c277487d8ade2f7243bc5491e3921d62d88d7a909314bc1b04845908a34940ee8d02908b077c0f18d009087210c42281e503ae3462422c8431a12076c693484383b2079c0f18d108517077c14548418ad62ff241cc56b15fd20c65f78c5702ce2bc2417c82f02f2058c0ba8ad0905f0b140b0815f15b109b61f2826c85e30b64178815f02ca2b9216cc82f05e20b62417cae917d20604631482994462b140a68af6904b106c70b4819895a153c29c46d780861b5a405c123024e04a45ca47ef8a660e023f5c13b08510bc60b082f08f5b2bb4629816717d51e865b78b9d02ce2b120d7c40509d206ba3cdce771ae6089a3c7cd051a8a093c5e5478b9702315c0a98a5a8f0f33545e58147191503e607c834502be059c57d4777848a1dda3c2c14d02922e5a3c1c0bd00ed1e060ba8c0e8eff290c547824f14f91dee3bd8aad1486053c532477b8ef6327c0ac8b8a8ef705340a88be488cb01140238006877b11941de4777848620820f7c04703de01da3b5c0bf1b191d861d0839b00ed122624484871acd1d7e3af856f0ad632623afcc730ad231ea3aec56b1a791d4e2e38ef10bd11d4678482af05561ec2354c2b70f5916b620283568a87077438145298286056a1a7ccc31952093c5cb429b8b5a09142a181d105d61aa41a78d7f0a520a6a3a7cd1d090e32c23a6c31f1d351d260a98a8e8e8704840948be08e7f2fec0b38afc8e7b335c61d815f19190fde2e483dc87c30fdc1f08f108c870ee4230844085af066c0cc82d70c26108c24e857e85af066c0cc86370c260eac32141ab840a06aa168c33b05ae0be2028c12d05a2014403b435386a60bd2006c08100191c9e01580af1b990e4608e831f07b60e42391c3b908ce0c5618a8f028e2b12b42d8859a8e1714f430546f99ae2233a34ecd7908ce3a746ef4697855e366a27cc5c509f21a562d885ea8b97180446b45578aae1c2a03dc32f00f5135e19f83ae862b2aac40c81ef062a17342b084d70d2a0fe42e581310dae0e1a284c6970d4d0ef62d8841b0b8e17a42f685090a160a4414b83bd00921be434e43bd8b8e106c1de46f98df2360a388c41b0b8e3b72387c55f1d7100460088dee8daf004436b40c78022031a309c0110c2515fe008857e84930044124470d802237da37fc0110e2919f6008867c8997004426540cb8022032a31bc0110c6d1bee0088dce8c5f004431746f9802235ba35dc0110d751b2600886c88def004437b46f180221bc2374c0111bf11b9600886e88d8b00446f046c1802237a2358c0111b75144e00885128d3b00446c44029802200a203bc01100ed1a162c985ec800b0c6c002467b8b4a1b1233bc5950b22162c783464b8b8e3c82027c0a9009d02ae12280aa8c571d0439f460b8b4e1d321c9c041072517de1638e348bdf0e247b045818b5e1602115c31b0455176e05e80a0826b04d409b85f08b57152478b4581848a35aa2b9c5af1ad5111601884448a4f17fc3c0451982c22b8a277c603053d137e0eb8d4b009d0ffe02480450772171c1ff44b580920114242c3b91c5911fe0b6816915c901ee1ca8bcf06fe0b7c03d43e187c2016c1cb85490abe12c425780d51d1e0b741c08eeb0d62397a1fbc01107c2016c0fb83970abe1a741be86e5017a0cd46c485890b2a163c15384210dda0ff2136c26d0b3504be1bd8538821f0fa42fb40e1825e0384087810b02220fdc170447d8022361223bc0111d0d0e4e190839288df04841278284838b077410f81c485270a4c6ed444980de01b428c4189802216442f482d503f206221eec007108609e21e9cbcd157e06045b443cd805a00ac51643b18446088468f439d965e2c8c10f8b42812b1544103809504390e4e0178d14871b130c0db435787a616041e64339802201dc33e81f70bd50cae2a3850509890c3e00880451c050c0e6a88a9706963532116c4fd0ae907f6018834b064619da0f6cb05044a32b20e1ca4702ce2862055c5a91c7501a60b6817f17fd00e61278ca4806f054c0a38a56806708040e14011806e00cc3cd854b0476004470f830e806b157c1cf822c806700dc37f86030ac600dc3d0803903da01a43c780330ea60afc1658a9105d61d82019c069065600d401982bf059611543354039806e158c195803901561d4a0dccbaf1502054c65a4039806e1c4430187a1006a00e40f680690f1e1d245c886710d5e1d8407782eb03720742034c037055e1d2201bc5ff006e1d742fe803706ae1d7a033c55d076100de19c8357007217f4187870f006e23343a84037889a1514033878b0a8e1bec0198037047608743a181fd055e1b02033c303006600dc0338069096a145c2a5823b1c1d0c0e2a285a70aba0c0c3c5854b047621f42bb43038a8e0c0a19cc3390d9a35fc37c870d0e7a0abc5c843398b4e0ce4226872286731d0438683390e9e150437c80330072154439e8201055e1b042218364860700dc01c830286af152c00843398f0e1d3c2d880370072153418041ed806e00e40f6432b865617fc300877a86571dfc303879a861f0c3c2fe86050efd0c3e14f86010f410bee5cf8a75029a317a178c17b02e6) (ReplayFast.packedGroup 6 0x28265938ad502ea2bb24fdc6070bfe231241fc607107d01a677a806915aa05a4582464b85720ac435445e582d605bc57142638bca108432582631e4527d66978ed71969142e5ea89fb1925034e2e380d30bd6142c16889f493f7053455043bb9cb20cbc1dd840293eb0cbc20149f38bfe2282069c5c70b16034c20149f18a660e0a4f5ca4902b22d8a12cca1b02b22ada12bc25904ae30724c1c22114fd1d766d6875d1ad125164a28ca503be32ca355c9830d55278625884af0a663caa44fc89f1d051bee37d89a88d5728ec0ab8bd483e307c435589e114a605645bc49e182a2053c516498593c226140a9815515451c1e0168706939327ac4e4816502d62fe24f5cc61181a05dc67a41c382ae070a137ce3904dd03f61a080fc93d33ac40a249e59996093c5d249db8ade36b44948181184d25d60c089d892db25d467b896d174926c6471856b11bf237c76d495392a626c2420c84117d5247e5ab8c4502e63262052c0af014924660a981c28d2b3964268869491c7247c48c40a791c6029a48fc91f1d9a30924e9c6b913a63acc0b5898a93a7274c0b7816b02aa2aca4e9cecf02b23b4248bc9170292051c51a49c592f215bc01b497992f22e144e28c5c92f325e44e28149147925e64bc8b9c93671e844918153136527464a58ed2937733046138167166526ce5268167144522f605a891a90fb22f461040b5816a054c43e49978b1236542f549958aa2083429c4037806e31422b6c91b0ebe26ec0a3856c84cb265c13289d48d571aac0f8814b02ae28aa471c0b311c5261e2818bf515ee25360bf8c868a0725342818ade929b05e40b98c3492772c5463281731821146637a856f068b0d1428c492592361d7c0af8925126315bc4984925923624ec2b58994912f261c66c8c1102ea249205ac0b50ad6225a45ec56b188910be031805f085d21f645e856b10f9020604c821b010122ae16388aa899313244a6816102be2b6a479c7ad13b627444e988f2868b0d144d98b9c932b26543af4345868a14624f0cce9173a056453949db8ade1eb24eccb2d0ad62d5a4ebc56f164d25a6683896917b1274e0b0815f0ade2b7a4e8c56f13a11eb63d689d302c2057c56a49d3960a05cc5ff49d198122c340b98c5c932b057c622456d917a15b443e49919c5e08720f8c99103e1146664a8bd9028e33a21a2c15502962e1207cc99501f214641a249bb8ebe246c4e981470ad62f72281c175167d0ec62818076873b0ec41ce89bb1a5917be6f285ef0ad627424e9cc731766051c65d49cf97b22a8c0a68c94923733b448d49c9993e057c62449c3981a05fc5884987930e323c0af8c3c935f3344604817518b9237e46f89af15cd263e298836092eb25d45f38153155d25be4b789c302ae05545194915922a27245c64037931e00dc0a48a329393054c53349c5828e054c52f497192e22b224e1ca8502a62eda4dfc52f06b90d9629783649377089468649b9840a144a4d9c14f18b926c66088cf902ee3192475c03d11d526be0b58b5e934301bc035842c932b03e45fc494b929605ac0af8c789327085471049918d562e240a48a40931f00dc5be491794b2054c5bf4915828e0524522491198d6245c7a78911028e24524c6c1f70f05262e527815316e526266068cd502ea31824c3c16302d22ff21d8c3b107390f9e1f387ee930b28f40ab8bd89307054c0aa8aa092df32f44b78b92930334f45968181184110ae092842a92bf3ad404c491d923a257a4bfc1a51df125ee5d28a7b029a319210cc20b043125e60a68a7292ef15441b1497582aa055c522497182a6055451240cd819a003a4b7c15914d525b60ac8a7a92d7321c6a9817b167d25a61278d4880732e4c01c8cb289e70d3c33681851c322c02278c4f109e6240a4b3c041007e00ec5904957805a00c40158a388967363c00a84b2815b02b44ab48eb808223aa4afc93516c6046c5ca495b92b6058c0af8c1e92b731c40b48bea815b02cc0564957815a02dc0578a7292ab00b4017802b145d254e4a9815f02ca31324a9cbfd02d6328a4a7cb63172e05fc55b425d84ba350c61a825b1a35097612e8c2b04ae306a12ec25904ba344a418c25904ba345a162c8310589248e4918b0c928700f44a1494d95e6059c5f8482f82de2b3a162c2c5105e2ba40bf8be892972fac0b28c249293057c0b4816b1919247608f891c928b07740f18ca686430c8469b831b1a750c8619383211a6512ce259859a928700fc01d8ad2927300f449c4941808e07ac03b493d80762b8a49dccbb18e6057c6104933926631c40bf8bea926705e40b98c1e891311d4244490d9266243249cc03b15a106d640581b4926f2fdc0b48c888a4f181c29349358242047c08b8c008f07010c3c14933926605840af8ab292672d8c0b98ab6906320bc418816d02d22b3a052c0a501622cb2498c569184d24a65968569166502d65448569150502b649480ad016a2a0a494ca6b016232ea053c0a7160a0294535492598ca15a462e492398120604675491f82ce05ac598491d824a04645b340b9808602e403b491b997615a466048bd977615a45d948a7917a229c5594919960a2ffc0c08cbe814f02b40538a1e9227244c30187a29227158c3a0490f96ce2e540b38abc9193047c464490d956a2de40b38b6091e72bdc0b38bf491d700ec56e48e38152))))) (q (q (q (ReplayFast.packedGroup 6 0x25601984ad000a025446088ff11ea21bc15884510cf61b346bf8282812b35e4233841f006622ac22b84b501a635b4257800507c616242e385eb012a23f474040d3852a11f404b86ba812b050445585950a6e165c29785890b8e219c2f582cf09d238bc152821d1c36100c13d82ff013a1a9c30086b30c82220a019c41f0842025406982ab045e0b1c15f82410d8211944a084bb0e3e1bcc27180330ef10aae0698005012a108420f877d0d910a06021804906fd034e06980950842107c13ec2cb057e1b040228043002e00640a282c481a7119c00280950c020afc16580d308ba064c66b425384fa15ea04ac0951e0908ae6b986968097012c41341b1803e3c2a04ac05b012906561f8821c82b70b941ab40959e0a001404a81951096061c0c68847105603bc0a1815a832b0254002884b000a02544158005012a11444238245032a0b3c14082910c0220f407785730556286432d85211d5d065615e82a5000a025442385c70c0206542f585b111ea0ad433d4195880a001404a8847054a180407782450bc239dc33786750d0e197436c83571e6e19ec16e81ad079623d204ac00511fe206c46a8447012a06340778883032a19cc31d8528832b220c0698e76812b235440d80ef110609143cf8db90b8e107c2028095032a0b3c140829108fa15cc11580970cb62e5c51b8d7f02920a720cac44701de16bc12287990f3a0af416c85eb0cde16c4343865d120a0d5c12982e9036212dc4f281951775025646a80ef0b5e09142e385e10bce0b3c16c866f0cba094c0d680951dc2064c0a18b7885b30a9473b415b848a056c31c863d1afe1b642cf42b59e261b32149c2b90f8909d62828e790c2509b62a080aa8457220c155884c81a7220c15787e481231df4300879e800b3c1400282bf05960b1c11580911b4e13bc136841f08422502048c00509de171c11582bf058e1c8c233838306fe084c296827d05fe0fb418883bb0d2a034c26283dd09d20242136cda7008613bc20f85c708420ce44c687830b1a36340508293003a042c41f825d0ad2225a131ceb30bca31240b38b5a845708ac002833d0a4e1b22115c42109dd02d60bd8b0880970aa415a86a8800b35e4002804b0bde13bc19e858f0b1210842f58457052a02d2025c5631af2001429784af1b2a0d0447e81ef095a14cc13a8dff009613a42c785950a6e35dc21a8457012a0874358899d141e100c17f80918c0e17fc41f887311f6372402bcdfb0d4d00166bc8091000a04ec6f580570b8e178422b8e811dc200942a8809509a2154a0f0cc87152605345e34057800a024409d8deb1b7235b402b83e91d46287c16081e10ade079e4998a0883c320a4281894d17e902462778f051af2171c00285e101220d542f384211aee10d47708df306d6078424240cd980e05cc62d40b981722bd40b38bf2817305840af8adc81670bc416c873f02d620ba048c0050bc210842e3834103ce024405980050682079c21080cd017223ca066c1e70b8e00142f08db908420d0406641e78b8e00142f081f303ce025477041e7816600142e385e103ce08ac16f88f2845701fc77041e7800a35e42e385e11b72079c21a8ee10106238c2b789b283cf36e44e241e184da0b3a076c14712310246770807f0121033604889c4816b0e64293807681670fa41f2844081233b8404180cc800b13bc21080051d46001402b809107d21d7405989290582061469885691a5102ce2b5856f13b206141608d54812321f46bc800500ae01640488929086a05cc3af40919af2001402b80590ad615bc21a891e80b321f43ae8059130215a44ed40598ade25d202bc42108290016210841f1af20f5441c83ed00ae115c6dc8563123606a41e6834306a2336c02c80a7012233045c98cb9196e0b4c1828e6b0d06188c17780ed09ea0012048c8410ad6339466f8b1504561a0c3138ef280b3246c36b837300b2330465c8cb705a608ac341862314ee0864652405983a60f3442080af0ad62e946728cdf1cd603b400240579af2115c2b1841f1af202d40d4883907da0fa46dc83d506860d541a8887512ae024419080b30612029c13181e700b2015c6a0816f1665015e0f0805680b3047c0928bac80af010430c80590c46196402b41e79a6a05bc59441e183c2079c4218d9d19fd02ce69c816f06122caa048c3ed07d20f542b58925061224c445980b304561a0c313809091672ac40b78a28812302440a988b2926335840b78b48924b35940b78309169d00160208004861302fc1b986bc80af0b4c02b8308816b20e46dc89251c3602d241ccd790b8e20e4498893b123524c641c85c71af224c449dc457086a26c41aa837306da100c2c5897e926320e46bc887d02d610d43ae48399072246c498856b0f5a0dc44e8493192a60dc449d48418ad629ea41ccd79083e158c492894b1082057c0b38839017e0dcc1d783550d7921064a5884102c215ac498494b8f5a0dc44a5493192a60dc4573487d926221f250fc0c11d0127ce30389f2924b246c3af892502ca0fa43ae48a782aa229a136c2e104da042a4cbc58f132d06d608f81b485e30504178428b82420a2a34ec69d1aed11be0ef846e809f075c027426f818209ba4f8c0e30d310f9e1f389f0826704cc4ee48c3823e230a1a9c33706a5137e01f84de83fb02c40fe41b383be06ca50cc5a91b0d) (ReplayFast.packedGroup 6 0x36c1608dc509ce1bfc35d86890a96157c36782191df219040c380550d96365c003886680ab16cc28b81a5020a17341ce884904a1000630483a303ca10d42af80db12de152c387837106d2029c16786410fd6158c3aa81e3046a1954332854b08b2000415d805504aa0a2414285d30c0a3bec2fe822b0fb9000677c821901ba255448e8000855f0abc3558b9b02b229c23f5c53713210e8e0f286090746157c41743a3886a035416e8877036e1084741806f13de1fba0f2c60901b6079478081f083cb18242af8647072e0e8c41b859503c9191e2af8e7e83cb270421f4001846a1c0c32a8647008200ec00087eb03ca2b0a242c3c71cd50fc663a8bb481b723e446480f508ae036a08cc48502320fc466248c980b6182206bc0d70d31230e30387509183079c2b78986916722cc530815718bd22ce0a5815114e922ae07082c4914b03047864753803a03d2263c6b700b6026206fc10d0222008c06f84c68313171c1fd882907fa01243a9818891431d04456489f913e047c0938be2913f33cc0918ba491372f340a98cd68a072124281829e8a4f1d4430287b48123149c048483190620b62400ca5d1706054c62d42fb90020bea44bc14f15d121f648a897a90eb1ca43a08f2e8453156c11445f3883617ca438c0110be5219e12886050f021ed43c748598a623872425cf0f053d212630286010fcd20c623a846d05f5069e0a48aa88347069c0d1425184a21d443c742579062095c617484782ae055450b400d818a00323a4c7491785210e0ee81e303ae33ea280c1e30a0111ce239846b05f5210654f815317a50476461811c9073054c5b447f18fe229a2417c20d043614e2415c35f1d86227c76548298b0e162c1fe47599d821d640a8814f14691d6652c815916fd1d5e18d831f1ab5187e14f8ed90eae1d6430f482798ae053c5cb480b87d6248232cc02d005e2e3a08ec8c90cb204745b1478d808200ec3f58b4b16322d1c3c68b4e9003200451f8149170d20060a9814714c11fc63f88a3102922dea3f8c153028e2952280c1d7175106d60da880b0a01121609384848a0333140908125173d07961858b1883b7076c0f28d0a876314041d84251853e1fb412887f28e931d2466447eb808200ec59b461f8652187a032c0f701ea36e403244df8152137a3cfc14d17bd1e2e53a8159173d1e1612a87308f072f7c677815315511e06300860510391df6303860111dd1dbe300881a87cb220c1f287e48ebf051c564475d8eba1d7c0aa814b16fd1d7e63f8bc08ebb3154663814f17291d563aa8bc1198e054c54647559e3e05540ab8a348e7f22b430188ae89e313c4764473d892e1c14335473b8fe2094440e471b8bfa21622bcc6c9059d13f62ae85cd09fa15e41988ea0897f17142d884be8d63245c35842af8d56338a115c2af04562e42379c5ff10dd1b5e4d3896502a624b2359c78b0f0a29bc0a38a368d632e54536814d18a91aa65528bdb02a633aa34bcd471876096c69042258446089468746959aa615bc69745938b2617aa349c58b0b2217aa040c99501011a0e1a087ea85df0bbc76a446588ca1cf232dc40d18ae060c5f44659918623245cf464184761b82208c0d505ba2122203c407082105a60b489ae8823221c208889a8b2f165c62f8cd302ea302a2e5c6410b9630dc0b98b408b9705d40bc8ae08913122432c45a58b4a18f40ba8ae4891312242e54659891233c42388ce68ae715cc669857318be05e4587464195f232240bf8bf68b4b05e431e44658b4a119231ecb45191a05cc61d463989f63d02313cd8d06fd188e2e485ed0b1a09ea30cc0af015228822f2c03f00762c922f0c71b01fe1d52193c3270636358a0b1c5e102c621c22f0cc8d02da2bf22d2c5a512922fec0b88bee8bbf178c2ef859a8b97120c2368cea881b05dc0be8c02880f1034203889082d305a40b1815f186905a6643816917e916960b1815f1875167e4dc86ce8b2f1a4c49b45738ae632240b08b408ae7058c0b68af88aa72364565452994f223345134521968a30ec0b38cd68a371cec14f425384a6270c77645038bfa1f7217ec5f10bda16c417e44f59d4e228422788c489af204c2ff880e896f27ec4604485823a04a46004119824a046461644658f02318a222c3c50889111e58e8c1702ce32aa210c0c5036d107e037851a87e3046c60543ed8b4e16942d4880087d30a442f843e5848a13521eec28f051a01da1e6c2b105721f221ddc48714190ea647684d687330814014437381ae3be213ac50d04e90d36589817f181d0d266468bcd029a2a6219cc577002607ba190cbb902a62a1a188c98b18190c264b88b1085e32f2c645814d152d00ce04b83a900650b6616c8ba314f20534631429385620a4a177c2ef05e10c160f281dd03ae33f2178c2f1043e088c50e42f193062882177c2e5029a0ba6174821f04462baa174caf1044231b2172c8a51756088455f42d985b22e2c0a48a4285b3054c0a38a64856b18142e542ab81aa0d341a48926852b14cc297897d0ae90a0e5f68aef02ce3152069c0d31311094e129816902ce2d0a129cc3902da2b8a069c0d302d2057c64540d397f2058c61c409586820cf42be40338a92094a008c0950b8e00cc2c480d30bd6240429985970a5e108420f827d0af63a8c16782bb1c7e09ec00883e90ede382a069c5e71bc5)) (q (ReplayFast.packedGroup 6 0x163c2ca81d9076a070424b83d70eda17f43b941c1801207642ca858f076a017c03180c703810766063800900c6122c24681cd852a07340638912839b279c06380610092011425684af0ed21e243c884eb12e5002613282cb04ca0b1c13481fd039a00240638e25053e076415f85f70f6a0a9a134c26505ee073429980c71e960cd41be41fd83fa073400480c70b1e16542008e5d0666133c20141fd83fa0b2c004826903fa002406383e705c7139c30742a793da266a0fec265039a07f41098264851f031c7a1426584ca0024134c52f0a6615dc0ec4265818e0024134860f03e6099423b42698a6614bc2bd81d884cb00244e041d9818e18220e6c009024b031c0004009851e049413482f7091a125c24d8469041e0b1c1328e25099e0bdc06380d5006212bc0048e311bb21a2c0e681d907ae385447485c31b7d0a3e1348125091a126c10981fc84d304941348497091a14cc2ca84cf1c6211043458735070d09a6092848d018e14cc29b852f051e0eac2bb82a703e609a410e428f892e09fe0638741095e12b428880d50c5613c414742698b2a3902092c3bb024a1654245861c824b09fc1dd826902490b0e3a084f0851b1d0439f4269891612640fec2bf0519049613f85330776122c24c852f04d20b0c06384af095a14442f784770636074c0638741095e12b4288841101aa0b743e188a109e21e744ef82eb05c626a4505892f024a07f223bc5370a5e0872161c2bd051b1b5c2fc879484ff0eec6dc8213077614cc297826907ce17bc13f80c7095a12bc10b874109e2381440d427f87760f9c2f785330a5e09a40638477058621d415e858f095e0a3413f44778b2a0eec245844087cf031c29984ad0a5e12bc4fb43c9818e12b4257873707910eee1d182c905960eea1e4c0c7095a12bc39c43bb818e14cc256852f095e15ec28885ef11010dce02f805d03390cde40287fd05d62052191c4991d010c2618480d48023106c008431b81aa0b742c78595095a162425941d99e8a280a0ebc1d903ae272a187c30f134611e44d2430f89020eea184c3c507922582147cf511421099625289bd134504f606a8323064a2812063c13d018e0c24008858f0b120b2434185ea827b031c09e813706e60cf425b413d818e0c241b9833d00220cdc09e8105042e19fc147826501aa12bc2588f2907ce0c6c2148131116a002408a80d50062265c2b18901061e1c0a1f3c99f12ba05544ff433787ce0cdc48883730a6612bc25880c706120044794876b070d0cde19b83e7861227041b9c477018e0c24008837313c2031a1b9c373018e0b7c1f344b78612004421444779b72031e2c78589018e17b2187c30f08ed031e700858f0b1217b425b84c700de017406480c70e41131e184858f0b123c342f644b78b2a12dc21d84ad0b1e16242f484af0bda131c5008d5f05ee0c2478044c7898e0c2406a82dd0a5e0d8422b44c7898e12dc184858f0b2a12bc25889c1133a0ff47258e8f0e41131e3b884b7898e12dc0828dd30842280406a82dd095a163c2c485e9095e17b443b8d5e898f12dc0828dd301aa0b7403f895f0b1e14cc2c485e91c5623f225bc309096e270419b44b79c4616242c785ed0612035416e82bd05223d243a88959096d12960948127133111de4d689ca8613118c2ca843b08c611dc18483a30b1e12b429784af0b1217a42f68a0105ee387c6af44879d0602ca23bc41b092e27821f8c8b913450e8e23184a486e7041419bc43512210c3e0ee81d713550c262c4858f059217b2182c59510a90ba614f8ed9117d0a0e00c828285cb134c3b342ad9096180430287a285330a644ce8dd28533133c082428f84260412133c5330a5e099c2bb406180c60184153428380be03ca133cf4d0af5098626e851084b3157c1b884c10af5094645582ce83f314d4298837283db0d4422b41e589920c9418d80b919c1076e554879f1935069e1948702834b3ce463e41479aee36c208fc283023e2c1c0b98c00823f05840af8ad6820b37d44a840c580fa19ac0b6817f13d6094a03ec309108e0962007c2071b850006000823b0c1100060d28001114a380430481a500020af4007807d0b6e0414128857d03f20b7c18782c480fb01cc03a8298801f182400081a5020a09840f2800f0c8d007e174814705c9003e147828d018a395400f801700fa003c23b8319067a0cc419b84fd1d7e259c2b18217071e140c08f81a703b607b424383f083b70ba4172821f0446051c58141a78e9e069c69584871969069e17482e50442051c584411f853e069c13385d51a56334c0ed8bc9023e38ca133cd3119b2227c1828e3283cb08340f24261857a0002082c609020a0696304800105920004700854b034a00040f88911006e10cc15e85030d66087c29387f104c2099c0d1859b1d7e1b2c2d941a580020b240d241a78a060a7c1568efa834b000421a84e5057a19ac3048527051a0a3c35d854b0abe1adc3208eb91df2006423b40559166326c0d38cee800318240008055034a09440608dc5052a157c0404251841a27040f2cdd30d9d06ee0b98a20834b015400084e70d763c040d2820b0d9d06962a5821d0a6a2164362805f1d45015602a810580fe131a06dce7b1d0101560008055086a152c3448dc509ce0b0473f88590afa157410e85170376367c0c3839d0a0501560008439086a) (q (ReplayFast.packedGroup 6 0x28e0518ba707461c4419882ff0772123422183a10c2211041b58164832f03743848c911809059606e81410b8e0ef423e83ed036e17c460284e903de042c13b82a5061e14ec2fa86d50d9a37746bf86a7074e2d4414e82450f5104f62a785b304e5028e22a874107461234221839b074211f416a8441028217c427481b70bfe05942e480a30bda1c542ce8293027a065c2ad885f120e1f7a0b2c39b074211f416a84410282109c04e82b703fa028c15d8164871709ec09f81ee86e7210466e4365836e0b542e487150be20c5c6c9826d03de188a12ccc9d0bb23202004c00904b1003e004800e801b0024006435980123ba20fcc00903f10cce004880a865b0024417408180120202193c0090b3d0c7600485de84e70024139431b80121b3a187c0091df10c260048e84860f002476243058012264a10cc0090431038600480e0825f002409742fd80123b7a17bc0091b85036600480d885db002426042e980121c92173c0091cd90b8600482e085cb002417342e380120e2a169c00906b10b0e00486bc8557002429c42a78aaa180c35f884e85470804151429f82a6289a14ccac107862b1a14ac2a90a3d09fe004855f0a6209fa095ce830255009e22488bc80430084013851284a30024128428f8576192c359427f84b20e02137c8d711e2213c40e845f01fe03bc5ba426d81ba1944312810c84d30a442e482fc84cf2cd458f825b15b1099615882b90f8d058665a8b2702c231c2126c785057504ae09582c4847b154c76841fd81ea23e40ecc3c10881072e0d181ca839b073416c40a388be023440488ef116e226415880a283af102c394408f88ca023c32d894917dd059629082df0381058e0b8865a816b02d40b1817d02e206145744163816a058c6318179162502d60eb8165016a315a0b2c16502de2bc20ebc16319ad074e004827301ba16cc25e8ef8839b3a0c09580b28383226c54c41b78b1a1a120cbc5450bfe17d436686db1afe17ec1138583095221a209ec5ff11461f343fd826d10ad04ae0888ee50225049600485e301c1048e1ca882a820b17cc43840d582821692063c0e30499014605d8050811f05942064033847a00ca030c325064d01460238050807f0ac43cd4009818e0024031805f020a10c4004803f02490026004803f820a061c030400980120354509803f020a0184299852f011e15d42bb833d047e1ba2047c0c7095a12bc04740d5820a04ac01fc10500c200fc0918e450012283406a8963078e076450982dd06ca031c29984ad1e3608442ea88d31195048e06a82dd001226fc03080c705c500fe030803f1c8a07642998640807f00240828061051e00fc77f8962807f002409e892b018e12bc25685110ac6035450683250246065c1a58a0705ee183c7ab89d503a602bc01f41978012283406a83c7051e0184063858f0b2a222420380011eb504f606384af095a14442b180d500122834192806100623a0c137823b128e065c4b189d50076048c38181e304ce278a082c10500c2002406a82dd137e12741d281cc820b018400485951b1600240828061018e16540e08dd308763644745849506120aac093c5fd1125041600480d505ba14bc0938a13027a0fcc082413d80c214cc297849d0aea06da082c009020a24ac09e8e4500c104f60048a0d00c203542ca8963078e07f41a58633140d0416030826f020a0762093c00901aa0b740eb813d137e049a0ebc0c7095e12b42888061093a0d0414a4127818e12bc256851100120354082892b027a281c1a580611c8a0024506806101aa258c18283c70246049a09ec30700c1049e06384af095a11a4446888b1122224c2d085410bea1b546ee812705fe21fa093c009141a018406a89ff05a60bb41ea89cd13f904160048e83128e00ec506806104de258c09180d5064a158c0188213042e27540cb8543136d018600480c7095e041409380470092018409e89a5065a1de42258796827b049c141812700be018c0828009018e10c4092830907e211ec3ad412b818e1a440954127824e041400480c71af2100201fc009138e00fc4ea80d500621c0a095c0c71e8d049e0048105018e12bc2568127061e0ba2093c12700121bea093c009018e035416e84ad095e144443b8009020a031c0938f4d061e0a7c27a8009141a17644f141278012041470384f5020a031c0048e07027a12bc25684b1134a2834503812b024e099474783351aea0f547a58e75138e075c30f42658012035408280c7053e3b644d28a0d024e27fc13284130d3e1a0418e426580120a644fe412593ce031c0308049008e011400484af1426271c4ff89fd05c904160828b3902490416092800901aa0b744df80c71ba61bbc4d08705020907f606384ad095e38f20ecc0c7095e12b4288800901aa28345098963078e0f220e6c0c7095e12b428880d5036e07341e282c314210736063862a836f031c25784ad0a2200241618a12820b06dc08241258012049447c8dd28383208c457844f11ad049600484a704fe0eb41d28125047609fa092c27f018e14cc29785770c1e07cc0048dd3036e11da004c00900ba017c0928e99038204941b98008838304940048063018e126c0e641258012070409280c700c2012402380450b1e165425684af076a10bc1eb876d0ec61d943b384ed142a0cb2092c1250383031c0048049008a) (ReplayFast.packedGroup 6 0x223c13f8127112108b62ae83ab045909062fe8890847f08142be84a7048208fc022427f89f6157432042498a6a14c405f82c280f71144077835680b701ec091401785d20e5c02d827f131d003e00b800e8207005c08141cd802e073209ec0170279032e00b80ca820f005c08341fb802e07ea02bc01700ad005600b80148043005c0104211802e0ec2102c01705ad051600b8e9281e7005c3094091802e092203bc0170cf9019e00b8e6e80c7005c31b405f802e18ba02ec0170d91012600b86f6808b005c3784029802e00a2021c01700ed006e00b84d9040a0c4c09e4017802e006c048401986de003200bc463002e017c02e8043008a067402480b2802f006400b81450502010c02280b3093610f200dc06300be01740ce801b0093006400b8144808f05ac584401b81e6011c15680490e3e006c0eb85fd0e55006e02380f300921c7c0218045055a1c64229801b01f10126021804501e60b1415280b308b20124031800100ce1de42ab86df1ae2372439940638086080a00dc045008602cc230805d002e006c031848b08aa0a0c17a8099121a132417d80ed078e17843ba40f38c020ab2023c21101e6010c02282c50166116402385fd0559011e15280470f26155c36f8d71119e1bf2079c045008608440a182550ac6017c00c85d101e62434148823b126a047c3d681d3032202a45744211855a12ec2fe82110e8d0ab615687010092019c3cb85590b721c043a58713045600fc22c84b50ee50ab63a587010e261e8c2da8049008608ac22c838505590b3616a843e854f18040554253886a094a023c049008e1574754429b8772171c38a429981c60512102c551040a0aaa14bc55105c90a4e2ad8226801f152c007832684ff0cbc13f4277903a36846da82750e81091e12385bd09a909d6101855f05da387a081c48f020509ce64682c118c509c61bd8358810b0214097426f98fa30a40b98b3484d31144055425981ba0f7a121c3290252186a0d4ce55035207d62a5800e83a31134657418b8836171c1218e090b1624fc2f8818b0afa0eac1d6847c8317062c20d82430be207d42e38e090b1624fc14b80570e1a07420c5c41b048617c4166841b048615f424a818a84872e9c121839f104a080c09680bb0c25090e20d83fe80b7084c02d418b83160b5a0ebc4550a920e9412188c71dce129c06081d7033209d2121cee703ae14141d28549118e1154168843f13e20b4a108c291008a011c31141d783ae0b5c78c83a508aa16ac2a4835d00c6006c10884c505f1075e78c83a508aa16ac2a4835d094e075c00d8e5904220caa0ebcf19074a1154253842508461b020e8c5f1059a129a0e6c0570941065e244851a832b1bb4184418b808a1c5a055c85d01561ffa0b2c5c7002217b2055c0ab1162117c2dd822b0fa102ae3e882b11d5a35e422180ab1189058e44e81630bfe168c44c4163913a180444a413d840e0e62083c419083a1b02081c48b00ad025e1c1837f0ac23ca200ac0150e82015c24b870e802b17fc00a80570836025c070c861116e1f4c2dd845f10d9025e00a80570836101422a809710d222643eb85450c15025e2dd809710ae1f3422f822b0ff5025e1d984430a8a025c3fb860b0f55025e2d383cf1e65024e3498440811f163413b403388ca058c047401580ae109421186c1092e15fc2f3818b00ae125c21184250d8215fc2f382cf05c61094309850f092e3cd442c848b0a96005404b8195006500562ee85e703f60054169827b086e3674243821c802b092400a80930439032e2a38e1309ee387c28384ca814703842f64065848a03bc721405788aa0194051805701960e8c032839f00ae040c301887481970e8c6bb83b907420e6c2468443019605942e783dd0c4a0ff41b580dd020e0c3c09e857882cb0e6c42782b70e46242c2dc84ab11ae35dc0a081fd103a16bc077824302ca03740fd8885028a0bd473b80831c8619bc0b782991bf905961fd836d1da205ac0b78ab281970e8c0658103874635dc1dc83a1073612342e7862507fa0dac0b240cb873e1ca442782a7056e1b7c6b8881d1cee2212032c06500ae028c1d1848d07360e7c1d080cb07ba065c0e6810304b107362da81410c060f9440d41978e5223c440e8555007e2212081c6030286220a032c45507460e7c02b80a300ca032e22f852311e101961d1839f00ae028c24681fd039a109c137862b0c06213447781d7188d015e2e880a30746123408185c700ca11541dc8711174e0e7c0cb82550522041c0db85f101961c5402982cf06d60a942748e8905fe0e84391836d0d3a0f44149827103a21f3c42d8057115107460e8826901de0bac1db42718fc221e4481805780ae233a134c86311a2015c73b41d1900a205440b850903a1065e1cf81968207028c1d18271073e0e8c14885f1067e13a42e485ed0b620b540db845504d209542e8848d0712110c1d084411d3a23e40fd81b107160d940268b0b020615840a28083070e014c1e6827704e6117c149c9570bca0afc0538373066e1d240da866d0efe0c840a98731064a2f82139c89d117621ac406829b11c909c61d1848d07360e8423e82d50882109c47c813f057615e20fdc0250041074e0f184cd0511028e051839f0745065e5d383b90c22065c22040a381461d020b2c1070ec2041c1ee86c9059e086413881d303f5)))) (q (q (ReplayFast.packedGroup 6 0x125c2118425006a17044c680bd1d4a01dc04940358916125c211857d09f6062c01a81fb062d01d6037843a80db020c4f44063831a03e40a581c280bf157c1614023852208ec2a58bc500be008c10282c107ee04b42e480df033a059406081cb011d008e11d854b1c3e0a4403182d50476008c18d8efd08ae1a9421f80dd0279008e2f8850d0a96188c011813f01e9018e02f823b0a962f1414885c9012a004421481311dfa0bdc22b86a51b2e081c048827a80bf0a4411d807500da01c428780630afa1a4c00884290162017c21d41119a4234bc1108b448217042c6a9846d1a9d042e24184711aad04062c68592810b154404240cb8c9a032a037c49703ad0126211806f00ea012207ac55f0671008e07b80f51b7204d401186390c4503ee41f809c81d30ac415c801481a30aa41598014815f095c068408f8b0e023a028ca9914420604525401b8aa2006a020c2df015e0af4771804101d20b34000404180a2010426789c881d336e402040d384920b9a068cd1f04ae30e412d8d44815f014402084cf01a5014602080bb1dc63bfa020c1f10176010416082f102ea014409680af04aa3a5c08540af83e2010405d82cb18ee0b243ac82c105e205d4028812d033a078c06881db0bb204a414486670cf21ab44e78495015d03460f8804101760b04178817500a204b40ce8493015f05f43bd405196e60534527404181a22e2453180e903e202ec16582c9058231dc3ac82f102020104650834106760cfc0ed81c906be273c1e3834b048101060f880bb14c62e2407480d1059631dc164875905820bc4080831900ea03ec5fc8121015e00ac2b585d704661cc410f804118de014428541018242078c0578043020231a423786610cce188432b81c5046a31bc2b58110820307a40f98c6f1942087c2b585d7046503ee0f882c105e200f407d81830ef503ee5c481f114c60b243ac8121059631dc057810101d200ac1b88493139e03ec0ed410181a210540f840d19712298c07481f1022a04b409c8bf90eb200f4068812b020218d409d82cb04fe31da09dc1f10276076c194831f192a0db4285412b83e204ec0ed812d17f20f641ed8c9f06ee142a088c1ef194103a6074808b03e20b0415b82f081f7078c12185d901f5043e060838d13b903ae24d8ea2803b00742ed40b1867a03aa040c15907a5019e033808102d605bc52582df15b1020629082df1531019e66b8c0314de060416f8b08801723e4005401f9a8e060459a400b803e3914005806717de007c6e284e70a3617445c080b105be22940a282d118fa172c2338081190a0e441ed86a3106a19a412d828b18da1614633408181820b7c1688375010102c6005806717de2e0408b802d007a007c28d85d114b60b241658c7d18e2078c05780b101763a0464485f1021e32140888c6d04b6368c194836d190d044627083770209043e08b802d007a0442058c00b14b6007c5c082cb18e202bc1648c7d03c6019c5f78117005a00f428d85d105a2119c058810f0276172c2f884e1190a044618f89b4821f002c0338bef003e2e0416582c918fa02c4168846718e2078c08b802d1b8a146c75181e111821b0c64284e1085217c2058c2ef18da096c3d84067828e007e005851b0ba2315c0c8818f003e133c5c086b3050600b416f8af1016a00ec233810f025618a408881130ae60d6c03880231906084c1e383251b4a31c42808416803f315c0c781910ba200cc1628bef05be296c359802b1c020694033801f06e236e40b483290b2d019e0f181df12b6083c633401f807a368c07f8e9b1b72165a005c01f00ce1acc371814900163804661400b80ce007c35982d70dc60b140a48a6f0162000c28d85d102c2057c00586a118060b140508377003a333c73383910b2d02c6058837119a1057e601811b14de00ac16286b31b72165c0bb81a9015e057a0d4c003007a3a6c1ed8377199d05de0f1815f841e32d20a4c15f0292292a005cc03001632a20b0c01f00ce1acc03580f680cf007c28d81470ba2019c05d8eff033a3c347408177022a0d241b881e102c200f40dd8a3715162a54016832905962a040f180b703521c1a0ddc03d005605340588bc9177a0b2c1948baf0e62078c0d4c0ff1d3505865b4814d1495019e033802b029a0b24165826f03ce02bc0f1816115b22da401d8eff1b7203242e58987118204a40994161859209bc16581e703c600f40b9811b157e3bfc6dc80c90b96261c4608133865237c2033c1bb1495007e0a1801f0182146c16f84e71b8a019c09682d108ce22941378115028a0b2c16a81e7087e078c432872f104206a404080ff130e23041ba86c31865007e16f8133016a0b1423386290222044c03880230426085c0b08da5002a1fcc00f834e82671b8c09982c482ef05dc5b4814d05be292a16bc6e300663bfc05d82d18c7a0ab6156817b02ee2b62156caf103022fba13fc1e30e4d08fe022804980ae01220ebc49b00ad06be6dc8e45074500563e485fd0f8e1f2415687bb05a21f140c581d7040a1ef400a87b9076611341cf864d04fe08fc0d787c085a317fc3e442ad8f9218043df42a780fa061435c4085810a0222141c7871ba2209a140c207055509fe00a84a68483049c2ff8892824f224c120885104fe223c0c58887024e2234158845f0aae1b7c6b888cf0f9509fe1538892824f) (q (ReplayFast.packedGroup 6 0x14c7ae4137804e01ee09b851b00ca169c437807b107a372414a82a90cea236c36c86e7077217d433d851d11ea16f42fd829b08b2031c220407b90de019428d87d90c16233c2a0866f11ea1a1c32e85b11e4a203c202824500f63cdc16e81ad079504de2288064821b1d04032408d8c02019608687990f3a04dc22c808d027e23fc261881b115a0ac46bb8d790282110c3f288d50246080403280ef0ce219bc0c6816f031e36ac343865d039a08a42c0840502b61eca09fc45d026f043423387e5021a35dc0a083b9062a24242dc8da90dbe35c444182b90546206a089c5611d51043644187e50ab623bc22f85bb0fc5040637c86de81ff106c02b40fb8746065a06fc5ff0c0e237206dc6291021004600882c91b8a139c1868164806700cc15882b90a060164011875080670ae428182b1056e0ae402c80230365008622082df08ae0d0c1e08d6d004200cc7398ebd05b21acc17d817d02e22de406d815108b60d441b68c59090a200206dc5910b16065428d402188ae110405e82df00420f042c8858b03fa25e416c80db06c204f400582bd043a11c426885eb0a35036e2a88456817b0d5406940b580160b3a047c253058901ce2e4808f000e05940ca400b801608ec02cc1130c0e1804441400b80b208ec0d482b1001611641178e77042a082433886751b561b9c2ab80730c0e13640e14073856223fc3ee88fb0aaa36dc14981bf1b82237202cc00b08b20b1c15f82cb0c0217fc04987d9035208ac2dd85b911b61c8c1f1401d8bfa1f6a005c23b01b60b1c15f82cb0016007430480591ce201cc58540598b9202d405e8195011e07ac30b80a10ac20854140401d81b6002c33b84270881002e00580db058e0afc16586090066007431881b7041e1c140d48ea5186203d4279824f08ea111a00ec0fb01fe064c60782870256183406f400b8476002c06d82bf059601640868b0b003a02d202cc00b057e0b2c019821301e2040403381c100b2300c75280468203002c15f8609058e1d44318810100b9002e0058131026e08ec05582cb057e00cc75280f501de06a2089c6f310e5002e11d8609058e06dc16a85f105960afc06d811300e6109c09f8751001501ce16381b70be20b2c15f809300d601cc3728f250b62364c26d830482270b2c15f82c7012601ac08985c90e2a364c10a820909b1044e16582bf006602d406d8e970225036e11d860907720b1c15f82cb0126171c008816507f217c42d8833503ee0c5428a40978376025c00880da8387155c1f140ff81f603fc3be41bb812e36ca0d9c6010f6d03f62b78c411a0e348c6a489690236096c0d081b2812f126407e849d0d4a124c21e813b012d02060408050815b02b41b880a6835306a426b4101836e0d040804145828a30e20d4c6070edd062e6548c1302ce2c5a0afc85b0e36057c42b818b0046207a0c5c85b0bfe216c38d885704aa216c11d860110a60e7c0c582050afa0e8c74682bb0125057e2ff885a82af0dfc36984d91e51011e0c0804682a325e423982d8819734b40658c22819b09dc06685fd0ff1033613b85fd0e7502e65f481511491026e04d80b9019903e658880f915f6133c3af414d95d2054450d414b8296055444b4041808203e20a5cab702962ad2097c78b02aa055c51f412b88ba117c46e409985c23af203bc1f505d2004c04c40438aba010c27f807682470914158829c820f03bc0554035806a015a065c18302fe34fc0978b2e8187030c27783950986115423183bf029a127c72c81228187180c2ff88850286158c277828d0a7e030c158855504ee00fc37588f10cea1b9c2ab87231215030e44282b108be23c46bb8d790e460504221890b0c5609dc07787e70dd609140ba82010cde092c0c682a10d0e015c1a385ac804f030c230864303522e9c01381cd1af201bc43a86890b81030e20e841b0186041c32180cb040616cc041829905f9041e20d802710e9030e06182bb0836009c43a810701fa0b3a061c64b1c020b2415e83eb07de106c013846101860b2415e84610116019a061c6b30e7a21ec43a405982d620e2013c64303762e9c23084c3004e14b4377806f0256126438280590da60df40418299066616cc25e8ea5117901662b18e830186016403f80990a9e107a095c64308c2009c37780570a5a01bc0af40278c8606ec5d3856308c2130c1dc802702563c5441483fd07f635e4037872d04c21a2416580588257009c07ec4990ddd009e013806f1af1009e3218461039a1c140dd8ba70ac6130c0138e8301ea04ac077862a804f118432181cd0e0a06ec5d3856307720c5401389b30ad215bc46f80fd11c5009e2b18083004e0de417688bd08920282013c5630c4e3a9401341bb88c20ee40ff81a984b21ad40e6415f8d120e0a088c15f022106964fa81a5030a05c458241a5966205b465f4045808a12820bbc2911af905d60a1806482d3106c0e6416196e6059c564415f844a2c9410f8b3081e703cc2be410f939a04b408741598986118c0a6c4550a9a0fcc1ca836305be1b1a0a4c2ad030606140be8ace828f06140c18ae2828b35640c08b428277020c7778d8082730ca426f413588be2032095c60304ed03d676888d9156605ac11e40df91de180446d40b1800220c2049c23b059d007e00f8c28807b00f449e40919442292c0b38a6e80ef09f437040358916) (ReplayFast.packedGroup 6 0x1e3412a80210152052c07c402183c61c0c0e980610bb2175c6ae4019802a0b7c0048019058a005c230810300120e8c0988e9e8033005416f80090426005c230810308d20af41d1801902b202541ba82bb087e008c0d7858b0b2210b437a875d068a026408a81e3121a01040168155029e1b0c62d4019802e040c00a82130012146426788f2802f00540048017099e0064000821305be0b14479807a80330054106821b0031005e00a820d0436006400a821b041a07240008015042600242b6851908860b7c4798125059e0a9400a808b00b206a40a18245053a19cc31d815d01de27ea00ac009002a07c400b8009001d005e22c8103002e00d200ac0090042005400740218012133c010804101660b1403182bd057e02e40a68939023e029c3d6811b02e6078c529802b005211a40ef81af01860da424885d10da2026c3a6805480530af4000843f1b720b52010c4cf001236e402b802101660b140058001057a029c3d685d1023e046404988f300ca0da426488eb03ca00c41264021801236e402b808508b2008200bc0010ba20024042800b014e005c162890d057a03b449a86b10eea14ac0b980290eea05cc1b783690432026c627828b013a199c0cf81a107261fc42df887c8053000400480230352093c627836f0431005e00481f108ae36f400482fb001600dc0f880010ba20214053855101120d444ab8433002e0fd416d80b104aa0a4408486b1036a00a40f181a305121fc44b386671b46195c732831f009e2d1a058c009051d005e0048001002e06542e4828e802f0024000800b0b62005c01b856500b206a401f80de810b002400a81fd05b10056004808503e200541b881ae810b040c00ac009002a0dc401ac00b138a006e0978158802b1d4c07b806b01410026042801b002a002416482c10596025c0a484cf025a03ac05880b70176030401a8aef02fa2cd2060cb2702fa2bb205dcb4102fa2be205bcaf702fa2cfa01ac12903c6052426780b708d602ec0a1817d00b62afc4eb80350bb200b43a28132817702dc0948af10bb215bc06881d2816300ec0bd818518fa31c4644810b170225ac0f180a9025200b42b78132810b006c00a8009059206340428c8115fa00ec165809704e631e464e817f0446078c0548bfb0462133c096864f171603ac0168243192d021600d801500120b2416082cb012e0354267812d01d602140bc8367167a2cc45ac8b55018217642b780f304c902165a286951a8e34bc6ab8bcd12d600ec3a181e3015200b40d3401b8036017e05d810d00bd006e00a80bb0646002416480c305aa110200ac43d001300240ef8493059202c2004c00109ce0b2c16482c1012e006c011810d02a2192c0e7812f031e004c00481c902b20c1c0ce8eff1e62082c1b48ed505de186408a85cb1286255442180151bce050c18f8c8480370b240008467012e06dc2f882d50582371427382cb087e006c4fc854f0b623c9406d81cf035602140d98271118102162a780851c8a039c014868f05e60dd41b4832d06c1006e04b81b705aa0b046e284e70ac212fc1968e4508ae15441ac801b0dfe3aec1c0401b8b8a18c4073801a8163215416a80c280b70074439400f83fa003c2208d6d0b1616441e0843d027e02cc75e81950a3602c402d80fa827f0b7c01081f0801f07f409f82df03e201bc0078053046e08e411f80c2801f2714007413f8166073432181d91d79048e300801c80f7008c15d401d82b6058c03d8059003a008c3a888210eee048c32f81e102be3ccc36686db0aae0e9c09f8141037e097c43241e180f601640c741238db23ccc0c7815e80f7056c0b181430b520ac42ff801d024619d436c86e70aae07842de810d004601ec41d41e18bf6147413485f482c71fcc0a181a9003a008c3f682470f4d056e134845902b6058a049c0230576024a0adcd790bfe056c22b416382c6117c432416388be116440385a903c219d436c8f330bea058c29e815a83c3233c3ea416982d2030a008c563002101662b1805880a708ec029407b80f6014a03bc07700a5010e0218052806b00d402940938126014a079c0f300a5077e2d1805280bf017c02940238046014a0d4c5630351076e116805283af3bdc0294017802e014a007c00f00a5074613a80528013002402941cb83ea014a0e4c2f700a5071632080528387158c1d441bb8636014a04ac09500a506ce2b18dd4835b081402941978656014a0c7cefd00a5056e1f0805282b33ae402941519d6e014a0a0c71d00a5004e0098052827f138c02941378ae2014a097c55f00a5049e2ae8052821b152c02941018ac60eba070c57d00a502761458649061501d61e08074811b04bc3c140478306011a03dc23b178900d6102803480cb01bc0f6405b80de270200dc5610035014e02d805310c2014c40180650286180409180ab0cea130c36c8f33024d016e0708053811a016c00a80650b4e0ac4029845102861fd436f82270a4a14746eb883280a7014c3eb805b8572043402d81010525016e086805300f6019404e845900b6182c2a28162813b043415c805300ca169c228860b02861fd42a08741048e1b7c470809d0aae0a4427c88e6821b014c434807b08c601ec02d82b905261b7c30a810c80b711540ac805a821b215c0e8806480a704dc03d810d08363c942d88291036e0fa42308711039a))) (q (ReplayFast.packedGroup 6 0xdfc1c185350ac20a5c00880c28003000c00081870002000c04b8009199a0b2409d8463093e002c21d80750b32164434c82790c960202006c0c301c1001608681db008500060018009000204ec231800b028a051c5ad817f189100060018009199a0014000851b00da002c0a281470f0218fc15a400b9b5e2732002c003012e0b2416a843b0006025c16481b71b8a139c16580090362048c00283710dfe1a3400540058012000c04b82c9036e17446e284e70596333401281b1000a3a2c087820d042e086c75a868d0196369417c80fd032d001600481230006025c16481b71b8a139c1658025036225dc17a80050d1a002c014805f060627ca005cda5015e0e743db40058be2333412c812d0ca2028c011804d00661e3c0d440038012000c00780170032006c00682bd00260014303800e800b016c00e8813001600940d880c3002a037409e8555007e037c00281651b5e17c422b804d038d005608380f48027003415e801b0032002c00b800f000600247968013032600743b580c3020a04ac00a83208027003c061800900363c9c0728013087500562b786a88027006c00682bd00123c9c07280e3054a00640058017001e000c221801505a6004c244805b003a204c0ba80aa80270cfc0094015917a17c419e8013817e02f4080400d803600640058017001e000c0048013086e00340dc80151e4e038c05a80c30ad60c7454d4015800600640058017001a006c0e08009001e00840158014804305bc55f81531441003600d8019002e003c001800900420034017816d053e2b2a017c00b034a029c00a8a79162600bc3a48177018500be111807903c608c4329862d013d003600c80210012003c006800b0057030c0bb82ce80430024796800f00323c9c07180208053002479380e31e5a1a34091804a8043030c34688c28037006400b8003001210d400d80330cd5006e00b80190016000c004843512de000421c800f0ade15ac4c2896d00360da41698299018e09ac1b780870226086440c81c70385006e0018009086a005c0078019001625bc2b7898506e201f401d82bd0eaa02b4000808d036e06d42b3856b054a17440918059035227ec1228e770b5e19c433786af0cba3cdc017824d064a103c20484b901be0a6c47b4019802e003c001800903620064037801b00420dc4230849100fa0da4585808d00760abc08e80c501860c7c15e82bf0ba217c43aa80ad12de09344aa81bd12ad0086037802113a605a4585402180ea3c9a00dc01900de003c038806b08c601140614019801e0e8c00c84250185004e33586b90026060c0b88f2d13d60c4200cc0090006003c00b8025074600642518437003622f401080ff05a60a64041808702ad0086061800e8037003c02e80490185006621a8985018615bc024805d12dd005e47c800880270a9c335400f8012003c0e58bd0801f014c08680030012003c27282bd0026031421a80f5002a054c048800d0a51005600a800d0699005606781c08027020c00980a0801f0024007811501e22472007c10d03a2003c36e8605001f000c00b8053059e0054053800f18621a6c0e94017801210e421a800f0006014c00a80a7021a04bc155830f043205640e281f901c6255448e875500fa078c01d8703002e023424882d30001005e18f8369055d003e0298015001e238a00ac10d01a6006a007c0530006002421a88f912dd000e00481b101ae386c16f820d042e084c10d8003057a247400789450556005c6598039194a005409382bb04aa008c14282770cc6175c32289bb03aa3d046564015842e003c0048213002e000c15e80d70072386c16f820d04361a64072801508c606a200bc0091c360b7c106821304361a640728003057a003c00a82ab13e206c400b84d906de118c15d8ced000217247a0827a802f083410d81c8802b238c00a89230ade01da00ace9d0875003e00182bd0012084c10b82df1c36035c00a816f02ce005c47180f51862111c0aa8c491d3a310c2b7800e802f00540b3803b0322000c15e80090d32039410d8213042e08344f88e1b00fe10d41558017005a05546178c23182a2114127800f0ade15ac0618c4118961744169837517ae10ac3ab8c3e802f086c004820d055610d400a81670322035c70d8003057a247434c80e504260b7c4f8807f121e05845b281e3039215bc2b580c30f422ddc169842117ae0dac5b8834316d611145b640158322002406b8e1b00060af448e869901ca086c109820d05be27c400a8155121e2aec0f182ab039201fc2b7856b01861e8456682d308422f5c1b58ac706862b042228ac2802b064400182bd00121a640728213042e083416f89f11c3601fc06b8015086a21140b08b2f167600f458d802d049e003c2b7856b01862d4c5ae85d105a60da45eb842b0eae2d32007cec70576195412a800e802b238c1318e9d002e05ac00a8ade802f2d5400ac56f0375000e00482df1c36035c0458003114e023c033800d08fd000e00482df1c36084c16780690d32039410b89f101ae19644a78015015203a449c80030316300c0ee81170e0615ac061831d19b100560748b08801f1994237400d808e05c40c28ad0801300240078009002a0834109821b002e040c10b82df0032124400686a5087e0d4c1b4858b0b220c0406c86f5071e094415e875d036a0b5406181370576) (q (ReplayFast.packedGroup 3 0x142f8800c800b3d0400282110185001e745819b0332025c16582c9001e001c03980dd04da04f400683d10186075a007c689059633341648259004e192c00f83d300a2048401680a5001e0044133825d0302306461b8139183d0046008801308be20b2009c0ef019a1fa409a870b035900463d280ef0f5d003e34a81110d2e34bc6ab85d90465002e0048001086a000c04b82cb059200940d884e71b8a115c344800b0dfe00440db85f10d1a16fc325800f0246044434b87b6801f003c091812a8023000422b80c3031d003e00480250002000c21a84570d12002c2738dc50dfe03240c780970312030a005c18f1b8a) (ReplayFast.packedGroup 1 0x60b040048003004a06c4000843500161154037819b0332025c16582c9000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21897 : (runProg 6 (evenMask 217) (s21897,get4 s21897 0) p21897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h86 h87 h94 h96 h103 h106 h109
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have good : Claims4 f s21897 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5376 u90 90) u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),Z6642,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2240,Z7191,Z2240,Z2240⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u65 Z207 65),(R Z5581 u93 93),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1394,Z6820,Z1394,Z1394⟩,⟨(R u64 Z2470 64),Z7350,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3642⟩,⟨⟨Z517,(R Z5850 u126 126),Z517,Z517⟩,⟨Z1773,Z6932,Z1773,Z1773⟩,⟨Z2700,Z7508,Z2700,Z2700⟩,(R (R Z4248 u87 87) u126 126)⟩,⟨⟨(R u15 Z723 15),Z6234,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z7059,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R u57 Z2917 57),(R Z4668 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5424 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z6722,Z1135,Z1135⟩,⟨Z2278,Z7232,Z2278,Z2278⟩,Z3357⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z5691 u126 126),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6865,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2503 u128 128),Z7393,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3729⟩,⟨⟨(R u4 Z560 4),Z5994,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1828 4),Z6964,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z7602,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4346⟩,⟨⟨(R u1 Z814 1),Z6326,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2065 103),Z7078,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z2948 57),(R Z4722 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5494,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1228 96),Z6744,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u109 (R Z2347 u101 101) 109) u125 125),Z7279,(R (R u109 (R Z2347 u101 101) 109) u125 125),(R (R u109 (R Z2347 u101 101) 109) u125 125)⟩,Z3467⟩,⟨⟨(R u68 Z371 68),(R Z5770 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6893,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2600,Z7432,Z2600,Z2600⟩,Z3835⟩,⟨⟨Z599,Z6074,Z599,Z599⟩,⟨(R u68 Z1864 68),Z7004,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z7685,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4408 u93 93)⟩,⟨⟨Z924,Z6418,Z924,Z924⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7124,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3014 57),(R (R Z5229 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5547 u93 93) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1369,Z6774,Z1369,Z1369⟩,⟨(R u109 Z2428 109),Z7303,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3581⟩,⟨⟨(R u65 Z428 65),Z5803,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1715,Z6912,Z1715,Z1715⟩,⟨Z2660,Z7469,Z2660,Z2660⟩,Z3883⟩,⟨⟨(R u15 Z707 15),Z6150,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1973 u101 101),Z7037,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7815,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R (R Z4582 u106 106) u126 126)⟩,⟨⟨(R u4 Z986 4),Z6514,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2212,Z7164,Z2212,Z2212⟩,Z3092,(R (R Z5301 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5386 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 (R u86 Z1104 86) 94),Z6662,(R u94 (R u86 Z1104 86) 94),(R u94 (R u86 Z1104 86) 94)⟩,⟨Z2244,Z7196,Z2244,Z2244⟩,(R u64 Z3275 64)⟩,⟨⟨(R Z225 u101 101),(R Z5665 u106 106),(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R Z1419 u32 32),Z6827,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u64 Z2474 64),Z7365,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3677⟩,⟨⟨Z535,(R Z5864 u126 126),Z535,Z535⟩,⟨Z1789,Z6937,Z1789,Z1789⟩,⟨Z2706,Z7567,Z2706,Z2706⟩,(R Z4290 u90 90)⟩,⟨⟨(R u15 Z730 15),Z6262,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2030,Z7064,Z2030,Z2030⟩,(R u121 Z2932 121),Z4680⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5447,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,Z6729,Z1153,Z1153⟩,⟨(R Z2290 u106 106),Z7239,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3375⟩,⟨⟨(R u4 Z340 4),(R Z5700 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u15 Z1565 15),Z6874,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7402,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3775⟩,⟨⟨(R u4 Z566 4),Z6010,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1836 4),Z6974,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z7654,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4356⟩,⟨⟨(R u65 Z854 65),Z6342,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2072,Z7096,Z2072,Z2072⟩,(R u57 Z2953 57),(R (R Z5203 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5500,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1276 121),Z6749,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u14 Z2363 14),Z7287,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3493⟩,⟨⟨(R u68 Z378 68),(R Z5775 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6897,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2607,Z7441,Z2607,Z2607⟩,Z3866⟩,⟨⟨(R u14 Z654 14),Z6090,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1935,Z7014,Z1935,Z1935⟩,⟨(R u117 Z2782 117),Z7719,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4414 u93 93) u126 126)⟩,⟨⟨(R Z964 u87 87),Z6442,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2154,Z7140,Z2154,Z2154⟩,(R u121 Z3029 121),(R (R (R Z5233 u87 87) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5555 u93 93),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1377,Z6780,Z1377,Z1377⟩,⟨Z2454,Z7316,Z2454,Z2454⟩,Z3586⟩,⟨⟨Z440,Z5808,Z440,Z440⟩,⟨Z1726,Z6917,Z1726,Z1726⟩,⟨Z2666,Z7475,Z2666,Z2666⟩,(R (R Z4190 u87 87) u90 90)⟩,⟨⟨(R u15 Z711 15),Z6174,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z2008 103),Z7044,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u64 Z2876 64),Z7840,(R u64 Z2876 64),(R u64 Z2876 64)⟩,Z4608⟩,⟨⟨(R u68 Z999 68),Z6578,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2222,Z7173,Z2222,Z2222⟩,(R Z3099 u128 128),(R (R Z5313 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5400 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1114 86),Z6682,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2254,Z7200,Z2254,Z2254⟩,Z3317⟩,⟨⟨(R Z251 u22 22),(R Z5669 u106 106),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 Z1427 96),Z6848,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2485,Z7373,Z2485,Z2485⟩,Z3707⟩,⟨⟨(R Z544 u79 79),Z5958,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u103 Z1802 103),Z6942,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2713,Z7576,Z2713,Z2713⟩,(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z6286,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R Z2055 u39 39),Z7069,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2937 121),Z4696⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5468 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6735,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2294 u106 106),Z7245,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3385⟩,⟨⟨(R u4 Z347 4),(R Z5754 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6881,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7414,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3782⟩,⟨⟨(R u68 Z581 68),Z6030,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1851 68),Z6979,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z7658,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4394 u93 93)⟩,⟨⟨Z879,Z6370,Z879,Z879⟩,⟨Z2083,Z7110,Z2083,Z2083⟩,(R u121 Z2974 121),(R Z5215 u87 87)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5522 u93 93) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1311 u30 30),Z6761,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u14 Z2367 14),Z7294,(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3540⟩,⟨⟨(R u1 Z389 1),(R (R Z5781 u106 106) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,Z6902,Z1659,Z1659⟩,⟨Z2613,Z7455,Z2613,Z2613⟩,Z3875⟩,⟨⟨(R u14 Z661 14),Z6110,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1961,Z7022,Z1961,Z1961⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7783,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z4502⟩,⟨⟨(R Z969 u87 87),Z6470,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2161,Z7148,Z2161,Z2161⟩,Z3052,(R (R Z5270 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5569 u93 93),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1384,Z6786,Z1384,Z1384⟩,⟨(R u64 Z2462 64),Z7334,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3594⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5814 u126 126),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1736,Z6923,Z1736,Z1736⟩,⟨Z2671,Z7480,Z2671,Z2671⟩,(R Z4226 u87 87)⟩,⟨⟨(R u15 Z715 15),Z6190,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u103 Z2012 103),Z7048,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2891,(R Z4614 u126 126)⟩,⟨⟨(R u68 Z1010 68),Z6606,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2228,Z7180,Z2228,Z2228⟩,(R Z3103 u128 128),(R (R Z5325 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5412 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),Z6715,(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2273,Z7218,Z2273,Z2273⟩,Z3351⟩,⟨⟨(R Z276 u78 78),Z5676,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1444 u90 90),Z6853,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2493,Z7386,Z2493,Z2493⟩,Z3716⟩,⟨⟨(R u4 Z551 4),Z5974,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1818,Z6952,Z1818,Z1818⟩,⟨Z2717,Z7586,Z2717,Z2717⟩,Z4324⟩,⟨⟨(R u96 Z803 96),Z6306,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z2060 103),Z7074,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2944 121),(R Z4713 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5478,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z6740,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u109 Z2334 109),Z7261,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3451⟩,⟨⟨(R u68 Z361 68),(R Z5758 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6888,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2581,Z7427,Z2581,Z2581⟩,Z3806⟩,⟨⟨(R u68 Z589 68),Z6050,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1859 68),Z6986,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z7670,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,(R Z4404 u93 93)⟩,⟨⟨(R Z890 u22 22),Z6394,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7115,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u63 (R u57 Z3010 57) 63),(R (R Z5223 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5529 u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1347,Z6768,Z1347,Z1347⟩,⟨Z2401,Z7299,Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u65 Z421 65),Z5796,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1700 65),Z6908,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z7459,Z2645,Z2645⟩,Z3879⟩,⟨⟨(R u14 Z670 14),Z6134,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1966,Z7028,Z1966,Z1966⟩,⟨(R u53 Z2819 53),Z7791,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4563 u106 106)⟩,⟨⟨(R u4 Z978 4),Z6486,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2196,Z7159,Z2196,Z2196⟩,(R u64 Z3071 64),(R Z5294 u87 87)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5575 u93 93) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1390,Z6790,Z1390,Z1390⟩,⟨(R u64 Z2466 64),Z7340,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3620⟩,⟨⟨Z493,Z5843,Z493,Z493⟩,⟨(R Z1762 u106 106),Z6927,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2694,Z7486,Z2694,Z2694⟩,(R Z4238 u87 87)⟩,⟨⟨(R u15 Z719 15),Z6214,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z2022 103),Z7053,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2908,Z4656⟩,⟨⟨(R u68 Z1016 68),Z6622,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2236,Z7184,Z2236,Z2236⟩,(R u64 (R u63 Z3221 63) 64),(R (R (R Z5338 u90 90) u93 93) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5378 u90 90) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1039 53),Z6646,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2241,Z7193,Z2241,Z2241⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u65 Z212 65),(R (R Z5582 u93 93) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1398,Z6823,Z1398,Z1398⟩,⟨(R u64 Z2471 64),Z7362,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3644⟩,⟨⟨Z522,(R Z5855 u126 126),Z522,Z522⟩,⟨Z1779,Z6933,Z1779,Z1779⟩,⟨Z2701,Z7518,Z2701,Z2701⟩,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u15 Z724 15),Z6238,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z7061,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u57 Z2922 57),Z4674⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5426 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z6725,Z1137,Z1137⟩,⟨Z2285,Z7234,Z2285,Z2285⟩,Z3359⟩,⟨⟨Z334,Z5694,Z334,Z334⟩,⟨(R Z1473 u61 61),Z6870,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2504 u128 128),Z7395,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3730⟩,⟨⟨(R u4 Z561 4),Z5998,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1831 4),Z6967,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z7619,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z4353⟩,⟨⟨(R u65 Z840 65),Z6330,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2066 103),Z7079,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z2949 57),(R Z4724 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5495,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1239 57),Z6745,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2348,Z7280,Z2348,Z2348⟩,Z3488⟩,⟨⟨(R u68 Z372 68),(R Z5771 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1638 96),Z6894,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2601,Z7435,Z2601,Z2601⟩,Z3837⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z6078,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1924,Z7005,Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z7699,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4410 u93 93)⟩,⟨⟨Z935,Z6422,Z935,Z935⟩,⟨Z2138,Z7125,Z2138,Z2138⟩,(R u57 Z3015 57),(R (R Z5230 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5549 u93 93) u106 106) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1370,Z6775,Z1370,Z1370⟩,⟨(R u109 (R u103 Z2429 103) 109),Z7304,(R u109 (R u103 Z2429 103) 109),(R u109 (R u103 Z2429 103) 109)⟩,Z3582⟩,⟨⟨(R u65 Z430 65),Z5804,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1718,Z6913,Z1718,Z1718⟩,⟨Z2661,Z7470,Z2661,Z2661⟩,Z3884⟩,⟨⟨(R u15 Z708 15),Z6154,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1974 u101 101),Z7038,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2859,Z7825,Z2859,Z2859⟩,Z4596⟩,⟨⟨(R u4 Z987 4),Z6518,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2217,Z7165,Z2217,Z2217⟩,Z3093,(R Z5307 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5387 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z6666,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2245,Z7197,Z2245,Z2245⟩,(R u64 Z3276 64)⟩,⟨⟨Z228,(R Z5666 u106 106),Z228,Z228⟩,⟨(R Z1420 u32 32),Z6830,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2481,Z7366,Z2481,Z2481⟩,Z3691⟩,⟨⟨(R Z540 u79 79),(R Z5866 u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1791 u39 39),Z6938,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2707,Z7573,Z2707,Z2707⟩,(R Z4294 u90 90)⟩,⟨⟨(R u15 Z731 15),Z6270,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2051 u39 39),Z7065,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u121 Z2933 121),Z4682⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5450,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1154,Z6732,Z1154,Z1154⟩,⟨(R Z2291 u106 106),Z7242,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3380⟩,⟨⟨(R u4 Z341 4),Z5702,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u63 Z1566 63),Z6875,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7408,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3776⟩,⟨⟨(R u68 Z574 68),Z6014,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1837 4),Z6975,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7655,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z4360⟩,⟨⟨Z859,Z6350,Z859,Z859⟩,⟨Z2073,Z7098,Z2073,Z2073⟩,(R u57 Z2954 57),(R (R Z5204 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5503,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1277 121),Z6755,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u14 Z2364 14),Z7288,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3498⟩,⟨⟨(R u68 Z379 68),(R Z5776 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6898,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2608,Z7442,Z2608,Z2608⟩,Z3868⟩,⟨⟨(R u14 Z656 14),Z6094,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1937,Z7017,Z1937,Z1937⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7720,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,(R (R Z4416 u93 93) u126 126)⟩,⟨⟨(R Z966 u87 87),Z6450,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2157,Z7141,Z2157,Z2157⟩,(R u121 Z3039 121),(R (R Z5248 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5557 u93 93) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1378,Z6781,Z1378,Z1378⟩,⟨Z2459,Z7321,Z2459,Z2459⟩,Z3589⟩,⟨⟨(R u14 Z446 14),(R Z5809 u126 126),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1729,Z6919,Z1729,Z1729⟩,⟨Z2667,Z7476,Z2667,Z2667⟩,(R Z4194 u87 87)⟩,⟨⟨(R u15 Z712 15),Z6178,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u103 Z2009 103),Z7045,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u64 Z2877 64),Z4609⟩,⟨⟨(R u68 Z1002 68),Z6582,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2223,Z7176,Z2223,Z2223⟩,(R Z3100 u128 128),(R (R Z5317 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5401 u90 90) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 (R u86 Z1116 86) 94),Z6694,(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨Z2264,Z7206,Z2264,Z2264⟩,Z3321⟩,⟨⟨(R u86 Z257 86),(R (R Z5670 u106 106) u126 126),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1429,Z6850,Z1429,Z1429⟩,⟨Z2487,Z7379,Z2487,Z2487⟩,Z3710⟩,⟨⟨(R Z545 u79 79),Z5962,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u103 Z1803 103),Z6943,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2714,Z7582,Z2714,Z2714⟩,(R (R Z4308 u90 90) u126 126)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6294,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z2056,Z7070,Z2056,Z2056⟩,(R u121 Z2938 121),Z4700⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5469 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1207 u32 32),Z6736,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u109 Z2322 109),Z7258,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422⟩,⟨⟨(R u4 Z351 4),(R Z5755 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u15 Z1570 15),Z6884,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7423,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3786⟩,⟨⟨(R u68 Z583 68),Z6034,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1853 68),Z6980,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z7660,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4396 u93 93)⟩,⟨⟨(R Z885 u22 22),Z6374,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u57 Z2086 57),Z7112,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z2998 u90 90) u106 106) u126 126),(R Z5218 u87 87)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5525 u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1313 u30 30),Z6764,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u14 Z2368 14),Z7295,(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3545⟩,⟨⟨(R u1 Z401 1),(R Z5783 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1663 1),Z6904,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z7456,Z2623,Z2623⟩,Z3876⟩,⟨⟨(R u14 Z663 14),Z6114,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1963,Z7023,Z1963,Z1963⟩,⟨Z2806,Z7784,Z2806,Z2806⟩,(R Z4506 u126 126)⟩,⟨⟨Z970,Z6474,Z970,Z970⟩,⟨Z2162,Z7149,Z2162,Z2162⟩,(R u64 Z3059 64),(R (R Z5273 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5570 u93 93) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1386,Z6787,Z1386,Z1386⟩,⟨Z2463,Z7337,Z2463,Z2463⟩,Z3595⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5838,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1744,Z6924,Z1744,Z1744⟩,⟨Z2677,Z7481,Z2677,Z2677⟩,(R Z4228 u87 87)⟩,⟨⟨(R u15 Z716 15),Z6202,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z2013 103),Z7049,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2904,(R Z4616 u126 126)⟩,⟨⟨(R u68 Z1012 68),Z6610,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2230,Z7181,Z2230,Z2230⟩,(R Z3104 u128 128),(R (R Z5333 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5413 u90 90) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z6716,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2274,Z7221,Z2274,Z2274⟩,Z3352⟩,⟨⟨Z281,Z5677,Z281,Z281⟩,⟨(R (R Z1469 u30 30) u61 61),Z6854,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2495,Z7388,Z2495,Z2495⟩,Z3718⟩,⟨⟨(R u4 Z554 4),Z5978,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1822 4),Z6955,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2718,Z7599,Z2718,Z2718⟩,(R Z4332 u106 106)⟩,⟨⟨(R u96 Z804 96),Z6314,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z2061 103),Z7075,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R u121 Z2945 121) u125 125),(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5489,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z6741,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R u109 (R Z2342 u101 101) 109) u125 125),Z7262,(R (R u109 (R Z2342 u101 101) 109) u125 125),(R (R u109 (R Z2342 u101 101) 109) u125 125)⟩,Z3456⟩,⟨⟨(R u68 Z365 68),(R (R Z5759 u106 106) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z6889,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2585,Z7428,Z2585,Z2585⟩,Z3823⟩,⟨⟨(R u68 Z590 68),Z6054,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1860 68),Z6988,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,Z7671,Z2753,Z2753⟩,(R Z4405 u93 93)⟩,⟨⟨(R u86 Z897 86),Z6402,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u121 Z2123 121),Z7116,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3011 57) 63),(R (R (R Z5225 u87 87) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5530 u93 93) u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1349,Z6770,Z1349,Z1349⟩,⟨(R u15 Z2408 15),Z7300,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3563⟩,⟨⟨(R u65 Z422 65),Z5798,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1706 u101 101),Z6909,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2646,Z7461,Z2646,Z2646⟩,Z3880⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z6138,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1968,Z7031,Z1968,Z1968⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7808,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩,(R Z4564 u106 106)⟩,⟨⟨(R u4 Z980 4),Z6498,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2198,Z7160,Z2198,Z2198⟩,Z3072,(R Z5295 u87 87)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5577 u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1391,Z6791,Z1391,Z1391⟩,⟨Z2467,Z7341,Z2467,Z2467⟩,Z3633⟩,⟨⟨(R u15 Z500 15),(R Z5845 u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1763 u106 106),Z6928,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2697,Z7490,Z2697,Z2697⟩,(R Z4242 u87 87)⟩,⟨⟨(R u15 Z720 15),Z6218,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z2023 103),Z7055,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z2909 u128 128),Z4658⟩,⟨⟨Z1018,Z6630,Z1018,Z1018⟩,⟨Z2237,Z7185,Z2237,Z2237⟩,(R u63 (R Z3237 u61 61) 63),(R Z5359 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z6654,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2242,Z7194,Z2242,Z2242⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u65 Z213 65),(R (R Z5584 u93 93) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1415 u32 32),Z6825,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,Z7363,Z2472,Z2472⟩,Z3649⟩,⟨⟨Z523,(R Z5858 u126 126),Z523,Z523⟩,⟨(R Z1787 u39 39),Z6934,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2703,Z7535,Z2703,Z2703⟩,(R Z4266 u90 90)⟩,⟨⟨(R u15 Z725 15),Z6242,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u103 Z2028 103),Z7062,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R (R u57 Z2929 57) u61 61),Z4676⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5427 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z6727,Z1146,Z1146⟩,⟨Z2287,Z7235,Z2287,Z2287⟩,Z3372⟩,⟨⟨(R u4 Z335 4),Z5698,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1553,Z6871,Z1553,Z1553⟩,⟨(R Z2505 u128 128),Z7399,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3756⟩,⟨⟨(R u4 Z563 4),Z6002,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1833 4),Z6968,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z7639,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4354⟩,⟨⟨(R u65 Z845 65),Z6334,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2070,Z7080,Z2070,Z2070⟩,(R u57 Z2951 57),(R (R Z5193 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5496,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1242 57),Z6746,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2360,Z7281,Z2360,Z2360⟩,Z3489⟩,⟨⟨(R u68 Z373 68),(R (R Z5772 u106 106) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1640 96),Z6895,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2602,Z7439,Z2602,Z2602⟩,Z3854⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z6082,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1929,Z7006,Z1929,Z1929⟩,⟨(R u53 Z2761 53),Z7701,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4411 u93 93)⟩,⟨⟨Z938,Z6430,Z938,Z938⟩,⟨Z2147,Z7137,Z2147,Z2147⟩,(R u121 Z3027 121),(R (R Z5231 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5552 u93 93),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1375,Z6776,Z1375,Z1375⟩,⟨(R u103 Z2432 103),Z7305,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3583⟩,⟨⟨(R u65 Z431 65),(R Z5805 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1723,Z6914,Z1723,Z1723⟩,⟨Z2663,Z7472,Z2663,Z2663⟩,Z3885⟩,⟨⟨(R u15 Z709 15),Z6158,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1975 u101 101),Z7041,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u64 Z2868 64),Z7830,(R u64 Z2868 64),(R u64 Z2868 64)⟩,Z4600⟩,⟨⟨(R u4 Z989 4),Z6526,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2219,Z7167,Z2219,Z2219⟩,Z3094,(R (R Z5308 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5388 u90 90) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z6674,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2248,Z7198,Z2248,Z2248⟩,(R u64 Z3278 64)⟩,⟨⟨(R u14 Z237 14),(R Z5667 u106 106),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u96 Z1425 96),Z6835,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2482,Z7367,Z2482,Z2482⟩,Z3692⟩,⟨⟨(R Z541 u79 79),(R Z5869 u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u103 Z1796 103),Z6940,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2709,Z7574,Z2709,Z2709⟩,(R Z4298 u90 90)⟩,⟨⟨Z758,Z6274,Z758,Z758⟩,⟨(R Z2052 u39 39),Z7066,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2934 121),Z4683⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5464 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1155,Z6733,Z1155,Z1155⟩,⟨(R Z2292 u106 106),Z7243,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3382⟩,⟨⟨(R u4 Z345 4),(R Z5703 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u15 Z1567 15),Z6878,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7411,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3778⟩,⟨⟨(R u68 Z577 68),Z6018,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1838 4),Z6976,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7656,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4364 u126 126)⟩,⟨⟨Z864,Z6354,Z864,Z864⟩,⟨Z2076,Z7107,Z2076,Z2076⟩,(R u57 Z2955 57),(R (R Z5208 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z5504 u126 126),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6758,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2365,Z7290,Z2365,Z2365⟩,Z3500⟩,⟨⟨Z384,(R Z5779 u106 106),Z384,Z384⟩,⟨(R u96 Z1649 96),Z6899,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2609,Z7453,Z2609,Z2609⟩,Z3873⟩,⟨⟨(R u14 Z657 14),Z6102,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1942,Z7018,Z1942,Z1942⟩,⟨(R u117 Z2785 117),Z7772,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4474 u106 106)⟩,⟨⟨Z967,Z6462,Z967,Z967⟩,⟨Z2158,Z7142,Z2158,Z2158⟩,(R u121 Z3040 121),(R Z5254 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5567 u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1379,Z6782,Z1379,Z1379⟩,⟨(R u64 Z2460 64),Z7323,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3591⟩,⟨⟨(R u14 Z453 14),Z5811,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1734,Z6920,Z1734,Z1734⟩,⟨Z2668,Z7477,Z2668,Z2668⟩,(R (R Z4198 u87 87) u93 93)⟩,⟨⟨(R u15 Z713 15),Z6182,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u103 Z2010 103),Z7046,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2878,Z4612⟩,⟨⟨(R u68 Z1004 68),Z6590,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2224,Z7177,Z2224,Z2224⟩,(R Z3101 u128 128),(R Z5320 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5406 u90 90) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u86 Z1117 86) 94),Z6702,(R u94 (R u86 Z1117 86) 94),(R u94 (R u86 Z1117 86) 94)⟩,⟨Z2267,Z7211,Z2267,Z2267⟩,Z3331⟩,⟨⟨(R u86 Z264 86),Z5673,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 Z1438 96),Z6851,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2489,Z7384,Z2489,Z2489⟩,Z3712⟩,⟨⟨Z546,Z5966,Z546,Z546⟩,⟨(R u103 Z1808 103),Z6944,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2715,Z7583,Z2715,Z2715⟩,(R Z4314 u93 93)⟩,⟨⟨(R u14 Z771 14),Z6298,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u103 Z2058 103),Z7071,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2942 121),(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5474,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6737,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u109 Z2325 109),Z7259,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3427⟩,⟨⟨(R u4 Z352 4),(R Z5756 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u63 Z1571 63),Z6885,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2560,Z7425,Z2560,Z2560⟩,Z3787⟩,⟨⟨(R u68 Z586 68),Z6042,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1854 68),Z6983,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z7664,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4398 u93 93)⟩,⟨⟨(R Z887 u22 22),Z6382,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u57 Z2091 57),Z7113,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 (R u57 Z3000 57) 63),(R Z5219 u87 87)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5527 u93 93),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1341,Z6766,Z1341,Z1341⟩,⟨(R u109 Z2376 109),Z7296,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3547⟩,⟨⟨(R u65 Z415 65),(R (R Z5784 u106 106) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),Z6905,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z7457,Z2634,Z2634⟩,Z3877⟩,⟨⟨(R u14 Z665 14),Z6118,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1964,Z7024,Z1964,Z1964⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7785,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩,(R Z4556 u106 106)⟩,⟨⟨(R u4 Z973 4),Z6478,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2189,Z7154,Z2189,Z2189⟩,(R u64 Z3069 64),(R Z5278 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5572 u93 93),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1388,Z6788,Z1388,Z1388⟩,⟨(R u64 Z2464 64),Z7338,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3596⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z5839,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1760 u106 106),Z6925,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2679,Z7483,Z2679,Z2679⟩,(R Z4230 u87 87)⟩,⟨⟨(R u15 Z717 15),Z6206,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u103 Z2020 103),Z7050,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2906 u128 128),Z4650⟩,⟨⟨(R u68 Z1013 68),Z6614,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2233,Z7182,Z2233,Z2233⟩,(R (R Z3183 u30 30) u61 61),(R (R Z5335 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5415 u90 90) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1125 86),Z6718,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2275,Z7223,Z2275,Z2275⟩,Z3353⟩,⟨⟨(R u15 Z289 15),(R Z5678 u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6859,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2498,Z7389,Z2498,Z2498⟩,Z3719⟩,⟨⟨(R u4 Z555 4),Z5982,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1825 4),Z6956,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z7600,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z4342⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6318,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u103 Z2062 103),Z7076,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2946,(R Z4715 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5490,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1224 86),Z6742,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R u109 (R Z2345 u101 101) 109) u125 125),Z7263,(R (R u109 (R Z2345 u101 101) 109) u125 125),(R (R u109 (R Z2345 u101 101) 109) u125 125)⟩,Z3458⟩,⟨⟨(R u68 Z366 68),(R Z5768 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6890,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2597,Z7430,Z2597,Z2597⟩,Z3830⟩,⟨⟨(R u68 Z592 68),Z6058,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1862 68),Z6989,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z7675,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4406 u93 93)⟩,⟨⟨(R Z914 u90 90),Z6406,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u121 Z2125 121),Z7119,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3012 57) 63),(R (R Z5226 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5544 u93 93) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1358,Z6772,Z1358,Z1358⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7301,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3566⟩,⟨⟨(R u65 Z424 65),(R Z5800 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,Z6910,Z1712,Z1712⟩,⟨Z2647,Z7465,Z2647,Z2647⟩,Z3881⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z6142,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1971 u101 101),Z7032,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u117 Z2833 117),Z7810,(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4574 u106 106)⟩,⟨⟨(R u4 Z982 4),Z6502,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2207,Z7161,Z2207,Z2207⟩,Z3086,(R (R Z5296 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5578 u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1392,Z6803,Z1392,Z1392⟩,⟨(R u64 Z2468 64),Z7344,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3637⟩,⟨⟨(R u15 Z506 15),Z5847,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1764 u106 106),Z6929,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2698,Z7499,Z2698,Z2698⟩,(R Z4244 u87 87)⟩,⟨⟨(R u15 Z721 15),Z6222,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z7056,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R Z2910 u128 128),Z4660⟩,⟨⟨Z1023,Z6634,Z1023,Z1023⟩,⟨Z2238,Z7186,Z2238,Z2238⟩,(R u64 (R u63 Z3265 63) 64),(R (R Z5361 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5383 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z6658,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2243,Z7195,Z2243,Z2243⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u65 Z218 65),(R Z5663 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1418,Z6826,Z1418,Z1418⟩,⟨(R u64 Z2473 64),Z7364,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3651⟩,⟨⟨Z529,(R Z5860 u126 126),Z529,Z529⟩,⟨(R Z1788 u39 39),Z6935,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2704,Z7553,Z2704,Z2704⟩,(R Z4286 u90 90)⟩,⟨⟨(R u15 Z728 15),Z6246,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z7063,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u121 Z2930 121),Z4678⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5429 u93 93) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1151,Z6728,Z1151,Z1151⟩,⟨(R Z2289 u106 106),Z7236,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3373⟩,⟨⟨(R u4 Z339 4),Z5699,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1564,Z6872,Z1564,Z1564⟩,⟨(R Z2506 u128 128),Z7400,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3763⟩,⟨⟨(R u4 Z564 4),Z6006,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1834 4),Z6973,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7641,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4355⟩,⟨⟨(R u65 Z849 65),Z6338,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2071,Z7087,Z2071,Z2071⟩,(R u57 Z2952 57),(R (R Z5201 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5499,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1248 57),Z6748,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u14 Z2361 14),Z7284,(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3491⟩,⟨⟨(R u68 Z377 68),(R Z5774 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6896,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2606,Z7440,Z2606,Z2606⟩,Z3861⟩,⟨⟨(R u14 Z653 14),Z6086,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1931,Z7009,Z1931,Z1931⟩,⟨(R u117 Z2780 117),Z7702,(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4412 u93 93)⟩,⟨⟨Z941,Z6434,Z941,Z941⟩,⟨Z2151,Z7139,Z2151,Z2151⟩,(R u121 Z3028 121),(R (R Z5232 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5554 u93 93),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1376,Z6777,Z1376,Z1376⟩,⟨(R u109 (R u103 Z2438 103) 109),Z7311,(R u109 (R u103 Z2438 103) 109),(R u109 (R u103 Z2438 103) 109)⟩,Z3585⟩,⟨⟨Z436,Z5807,Z436,Z436⟩,⟨Z1724,Z6915,Z1724,Z1724⟩,⟨Z2665,Z7474,Z2665,Z2665⟩,Z3886⟩,⟨⟨(R u15 Z710 15),Z6162,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1976,Z7042,Z1976,Z1976⟩,⟨(R u64 Z2874 64),Z7834,(R u64 Z2874 64),(R u64 Z2874 64)⟩,Z4604⟩,⟨⟨(R u4 Z990 4),Z6570,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2220,Z7168,Z2220,Z2220⟩,Z3098,(R (R Z5310 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5399 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u86 Z1113 86) 94),Z6678,(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨Z2253,Z7199,Z2253,Z2253⟩,(R u64 Z3281 64)⟩,⟨⟨(R u14 Z243 14),(R Z5668 u106 106),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u96 Z1426 96),Z6836,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2484,Z7368,Z2484,Z2484⟩,Z3696⟩,⟨⟨Z543,Z5954,Z543,Z543⟩,⟨(R u103 Z1797 103),Z6941,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2710,Z7575,Z2710,Z2710⟩,(R Z4302 u90 90)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6278,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z2054 u39 39),Z7068,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u121 Z2936 121),(R Z4686 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5467 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1182,Z6734,Z1182,Z1182⟩,⟨Z2293,Z7244,Z2293,Z2293⟩,Z3384⟩,⟨⟨(R u4 Z346 4),(R Z5705 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u63 Z1568 63),Z6879,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7412,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3780⟩,⟨⟨(R u68 Z580 68),Z6022,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1848 68),Z6978,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z7657,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4393 u93 93)⟩,⟨⟨Z873,Z6358,Z873,Z873⟩,⟨Z2082,Z7109,Z2082,Z2082⟩,(R u57 Z2956 57),(R (R Z5212 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5506 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1302,Z6760,Z1302,Z1302⟩,⟨(R u14 Z2366 14),Z7293,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3505⟩,⟨⟨Z387,(R Z5780 u106 106),Z387,Z387⟩,⟨(R (R u96 Z1657 96) u128 128),Z6901,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2611,Z7454,Z2611,Z2611⟩,Z3874⟩,⟨⟨(R u14 Z659 14),Z6106,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1945,Z7020,Z1945,Z1945⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7782,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z4498⟩,⟨⟨(R Z968 u87 87),Z6466,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2159,Z7143,Z2159,Z2159⟩,(R u121 Z3041 121),(R (R Z5256 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5568 u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1381,Z6784,Z1381,Z1381⟩,⟨Z2461,Z7328,Z2461,Z2461⟩,Z3593⟩,⟨⟨(R u14 Z459 14),(R Z5812 u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1735,Z6921,Z1735,Z1735⟩,⟨Z2670,Z7479,Z2670,Z2670⟩,(R Z4206 u87 87)⟩,⟨⟨(R u15 Z714 15),Z6186,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z2011 103),Z7047,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u64 Z2879 64),(R Z4613 u126 126)⟩,⟨⟨(R u68 Z1006 68),Z6602,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2225,Z7179,Z2225,Z2225⟩,Z3102,(R Z5323 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5410 u90 90) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z6713,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2268,Z7212,Z2268,Z2268⟩,Z3341⟩,⟨⟨(R u86 Z270 86),Z5675,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 Z1439 96),Z6852,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2491,Z7385,Z2491,Z2491⟩,Z3713⟩,⟨⟨(R u4 Z548 4),Z5970,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1815,Z6950,Z1815,Z1815⟩,⟨Z2716,Z7584,Z2716,Z2716⟩,Z4322⟩,⟨⟨(R u14 Z773 14),Z6302,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u103 Z2059 103),Z7073,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2943 121),(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5477,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z6739,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u109 Z2328 109),Z7260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3430⟩,⟨⟨(R u4 Z353 4),(R Z5757 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6886,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2576,Z7426,Z2576,Z2576⟩,Z3789⟩,⟨⟨(R u68 Z587 68),Z6046,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1857 68),Z6985,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z7665,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4402 u93 93)⟩,⟨⟨Z888,Z6386,Z888,Z888⟩,⟨(R u57 Z2093 57),Z7114,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3003 57),(R (R Z5220 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5528 u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1346,Z6767,Z1346,Z1346⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7298,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3548⟩,⟨⟨(R u65 Z418 65),(R (R Z5786 u106 106) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),Z6906,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z7458,Z2635,Z2635⟩,Z3878⟩,⟨⟨(R u14 Z667 14),Z6122,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1965,Z7025,Z1965,Z1965⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7788,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,(R Z4561 u106 106)⟩,⟨⟨(R u4 Z976 4),Z6482,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2194,Z7155,Z2194,Z2194⟩,(R u64 Z3070 64),(R Z5281 u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5573 u93 93),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1389,Z6789,Z1389,Z1389⟩,⟨Z2465,Z7339,Z2465,Z2465⟩,Z3613⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5841 u126 126),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1761,Z6926,Z1761,Z1761⟩,⟨Z2693,Z7484,Z2693,Z2693⟩,(R Z4234 u87 87)⟩,⟨⟨(R u15 Z718 15),Z6210,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z2021 103),Z7051,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2907 u128 128),Z4654⟩,⟨⟨(R u68 Z1015 68),Z6618,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2234,Z7183,Z2234,Z2234⟩,(R u64 (R u63 Z3216 63) 64),(R (R Z5336 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5419 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z6719,Z1134,Z1134⟩,⟨Z2276,Z7229,Z2276,Z2276⟩,Z3355⟩,⟨⟨(R Z304 u39 39),Z5690,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6860,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2501 u128 128),Z7392,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3725⟩,⟨⟨(R u4 Z557 4),Z5986,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1827 4),Z6962,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z7601,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z4344⟩,⟨⟨Z811,Z6322,Z811,Z811⟩,⟨(R u103 Z2064 103),Z7077,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u57 Z2947 57),(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5492 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1226 96),Z6743,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z7274,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,Z3465⟩,⟨⟨(R u68 Z367 68),(R Z5769 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6892,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2598,Z7431,Z2598,Z2598⟩,Z3833⟩,⟨⟨Z595,Z6070,Z595,Z595⟩,⟨(R u68 Z1863 68),Z7003,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),Z7682,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4407 u93 93)⟩,⟨⟨Z917,Z6414,Z917,Z917⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7123,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3013 57),(R (R Z5228 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5546 u93 93) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1367,Z6773,Z1367,Z1367⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7302,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3579⟩,⟨⟨(R u65 Z427 65),Z5802,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1713,Z6911,Z1713,Z1713⟩,⟨Z2649,Z7466,Z2649,Z2649⟩,Z3882⟩,⟨⟨(R u15 Z706 15),Z6146,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1972 u101 101),Z7034,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7812,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R Z4578 u106 106)⟩,⟨⟨(R u4 Z984 4),Z6510,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2210,Z7163,Z2210,Z2210⟩,Z3087,(R Z5299 u87 87)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5579 u93 93) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1393,Z6809,Z1393,Z1393⟩,⟨Z2469,Z7349,Z2469,Z2469⟩,Z3641⟩,⟨⟨(R u15 Z512 15),(R Z5848 u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1765,Z6930,Z1765,Z1765⟩,⟨Z2699,Z7501,Z2699,Z2699⟩,(R (R Z4246 u87 87) u126 126)⟩,⟨⟨(R u15 Z722 15),Z6226,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z7057,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R Z2911 u128 128),(R Z4666 u126 126)⟩,⟨⟨(R u53 Z1036 53),Z6638,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2239,Z7190,Z2239,Z2239⟩,(R u64 (R u63 Z3266 63) 64),(R (R Z5375 u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21897 ok21897)
