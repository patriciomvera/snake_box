import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s24317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008911878976176192) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 1153057310131617900) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804051) (lf 990888681219162148) (lf 14832804051) (lf 14832804051)) (lf 2039929)) (node (node (lf 96766755176584) (lf 1135043455203901560) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466519) (lf 108861046964236) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 9445777922907221852254) (lf 69825498701855) (lf 69825498701855)) (lf 9445881518900173848766)) (node (node (lf 51129505521677) (lf 7084387488397454164012) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472877) (lf 122056126218266) (lf 139101174472877) (lf 139101174472877)) (lf 128108608643271) (lf 3309861)) (node (node (lf 8265006124671624741008) (lf 2023504) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15302557900) (lf 140752387571806) (lf 15302557900) (lf 15302557900)) (lf 1144045712696983758) (lf 3285391))) (node (node (node (lf 872488965) (lf 1116976280136253464) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 122054918258696) (lf 7449485359) (lf 7449485359)) (node (lf 8120885333) (lf 8707709976285125509168) (lf 8120885333) (lf 8120885333)) (lf 17114816731)) (node (node (lf 98966516727954) (lf 900812294920142876) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622745) (lf 6936696424625011425292) (lf 12416622745) (lf 12416622745)) (lf 6510338141) (lf 70926889394241)) (node (node (lf 103914654638221) (lf 9298023803242437673012) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523358271) (lf 11811553316) (lf 8523358271) (lf 8523358271)) (lf 8121032805) (lf 3424567)) (node (node (lf 15503515811) (lf 17181892736) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147913) (lf 8117360110635189665818) (lf 128106595147913) (lf 128106595147913)) (lf 8657936489) (lf 3383707))) (node (node (node (lf 1188972292462395396) (lf 774711504548495400) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318524526761) (lf 8781370829800298774536) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241869851) (lf 8781695110963702595632) (lf 6241869851) (lf 6241869851)) (lf 139105067180253)) (node (node (lf 2214797335) (lf 9298023790048298139676) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 8191147079233580695564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 141302345490653) (lf 1157563659344150720)) (node (node (lf 122606352326807) (lf 16577003528) (lf 122606352326807) (lf 122606352326807)) (node (lf 1581121) (lf 129754184122416) (lf 1581121) (lf 1581121)) (lf 1925227) (lf 3260743)) (node (node (lf 128104447402121) (lf 108863664209956) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 1062937480237711392) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 117657408987222))) (node (node (node (lf 1155085) (lf 864786795630952494) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 891787498379329544) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861148) (lf 8781695123058330501190) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872510601273245884)) (node (node (lf 10404369013426501156891) (lf 8264979106917989695528) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311925) (lf 8560280119092047478796) (lf 68723839311925) (lf 68723839311925)) (lf 1876069) (lf 3326221)) (node (node (lf 10625756950164884652056) (lf 10737836064) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197695649) (lf 130855172161606) (lf 141300197695649) (lf 141300197695649)) (lf 8389500973) (lf 3195229)) (node (node (lf 1417261) (lf 1112516664597741638) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1153009474127659040) (lf 7449862223) (lf 7449862223)) (lf 16712114405) (lf 1008893187278503966)))) (node (node (node (node (lf 286727) (lf 138551888011388) (lf 286727) (lf 286727)) (node (lf 59927477723149) (lf 630578719991365640) (lf 59927477723149) (lf 59927477723149)) (node (lf 1810645) (lf 891816085010481188) (lf 1810645) (lf 1810645)) (lf 141303956185273)) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 127552744914956) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 9445804952201567518828) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8658083965)) (node (node (lf 88521223397517) (lf 8412580083304722071596) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905971869) (lf 140747824168986) (lf 139100905971869) (lf 139100905971869)) (lf 131407143526599) (lf 3195179)) (node (node (lf 15235080355) (lf 16577708126) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 130857722298476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1144045712428351662) (lf 3424627))) (node (node (node (lf 1543577607) (lf 810733704497758236) (lf 1543577607) (lf 1543577607)) (node (lf 104465417232550) (lf 140746616209416) (lf 104465417232550) (lf 104465417232550)) (node (lf 8120885273) (lf 8560181059691454447664) (lf 8120885273) (lf 8120885273)) (lf 9372081034554964132026)) (node (node (lf 116560313417880) (lf 7084324429206577840156) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711688377) (lf 8781370831999322030092) (lf 16711688377) (lf 16711688377)) (lf 6510338129) (lf 8657838145)) (node (node (lf 14832345229) (lf 9150593972437638709312) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 14764703780) (lf 8523341871) (lf 8523341871)) (lf 128108608659657) (lf 3178813)) (node (node (lf 1384489) (lf 891811143248035872) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 8117414153830718210074) (lf 876623) (lf 876623)) (lf 8657936433) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 1008898685172187176) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751766673) (lf 990866690986508296) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846135515) (lf 8707908141265799938108) (lf 16846135515) (lf 16846135515)) (lf 141304224719037)) (node (node (lf 10805780631) (lf 9371909845535072895004) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026805) (lf 7305757406889440149516) (lf 35738222026805) (lf 35738222026805)) (lf 140752589668572) (lf 3383707)) (node (node (lf 999903581619609754) (lf 1112485874110955528) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 70922862567457) (lf 12617121852) (lf 70922862567457) (lf 70922862567457)) (lf 893035) (lf 3260747)) (node (node (lf 128105521160329) (lf 127555362160676) (lf 128105521160329) (lf 128105521160329)) (node (lf 1810637) (lf 8117360113933724549152) (lf 1810637) (lf 1810637)) (lf 1859763) (lf 139647641542782))) (node (node (node (lf 1206988891270258692) (lf 109964048859200) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1482805) (lf 8707854069482969071624) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 1044956066809086032) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711704186634616894)) (node (node (lf 8043492070650799079562) (lf 9150539916047970631720) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 8707908114877520871436) (lf 68723570810925) (lf 68723570810925)) (lf 130307766132963) (lf 3293467)) (node (node (lf 88521357598865) (lf 2023460) (lf 88521357598865) (lf 88521357598865)) (node (lf 9445602264933595545760) (lf 15570108496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127590573) (lf 3342685)) (node (node (lf 7315267629) (lf 127555362160720) (lf 7315267629) (lf 7315267629)) (node (lf 130856783569094) (lf 8781641058972081029152) (lf 130856783569094) (lf 130856783569094)) (lf 16980549845) (lf 774711504212951080)))) (node (node (node (node (lf 548899) (lf 1144050654123114616) (lf 548899) (lf 548899)) (node (lf 130304812884109) (lf 84671522357256) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376054855) (lf 108857020432420) (lf 6376054855) (lf 6376054855)) (lf 1153058410315186360)) (node (node (lf 10403111059) (lf 1117002668952191000) (lf 10403111059) (lf 10403111059)) (node (lf 4362543157) (lf 5903651734897633214476) (lf 4362543157) (lf 4362543157)) (lf 140202833862815) (lf 70927023808577)) (node (node (lf 12684861595) (lf 1135017068803883052) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697948) (lf 108862389141536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9076843046387410583718) (lf 3359023)) (node (node (lf 88255274414894044227608610) (lf 15839158380) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023044231) (lf 6936696432321592819738) (lf 127008023044231) (lf 127008023044231)) (lf 7449976913) (lf 3424633))) (node (node (node (lf 11208302727) (lf 954848892573876252) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 8559982879317617229832) (lf 1450033) (lf 1450033)) (node (lf 8120967193) (lf 999895880608383024) (lf 8120967193) (lf 8120967193)) (lf 70926889492573)) (node (node (lf 10268893319) (lf 9297933718055750565916) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 891789696731217932) (lf 1531963) (lf 1531963)) (lf 6510321745) (lf 141304358772929)) (node (node (lf 1302559) (lf 1117010368754810966) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 15972810788) (lf 12953575583) (lf 12953575583)) (lf 136904835899593) (lf 3408193)) (node (node (lf 57727649128485) (lf 1044933530578911264) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486246157188972610) (lf 990876586591518746) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 7047094321) (lf 92368641548328))) (node (node (node (lf 110512261177481) (lf 837764098355052588) (lf 110512261177481) (lf 110512261177481)) (node (lf 864788446912544912) (lf 7305703361494888349704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967070875) (lf 1071965570347958342) (lf 14967070875) (lf 14967070875)) (lf 139104664527069)) (node (node (lf 12416458905) (lf 9150359766565317345310) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 8117459182130410602508) (lf 33539064504365) (lf 33539064504365)) (lf 6913040483) (lf 3260681)) (node (node (lf 35736342749213) (lf 1112518859460280328) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691323553) (lf 129754989428796) (lf 106115691323553) (lf 106115691323553)) (lf 15906726115) (lf 3211601)) (node (node (lf 1044936279962468488) (lf 1112510066051481648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832738445) (lf 8781442900588476366880) (lf 14832738445) (lf 14832738445)) (lf 8121131109) (lf 837755301926486044))) (node (node (node (lf 918828891648401546) (lf 1026926277821235264) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123072213014) (lf 8781695088973470040072) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265136760400524181660) (lf 1071986461069115472) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358887647)) (node (node (lf 1286173) (lf 8486529186987256873000) (lf 1286173) (lf 1286173)) (node (lf 103916399665325) (lf 9445795892225754628108) (lf 103916399665325) (lf 103916399665325)) (lf 15906709733) (lf 3211553)) (node (node (lf 123705863938193) (lf 16577429564) (lf 123705863938193) (lf 123705863938193)) (node (lf 581699) (lf 122060555403356) (lf 581699) (lf 581699)) (lf 1135037413930401964) (lf 3277151)) (node (node (lf 4094009357) (lf 140754065293392) (lf 4094009357) (lf 4094009357)) (node (lf 14698586323) (lf 8707908125872637149216) (lf 14698586323) (lf 14698586323)) (lf 16443416757) (lf 1008898684836642856)))) (node (node (node (node (lf 1335431) (lf 864774701003046936) (lf 1335431) (lf 1335431)) (node (lf 1062952877965025420) (lf 103363220307976) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108007568553951382) (lf 999920069864292388) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114833147)) (node (node (lf 12147990681) (lf 9371657643955939688476) (lf 12147990681) (lf 12147990681)) (node (lf 4362543129) (lf 8117261023746805940236) (lf 4362543129) (lf 4362543129)) (lf 8265145767599913156766) (lf 8658067577)) (node (node (lf 121508719730843) (lf 9372062976718496792620) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564735) (lf 127554087092256) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 3424565)) (node (node (lf 3154452519) (lf 15973376110) (lf 3154452519) (lf 3154452519)) (node (lf 1035945575462789254) (lf 84667764342810) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449944113) (lf 3375485))) (node (node (node (lf 891803995751907463) (lf 1035913685866692636) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 4362477615) (lf 720650712538939400) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 8707854091473201627184) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419772)) (node (node (lf 14429708439) (lf 6862999529118679597084) (lf 14429708439) (lf 14429708439)) (node (lf 138001528627387) (lf 1071933684510392332) (lf 138001528627387) (lf 138001528627387)) (lf 53332555735073) (lf 1157564759124410592)) (node (node (lf 10551960982613844549654) (lf 9372063005305799114848) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325179) (lf 11811815472) (lf 17114325179) (lf 17114325179)) (lf 1117020816129425576) (lf 3547567)) (node (node (lf 57727649128457) (lf 1112519960582537248) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679499) (lf 792721498568949792) (lf 1679499) (lf 1679499)) (lf 2056437) (lf 105562781081664))) (node (node (node (lf 900812294652502150) (lf 1008900884195442732) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 434227) (lf 8560081958509419560968) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 8707854103567829532742) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 1269787) (lf 8264916056523206393896) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 990868890010124300) (lf 68723570860077) (lf 68723570860077)) (lf 15369789603) (lf 3195149)) (node (node (lf 53330676293663) (lf 16577036300) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197728433) (lf 120959567364166) (lf 141300197728433) (lf 141300197728433)) (lf 1941613) (lf 3342673)) (node (node (lf 1342104577880981538) (lf 108863664291910) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376005711) (lf 891800692518862880) (lf 6376005711) (lf 6376005711)) (lf 8389566517) (lf 1008892084880957468))) (node (node (node (lf 97317584773261) (lf 123158725263456) (lf 97317584773261) (lf 97317584773261)) (node (lf 1515671) (lf 87970325725196) (lf 1515671) (lf 1515671)) (node (lf 9298167940976408625308) (lf 8781695135152958406748) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140204578693311)) (node (node (lf 33537051025421) (lf 6862999537914772619308) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 103364428267546) (lf 139100906021021) (lf 139100906021021)) (lf 1892455) (lf 3326241)) (node (node (lf 123708011454617) (lf 16577511494) (lf 123708011454617) (lf 123708011454617)) (node (lf 125358554317000) (lf 140752253354076) (lf 125358554317000) (lf 125358554317000)) (lf 7449960551) (lf 3178861)) (node (node (lf 26941055082509) (lf 1044957171353976926) (lf 26941055082509) (lf 26941055082509)) (node (lf 981902380739747986) (lf 9445795903220870905888) (lf 981902380739747986) (lf 981902380739747986)) (lf 2040055) (lf 864785695783780396))))) (node (node (node (node (node (lf 155653) (lf 1116998270033264704) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 1153052358504087662) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832804051) (lf 999895880608120868) (lf 14832804051) (lf 14832804051)) (lf 8658034793)) (node (node (lf 96767761850508) (lf 1144050654458658936) (lf 96767761850508) (lf 96767761850508)) (node (lf 1564839) (lf 9395896332) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 8781713150650979549278) (lf 69825364418591) (lf 69825364418591)) (lf 9408965512754617893054)) (node (node (lf 51131384602653) (lf 9297996777246626889772) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472861) (lf 127553684439066) (lf 139101174472861) (lf 139101174472861)) (lf 131407277777095) (lf 3326245)) (node (node (lf 8265006124671490523280) (lf 14765416540) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 129757942218856) (lf 1630279) (lf 1630279)) (lf 1144045712696983726) (lf 3375473))) (node (node (node (lf 2483101701) (lf 711654512695427100) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567662002214) (lf 127552476479496) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167513) (lf 891809488611885104) (lf 5839167513) (lf 5839167513)) (lf 17114816699)) (node (node (lf 116558702772370) (lf 8264898035527627112476) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622837) (lf 720652911562194956) (lf 16711622837) (lf 16711622837)) (lf 53332690051153) (lf 8658034785)) (node (node (lf 121506840682637) (lf 8412580091001303466042) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341807) (lf 12616957988) (lf 4228341807) (lf 4228341807)) (lf 7047258153) (lf 3391803)) (node (node (lf 11745419399) (lf 1071955127940530202) (lf 11745419399) (lf 11745419399)) (node (lf 15638012041) (lf 8560081968405024210970) (lf 15638012041) (lf 15638012041)) (lf 7315726417) (lf 3408255))) (node (node (node (lf 1188972293469052934) (lf 783718703803252776) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318524526737) (lf 792708304429416456) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376087579) (lf 8781713125362212110384) (lf 6376087579) (lf 6376087579)) (lf 139105067180221)) (node (node (lf 1677910025) (lf 1008916278163537948) (lf 1677910025) (lf 1677910025)) (node (lf 1126003273486450842) (lf 8560081960708442816524) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 123710025212065) (lf 3162371)) (node (node (lf 122608365609119) (lf 806232303356608520) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222010401) (lf 130853695766576) (lf 35738222010401) (lf 35738222010401)) (lf 7449976939) (lf 3162443)) (node (node (lf 101716705222793) (lf 12013142052) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794187) (lf 1071944679626670112) (lf 1794187) (lf 1794187)) (lf 2056403) (lf 123154967126112))) (node (node (node (lf 147336437276676) (lf 864790094165835828) (lf 147336437276676) (lf 147336437276676)) (node (lf 1532083) (lf 990866690986868744) (lf 1532083) (lf 1532083)) (node (lf 12839492372788973043740) (lf 8781713137456840015942) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2089087)) (node (node (lf 10404369013426366930962) (lf 1008916278968844328) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221912093) (lf 8781641047976964751372) (lf 35738221912093) (lf 35738221912093)) (lf 59930162520101) (lf 3162395)) (node (node (lf 10625756967207516225564) (lf 12013797408) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197630113) (lf 140750776959046) (lf 141300197630113) (lf 141300197630113)) (lf 13429788191944845590572) (lf 3244381)) (node (node (lf 3288703013) (lf 1112519963132674118) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 8191345248612301635616) (lf 14966972615) (lf 14966972615)) (lf 16712114389) (lf 1116979578335592478)))) (node (node (node (node (lf 548871) (lf 1117015862219309152) (lf 548871) (lf 548871)) (node (lf 103915728511117) (lf 8117197971152999383048) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443482325) (lf 990895278289027108) (lf 16443482325) (lf 16443482325)) (lf 1153058410315284712)) (node (node (lf 1237139) (lf 900814493674995736) (lf 1237139) (lf 1237139)) (node (lf 2023591) (lf 129751768203276) (lf 2023591) (lf 2023591)) (lf 140202833862871) (lf 70927023841345)) (node (node (lf 103914654638235) (lf 9298023798844391161900) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905906333) (lf 10737713184) (lf 139100905906333) (lf 139100905906333)) (lf 131407143297191) (lf 3244331)) (node (node (lf 124256760676515) (lf 15570722920) (lf 124256760676515) (lf 124256760676515)) (node (lf 98531217821735768159698950) (lf 140753327095916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9372022478413690945710) (lf 3473779))) (node (node (node (lf 2617319431) (lf 837755302262030364) (lf 2617319431) (lf 2617319431)) (node (lf 130853696299174) (lf 693629111821877256) (lf 130853696299174) (lf 130853696299174)) (node (lf 8120967253) (lf 8707755012281399296048) (lf 8120967253) (lf 8120967253)) (lf 2072701)) (node (node (lf 5838675991) (lf 900814493943431196) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 9445453618654073847820) (lf 12416524441) (lf 12416524441)) (lf 8657838175) (lf 141304359002361)) (node (node (lf 14832607389) (lf 9371954901322555981888) (lf 14832607389) (lf 14832607389)) (node (lf 8523341855) (lf 14898937892) (lf 8523341855) (lf 8523341855)) (lf 128108608659625) (lf 3309885)) (node (node (lf 22542605918217) (lf 98417028759584) (lf 22542605918217) (lf 22542605918217)) (node (lf 745539) (lf 8781496940485470027802) (lf 745539) (lf 745539)) (lf 7315529777) (lf 83572548526104))) (node (node (node (lf 110512261111943) (lf 1026913083681701928) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751733905) (lf 999873890375467016) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853147) (lf 990900775847329862) (lf 14832853147) (lf 14832853147)) (lf 141304224653533)) (node (node (lf 10268893321) (lf 9150593952646429409308) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 8117414146134136815628) (lf 35738222026797) (lf 35738222026797)) (lf 123709958095008) (lf 3178761)) (node (node (lf 999903581619609750) (lf 891811141637423112) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 35737953509409) (lf 120958896275516) (lf 35737953509409) (lf 35737953509409)) (lf 7449960547) (lf 3293515)) (node (node (lf 828759099802173576) (lf 130853897093156) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1941709) (lf 8191147090228696973344) (lf 1941709) (lf 1941709)) (lf 1728691) (lf 1134990678310223896))) (node (node (node (lf 95118293082253) (lf 954868683783176256) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716799950966136882) (lf 8781641045777941495816) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218653) (lf 1153042459476590672) (lf 139103322218653) (lf 139103322218653)) (lf 115457138711701987074490430)) (node (node (lf 8043618172539944263818) (lf 8265105207707556298792) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 95509714830349899919622172) (lf 8781695091172493295628) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15638241507) (lf 3326235)) (node (node (lf 106113677910161) (lf 12013928496) (lf 106113677910161) (lf 106113677910161)) (node (lf 9445602264933595480224) (lf 15838576720) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1135037413930598604) (lf 3162463)) (node (node (lf 4094009381) (lf 135805256138832) (lf 4094009381) (lf 4094009381)) (node (lf 6510223439) (lf 8560289137286418513952) (lf 6510223439) (lf 6510223439)) (lf 16980549813) (lf 783718703467708456)))) (node (node (node (node (lf 9518817198302440767492) (lf 702645114417414168) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 103365905588364) (lf 87970057289736) (lf 103365905588364) (lf 103365905588364)) (node (lf 122609976631495) (lf 990900775847247908) (lf 122609976631495) (lf 122609976631495)) (lf 8523849851)) (node (node (lf 14161207443) (lf 8265105198911463276568) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 6493947545257412608012) (lf 3825639465) (lf 3825639465)) (lf 140202699612375) (lf 8658083937)) (node (node (lf 14832345243) (lf 9150548925446248644652) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401632412) (lf 10738073632) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9076870067985174806694) (lf 3440943)) (node (node (lf 88255274378863047984037892) (lf 15838666860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865450695) (lf 720660608143589402) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 7449976881) (lf 3449251))) (node (node (node (lf 13355786375) (lf 963856091828633628) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 8781343808202534502408) (lf 3288719405) (lf 3288719405)) (node (lf 1549291054145634328) (lf 1044931877553176624) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70926889361469)) (node (node (lf 14429659287) (lf 6862972507520915324956) (lf 14429659287) (lf 14429659287)) (node (lf 4094124059) (lf 76971182948364) (lf 4094124059) (lf 4094124059)) (lf 8657838173) (lf 141304224751841)) (node (node (lf 18144022454295) (lf 1117015866312949856) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114341567) (lf 17180917796) (lf 17114341567) (lf 17114341567)) (lf 136904835899561) (lf 3440961)) (node (node (lf 31338833158153) (lf 1112516662047604768) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695949) (lf 1044919782925271066) (lf 1695949) (lf 1695949)) (lf 8657707057) (lf 94567664803884))) (node (node (node (lf 756688309946753158) (lf 864785696119324716) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 864788446912512144) (lf 792708306576998408) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14698569883) (lf 1153030364848586822) (lf 14698569883) (lf 14698569883)) (lf 139104664527037)) (node (node (lf 12416393353) (lf 6862963506918730334248) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504349) (lf 8560181039900245147660) (lf 33539064504349) (lf 33539064504349)) (lf 106993846205060452603936802) (lf 3293449)) (node (node (lf 53328528793629) (lf 1071955126732570632) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744817) (lf 130854501072956) (lf 141300197744817) (lf 141300197744817)) (lf 16846266603) (lf 3244369)) (node (node (lf 8560118009301034123400) (lf 1112516663121346608) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480269) (lf 8117414157129253093408) (lf 15906480269) (lf 15906480269)) (lf 8121131093) (lf 864776899690758172))) (node (node (node (lf 918828892453707914) (lf 1116998270368809024) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515699) (lf 8781713103371979554824) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344028) (lf 8781650099156684619868) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358887615)) (node (node (lf 18143888236557) (lf 9150611973642008690728) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021045) (lf 87971265249306) (lf 139100906021045) (lf 139100906021045)) (lf 16443580645) (lf 3244321)) (node (node (lf 123708011454621) (lf 13288128563) (lf 123708011454621) (lf 123708011454621)) (node (lf 680003) (lf 127558113624156) (lf 680003) (lf 680003)) (lf 9298226494919463764140) (lf 3318163)) (node (node (lf 7315365933) (lf 1112516666074136668) (lf 7315365933) (lf 7315365933)) (node (lf 14698602707) (lf 8781695102167609573408) (lf 14698602707) (lf 14698602707)) (lf 991351) (lf 1116985075893731368)))) (node (node (node (node (lf 1204363) (lf 109961364504600) (lf 1204363) (lf 1204363)) (node (lf 129754989961356) (lf 108860778528776) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108003719927611542) (lf 1071977664975962148) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980599019)) (node (node (lf 14295474329) (lf 6420223628153316507676) (lf 14295474329) (lf 14295474329)) (node (lf 8120705081) (lf 8559982881516640485388) (lf 8120705081) (lf 8120705081)) (lf 9371954918371161129118) (lf 70926889590881)) (node (node (lf 10805813389) (lf 7084387492795500675124) (lf 10805813389) (lf 10805813389)) (node (lf 4362592315) (lf 129753110380576) (lf 4362592315) (lf 4362592315)) (lf 57731273498665) (lf 3522869)) (node (node (lf 6912548903) (lf 15972884590) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575865442438) (lf 990876586591158298) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8657952849) (lf 3416479))) (node (node (node (lf 1122313) (lf 1116978479159509020) (lf 1122313) (lf 1122313)) (node (lf 3288703017) (lf 8117288043145546956808) (lf 3288703017) (lf 3288703017)) (node (lf 6376104027) (lf 8781641067768174051376) (lf 6376104027) (lf 6376104027)) (lf 114852675792889672658288700)) (node (node (lf 14429642887) (lf 7084360458003596869660) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 7305703363693911605260) (lf 138001394393243) (lf 138001394393243)) (lf 70925010313249) (lf 1157564759124410560)) (node (node (lf 88521357615255) (lf 9150621013826612281444) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 120958090969136) (lf 12819226783) (lf 12819226783)) (lf 1049465172316979368) (lf 3162439)) (node (node (lf 89464347826477860678582280) (lf 1153019921635999776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794255) (lf 87966299226144) (lf 1794255) (lf 1794255)) (lf 2007251) (lf 13422952587))) (node (node (node (lf 900812294652559497) (lf 1116987275252531244) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 483379) (lf 8707655911099364409352) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 9445723866517553774662) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345000124)) (node (node (lf 32437673631771) (lf 9297933724652820332584) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 1044912086343876620) (lf 68723570860061) (lf 68723570860061)) (lf 15504007331) (lf 3244301)) (node (node (lf 35736342732825) (lf 98415686221836) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197728417) (lf 122059079008326) (lf 141300197728417) (lf 141300197728417)) (lf 7315742765) (lf 3227993)) (node (node (lf 1342130966160048162) (lf 135802974240838) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449747535) (lf 9445624766435030515744) (lf 7449747535) (lf 7449747535)) (lf 7852564565) (lf 1116978478823964700))) (node (node (node (lf 97317584773257) (lf 1008923973939626070) (lf 97317584773257) (lf 97317584773257)) (node (lf 2023609) (lf 9395535884) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 8781713149551467921500) (lf 1826911) (lf 1826911)) (lf 140203773386943)) (node (node (lf 51129237069837) (lf 7084360466799689891884) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 108861986488346) (lf 106115557138605) (lf 106115557138605)) (lf 61029942616135) (lf 3178789)) (node (node (lf 7084274890716363292816) (lf 655411) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14228750536) (lf 127558247841886) (lf 14228750536) (lf 14228750536)) (lf 8523735147) (lf 3195245)) (node (node (lf 59926672416805) (lf 1112516666208354398) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 9445804910420125663264) (lf 1744981) (lf 1744981)) (lf 2089207) (lf 864793392365174842))))) (node (node (node (node (node (lf 286725) (lf 1135012668542779456) (lf 286725) (lf 286725)) (node (lf 59927477723173) (lf 76974940848136) (lf 59927477723173) (lf 59927477723173)) (node (lf 1745107) (lf 1062946276330831908) (lf 1745107) (lf 1745107)) (lf 113643749955258445950943288)) (node (node (lf 96767761850504) (lf 1144052853481914492) (lf 96767761850504) (lf 96767761850504)) (node (lf 1564823) (lf 120955675049996) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186958) (lf 8781713156148537688168) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2105473)) (node (node (lf 51131384569869) (lf 900825490133614636) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 129752707727386) (lf 103915996946589) (lf 103915996946589)) (lf 131407277777063) (lf 3375401)) (node (node (lf 303139) (lf 16577691740) (lf 303139) (lf 303139)) (node (lf 12027736550504854511682) (lf 130857453863016) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1076488969238724782) (lf 3482023))) (node (node (node (lf 2483134469) (lf 756690508969213980) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 129751499767816) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967255) (lf 8117459201921619902512) (lf 8120967255) (lf 8120967255)) (lf 16846250171)) (node (node (lf 116560313385106) (lf 6641602571436743295004) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953526441) (lf 8117288045344570212364) (lf 12953526441) (lf 12953526441)) (lf 70925010329693) (lf 8658034753)) (node (node (lf 121508719763613) (lf 9298023806540972556346) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228341791) (lf 13288128548) (lf 4228341791) (lf 4228341791)) (lf 8121032745) (lf 3440955)) (node (node (lf 15503581351) (lf 98417028399136) (lf 15503581351) (lf 15503581351)) (node (lf 127556839325832) (lf 8707655920994969059354) (lf 127556839325832) (lf 127556839325832)) (lf 7315726385) (lf 3441023))) (node (node (node (lf 1188972293469052932) (lf 837761899331797032) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318524493969) (lf 846751500763168776) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967087323) (lf 8560181066288524214332) (lf 14967087323) (lf 14967087323)) (lf 139105067049149)) (node (node (lf 2214797321) (lf 1117002669220626460) (lf 2214797321) (lf 2214797321)) (node (lf 1126004372998078618) (lf 8707655913298387664908) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 141302345490593) (lf 3318163)) (node (node (lf 855771900802187414) (lf 98415417786376) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738221944865) (lf 140749300564016) (lf 35738221944865) (lf 35738221944865)) (lf 7315742819) (lf 3195211)) (node (node (lf 128105521225897) (lf 16576544804) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925259) (lf 7305703374689027883040) (lf 1925259) (lf 1925259)) (lf 2056371) (lf 136349106659448))) (node (node (node (lf 147337511018500) (lf 1008905282241953844) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466531) (lf 1044909887320621064) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441811996) (lf 9445795924111591833670) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 115457138711704186634747998)) (node (node (lf 102815008792731) (lf 7896161319033439420456) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311917) (lf 9445723834631716569100) (lf 68723839311917) (lf 68723839311917)) (lf 59930430971941) (lf 3195163)) (node (node (lf 10625756967207516209176) (lf 16577200160) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7121298999747529801888) (lf 14764703824) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139104127639781) (lf 3277149)) (node (node (lf 4094042157) (lf 1153030368271532102) (lf 4094042157) (lf 4094042157)) (node (lf 16040714439) (lf 8560280130087163756576) (lf 16040714439) (lf 16040714439)) (lf 16712114357) (lf 1134993976845107230)))) (node (node (node (node (lf 286739) (lf 1135030260728823904) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 8559919828922833928200) (lf 130304812916909) (lf 130304812916909)) (node (lf 2007253) (lf 1044938474622779428) (lf 2007253) (lf 2007253)) (lf 1153058410315284664)) (node (node (lf 1269907) (lf 963880281621315608) (lf 1269907) (lf 1269907)) (node (lf 2023575) (lf 130851279847436) (lf 2023575) (lf 2023575)) (lf 123710025162911) (lf 8658083961)) (node (node (lf 121506840682651) (lf 963880282963492908) (lf 121506840682651) (lf 121506840682651)) (node (lf 7084401006900703232156) (lf 96767761055776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9076870068535266394310) (lf 3309867)) (node (node (lf 55528894308389) (lf 16577790056) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 140753461313646) (lf 127008023060679) (lf 127008023060679)) (lf 7449976937) (lf 3539315))) (node (node (node (lf 4764803079) (lf 864776900026302492) (lf 4764803079) (lf 4764803079)) (node (lf 130854635831471) (lf 6493947543058389352456) (lf 130854635831471) (lf 130854635831471)) (node (lf 6510256153) (lf 8781541988576371720240) (lf 6510256153) (lf 6510256153)) (lf 70926889607261)) (node (node (lf 10268893331) (lf 8264916049926136627228) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 792710503452672012) (lf 16711622825) (lf 16711622825)) (lf 6510338081) (lf 141304359002337)) (node (node (lf 121508719730829) (lf 9372062987713613070400) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575611) (lf 15570108452) (lf 12953575611) (lf 12953575611)) (lf 136904835915977) (lf 3350935)) (node (node (lf 57727112241189) (lf 135800424103968) (lf 57727112241189) (lf 57727112241189)) (node (lf 876611) (lf 891797393983979546) (lf 876611) (lf 876611)) (lf 8657903697) (lf 85771571781660))) (node (node (node (lf 92919001391241) (lf 1035920282936459304) (lf 92919001391241) (lf 92919001391241)) (node (lf 864788446912544936) (lf 1062924286098178056) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070931) (lf 999907975236288582) (lf 14967070931) (lf 14967070931)) (lf 141304224653501)) (node (node (lf 88520954929289) (lf 9298167905236374257692) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026781) (lf 8560136003903971360780) (lf 35738222026781) (lf 35738222026781)) (lf 1153045214564941984) (lf 3211529)) (node (node (lf 999903581552459926) (lf 1044933528968298504) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96718788228421268288241712) (lf 122058407919676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 909419) (lf 3342667)) (node (node (lf 1044936280432255142) (lf 891811144321777712) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1679501) (lf 8560081971703559094304) (lf 1679501) (lf 1679501)) (lf 9224480056518695862450) (lf 774704907143184412))) (node (node (node (lf 774704907479523466) (lf 963875883037933632) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685090997) (lf 8560289124092278980616) (lf 12685090997) (lf 12685090997)) (node (lf 139103053717661) (lf 1071978764487606352) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985967)) (node (node (lf 8043618171440365453450) (lf 9150548923247225389096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187765) (lf 9445777877827245113356) (lf 106115557187765) (lf 106115557187765)) (lf 15906676963) (lf 3440927)) (node (node (lf 123705863954577) (lf 16577331248) (lf 123705863954577) (lf 123705863954577)) (node (lf 9445602264933327044768) (lf 15972810832) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1135037413930598572) (lf 3211615)) (node (node (lf 3020201997) (lf 129754385449040) (lf 3020201997) (lf 3020201997)) (node (lf 184724396580942) (lf 8707863089876363362336) (lf 184724396580942) (lf 184724396580942)) (lf 16443547861) (lf 837761898996252712)))) (node (node (node (node (lf 1138823) (lf 756688309945958424) (lf 1138823) (lf 1138823)) (node (lf 129754989985965) (lf 9127100424) (lf 129754989985965) (lf 129754989985965)) (node (lf 122609976533143) (lf 1153030364848504868) (lf 122609976533143) (lf 122609976533143)) (lf 8389615675)) (node (node (lf 14161240211) (lf 7895918118056491204636) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 6936669403027247153164) (lf 8120639541) (lf 8120639541)) (lf 140202699579551) (lf 8658083905)) (node (node (lf 103914386186381) (lf 8412724198492798189612) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298010295745849426076) (lf 120957017227296) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1908841) (lf 3457327)) (node (node (lf 88255274414894044026257412) (lf 16577822828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963883583378350214) (lf 8117288053041151606810) (lf 963883583378350214) (lf 963883583378350214)) (lf 8657952873) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1008892088102420508) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 720650709586149384) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272664) (lf 1071953475720052784) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 68727329366109)) (node (node (lf 14429642899) (lf 7084333436405832597532) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 990868890009763852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321697) (lf 141304224555201)) (node (node (lf 52229017165851) (lf 1135030264822464608) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325103) (lf 103365904662576) (lf 12819325103) (lf 12819325103)) (lf 128108474212521) (lf 3473729)) (node (node (lf 57728185999397) (lf 1062947929088426016) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794253) (lf 1153006175592775706) (lf 1794253) (lf 1794253)) (lf 13577299093589848621104) (lf 98965711314996))) (node (node (node (lf 900803498022609030) (lf 109962706681900) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 864788446778294416) (lf 8117360100739585015816) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16846119067) (lf 8191345269503022563398) (lf 16846119067) (lf 16846119067)) (lf 139104664395965)) (node (node (lf 101715631349897) (lf 7084324435803647606824) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570860085) (lf 8707754992490189996044) (lf 68723570860085) (lf 68723570860085)) (lf 15504023779) (lf 3326217)) (node (node (lf 35736342749209) (lf 12013633548) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 140750105870396) (lf 141300197744801) (lf 141300197744801)) (lf 16040943843) (lf 3260753)) (node (node (lf 1044936280432255112) (lf 1112518862144634928) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1695823) (lf 8560136014899087638560) (lf 1695823) (lf 1695823)) (lf 8121131061) (lf 109961632899100))) (node (node (node (lf 88520417976457) (lf 1135012668878323776) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564857) (lf 9445795890026731372552) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811278492) (lf 9445732885811436437596) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358756543)) (node (node (lf 33537319477275) (lf 9150620980841263448104) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399599773) (lf 10335059994) (lf 103916399599773) (lf 103916399599773)) (lf 16443613413) (lf 3277089)) (node (node (lf 106113677861009) (lf 13289021510) (lf 106113677861009) (lf 106113677861009)) (node (lf 811075) (lf 129757136912476) (lf 811075) (lf 811075)) (lf 1135037413527748780) (lf 3309923)) (node (node (lf 7315234829) (lf 1071977669606621276) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 9445777888822361391136) (lf 14430134419) (lf 14430134419)) (lf 1040503) (lf 783720902490964012)))) (node (node (node (node (lf 1335435) (lf 954846693550620696) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025420) (lf 9127460872) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108007568553853078) (lf 1071986461069115428) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599003)) (node (node (lf 14295670937) (lf 6862945485923151052828) (lf 14295670937) (lf 14295670937)) (node (lf 12953526453) (lf 720652908609404940) (lf 12953526453) (lf 12953526453)) (lf 9371950412022486253726) (lf 70926889590849)) (node (node (lf 12684894365) (lf 9297996781644673400884) (lf 12684894365) (lf 12684894365)) (node (lf 4362592303) (lf 130852622024736) (lf 4362592303) (lf 4362592303)) (lf 8121032807) (lf 3359031)) (node (node (lf 11745435815) (lf 16577839214) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 1062934181702828058) (lf 15638012103) (lf 15638012103)) (lf 8657952817) (lf 3539325))) (node (node (node (lf 9740061028098481635332) (lf 1144000076923781148) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362477613) (lf 8191075019440519381000) (lf 4362477613) (lf 4362477613)) (node (lf 6241869907) (lf 8560289146082511536176) (lf 6241869907) (lf 6241869907)) (lf 141304224768237)) (node (node (lf 7895918115861830975622) (lf 7084387479601361141788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295844221082) (lf 792710505600253964) (lf 855787295844221082) (lf 855787295844221082)) (lf 8657838161) (lf 1157564759124213952)) (node (node (lf 105014166282395) (lf 1466487) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325167) (lf 122057602613296) (lf 17114325167) (lf 17114325167)) (lf 1117020816129196200) (lf 3211591)) (node (node (lf 97318121824393) (lf 98418102239268) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925327) (lf 990879885126041632) (lf 1925327) (lf 1925327)) (lf 2007219) (lf 13422952515))) (node (node (node (lf 1155211) (lf 1135001673762045996) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 8781442887394336833544) (lf 417827) (lf 417827)) (node (lf 12839492374438441861204) (lf 8781650087062056714310) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513899808129212)) (node (node (lf 10404224882845128286226) (lf 7084360464600666636328) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221977645) (lf 1152998479011381260) (lf 35738221977645) (lf 35738221977645)) (lf 15772442787) (lf 3260685)) (node (node (lf 53330676293661) (lf 12013748250) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 127556637229126) (lf 106115288670369) (lf 106115288670369)) (lf 68726792478765) (lf 3277145)) (node (node (lf 1342130966965370924) (lf 999907980940656710) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6375989319) (lf 990879885126402080) (lf 6375989319) (lf 6375989319)) (lf 7852433461) (lf 1134992877333479452))) (node (node (node (lf 792721505079361672) (lf 1117015862554853472) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1564851) (lf 96766418878476) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 8707908159957497610334) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106334)) (node (node (lf 51131384569883) (lf 8264952087519248678956) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472885) (lf 10335420442) (lf 139101174472885) (lf 139101174472885)) (lf 108203214782563847118798886) (lf 3195173)) (node (node (lf 8265006124671624773784) (lf 1466448) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15302492360) (lf 129757271130206) (lf 15302492360) (lf 15302492360)) (lf 8523735143) (lf 3309933)) (node (node (lf 33538393350157) (lf 1071984266676387944) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241820755) (lf 846773490995822628) (lf 6241820755) (lf 6241820755)) (lf 2023655) (lf 1008908580441292858))))) (node (node (node (node (node (lf 155655) (lf 1144019867797536832) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 6493884492663606050824) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482325) (lf 1071953475719790628) (lf 16443482325) (lf 16443482325)) (lf 136905641238713)) (node (node (lf 792721505079361672) (lf 6862963498122637312024) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 2023615) (lf 122055186694156) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 9445795942803289505896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841401)) (node (node (lf 10805813403) (lf 7896071249239915102252) (lf 10805813403) (lf 10805813403)) (node (lf 139100905971885) (lf 130852219371546) (lf 139100905971885) (lf 139100905971885)) (lf 128108608413863) (lf 3162411)) (node (node (lf 6644080675) (lf 14899634270) (lf 6644080675) (lf 6644080675)) (node (lf 12027664488512300269574) (lf 140753058660456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1144045712696787118) (lf 3391859))) (node (node (node (lf 1105927) (lf 774704907478728732) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 130851011411976) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510272537) (lf 8191246178216592326704) (lf 6510272537) (lf 6510272537)) (lf 16846119099)) (node (node (lf 116560313417874) (lf 6862963500321660567580) (lf 116560313417874) (lf 116560313417874)) (node (lf 12953526425) (lf 8560009903114404757516) (lf 12953526425) (lf 12953526425)) (lf 53332690051105) (lf 70926620958785)) (node (node (lf 12684861581) (lf 8265105220901695832128) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 655396) (lf 4228243487) (lf 4228243487)) (lf 136904835916005) (lf 3522875)) (node (node (lf 15503515783) (lf 846775146974248992) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 8781442897289941483546) (lf 745551) (lf 745551)) (lf 8657936465) (lf 3473791))) (node (node (node (lf 84122371432583) (lf 864783497096069160) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390276241) (lf 74772159692808) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853203) (lf 8560280145480326545468) (lf 14832853203) (lf 14832853203)) (lf 141304224719085)) (node (node (lf 3825410057) (lf 8265105201110486532124) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 8781442889593360089100) (lf 1548349) (lf 1548349)) (lf 141302345474209) (lf 3547567)) (node (node (lf 999887088878043286) (lf 806241099449761800) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 70922862567473) (lf 108864268189756) (lf 70922862567473) (lf 70922862567473)) (lf 8255283307) (lf 3244363)) (node (node (lf 128104984289417) (lf 120958292295716) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053962173398220938) (lf 792721500716531744) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 1859795) (lf 138548129915004))) (node (node (node (lf 147337511141389) (lf 1008908580776837178) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466515) (lf 8560280116893024223240) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 999920069864292432) (lf 139103053766869) (lf 139103053766869)) (lf 115457138711704186634747966)) (node (node (lf 6862900449933387776138) (lf 8265096200508301541416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 8560289126291302236172) (lf 33538661785629) (lf 33538661785629)) (lf 64328745918501) (lf 3277083)) (node (node (lf 88521357631633) (lf 1466404) (lf 88521357631633) (lf 88521357631633)) (node (lf 9445602264933595545776) (lf 14898937936) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 130307900350637) (lf 3293533)) (node (node (lf 3288702989) (lf 1153057307581481030) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 8707854082677108604960) (lf 16040845519) (lf 16040845519)) (lf 16980549861) (lf 1144001176099864606)))) (node (node (node (node (lf 548883) (lf 1144037459983581280) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 8781280757807751200776) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 1062952873400696868) (lf 1761367) (lf 1761367)) (lf 1121531563521933496)) (node (node (lf 1728659) (lf 1008916277895102488) (lf 1728659) (lf 1728659)) (node (lf 9076653869361316282518) (lf 140746884644876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 123710025097375) (lf 70927023808609)) (node (node (lf 10537361549) (lf 1008916279237279788) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808194401697964) (lf 103364830920736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076870068535266394278) (lf 3326251)) (node (node (lf 88253503491431971867082756) (lf 15838576691) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007083520135) (lf 720660605190799386) (lf 127007083520135) (lf 127007083520135)) (lf 8657952877) (lf 3252619))) (node (node (node (lf 10134560903) (lf 109961632940060) (lf 10134560903) (lf 10134560903)) (node (lf 130854635823270) (lf 693629114774667272) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120868889) (lf 990888681219424304) (lf 8120868889) (lf 8120868889)) (lf 68727732019293)) (node (node (lf 10671562903) (lf 9150359765465805717532) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 846753699786424332) (lf 16711622809) (lf 16711622809)) (lf 53332689952801) (lf 141304359002305)) (node (node (lf 8117414157133615939724) (lf 1008923977697722454) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575599) (lf 15838576676) (lf 12953575599) (lf 12953575599)) (lf 136904835915945) (lf 3375425)) (node (node (lf 26940786647049) (lf 990890335050367008) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 8560181047596826542106) (lf 876635) (lf 876635)) (lf 8657903665) (lf 86871083409438))) (node (node (node (lf 110511187435657) (lf 1116985076229275688) (lf 110511187435657) (lf 110511187435657)) (node (lf 797232803100295312) (lf 1071931485487136776) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16846151899) (lf 1044943972181082182) (lf 16846151899) (lf 16846151899)) (lf 141304224522429)) (node (node (lf 10805780617) (lf 9371954881531346681884) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311931) (lf 891789697402585100) (lf 68723839311931) (lf 68723839311931)) (lf 140752589652128) (lf 3227913)) (node (node (lf 1318945) (lf 1112516660436992008) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 127555966140476) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040960235) (lf 3178833)) (node (node (lf 1044931881915957384) (lf 1112497971423395888) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15906611405) (lf 8707655924293503942688) (lf 15906611405) (lf 15906611405)) (lf 8389599349) (lf 810733704162213916))) (node (node (node (lf 918820095555379338) (lf 1008911879311720512) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1098981675520925874) (lf 8707908112678497615880) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9298167940976811344076) (lf 1153043558988234832) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358985951)) (node (node (lf 8043618172539877081226) (lf 9150593959243499175976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187757) (lf 8781713105571002810380) (lf 106115557187757) (lf 106115557187757)) (lf 134706081112293) (lf 3178785)) (node (node (lf 106113677893777) (lf 12617932860) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602263833815416992) (lf 17180917840) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1067481769849749676) (lf 3244383)) (node (node (lf 7315234853) (lf 140749501890640) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 9445732852826087604256) (lf 14430150867) (lf 14430150867)) (lf 16443547829) (lf 954855489308098600)))) (node (node (node (node (lf 1204359) (lf 774702708455473176) (lf 1204359) (lf 1204359)) (node (lf 129754184654988) (lf 96766150443016) (lf 129754184654988) (lf 129754184654988)) (node (lf 1108007568553951430) (lf 120952453726244) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8523833403)) (node (node (lf 14295441555) (lf 8264852999531353325596) (lf 14295441555) (lf 14295441555)) (node (lf 4362543145) (lf 693631313797922828) (lf 4362543145) (lf 4362543145)) (lf 9371954918371161194702) (lf 70927023611969)) (node (node (lf 121506572230797) (lf 9150593961442522431532) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808193998979228) (lf 122056528871456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7047274597) (lf 3391797)) (node (node (lf 88255274414894044227608580) (lf 15972810803) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1035941177416278150) (lf 792718200034066458) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7449944145) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1026906486611935260) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 6493974564656153624584) (lf 3288719401) (lf 3288719401)) (node (lf 1549304248956256280) (lf 8560280138883256778800) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 68726792364093)) (node (node (lf 10671546503) (lf 8264925057125391384604) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559963) (lf 1062926485121433612) (lf 105016045559963) (lf 105016045559963)) (lf 70925010313297) (lf 141303956119745)) (node (node (lf 52229017165847) (lf 9150621011627589025888) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819325087) (lf 108863462883376) (lf 12819325087) (lf 12819325087)) (lf 136904835670185) (lf 3522881)) (node (node (lf 57727112224777) (lf 1071955128343183392) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925325) (lf 9445777885523826507802) (lf 1925325) (lf 1925325)) (lf 111830139851395718072385586) (lf 102264246198330))) (node (node (node (lf 900812294115631238) (lf 963864887921655852) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466419) (lf 8191147077034557440008) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 8560280150977884684358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104127525053)) (node (node (lf 828750302635278472) (lf 7895981175048344272936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064438813) (lf 9445624755439914237964) (lf 33539064438813) (lf 33539064438813)) (lf 15772459235) (lf 3178765)) (node (node (lf 53328528793625) (lf 9396215820) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557105825) (lf 13288210502) (lf 106115557105825) (lf 106115557105825)) (lf 16846282987) (lf 3293521)) (node (node (lf 7181131821) (lf 1112519962461585468) (lf 7181131821) (lf 7181131821)) (node (lf 5436465223) (lf 8781496943784004911136) (lf 5436465223) (lf 5436465223)) (lf 8389566549) (lf 1008892087766876188))) (node (node (node (lf 97316510998665) (lf 1144019868133081152) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515687) (lf 84671790792716) (lf 1515687) (lf 1515687)) (node (lf 9298154428528259072156) (lf 8707908158857985982556) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140204578824415)) (node (node (lf 51129505521691) (lf 7895990184446622285868) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021037) (lf 96767358402586) (lf 139100906021037) (lf 139100906021037)) (lf 1099008067021611234) (lf 3293473)) (node (node (lf 123705863905425) (lf 13288529990) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369674953) (lf 130856648556636) (lf 15369674953) (lf 15369674953)) (lf 1957999) (lf 3408231)) (node (node (lf 33538393350181) (lf 1153042462899437660) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 8781713116566119088160) (lf 14698569875) (lf 14698569875)) (lf 974951) (lf 837764098019508268)))) (node (node (node (node (lf 89070240874630) (lf 1008889889079164952) (lf 89070240874630) (lf 89070240874630)) (node (lf 1433647) (lf 120955406614536) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 1153051255569743908) (lf 6510272597) (lf 6510272597)) (lf 16980598971)) (node (node (lf 14295670941) (lf 7084306414808068325404) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 6493974566855176880140) (lf 12416622761) (lf 12416622761)) (lf 1843297) (lf 8658067521)) (node (node (lf 14832378013) (lf 8412580087702768582708) (lf 14832378013) (lf 14832378013)) (node (lf 4362592287) (lf 140748226822176) (lf 4362592287) (lf 4362592287)) (lf 7047274537) (lf 3408183)) (node (node (lf 15503532199) (lf 17181335680) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 7305703371390492999706) (lf 13490512009) (lf 13490512009)) (lf 7449747505) (lf 3359103))) (node (node (node (lf 1188963496369373188) (lf 1008893187614048286) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362477609) (lf 8707583853505326350344) (lf 4362477609) (lf 4362477609)) (node (lf 8255152219) (lf 8781650074967428808752) (lf 8255152219) (lf 8255152219)) (lf 141304224768189)) (node (node (lf 1253401) (lf 8412580074508629049372) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261234) (lf 8117360102938608271372) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 6510223393) (lf 1157564758855778496)) (node (node (lf 122606352326811) (lf 12013600776) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325151) (lf 127555160834096) (lf 17114325151) (lf 17114325151)) (lf 1117020815994978472) (lf 3227975)) (node (node (lf 128104984289447) (lf 135801497583652) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695883) (lf 999887084515000352) (lf 1695883) (lf 1695883)) (lf 2023651) (lf 116557897359444))) (node (node (node (lf 1269899) (lf 1144008873016803372) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 8560136001704948105224) (lf 417811) (lf 417811)) (node (lf 12839366271999406669852) (lf 8707908146763358076998) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9335178535360133824700)) (node (node (lf 10404368998033204142098) (lf 7084387486198430908456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977629) (lf 8191345237617185357836) (lf 35738221977629) (lf 35738221977629)) (lf 1053968771944571042) (lf 3293453)) (node (node (lf 53330676293657) (lf 16577151002) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695665) (lf 129755660517446) (lf 141300197695665) (lf 141300197695665)) (lf 8389501029) (lf 3178845)) (node (node (lf 1342130966965354530) (lf 1112511167039520838) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449731143) (lf 999887084515360800) (lf 7449731143) (lf 7449731143)) (lf 16980582645) (lf 864777999202385950))) (node (node (node (lf 87970662154376) (lf 1144037460319125600) (lf 87970662154376) (lf 87970662154376)) (node (lf 1466535) (lf 103363488743436) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 8781695136252470034526) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099733975230)) (node (node (lf 33537319477261) (lf 9297969755648862617644) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557073053) (lf 120956614574106) (lf 106115557073053) (lf 106115557073053)) (lf 131407277777123) (lf 3227941)) (node (node (lf 8265006124671624773776) (lf 974928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15302557896) (lf 130856782774366) (lf 15302557896) (lf 15302557896)) (lf 7449927727) (lf 3342701)) (node (node (lf 59927477755949) (lf 1153049059969204328) (lf 59927477755949) (lf 59927477755949)) (node (lf 7852499029) (lf 96762392346660) (lf 7852499029) (lf 7852499029)) (lf 2023639) (lf 1116994971498381370))))))
set_option maxRecDepth 524288 in
private def p24317 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53c0a3848d0d3e055c22d8b450d661f1415e87aa88b71a1436382db8bf2328a0aac1570f9202640a7805f015e051419b87b70c2e17d406d87c706320a1c0a3847b02aa2d1433484c10f3e096c3d087ad0e5e333a0aac68505321b1a04cc15701b60264248815505b620120aacb4501b6053c1e183bf08b6335424e8155198a1f220aac14f0d2233142ff81550f8a0a643e3445b829e1f9c3f286910fc617e414c845a892302645a2815707860efc24d8cd50fc21f7c34b87e68133055c1e183bf0132126c1774099829e017466584910d0a036c0a7805f00ba020c1778ccd101e1f1c260831f025e0be4359809b01320b1c3db87c50f7e1ed414d85d31916158639882588923053c22dc05d010605521b6c7cb1009055e06d814f00ba055c24880830f8e1ab416d407d8f8e01f44044157829e0174041815685b7053c02e808318e2133a14cc2af194501f602e804f00f9056602f8331017205120abc80d0f71036e06d814f00ba020c3e181590532055c3d5429985b6026c14c42ef829e017c0a38cd682af01740a7808300be055c6668331028a02e421387c085b701740a7808301b618ac1e183b90f5a0ad623a825a8533036c02e814f01061f0c31583c3077211bc3df845b097e30ba0acc0db00ba053c04187c30f721a84406815902be05743d58cd90f59036e0a7805d0532036c66542a98d12204206dc3c301b6053c154836d06660a1c5a2862b0772017415a80f104b611dc20580830c1a1f1434387c8856b036c0a7836b099e017409580830f590aa606d8b4505520a9c0a782b519aa017404187c50f561a1c3e4848b057b10a43e042b599a2333206dc299029e017406d8cca84b7017c02e8cdb152604045d040db8d6e1ac43428cd1029e017c02e8083199a1f243e28cd319aa17d419586130b9e1304334879f0f461e843cd87990e460bbc09782bd0f5a1edc16d825b01b60ad2177c2c70c7618e42b087b305fe0bbc3d687b701ee337612d82b499a30a640a7805f00ba051c2468cd101061f043dc83310d6e05143e280af08521eaa668c14f053201741908ccb81061ee234fc05f04f209d40a2432180be332a14cc14f00ba0a645a2868b0642124404187c88643334466642998d0a334434f814f00be01740418ccd0922051c23d87c90bea184c66e83210cd21eac3cf815b05321e843d6872f025e0b1c1a64cdd8f92184c2fa805f029e051c23d805d015e051418c83370f6e3364334825b059e1eb43d1879b0e460ad466dc0f301ee2afa66cc05f015e051418c814708f61f2466785f50c2619a439787a10f3d334634f8341029e017c02e8131063e3344342808302aa203c09782c70132026c3da87bf0522177412c87310699334634f814f099d1a7e66884c10d3e2d12668ccd119af3354666c14f00ba333266acb3d19a7017c09a8af699a3053c02f805d0922051c2608083168a1a2c3e4416f82de0daa667c05f015e02640a287b5066e0cc43db8c8b0f71333604187ae99970cc41b68279028914de64c86d6855b14dc1564cc98172331e1f7841a998b017404148e98ed61e543a7480d829e017c00e8015077e05640a38495067e051447487c302be1eaa0acc7af02b21f0a0aac7af02aa1eaa38cc7930e311f2e406815f0f95330e0ce822904ea073265fc33b045131c6235880f8f5a203c3d7471b80ba29e2363c7b90f8a1a443e446a789d21732347c5b30b521674638433d867a1612335c66b0d1e1a9a135c6c70e35096612c826a8cfb17ec30c867c901f05443dc480780be017453b417388d605cc02f805d197d124602f8491028d1a9e40386a7101d1cce39987918f261e42400c5e70cb51a3e347869110010af602f814984c60af20a3c147050a05223ffc2b30ffd1cde3638736857b0cb415e4cc189aa1442398c7310e2f1e6c38b471d8c4619fa364c6c90e3a09c265fc303025d237e13185fb0c46173246ec26104dd19860f681ef158908b660281f5155908ae11582830459197622580e88b7319842dc865c913f227c46e82d311bd32f62ff80b307de106265dc5f90bc223aa3f9c26305791fbe2f4865e88571fc43f9842b0fdd239e2fc88e686df17f40d084db0a1d0dae1b7827506d532e615580d705120742477c11f081211c2037c12300dd23b608d88029017026c401c05d00dd1e9e1af8353051d1e161e8812900dd1c5611182710e261e4c390461180ba0f3403842ad855a1842335c81110161a5c40143298bea0ca433582230f4e07563c28714839f073c13b81d491d70ab430748e9815e02b424c83c3003d239e157860e91cb239447688ef083e23a2472c8e511d6108447348e5884a10ac4724cb7834a13542874cb58bc2182a383c7950e0d32ce36e8cb18f021d92386c023036e0102362c6c50e1932be06780a08e031dcc3804cad889a1732384c7970e1132ae22883c6992f009464b8064995306bc653c02d008132962a6822103b5328e2ef860c9943071c02b4c9f8556073239dc7950e75327637e87970d99326e38387950dad325619f861919290336066828e99331e543714c9783261bfe36d878f0dfd32562fd84910d5a19fa649c3e70b1132462fe819f051d323e19c8623058123d61e6837c82eb0a9c0ba80d68a47145c29188f4991b067c28741c5816610620dfc1c5037e0a3a645c29105920d3227ec4d109f9) (q (ReplayFast.packedGroup 6 0x188c19c82be8ef7140c1cb41bd837a070c147477587920df2344c5570ef519ee1f386888ccb0f9c33d42a98d320aa20cdc5f7033518160f186608be717cc30245f58bea1992333c5f50ccd0e2e1b8838a870b0dc41c2438986e20e221c3c371070d1dce18d8c8a8e93098c3e447398fca0f5c3f145cf87ca173a398c3e70e611c9e39c87268e5b1e4c3a442718f2609c2387c72d0e1d1c0e39687028dd71cb437547438f2e1d0a37ec7970df91dae3cd87868e231e8438844d38ee6134a395c7730e551d763c0875c8eb71e3c3ad473f8f1e1cfa38fc7950e3d004e3ca80128e971e543b545b78f1a16da3a4c7890b6d1d1e3c585b689a71dd426943b18e920ec23a2c74707611d0e3a283b08e431d2c1d8471f8e860ec2138c72104e11b0e38f827080271b0c00942998bf20a62190c05d06410bf61fa82fc998317f4660465d80be197265ac5f9196923ae2fc88ea996f17f465b40eb80be03aa073c05f01cd03b602f80ec81df017c07742c584c60b12161c26305851a0e2fd868281d3017c074407380ba01ca036c05d00d9183e2fc860e8c1717e430546818bf61a02288c5fd0a2114362fe850c991b17f4646450f8bfa143a0c5c265031501c602e8070838b17fc0e244178bfe105a20cc5ff083110762ff841c997714cc65d4d0187f611c23b8c7810ee133fe28085cc99fb00fc36c86cc99f70f941e34bd388922f4a09dc1c3037a04f409d828e99f3110c20883b1070e1d143cb873c99ef0ecc1dd847099eb13ac27985cc99e70e941be4cf1823e033c0c146d98f2e1b62671c0cf19c533be1ae8ce68db31b646764ce7805e339a676c1f500c933ae1d2845a99d30d44113825299c301d46704ce780620a3a671cce3014533960fa806880df0f2402e807900dd12661f3844509861262671c01700a5338602e83d100dd337e211803e8dab1cb436a4cdb838e016a66cc5e70cb1335e1d38cd58c6e1182636c02d0d3531ae06284b502c931760168a9897a7111c2e64ba9801a038a3f2c7e507ba0f7c63646698cd2158a0e4c1c9051d2e4e5c980ff18d52e4e55180f917252e4636286e88fbf1af43ef86be8dcb1e5c37246f598ba1bd2565cacb01fa040c5c94acb97ba03d45d84aa1854a0d923b2cc5d0ec9144e29f853d09aa144a54acb9115422a5407b8aca97232e44079810117512e465e980fb1721334e0dc804299a31b34667c7970db133266648062991f098c647442d885a118a666c62105dd1a7e010869e972b00b45ca4cc98db21e5c5cac6cd1533031401f4a91952203fc07a810315312a465ca810501fa2a425cacaa501f22e52663c3ef1009331625d84608583098c1604ca387de173263ac6090d751e1e3c385b68e530e9c3944c6f98de038a638c10f011a029a5dac2b3176931be00681de98d703d454b472985d6038464c87288f3f03d43cf4c678746116a62ec7810da13146062804297c704d425680c502c11b3e3a68750808b1e3c3678043808a0004021417582ea0a9c14283648f0b01743c24ba1880e100440248ef881211ba428c6dd0ec20592377c5ff19910afe13182be8dc71b8c3ca86ee857b111415e48118eb21be639686f8901f20141e3480d8bfe331a404c7f30c5120162ab85550b991f9e1a281628fcb1f8c62883e118991f8e1ed83d918b91a2626286888cf719ec24d47e18ce2161a3efc5df0cbd1f7626187cb879223ba3e4c61f057d1f1e1538364894b129423047b98e0e1de23dac0cf00a91ea61fd84628f3f0acc17546e18e5a1b823bec0cf01451dee33685868ec31e0437a474d8f2e1d8239bc0fd0962118220dc5ff08351cc622286710982126a397c10308c11c8e02f808d0cb91c7601080648dcf17fc2fd849c8d8f17fc2fd84968d630edc1d986a18a06161234fc0630dae1b643ca87970dc61b3406f80070081181e30385cc8d37008402046978f021b9a344c671093519fe31f86490b9919ae019839f072d162e114858a8cd30db43b3435586aa0d84147461784ce099400f460d896212fc5f145cf8a060e741cb44fd85662142255c7590ed20fb41d3845e8923124425584a9096231d2255c49118d612846374491895612f42598c6688d30724069805888b70f24204837a8337066c27e436d8ee61df2190c3cd00e50c6615580d685fb02d420c42f18bf60ce438e42ef8bf619fa137c26305e209ba16dc185192d0af62618474856b1d341d842ad80ca096e1f681738dc21cb43ac415f8bf218320aec5f90559056603286db008205563c786ce82a71f1434d87c281b70acc3db409984261eca03ec0db02aa1f1c0a9807d029e0c0c04c836a82a7054c0aa807d029e057c0ac809982ba01f40a786af01320bba0afc15d01b60f0c1dc82b50fb905760aa80db0f8e054c0aa807d029e1ad40acc3210f5d054e0aa807d01b6053c00d8cd502ba05640a9825b0f8e1f0c260846906d60bf4053415d99aa055403e80db02ba053c04c87c706061abc1b5415d82aa01f406d81730f8d05663d68155829e331204cc3c3077e126c0ac849680fb036c0a78155013201f41b641578f2e1dea04cc157029e026434f8155057a0174041814f00be0f0c0a383bf092e02e40a28337063211ec3e187b90f921edc0ae815f0bea185c3d687ab0cd21ea439b8cce857b1a1416d866a82ab053c02e808301b61f1c0aa809900be) (ReplayFast.packedGroup 6 0x1b7403444318412081c5fe4427884e30841018c04884f07f40fc8c0e884b10c4213888f084a2242213c429084e24ca218c92f111a10c449842958baa0a5273ec5fd0bf6160273dc4a916f939e601a83969cef0f0c14080390c2d39d667380589ce71d443bf4e719966117a737c7511cd911e621d83d90e8511ce23983b508f139b625883ec9cd703cc1008066816f02dc057805485570aac0e84e6986ae09421aec3dd082236f21a8c0cf06a20d5c1ae8d8319ce022c6aa4e6787a6200a732c0d304db09b40504d5580f63552731c54903bd398601683869b9f156410b457587a6373a2b6c56d076e15d230ec45101d5186e30d861d078d397e15780d69cbb08840ee4e5b874200cc3bd48eb87920f1a333c6bf0d7a177c47546138c26199a72cc8e90909395e2a78570894b10ec2524e55888a0f9c1e34e53804a081c0324e51840e139464b4c938ce2324a706c1011c1a1dfa341c33f0d0537462a0862b0ae11e5e6e887969c9f043422584708e670f04238434d8be61ccc1a64e4d8982125a725c4051b09392609480729c8f10346844e31841e13c47184e4588823782721c4511c83043c3cb4e3f897e38cc54c4e3d9c7605ce0b9877e8c03180429c4e3b804238e608080629c4b00847124e3787ae38d625f8c5d1c6738641f64e3180e60e0423685749c5f112c076449787ce125a716c107027e1e5a715c5f90a7138a62788d3c9c4f192c2638475078215aa712c0651c43333c710875107d9388e2a98551080e10042e64e21805a1b5c36d873b02aa00fc21383869c3f0d8c12a4e1d8a921dfc220871f0e9d386e03c88ec8eff12e41f647038e061dfa70cc6d50eb1382e1eb8e0a85b707b416d4e178c9611ba70ac6cd0d961bf439d81930a2e0e22709c6df0dae1c0439d83890a3e145c0c94e11830a064a6b7c3d70042361c6b74e0f8e7e1d4a706c17300c535be01686cd0e7a35ba367c6cf08c9382e01680630dae1b6c39d81551add38260b980649c0f11043a14e0587ae2d1a701c4d909aa007c1cc839707c60bf2700c507051d37fe1f183969bfb005c02c4dfb8a9e161a6fcc5ef11b937de0038a989beb0e9447a42c18c3e0b026f9cc9d032537c60118db29bdf10442434ded8c0624a26f5c3230e2935c61ef8d709bd3005c0524de79b0a15ba6f2c4d50b99378e227844d1b911d1639f87449a37023468d8c709bc315243a14ddf89aa06840c54d91874636426eec6710b01376e0018c5c9bb315240ed4dd781da1d240744dd58c6212ec2324295852a17ca6e9c47508e217a430d85cc9ba30cdc0764dcf80ee083c0384dcd8262058237ac6f502c1372e22a84531b9313b427a85cc9b8f068426d818a9b8b0e7c22d4dc388121e3c05180a70bde034c46e4dc189c2325a0e4c1c1039136fe1f0871e9b7b03cc2218135090e1db43b786e50e7e037c00383869b770fd420d4db987f6035625380d49b6f044c6dac08d01d936ce62e802d1a330f742088d189b630f1c0768625057d1c9e047841307f10226044800d014e09a40ca45b78e4e16da6d7c1351b5b110c06f4dab8a9a076a3cdc3df0f351c166c283c68d9306140ca41bb8d921c140dd4da9900a32aa6d3c54903ea077c64d806699a3334462e478782261e1a6d2c037051d368e0f081da9b430f3c328840b08ed367e2a78cab80be32aa6cec47701da1d2619b87489ad735ac2e64d9b836e329a67ec0c519f936662708d2a8ef70f943bd4d9780ea200a6cac54f19f5364e0fc80649b230f2c278837c99b701ec66d4d8f882236222f8c0a10be2028a6c6c4c51185362e26384749b130f7c27d83849b0f333c0324d858aa615442e64d838142028c6c0c5f111b935fe315845c9afb10441c34d7b83ce153438e8d798dc20ad26bbcbd30b9a154c1e34d7589e21e3a6b9c3cb078d35c62a687429adf0e2428f8c6c9adb153c3504d6b811e0fe26abc1f9035e355c6364d69831e09a40544d678e3a334434d4d6583ce01926b1c1ed00c935860048c968acb0f2c27684f506ee2f4c23b8565078d357e07d83fb1a45357622985cc9ab733440324d598ca22f4c1e34d5799a21c726aac1bd00a5354e32385cc9aa30f3c6a7c64b0ad53536012818500d2352e64d8ca49a9301ec6a3c0cf1a61351603c8d43841e18426a0c6d700d1188e27c838886730ce431186828d4f13bc353450f89aa143a355c6ab0cb534fe1f784189a7b153c2b74d3b8882038a06ac43b08bd033606a80cc9a4710ec6914d398dc2018a69bc7710e8134d639d86ca9a670f2c278856e9a630e7c01980549a5f1b140ed44978ce2125a696c3cd11d934ae31585629a5306140ed4d278a060e4a692c07511d9348e250845e99570f9c6554d2186f6347e2f684f69a3b32f41ca4d1b814617bc15088dc9a331b2c39d83869a2b34540ed4d1799ce014a68ac70f0569344e1e688029a230f042c04d0f80f60d8c0bd418186c601ec0c04d0d873a0dfa685c07b038e094a684c4050b99341e1b182529a0b0ebc2304d03820e1e1a677c4510cf5322e2f0852709aa13da3f2c00d03251f8e33886bc8f9300cc1cf80568f43326422080e3001e1c7a3cdc4fb07111e5e04680e88f2b0d4467747938042018a3c7c3c908120e023c6c5490e3d1e2e1ce845a8d430f9435040d184021c72064c0c901a20a3a3c4c3e507291e1e04680a28f03))) (q (ReplayFast.packedGroup 6 0x15ee2bd84849e9b085c42a4665898611143324d15801a34527a5c3ef01453d262cf8a5a9c1f383c1994f478b4630da756c1c9019a016a3f3c63701fa1182371c0f51d5a1b8c3f34f458dca36ba7a1c54307be1c7a7a0c62505853cfe285839a9e7b03d4756c2b31d593cee2588be69e7319dc2c04a418b3e290251ec4a314793cde18380a69e6b19dc3144f3387a204a423b4db5821e36d23bbc59f1571066e3b5877703353cc62c88bd09e5f19c426086be9e5b099c13080a49e57049c03640cb8196022c0514f29843e3c92076c11101d93c9e2088486817b032c04580bc8fcf04d43f34f258a9207bc6944f238b462b0c72d8f1e8763110407e83b0990b167c2d88c849e4312bc3064e01874211a470083969e3f16445634f1d8b462b0a78dc59f15dd1f9e07a87e69e3307ec2a48ebb8d8a1c0470882371a511976220865c8e07152470887030ac53676638810f07a2112c7248ebb1b39197607b845e812302bc048865c9e2f3b6c3af8e929e2b112c23b4487826a110c2434f1381ea0ec2788c08d021e028a075c44b01d53b2e2288eca9ba7374c1e34681821e1a026dbc44b1b6d3c3e25d834902c53c36765812e9e17110407d84609e130d5c18b4f07876a0f042b84f05841a21da781c5fd073536ae0c28daa9aef0f3c6bb4f01879e15ac1e0846e9df70ecc77d4eff88861c7a756c443026a038272ec26704c603b25c7cbbd01f62e3a715c7110445380e270856a9abb11546ae4573876a0f042b942a58ea63b8a05cc5ff01720a3a128c5fd1c55093e1278251054a07426dec7a704990af61e78657024a0af23d0c0fd0f4116fe2df8e028cfb0f746de42f18cfa0bc21a6c23f06990b5e0f28e5c859b0b5c1664e9d87ae1dfa713c3cf1c4d382e0108e0a9a37346c77e4d4d83ce353273bc4411d39397e2628eac875700441d54431840210c2718c27f1ced33be1e98e3089a70dd4269412180f20482447c3e5111d2ff62638bfc8a3702cc72f413f827e33ba0cdc51b033539261e88e489dfb0f341c042fd8bfe0bf277dc3bd0ae1221632b83cf041a15c2441c54d03bd21de32b856c8d3b220c43b869d11093ac61e78eb09df301ec1ab82549def326c0ef4ef58cae3bb2474c43b090d12264748488867b0cf42c04ef389aa14ac646472382261c8a778c39f06f93bbe2248dc887130f5c1c44eed8896046423b40e782160adc09e80e69dd704fc228810b01d13ba60938802855f12b420883dd090d057e157815e99430e8c6504ee7856236d2772c3e3078d337e66f83869dc70f6425183ec91f70f6447d4ee1804e2a6276fc43b08c13a8e75186da9b3b0f44094808d089636747204edd8bc6182a712c3d71c491b6636c87509ca306dc7284edb86e210ec1ee871e9c5b11447164ed987960e0276bc1550ea639b276ac02d06653b4e01686d70e760cca768c43b08c53b3e22f83d91d0332c47404e6f999e39ba766c39f06f53b2e04680ee9d930fbc20b4dbf887636fa728c1851ca13b1e36f87011c221626270878e8b0716241de85829afb0f4c0394681811a039a199c3dd1af90bc634082f106660c4a31dc6150c752a5602f805d15232a4454a434d852e14942ea86a5069909662ec82588bd717ac46e4ec5824a1792759c05f1d653b0e30a8cdc866b0cd42c34d558282050c6aa4ec18fee090c3db4ba9877214b4293837c83bb1c1c64c81dd03b20ebc5d445e58c9e11d2151c5e505453afe0b3817109350a8e151860e9d7b0a8c2f288dc9d770c1c23b4eb98c9a15c275bc0251d6b07b4156403d82aa00f2759c3350fe53ac632b85709d5f178c4734ead8cea050c24d4e5d88820acc74e8b911cb937be21d8dee9d5704040334ea983fa04140334ca5830a32926c9c0251b25195632a85cc8bbb09642ee85d908c53a9e08788029d4b0d140818c6a9cbb153472e4ea382aa31423d0c2b30a9a1e821b7c01906de0e5a6cdc0231b353a8601983968a1b13542864d638ea2333c6b14e9f804a358a653c31d0e291ba60168ca71a6a1e6a1d6c11d03050eae1d5800f075a3a7415986e90d8a077a090c121041601b274ec2b301fa038a74dc1030fcd3a6604580cb01493a5e65980669d2b153c1e78e55199a0f1a1d8c54903e60acc1d887210d2e1b14071800d1cc53a4e08184a708763352748c4bd07d93a3e1d1837c871300b41c44e8d84020192745cbd308dd3a262308d399a721da204ac09507f13a1e73880688a6f14dc0314e858c9a15b270bc4450982385a6f5ce7100cd36966f581de806b00d46d24e83879a0dea704c3ed03c23822740c75507d938ce1ec83ec9a4f0f9469342a7854e0da26ffc28504ea035a419c83b106210844194de99c6600fa644c70703b131261e4838092170f5c481c4bf07d923ee25783ec80a737a402948a98b3e3222022c0450db52296101806885cf0f44096807285c7106c6ff8418812f025c00f42d785c60b9c16b891a85bf0b7c16688a5059222a2166c2df059a0b4c47d490183ea07c462448f987b212a41f642df914e23e416f8900859f0b3c48588ff0592240a167c2cf12020b5447d42cf859e0b8447c473583aa1cd2058c1b711c902b605880ad003d39fe08f8409014d30860168974981f098413380a697fb0494327847292671a5c3aa44e989d22f4a498c0b5003d224627f8584911f14241cd488d8d2e) (q (ReplayFast.packedGroup 6 0x16cc2cf85b102aa26ec4db89b10ea6153c1ce856b1352192c1eb8e6d135d012e27088f5079a3b8402e80ef0b9216f413f82731fd23a3c024804b1362144430781b1109e1464426471f8b5603ba34bc4091cb9188e1d784628b8b0b5473140ef92d6258c34b8991181e03bc4aa807712ce17143a887090c22082c4b78fbd03c225741598f768b8b17242e585bd0b8a3f944858f9a81df17242e585bd0b8a303c7f28f9b07ae0dc44c8827d0502098c1338fed0e7a3fac36f86d70d8a259c2d38591133e26642a48f250e3e087c21c8fef12ba017c07786170296009c33886230b053fbe13e828101b2051477f8441130e1cc44c14feb9fd626427f6c991199e3fae72989669fcb3f944c84fe980ba1dca7f2c5910b46266472d898a981f26442e58281127e303c4aa85a31316259c2d38591133e26647f2839d1a4e1064281802319fa19c436685830e123ca27f2c27f050200e4770c05d0c2d33f677085ce981f24fc60780271842168c4c585cf0b222662607c02119f91d9603b87848d2f258c4b587651fca255434b8c0e9fcf1024796469781e6259c01281ed00c61b7c36e8ccf0ea21b1434b84bf07da0f6c7d389990566153c442896e981f03cc06c85c90b8a16f42e58983097211047f383fb181e04bc1068fe9127e259c0128063199e0f2c766875107da0f5c7cd4fe9897203cc13182611c761b743b08cb11e1618ac187834102ca02fc7964fe79fce37aa7f2c76512c6098c7f28db712b93f967f2893f12ba260c4aa805f0ee625d41eb877f0ea2333c7558fe783da259a7f2c95d130625541e58e3d07b60f644cc8d9f130d1d964b1896b0aea083c1e9805d0642185c07880271fca0e9c1ed83d9127e26644c3854f12ce34cc72a8e571316260c315870d09721d942304fe58aea083c19080f1021e25747f2812913053f96139828109721dfc22087510e9a117c1fd80d71e59202e03b83a3038e3a0c405805a86f30f2c1ce83789c6b0f5c71a4cc9879e365229bc0210a6e03cc0038cc89fc7096c3c94e5d8252303a3b9c0330c2d158614882c9859215843b941198232397231dc027003d012602486168bb3176431d4fe181ae02827efc2111af939762258e5c928f251c2cf89529fbb028c15080a69fb703147ecc1b7008534ae2708d2b08dd1bd637a80429f83138415dc3fb06fd03b604682bb01d935e60818fc09a03110c29b83e100c6003c6bc44ef801611e2246c445081e1234680843289d313bc2744fd383d634a26d5c02303d6317436686cb0e121cec7e98daa9f470f2c2788381080a3e8a7ebc3cb0256195c22d84090f1e15947eac3bb08ed33460108cd119d93f4e2bf83889fa307c40344e35804238d2780c64b1e013bbe2238eee9f9f38840324fcd856203ba1bcc4f106f121de10684f110ed3f1e0f58fc68dd3008c3744fcb811a03b27e4c19505aa220a7e3c2b311053f1622080f719891ba60db86e89f870dc421d87458e8a3b527dfc0231f7d3f0631b84649f7f31741038d5a9ac700946b188f89f7b043c6894fbb804a3ee66b1890a9f6f13847084fb5999e1d4447d4fb38b22317e2cb8c5e9f5703e44524baf8b2e2eba452c025114924562658878920715e41c248fd9206019246cc8fd11b2063448a40b381661072441c1851105240e66789029e57082c795476f83de3842243c411026a121c22180f50eda1dbc372873f1f56037a7b9c1f31ee53ec60f58ac89f5f07ac5a44fa1895a0d725c7c101171d3dee0578d82981b07b40f88c0c8cab08347bd46458c8a19524ebcfa1162a03fc5a549c78bfa17ec2c189d681c3100c04780a281bb269408089c6801b0374070800d075e077a15bc305014903ae09e82b701d53eb62d68b8a9f57001c1994f878c96131c780427783e23e1a117c277045d3ea60f88b489b430acc7d3422f84ea08ba6b5c3cf1b4211dc3208d6a9f4f0e9c1d48c6e9f4b071c1068ef89f4708342b686531bcd3e860808105161d3e7e08e835703053e7631984a49f3725d44bc85cc9c430f5c7104f99841a3a127cbc3c108ed3e561ed8b7e99c701ec67149038ea2240a7c9c63308c93e460468f8f820e02827c6c2f3014d3e2e1d083949f1307b45e04f8783da29127c2c1ed16593e0e0f68b2e9f03147c7084f7f8b222c72147c225051d3df62fe85f90a793dee1ac8254851f089c1474f79836e38425f7c41117dd1d263918db70e923c527bbc1851cc53dd607c8f738566398c00680dc9a170d64126473586c6342a1a7c31d03320a5c1118735069d2ec608280f91761170e22b83c685df140c6938e790b020cf420c85c305dd253e0198398929b253c4a6828e9ee300d420a839a9edf17ec2c14f6d8876117225bc4b71e15338e08f8ce29ed7033c66d4f699daa2dc27b3ced516cd3d962fc85fb0d7d3d8e0fa871c9ec3060c057817e8ef70f94281877b1cf23d5c0df4f5f89c2158a7aec59116ed3d6e7168af49eb3140c649477b87ca140c3bd853d1cf200dc304828f1eaf089c33985829a830acc07c81dd1a813d562208af4998b18c46624f538896046423a4cdf805a337a78ac1131e293d2e10f8d289d333d2c20c4d69801235a2065c4170b760fbc0658e99023a2372022c1af008a364a7a8c4ad1e4d3b7e2538ede9e9f0acc0ee410d842e2162075c10d01d511ce08f84728a6f03cc29b80f31b5d) (ReplayFast.packedGroup 6 0xb7448e494f80660e7c6988057197a3bcc4a7496f804632a2169c3cb05a5259e1cf803300b1258e0d7895d83722cb23f6c3c90fd91f8e1e787e28bb30b542ec495b8b5632124a9c14f1e4125360878d1a92970dc46b8494783c632923cbc08d0f2d1c9e22687268ccb050c33240bd805e02f205ac0b51b75251602389aa928700e44f6493f80be36c2044c003011100f60d780211b26325c36d8009007924f625a8dea9273101467a492d879a0174019807719421ff2495c07b1941075e03180670882000c3a181d701c524a60988e40892f19c424b83e71a21248e1ee802d066712a4199491f80663802485c3711e8524262d18b4e920b13e42c148eb9de20dfc1d98d1c90170f3440548d58a120c3245fc64b1e0e1f8a45ec39d0ef522ee1eb8de889ef171c27b48b9867a08a244fc581067a3332444c21d121d188e1be84e106f6158c1fd862290eb32d476e838090e339e469f4847819e04740bd4431820a2292213c431084d172e14085cb083104261e98108908710246ce40ed88aa03b23fecef1073e00cc2df863a8ff72f4c6b543339c1e0fb2157c3331a6e0aba3f6c08d022610246e18387870e3bb23f1c64b1b1504260848d968fc3138477e45699dfa0c842b484768fbb3bf42b583fb1afd135e1be837b0bda135c27b47b78aa60ef40198ecd05a60fbc1ca40dd8ade03742b5461d9e1a1872387c45100be3b92377c4450fb91bae10882e68da7388c47546b187c61aa601983971de6015a352c15905691a8e66782568d2b13143f14693889a113c1e083e70ce2395c2b785810c8e3792346cba104f91a1e2c08587034a0cbc114463b9de2347c76645f781f61e4a2a8c3db1cd9146610f8f4e8a230f3c70b44db8342136c28844d180ce1b7c36e836d196212de6828562870f04ac0468f8d1b6d0d3e2048ce285bf046c03a8d128197032c20e419b8bee13440cd42cd85be0b341a788b9059622ea1a7c2dd05a222f218ac315069e24a434a8938869f1a4c354892c862b1a94351868d12550c3e3438874861b154426f42d39b923bc213fc445092e1bbc398427d87923952132c3cf0c96395a131c11b0109095e07d806282e30f5c71e41598dd61c3c637403f807e259a055c3c1026219ea01fc03f02e224fa01fc0390b2226640c285a7133e098c4c58549127a0094103823104ae0a0472986df0dae1b6c362873b02aa34a40ef821f0646099413e8c2112ea05641c3803f036606ac055871484fb0e7469385030d62160c1bd86711a7d09961ec83d7130e3d644ba42638b4600e20b8c04704ce098473f8983004a00e410380cf04c605c4050895d07f603c42208069096239c2131c26104ce033c7c7423987ce1f820e9c54f079e39520b8c0cf1e59046603a83d311d903be15981d881af0f3470d404b83520b6a01cc0ef132200e449f8d910a3225aa01cc96b04fe0a0401d804b12aa3b8401c810b0a31012e01d896b04fe09cc132826700c2012c04080d70216262c0e981b90f6218ec6b3410b8796042a06bc03b1842012c6b38e2501ae2732077c99112ce011c6a2895504ca099c01281ed030a019436d86dd02aa32c4077896f02e2007c01381191b2200cc4c5897507ae384a0b8c02503da019436f86c50462053c131805f12ba0acc07c8d410fee1f4444187b7048e09240b887ed0ff61ff4354834e823324fc1e5827f0502009c01c870d1316042e278839d06f903be023826304c208341ab80ef061e0c344c1862b0c9a042c4cf84b712b903be13182610cae049418a40dd8c9a084a025c1e703da26f2024c1af18d9011e077804b04fa01244b180ef0b66167c2d88047140627fc2a786a113ca0f5c08c89f702e6037208cc45910e1011e07785b10092193402383cf0232153c2b584f1131504660248047023203bc2cf88890da6258c4d180f300ce1b6c0aa85b10b3e27f41188d9105a631444a340478092193407785b10b3e222413e8963008e08c413f8273113e27f44fa81011b2213c404382d3039615b4421882504720bfc423489f81de16c413e854f113e0f541ec83d70b0e19c44fc86a113b9227e06e8ccf0ea2258c3bf898281bb222436980dd01dd2226023895481bb019c6c980dc90e327fc4fb865710c509f6077827f046209f41144863879613c42b5471f87fa1cb2024c0ef0462011c109896f01de011c4b186d3046209f41398365068a332c4298049010d1b4e02380ef0da6078c4ad46d383ce03ba024c0491209012e2d58990808f012c1e68ee10da6098413381271dd2011c05046d3809609cc140826104ce049c7f045bd824e0c82025c04b0e3e2642169c953035e272a06bc94b035e2702025c0ef009608c413e827306ca25bc077834503ca0b4c06b8d910b62272206bc0ef068a09cc140826104ce251406b80c51112206403580a085a703bc0f2823104fe09f4139828104c6098436981cb0b7a218c0d881af129a13c4438891f1212248c169806b117d218e131826111aa227c03588468b7b08c413080850b791b4e6c885188b7b211c0c688628a3316c44c5404b81de269c28c89a503ee15244da804b0b7a3b8401380ef035e008c02085c9993a384228cc9a5134e03bc0fb871f136a14642dec9431b2216c44d8451980963b8401380ef035e008c0208ebb0da5012e7708027079a03bc27088f50096250c0d780230082)))) (q (q (ReplayFast.packedGroup 6 0xbce71782f31ea51a2e34586911101385e1cf87b70e1d384e089844b011a375c3cb87230f0a0f4449f8475091e05b46578f7b02951d261e78ef50e91069e14f8df8834306840d3801e8523258c61e81b9036e300a12cc29104b1383e1ad86c09c0703fc10480669c030f6c5a94127824e2d3a6f4c27b1bf137465658b48822b04547ef46ab8c32177c35545fb8bf217ec35d435184422ce212cc2e104b10986130835085030a046e845e5824a17926f2c20d1d7130862608c2085b30b9416c46b587ba3d420c8c6b50321374e1e58e2893eb0f944fa47dd87a61f72177c3e505dd1ede1db87b68d270ed43494dd184f23dc25c7c1f51ee9144e7be8512925b083c49648bf879e22fa2b4c3c90ad109fe260827e86d311645c742ed82063c3a14ec29d065a0bb41b44dc382ee133a6dec2b3001936ee7018e108b1717f4143828b0bf6162a6d8c5ab171536762cb8b8c9b2f1b847e8470383de1c0a382c3cb0e09362e0de8dbc9aff00cc7c544d7876e135a6b8c05f089633226a0c4ad090d34de20c870f0835349e2d68b449a3f069466085809a3b0f9c2c04d0599520f2c1be4bc7844e08e255bc39d1a4d143630f865e866f2f242588bc6858314a428640e581ca0cdc1604365853a0bec1b24a33803602820d2c581034a161a467c025040601923f5c3cb0fd5136e1e5837a863b136c00f41bb863a066414b81ba901f153c2c0460589763e4a205c4030816203a116c22d119e181455b4773928e28ca2f2c4c70bc916fe68287e287870ae418843bb87923b3420084071de200cc1cf83bb0786112466587730b7e173265accb51dba312268dc35b0d2934461e483a31d1e0dec27584f308022f4c32284749a0b13a47134ce98b362d12671c06519b3333c3a888f8999b2f4c6e94ccb8bfe17f41c945739dde15ca01ec1f90079006626f8019072d32be13c82750295253e32b894e856f0adc0514387879210241c34ca99bc62342652c445098209fc2374c9d8b622c62642c5a316312a864ba8aa098df0f4c0878ea717de0212636c11504160c82162c2c5062130862228ec4981f1d343a18dd108c12fbe1078d7c97b7008c71b4bb788a203a25d0c4a308763b3a5c8c1c700f633a40174a038226112c3918797029527fe01983a100b127f60468dd693f322f45aa49f79c463542350c8c50d41124e1f9849308ad27d601b850b072d27b62c4819293cb1d44384894693bb12c415649cd86b21aea4e5c20f1c9127262a78884938300946ad8d9a937b17a4725455d888203ec258837107da1d44667874d0e86019c2ae8f0a93770f2c76c87270e0926de31b8e88936b169c2d189b1963e22f458c49af83ce0ab2498c5ab1635240e2a784cb0472133a17cc825047e20b20afc5e302bd02ee05d893085830be4160457b83d6220a066c3fb0fc1015620883af075212a402a80578ee215ea02ac41107521d04481402f80aa00c40178eac80ab015402b81c1019926ae1b18694935310ec2518e88934f138400249a589623a224d1c6710fbd1ea631587a8933f25ac01fc955007e25f24aac97d008e035c4aa499987463daa4c8c10f0641099e185818284c309841338cae918b0e7469383b70aae0dec1be83ef19e91c1627a87049143231429288a0931711447e5494f89063ac20f1c1e303ce07b4600422d83d208b249dc1f51f11233e0f3822c91930ee41e18476918f281c56181b71559078e55f81e3156901b610a806c91330f4c2b5489787663f5244ac3b9078611c2306c4a90c19215e59a810501fa2a4a428c1f11a8120ee01b83e51e7d17561da8db48a47041407d8af885430a842f54483876e3e5a240c5f90bf61ae2164c2c90a46175449d447f841218dc268447d88fa11fc4638483119d11fe240847f119111f644b889508fa226241cc02105591ac6358894e906f087442b4833804a0ab2216c441085a3c2a418c4b30c623c2a252c631094917ce2d18b508ba711141e8805d02521e3c204856908e23ccc260861b19b117460fa82ac8a3b182c65a85df0ad50e3671d810110a10a5641d82950ba220da14ac83b052a209429285d2852b20ec2f98829052a145428e882f1072067c660838d06ee20ca2f9c29f131626442e9c5f30ba620c41bb882e932314744178839033e33041cf81d08ba3174429085f2931714542f985d1106e14d4417473389623a0423246cf8c96218a235c4b90d9e1dfa181c3b70e65065e5f78bda832311ac18185b8800b065c002819092bb262c600895d1491262e4c58c37035e299a4c5c1b1036e2952479c2b31e7a06145c88e62890f0f7424345c7895a110c157c13507ba3c9c157876d000e3d1226cc40d1df9062e26c818a8b83171c2e08456896f1d340ab84b691e3008c7bc47b98a9206142b187b903bd170e1ee8fc289bb062c2e385c109ba170a2eac51f11e50b26292851d0a4223c214dc29b0baa0b221c8c2fd003e0e4405d841c930f2d541598bb69307049c7ef4975850609d40e547059bc61c1248ec1590ed1246e07e891985662272489c207055923462a783e71ae51d5e3ab8e6c917703dc5f147f587963b323f5cdc906f91fa61dd85648cc300846d942e9805a22ea13ec80504f90b7622a845319e90b6617482d9123508ee46889190906244a116c661045908ce16e823b04661faa16ec7e9046e1fd2165c2cb05ca) (q (ReplayFast.packedGroup 6 0x5d60cb8a491802302c06284bf068a18045cd8d9f09963064764841110f6249c0ba88928c0303d43cf81650e561bda08ac197146a04543008d9115d6167c5614601946a0f5c5568bdb0efe281c4f28a0e822b065c08a8d91165a2cfc1eb877f0ea21c244a384379b222e1208ac19707ae1dfc3a88709022a2cb45ed8a71128e296208ac197022a10dc5ed8a16886f065c1eb877f0ea21c243a68be509e23b641fd8c6f097219743b94115832e0f5c3bf87510e9a12e408a84f11db20fec32e8c6f172d04560cb83d70efe1d6437c87510e9a12e42788ed907f6197421b8a2b0c02045452246018cba28ac0818e9b0fd2117a21bc3d70efe12e43a9875b02aa1d3c39d80c50712010c21b84f903521802302c1030c0928d65208a351b222ae251ac983146a2c4461d8a551b562cd2588c4bf07ae0fb43a9815512de2c42186c4ff06192ae663c859f186d2ab655c859f15592fc621c843b11a230f45f28a6c94cf2cb4533895d186e311c011896f03ee1b3437e852b1c212fb61f38e7d195a0f1a5f3c62b08d52f9674e8e1912dd2f4627c8ddc85433c441508c7095272a4c220894a963f1e8457b4b1194d6167c52a4a41957e167c5714a359836167c600493b89623ad20cbc1971621082e28b8f80832f24ec5e8893b0416065c53c8a411632153c1eb8b0b004a28d44428b0f04060ab42d68b1f11de354251ac02503da28d25e8cb190b462c6a321c20d0c86395a5e4c1ed17830f5c4ee4a41963a28fe2cb8b1892772f2449d8a40947712a4156493b9b2224ec6338b0b004a28d61eb89dd1629139e6c88b1a832f2c3464e85ab032e28d46ba84e7147d28d652081e7032e28d46c884e78746139a51ac3d7146a28ec258883289cf29040f384e707ae2f0401282ad0b6612c42548bf917ce2fb45e7c3c90c3309fc1bd44e789ce3cc42d584e7832e18642734bcb8d9e2f42555c67109952aa610f88509483082c53c49318a821a92105caa90f0a082a1d8c2b11b69082e5548b11162a0dc41eb86111262350c1058b1b161e0ec45554931961a24c45868a411791101e20384f31df92aa655480771793065c5094bc388b614a41d24aa995522c325dcc27f08e12aa604289311483364464e42d785ae11041d58d14946f372467949618c4e0b0a448c3ab0761186630c859f179e3644367c597179918665e88bf71b223352273ca41146d0a962d18b2c833713844784197854a168c58c82a51616008c58881970d9e29e20cbc047032e139c0cd85298f0a1e3c724845b0a52090c7b786188337065c27382a516162c440cd85bd841616f20cdc57707ae2c544b0819b161d0b9e10582e689cf3dfc152419b9cda07bc011802d07ae0dc43a8874f0ea63784626873b02aa10f421f84e70712066c020465980461962356c1ed1add0a961528b0b1622008c53c865983da3f3a30cc20b19de0f4409487850f1e116c204824309e613ac294858311222f4c23b86190d5a1962152c2a515522c6a448c471060633dc4488bd29553272c0cb42a595522c2c0cb8b1107ae0a945f88be71b361ba4365815517ee1cec3a985ad071239841f68ee317f213e4207849f092e2fb2152c3cd00ba083c5dc8d3d162a011c58c89651b3632a40aa82a5162d2ee658c86e916392aae7de8af29553065c58d820f09e234cc77e856d0bd2011c4b28e4a954f083c6e94a9d8b4616445f949b9874a3a0a482c6711a3d1fa609884391c811b3e7108e52832f2c340cb89308aff1114726457980760cde0428784832f2c3458583371622355c4b786cd0e12065c4a38aa90a9e16cc2d88aab0d9e2a9a0cbc05d16220f5c585896f0d961cec73083370b62167c2d985790a9e074c0cb84f11daa2faa0cbcd51032d15e60238d2109e23bf44dc89f717f515a622d840902521e3c3f48568866f15e458883d70afe2a745e48bcf0b222f442d38b45066e0fb42a483710ea21d3c38484790e763c945e58389043e19c44824a9f830a07bc2a48da51e492a761eb896f02aa1d4c2d58f3b07d915fe5dc89310af32c442bc857f17ca2f0c54f802307ae0cdc75a457f97722c442bc8be50afe2a742d88b2c953b2fd40108a9c97eb374c0f083d713ba2a722bfcbf5004215fa5fac3d70afe079c4ee4be5954a2f245dec02103ce3f3a2bfc59f155115e658885790a9e2ef45f2857f17ea2f346cd86cb02aa1cec3a985ad07123b8c5a284f917d22f2a5fac96f0b621b2c0aa873b0ea616cc1c48ee317ea13e45f58be98ce234722bfcb11177a2f242bc857f17cb153c02e83d709e22c545e183371cda1d443a7874d0e761f7476a843911a22f2a5dec57916222ef459685b117712ef62a7805d07ae13c45de84b11cda1d443a7874d0e761f7476a843911a22efa5e1c3d71c4d15fe2d88be48af32c445e183d717d238a42cf8e6d0ea21d3c384873b0712260c2bf85791fa62cd2714c3d717a2389e76b896e9a432f4466ac5b117e52f0e5e1859f17712fa65f4859f179132be70c8ee29947041466a4c4d8a9206140ab86fd0e1217162b185c5032926f64de856c8a571384679425f80fe209a12ec08d003d004e12e825f0025067e0cf852b198123be24f85590072192c27684f509020f3c5e988ee910334841be426f8bda328a0a5c1291c92112c074c08d1b6a03a43cb814b195e02bc2f8826f01411a4662584a11899) (ReplayFast.packedGroup 6 0x1841c18515015e035c09346c788821b1a37bc3fb12991b1e31b8736851b0f9c146412780c20e0c28a80af024e1b1c2d58a168d8f0f5c1b885ab1cda1d443a7873b1daa2cf47168e4515ed180622783c6890701841c18515015e1b1c37b84831a4a0f4c5c444838dee1b1c241860114e51bde03083830a2a02bc06b80610706145405786f70d8e34941e982988def1b1c24186011e911b1e363806107061454373c0d7015d1b1e2c886c68907120c2c880610706145405784831a5a01e4363c5ab16851a0661f8e2d174d120e2418061070614540578d2d00f20a645c4460180c20e0c28a80af02362fbc2418a270b3e285a241c06107061454057811b17de0f5c1b884830b3e2cec736854d0ea211e47038b3d1c5a2bda241cb4316620f5c4b781550ea639b45bb44078b662a3a146c44f0aae0f1a143c59115c503360668d788423167c59f415795de084450740af82ae2a240cb80af02ae29ec5ed8c67140905161468287028a1b9a108cd9115d5055e0578211080e055c1e883d7032e12fc1f6874f0e96120c6338b7b0d6a2c0c08b84370ad316ac59f4483832e12fc1eb83ed0e9e1d2c2418bdb02ae288435a814b1421120e0ab8197165a319c25f83d707da1d3c39d8a151daa2caa236c05d0ad1101e2038b8302ae065c3758b7b169e35040a58b02880f065c0ab840717b611b46338a2488db153c55384f11b22218c0428efd08da344a203cb2d097e2cac2038433942a364459744078822031476a87410eba1dc421986b507f631242788843173909f617385d282af0f4402e8e5504fa065c1eb84bf07da1d440ab854102523924204878f090607846cc427d80ba074c5c18047080e16cc29483e700ba074c4ea827c880f102c26083e700ba074c500827d880e09f42008445025239242e9808f1e6e3cca205c3e7088a1b1c1e8805d1caa04a420583028af31ad458245678a9e353a21bc07710050e26297833d03910c6e1078b2e842302bc1088591032e2cc45ed8a2718ce2e12108c211015d0a2e5968d91149d0846108828b06362e24512878500ee0a662cf8b4085172cbc108c29904223924107831b0712083c023828b1aea167c52c428b8c9629c4145886284233924107821107130e246c88b3e8713167c21b421187123924107821106d6065c5138a29142e02141158a1904420d24430428b841e159c1458df487130e2472441cb89e2072a1c4c20f0af10a66724820f1662167c590428b9dfa072e711827b0516072c1284191840a18dc08184b682b716ac78f40af815e056c54481970c020e24057815b05320e8c34085ab14fa071c53e83d70efe1d443848a7b097207bc792821f0dee0b1c31b810304362444455890f0322093237bc1ef0a920f5c3bf87510e1206140ef82b106e2378421c8fcb14fd1a061eb8371032e387453b4299832e02bc0ad82988c0302bc0ad8a84871302bc0ad8a8a85bb15240f982f682b70b740cb838902b61a0437b872f0b56180459f472f87ae0dc42d58b03167e110403b8f131e562d3a37bc3cd032e12e402383a31d1e3a0c37b85ab03de152417b872f18da25b4334472f90162cd237bc3a31d060fec25c83d706e216ac4058af7088219743c6875e8d032cb42d5880b1641180603b8fbc85bb0e240ad8b8305ba202c5a042dd832e0e8c74183cd1d1e011c4ca83fb09720f5c2028cf50efe1d443ac874d0df2197458282dd01da18045a84669880a03b467a460192523a6a23ec59f171103a607483208713056c5b98b750b56202c59d431b97b6065a009c013153d0c063a883fb0fc212da17bc637079a3a0c1be83fb09c219a46bc415b832e056c17b8301032e0f5c50a831b1ce50d3631b872e86371c241eb8371030a07bc2a48de11cc6381c21c82b11b6a2842180c19702b6289417bcbdb05ee0c042c88e9d079a1d3c39d875107ae0dc45988ed516560f9c2a48de11c0e10e457a8c6d0633043c04683078f2e24fa180c5ab16410bde5ed8b2e82b7065c3008b2882a33bf426c8d08824f16ac59d40af815e049c2ba8150824f02bc093815b032e0a665028bdb14f5056e0cb84b907ae0a6459683a50efe1d443a68e8307f619745ed815a8533083c1eb819709e20c8476c856d01e20fec5f341758882303a0adcc6f1461049e0578a8516e6011c107898509e234cc4de8ed8822b0f9c30d8bec815f065c08a8175024e02bc0a8cd91151102be0578b2d17b62832057c0870972153c6e9886307120b1c326830705ee0c0418584cf10ca21bc433883502b60c6c0a8881f107e02bc14c831910fa0d3442443898426374a093c3891b2211f416381271fbd11f659f8197169e0f5c3bf87590df21d443a684b91d3604c40cb810307a6017425c80470dee2c0c6cf894d021e1a042658b7b1d921e0423e46f7931a350432e8b7b07f632a476c438980ba065c25c83d707122cb41d28bf11d061dfc1fd87510ea61d340aa898308be040c59a896f14bd0e2602e81970972153c1eb877f0ea21d342788dd310c61f7476c82110c5610e421d83fb11a211ac0818b4c82eb04542a7819702ea2b8455a8abf1b22282c011896f1b661b2c56f873b0b660f9c1c48bd115c905d60ba8d9116e505d602e8197008e05d44f981cf12ba0e9468284bf0996238a0bac3d30a9e218c2788dd30c563bf40f0821102ea065c300cbdb143d))) (q (q (ReplayFast.packedGroup 6 0x35d4539486183f2355c01283d70b560ab42588a6b1b2231ea145c15701ca167c145477792462ca44308b2a851716ac60e8bbd0515055e0ab80e50b3e1dda43dc4c70c9621ec7648417088e11ba3bbc12715d616ac6ba8aee82af1ddc07281271482049c1eb84b107da1d443a9870902aa25bc2d5894702ad241602a83d709620fb43a783711b7d1dde07281270eed1c8e4fb85108c33049c52d822d1c4913f60fa8eaa88eb0e0c71a89230bee065c6018e2d172d039623a80e507ae0e0c5908b3f004a13f471288ab055a285c59e84bd09620e8c5a28bcf167513f60f082071ba62d0223ac0e507ae0e0c27e83c908ea1c8c0128d9303f2333c3a888ab1d2216ac30c8b7b170e2e0c3b9c64b194918661e48d9107462e2c30c8b7c8e47319c59644758e46355c6c986db02aa16ac2d9877308ea28a4471c54f1aa11c8e5968a15004216ac7108b2f0e461c7227ec3d709fa00946ab8d9303f2333c3a888e3120a27745b9490587ae36442d582ad09622dd2471c3d71cda287a455c3d7147513f61eb8b2d165212c41f68751199e13f45958861142a36442d58b2e90c30e0c71a85f71eb6065a27ec923066628540008d911d1a2cba072c12701ca29f2203c3330dde2b02072c12715120e0c07280ae83ef191c2b540e5824e101c09388ab150a0f2453d8383098e2184543844504fe04fc3988c21194a14442388a77043a07dc53f80e502ce13f2430c127082221841eb896f1a6a3982455c12714f60f5c25883ed0ea605544b78861940a36442d58a8a8fbb00844d747338dde065a391c1e11ba51b9e2a782388be70ed42268cf51d1d15e632b8e568ad313045dc45419a3225ba23aca2509e2288a205c40f0afd0c6e2cb8b4285e70a344d1417587f61cca0b4c4b9032d049e093831b02d20b9c709416982ea049c18d86e70e46023422581290f0a0f440b4816d014211d41798dd6863701841c1831b081617ca199c3d70665102e2b4899f024e01bc18d854115ee15242d38b45098e15e459e840b0f4316445a14579805a0f5c1b88cf8863715040938e4903c201841c1857902ea02bc18d87dd0f1d05d62a08579024e05d42b4878f09c20e0c72481e100c2301439780ae8af315a40ba812700de2d022a0c5410af21b9e03083830be7168c05745418ad205d409387850a8201dc5a045798ad2049c670806f142d15a62d58569007608c40938785010a15a40ba81270dde2df4016803b046234643b945698af20e0c0938ce100c215a22bcc5ab0a8328940bac127025215645f780390a8205d44df846c82eb049c2ac803902ea150437385f30af239240f0802d0e1a06dc01183d711551b9e0948bef13a611b22f9c1270ab200e409486eb0f0a116c204878f08da013c6f480a88af304a45f7894908d915061c180610a8215a62d880ae8a8305d4093838319c233aa157c597167d077650b85b1144505d66ba8127855e1b9c0ba81270aea2182093c2af0dce05d443082af0b7a049c37381751696287c4c28383079a386c0cb8cf300c2255402e8c6f16522bfc6cd86e90d9a2ddc3728ca91e7a2dc20bac3d7070605d42ba80771e560b7c3088d131f7a065c0f080f10efe1d443a785f30e961d3425c83d706e2168c58285790882381c3d082b316fa11842a08b8903ba18cc10f8239171505d60ba83d707060f3470d81970efe1d4c0aa85a3144a366c597417587ae0e0c1e68e1b032e1dfc3a9815513062fbc10780f1021e05d45918d9b143105d61eb877f0ea21d4c0aa84b906e205d46cd856915e905d60ba8a108dcf0abc03083830dcd224e0f588f0855f0abc3f4889290c3168c5ba47dd89c21cbe016870d0d9a1bf447845698dca376c73b42af8ad20abc3cf41f783f607dc5a842af8ad2049c1eb83830ab200e439782df032e12e43bf87510e9e21843ee810f13062cd43a684b90ab200e41eb82af163e2d0a3eec983166a1c243a68b21055e2d0c3d0894b0af62bdc21c8ee6855f260c59a810307a61f7459a8103055e2bda3eecd9f129a36e459e42af8a9e25b402e8441055e1f746548b3c90c316c42b4472f8ab200e44c183d300ba0f5c1c18cf310c2065c3bf87510dca1cbc08785b1166a238c4df8b970b2e301c6548f3d1805238e1eb877f0ea605543a8874d09720e0c6cd8a2d0cba0fec4dc486187ae046c6be81e10b622c8450b802d10c122ae0c28e148ad3049c0308383015e2cb44558569170522ae08d838307a635f46928b3f03c233cc51181af030a13840118df312dd224e0938061070602bc1e68e1b186e224c2d58c76912701841c180af079a386c09382df1306299a433c3cd00ba0e040a883fb0aaa117c21c83c690c30614011870d036e385240fcb751007168c5b947e98b622cea3f0cb511cee2c123cfc5b10b462d0239bc3e712091cbe5f780851ccd049e03083830a2a02bc16f80610706145405780d7024d120e07e8f4e824f1cbc1eb8e6d079a049c01c848300ba2dd450f87370a9e260c27886cb10c6136439d875d1ed11cbe24181270ea6055439b8751007201841c18515015e046c1eb83710ee6260c3974773968228944b78b2e8e5f0c841e6874d00ba08542a784f110c613643ae84b10fba0ebc21c89fd0e5d1d761f3828d022a196c27f8ddc8e6f287c59d896f1651049e03083830a2a02bc16f81268e5f11e47038b00824f) (ReplayFast.packedGroup 6 0x78e2d88a7c82e3036c0938a8b0b46004a06dc01303c6382c06d838306c205c407d819712463d6c59541e386c2036c1eb837109620fb43a88ccf03c62cac20d83cb05d23d6c07d844100ce078460742e981b60ba459881e31656106c1b083d709620fb43a883cb1b3e333c1b88383032e0da475581e11eaa303a20dc0db06c2078c59583d709620fb43a88ccf07062cbc2ae8f5b09fa065a0f1c3d706c2078c06d84b107da1d3c3a58751199e0e0c199841111d2000409880631c1a03c40828197142a25a4591807b04c2211a1b0c0db00260e0c59483611656168c59783cf05d22cc42d6877316650d8606d801311f20ccc2cb875100022cc466788ab19da07840f88b2f079e15e459142e98b2e004a0f1c0db164216c400940db80261ab406d40e5969a38b457c40db8bca004c07280db03c60ba41e581ed0a9e009445585ad16f22dc43738de51b3e087c5a5885115fd0ba62cb8b7683c7036c3f4801281b70394009802507060ba41b080db032e23f42d681e281b70d8401281ed0a9e22141e583d7055a22ac2d6841b16aa28a45c0807b03a6367c3328b090fe6036a20dc3cb11de159a1b0c38312ba16b42cb85a3007200941b081e104062d4c6ce8125117d0d861eb82ad115626745c6841b16fd0ba607280130b6200941c182e906c2065c2d68b4504ca078447e43618796168c01c85b10a2a16b45a2864b0ace131c27a84ed09022f4c237831b8802372433686b90d7a0d8430742e9802616c418d40e58026168c5ba82e9002616b42b98025070624fc00985a30792009428a812701ca01ec5c5872310c22df2391c363098e19c4610821b0d03199c70f45738026165c2d18b8885d31e7c00941e383c2080c0f1427f89ea13b43fd41e38a9e09944428b5481cb168c51240af89460ab2018c57308ed004e0098031024e2a22009c0130062078a009c68104fe008c0728383006202bc39186ef00260f2c09383d7150a2a342588e6d1b3e153c3a8874f0ea629dc431874d0e760554220862b19be1172009c127004600b411883d706e2255c5458a85096239b417487510e9e1d4c06380c30e12055402081ab00251c8e3408383006202bc391812707ae0dc45428e6d0a9a1d447038e2d14ed1c8e340838300621bbc05746a38b22166c5784681806209fc016812706662a1a219c127140909fe0188127151200c40938a05074603941c180311ed602ba018c27f1c6a00c4340843316591a0613f8031165a285425f83d707da1d4466783a308b613f459444719cca339a13fc0e50462267c1c1819700622cb413f8471004238843bb44719332285213fc27f18ce1a040108e251c4207843c980f103ea0f244b48b2b165e11142618d331c4611c2340c6ef149509fe13f8923142909fe4958027066500c60f6803104fe00945e08b728cb30834734461982ca02fc73a427f8062039432c827e8bcb00945e4427f804a0f5c49d827e88e7149c31586ba84ff00941c18a1f1b220e8c5ba82070b2223f45bb815f032d00c60f680310706252c0cb403183da00941eb82ad04fe00c423980e48a272e1c2cd8b8488e708c44cf84a9097a26345bd8b87083723bc391427f806207b401280650dae326436f86c507ae0ab41c1849f07922e0c2c885a709522e145c38b7b088a1cc413f8c21027e11c40988b4f160603c47b9440788122ff20c3c1870329057e118899f038e3df45c8403181ca00c4118899f004a21dc32c84f11b220f5c4a08277055a22ac25e8a210e4628a2018c0e50cb200940188a25040e394c2c885a7079222ac36f86d7144e28a451086c519321cc409f8c21026228445c78a18806308c44cf8127070601ec0e383c9074624ac3ba837b19b63df45c880310f2a13cc275851304aa2f4c0af85e50435078e0938a7a839715fc398811f01c2050420d41578c96131c23940e5824e0f5c1c180e502ae072c0578ac71586078c55f89051cda2b043a88e2d1525078e09381e3140e00b4093840683c7049c6c8815b1589072e0ab80e50706072c6208c07004a078c61d861914ba05c40cb8e211246095c34046199876301c01283d71b22310c23ac20713b9078e0ab80e50396301c620838318ce297471a8e251246065c1038203187e186415e8b348397055c0e5891103c6290c60080211c4211d20f1c9110396055c1c180250d46065c0f18a59186e38844828257187a38b45d146a387ae12fc1f68751199e38e471a8a5483c71644012873309e2078c3518e2503c2080c59a8e8519d11a8e1eb89050962295c1f68e2d0ea21a8c51641e3824e29540f18e249223055c4888b2d1b22164460249118396055c1eb8383004a16444888197125236447068c3692530f5c7068c389223055c0e58591004a0f5c3998d91186e241425883ed187a1d446678e2d04ae2e8a399c12707ae30e4258822d0559072e0ab8383125224440e58c03148638d439941cb8706072c4aecfbb032d252e01288fc8397055c49485910c32072c32c8a58839713c44b5859b168a3e1c0e58d50922324a40ab89111246290a494c157125124fe7dc819691fb0f5c47e4929967e3644493c59116812446012886183da22aa3f1c11f0fc50a2e31e86ba82af167c0ab828b03f2009407283d7070621844888c7911560ab463f849f097e11143e58196922307e40128bc090c3355c4308c670b56)) (q (ReplayFast.packedGroup 6 0x36c57e80db150601240b583e70212036c0b7812f002614547d48b49159615642bb8b1316ca2c9c755802510a21b7c36b821f0d8a37ec647800c82d704240b780db1506036c5a48acb02d505be02481090026036c0b78a8307ce153c06d8b4901f23ea45b28b2708823a7c01282b310a21b7c36b86dd043e1b1464c873b196208e42c28fa71cee2dbc27c80070c660e2c230841f08c505be06d8a8301b62d2407c80db06e22d9c5b28b2707ba075c74f802510a21cf436e821f19623e745b787351daa2872006cc9904620acc7a7800d1056229c19385b5048e1e0c44e87110332088a084c1091aea153c1e78e5507ce036c5a483830f1e102435685110fe614740b7410981b62d240848b931506036c5a4816b9f522c4c5938b67004a223479e4109809235d4118899f01b60e0c4c080e119d5016e07e8a968093036c59c805b009204240b5854f07a6260c009805d07ce0f1c2268e7d051a0e0c71886a7113213643ae416b8212036c1848b268213016c084404980921ba202dc04901b60f3c0b58d9f16722c9c18483cf1506367c02d814a82d7036c59c80db164e153c1e7804902d61ba402e8e550613036c50e8b6704ff00b42a0416b879e012406d854f0dd201746708e550dd62d245898afd16ce12b4371404982d609fc024810901b60e0c4c0897d01c105ae13f81b10092042403080db07060af45a481fd042605aa0b7cafd05aa1ffa0b5c6650a9e0f3c65582bd0fe62d2472a84c304ca1ecc3fb8bb5068e1fe40b5816f06ce126444a8279101909fe06d8b1304fe012408487ed01b62d9c7d08afc84ff09fc03080830362012408483cf01b60e0c2a78e5503ce1ecc1098657194a32d43e282d596d2180c5b7427f9b220122070c0cf023e0384204878f082e09fa0ecc4bb0c5a1182024c0db00922ce20b1c0fb085901260b18d930db6055402480db1439058e06d8b2681bb03741c041099b22004a06ec61b1c8d016e0848a828027036c0098b6480a7095c71c8af2809f0f2c67984ed0a9e0f9c73e8d1f0cee391c1d284da8027036c5b485590026036c0278b4900a6036c59383091439014e2e485590026036c0278b49020a03741e5854f164e233c36e8cb100a63b642b583fb0c560daa029cb27030a0f2c46786dd19621d8436f86c50e02080c01284e11c2206540d481b5035a09a40b18b1300f6033c029837700b5058e4bf897b020a15dc25a848705c20b540b2816303b203041938714890f12d476f8f0b0ed50c2610189c0809f03744cf83cb0ab2004c2a780db0b923794321820d1cae15bc32984ed13022c9c2e68e47011e136c02784871439013e5b7860b0c06013c08e877c809f2dbc2598b13099e040443e88cb009e0c2405245c981ba06c2164c6ab0591121e0f689c08363036c59c40dd81b62da41e5855900260184118854f01b62c9c01281f90362364c36f870101ba121a26ec7a90ad503765938e1109c20372243c5af16dd0dae691836b08c510ae1fd83f7820224f21b5cb6708821d3a161c45709ba0fdc00f425d91ca10ac20b83f3078d045602f825c80a322e42c2401381b62dac30080db0a9e1ba402e83d3002615d41078e570ade179c27089551a8a0c842768b69143a2c4c59380f1021e04540118d9b036e2bf45b386cd026a1b9437e87e51b59004e374860107a6036c1c18b6916722c9c0d880131a4a287467980231b3613842e4401381b60e0c5938b6907a601440098a1c80a3036c5898b3916d22c9c0d8898316922d941e9805d0a9e12d41b5877300a23a9c57e848705662d9c14682390586330c422405196262d9425a8b4902060f4c02e806b0eee132c461805111451dde5a4898112fa367c682828d15fa014416189188ee7260c5a4898112fa0f4c02e854f1afa15bc0878ca915fa121c5b3436b96262d9425a8b3916920d145b48b6f06d6133c43a8dec8ed72d9c3a7cd9f15f91cbe02f8dcb078d1b4e369872f14c91cce0478dc88a43212c290884e8e5f1b4c52981b1148d1c8e1e98efd113217a430d865a8c03180406d86e90b7a3ebc59346e981b62a0a300c0db16d6036c54189830c011b4e4b18c33036e2ffa35cc963118d1ab61418cc10679180659c81e51691075e3728ccf01f6075a2f2c59114b502e626380b882e705cc7014579976e132c41a45738b462cfa108c5970421159e2d88c788abb16c45c2455381da391a0e5c0cf039514ae2d98b868a0b16c469344fd8b622e0a219c20b1519106e2d68a8e87fb114446840b98cca0d8c7b2857f0e623cbc0a08609051e02e42828c9286c3128c7b6433388821f9a174c5a315d5082e2cb8a8882e3111436941278aa61802077c3ff07fa1daa06dc12701b6000453d40138a561cba000c00100260f5c6cd86cb0e76398420781550ea6036c09380ef1daa39b42d68a87150a15fc54740ef8026000437480db024e2a32000c0db05d2049c0b8841b0a9e004c1b084b1079616b45478de514fe0f5c1f6874f0e761d4438486fd030a07ac0008a871b3e1b9c53b821f01dd00061eb841106660e14000820a8837004c06d81270b2e2a321b0c36101b610ca1b4c3cf0c96159c26384f509da0ddc745436182e2036c009812707060ba454283cf0b2e16b45468a8f0a9e192c6f28ca514fe2a1c254841106c2065c6a087ed14ed0d861e7807b10f50ba606d8013024e) (ReplayFast.packedGroup 6 0x3dc3738de502ca118410f8a7f05ca3d3a052c0a50593042c54441d18cee391c3938dc91db102962ac8039150e12c420d81b707ca153c73e86e7098a029412281d10fe232a214fc3670216090414f8ee30ea6055454482ab9fb2031453c429f86ce042c1208a891dc61d4c0aa87510dfa1b941e580230a9e06dc1a38fd90012001c05f829f1bca106a14fca7f1cee07ac53b818f04d23e42052c3cb0a9e379453f81eb02162a241f28e7d014a087c0e884e10e5e23c453b84830df509060268a0483a30f2c2a78de507ca39f469e856b1db2090431e8e470a120b2440740a582160f942a78e7d0b0a161c683850b0a1219b40e882ab053e391c05287331db10e0e0fc82ac86cf00345ac804d001a2a041c18367004a153c5ae8afb10c603ec220862b13490e0e1b383830a2a00342ac8039009f013c5ad4383801a2d6400680251dc61d44667825715f50d9e6b1800d06ce00941e581ed1b3e01940e18e6e86c3128c75a4347995e1c32125cd911851091e0958822809b0ff402641999cb60d1a049cc890df501361b0804d1fd2107a026c51907760d8472d83e50a9e013459689e913d631a456d849907963b341c18b4907f62ecc101844107ed013626e83bb009a25f424c404d86c20f2c7668033073e1e241f783e5199627d47788e5b01262a4409781991d5e32f40268083090d013601f88a10e0a01343d6419987762d241b083e5073e332c019878907963bc42768ecd012634c44b380830332091c125803f1cae0b3430f826e89bb153c1b083e500be00cc1e5861709ba35ca28cc09307762f745dd8945135a0d841f280330a9e0f2c7668ef1073e107c1c183fb09da1e2455184991ba22bcc1378b49114a110436e8cb108be118c259862b09422f845ef86e70ce20a342278eb30c510eee1b083bb0ab200e420fc05d083e0f941cf8ccb1a09107e2a783d300ba33ec2ba8e5b00663b341cf83f1083e1e2226ecef1073e332c6e544d98b5a2cca1ddc3bb07fb37141b043bb8ab200e41b080930776136424c83fc89b30d841dd855900720f94049854f12ca29e458a8383073e1264291812f0faa34121ddc55900720d84049849907750ff62ac8039097e0f94019854f07963b34778839f0e1e13b43c48ccb152204bc1378d050f5a1f5c04184cf120618f41218e568777156401c83fd152a0eea261c65519761aea24cc3611cb60f94019809307963b34778839f09da1e244fa8ccb04de190c0418d31090f327c3e4442d9b8e04521fec3e50066153c1e58ecd1de20e7c6b9878919960fc46e582fd038a106409782791b050eee1f28033073e19ac3c48dc707220e7c2ac803907ca153c73e8383025e1f521c1c3cb0e5e3bc21b4c5b316c50d866c8836086cf017c1fe8c5486c300345ab8361001a0d3a1b0c093001a15d41b08369139208341b38c11159e2eb45ec8c4b004a03ec25a84411d1218ac1e58e5686cf2a0459281ed004a019436e8ccf19621d445ae8afb16b223e407d84410b5a2d6c1b38b6286d300345ab800d0aea0d84049819705a62a041b4836b804a2c921b4c0650dbe1b5c3628c99168e2bec07a82b3097e3e9c15643618aea024c006836113920834088836918222b3c5ec8c4b03da12d408088ad09960f2c6cf4369832e08344e4800d0a9e0f2c6558de509960dac1b481ed165a16b460a436b92a622b41b4810118ae16b462d436995a616b456b43618aea0034169836116ad0b4e1698ab103e230221b0c00d164a024c0cb800d0a9e0f2c3f68cab12a6070c4198a80816f02dc05e42d383da3ec2049c119012509ce161845707e620ea119c4c9122d07362d88b2081270f2c6c8809306c20e7c01983e51d9a0eec3c489f5199610046648d49082e0af4332821306d208a4169827312d6073411943698c82084c72b436181263644006836106d2308c62789d913b60c6c1b543699b220da44e785b113c10da62ac803900910c6e4718369098e192c27a831b09b50d86049854f110a069a049cd9101260d841cf89f50706033c13981cd12cd107e4fa8417997a0ffe4b381cd04f210621c1c3cb1de23b341cf80330f1213b41f28ccb04de0fbc4fa8d91019e1ed44b381cd04f20a7c20c8d051bc619dc75f8a3286c300341b08b5686d716bc629436787ce0f2c2a786711a3e137476c4361801a024c6c8834f966e16c45ae4347873e34c43e489f5193d024e00680931a922d5a049c00d1a922d6403d8d91007e153c00683611a920f2c0498d9f019e0d1c10683571f3e34f472b8847192a347a1a3ca81068e0ea47028b2515f607b4467818505663bda049c03f0a9e00341b08e7d1a92070c1a7807b007e0f2c2a78de50126132424887c286c30f9c1f28361182631546b18ad086c30f941df83d512f2024c1a7ca81068f2d1c5928025040627720e1c3d916b5024e03d83cb041a190c32c8ef91a7a08940e1818b01250c9e11c85190ebd0c263a8874d06c1075e2a783e70d260f1a0d3c0cf0f1e102408f834f034e02a20ccc1c3034e360476c4093844e0a3c6e48ce70126007a0b7c3ff0e3d05ae3268d1a80931bbc0704013888203ec743400d80920034107816b1c92004a0b5c049154e0036024854f001a2214009820d1ba50036374816b0026003406d8b4916ca2c9c08288a50dae1cec1e58d911b3e3d9c50e416b801a04262048748801b))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c06e856a80a7013403e81cf00361b4c0ce8b6903da0094032804d0102153c1f287b11ae60f2c00d8e7d167216bc0c789ef0e5e014a0c7c6df0e020f2c012818e80a7212c2a785210ad6145c2ef80531099067603e804d039e020400d86d303da084c420419b833615aa0c7c54f0c9a36ea04cc01b150501f600d807d1505013e1e5804e80fb006c0268a1d03da006c5b481b7004a01f46ad809380860314589407d8796009403286db02aa1b5c64c86df0e0206dc386804316ca002400380bf192e063c27082691a7a08345a48e771f222bf2029c5091ab9013e39781f71ab9007631982ed069204c47e682ea8037003400d8b25003629ec085801b003a013450a401d80a6006c05283e50a9e39f42ac8039009e2cb46b8855900722bd459585370b5a2c2c18d8b328037013400e800d14360074026801b1409013e4e4854f009d006e08580531ae20f9400e85590072013403e80811ac6024c0e984450f76026415e81450cae074c00d8445079e153c1648eb106ee13d4276847705520bd479a409983da0262049ca570b6229b203ec02500a600742ac8039009a272403e827719c6288203ec3e50a9e39f4027c1d3088a0b24186801b1d6613d427682a90c823cd200ec04f003a0034540401d809e014c2ac8039009a153c1f2807d1ada140c407833d048200742a7808100a206743d881af14f9007628183e50ab200e4407854f067a090400a839b081e00743318d71044e2a1c1ec8a77088612a41a3407d80fa014c027804d07ca153c73e855900722a2420d847b1ae2238c27a84ed17a6332418d807f028e201c3d781350e3501f60278053009a01f40e780810d721ec40e98a8680fb008c2ac8039139201f40db8d71150e29fc53b82c9061a06140f582b309c2087c049819280fb27246b8855900722b9c54d8acd03a60c340f582b31d663b02027c0531aea01f4029800d009e0a441b08b5c85230f6401189c905a628ea027c07d0ab200e4026800d009d01f60e8810b00f909062a78e7d079e0f1c74a84e911c501f60298241009a02040e78361053e1ec40d7829100fa07b45e687b3057a084a14fc3e5079e153c1e381d30892111c4fd829e86c307b40db836109c2238c282429f8ab200e461e8dc911c616cc6404241848207461ec802303a109062ac803904820b242708559007209040e98015003a089c4e48023053e0d9e0db81ed06c335846b3430d8592074c00d83e50a9e39f46fd85850cee142427a82a88593074c00e801b07ca153c73e83cf0ad6194432088d5055311142e6841308020fe2113c3e50a9e39f46b68503044e203c140839b0cee06fc14784130d4e14e41868606853f35c4606871d0dbe1b5c66786c519321d445818b4f01f22144159821f1f4e1b9c7488b86848327245a688cf0db6055436f87010406008c0e681b70e1a00244f641cd82162dea029c04d00a628540298b2900a629ec029800d164a014c0e6810b014907361f2802100a6156401c81cd07b2128c77182ad0ea2078466785f70a9e39f457a83cb0e5e34f20e6c05302162cb40e684d900421b9c10f854f079632ac6f28af510a22c8a0e6c053165502960e68b2c80a702946b1805283a312a475a416b87b212241f64053814a014c1b380250a9e07441208b71079632ac25f8aff097a2c545bc816b0dce2aa45a5424196e209042d68b7884830b2437341d182162dca029c04d00a6074412085b1142d090602980a506ce013414f8a2107b2128c01283e50796153c73e8559007209041568a1103c21cbc2b7429f879600946cf8a110962090622080fb04ae3a2436f86d7199e18ac3628c990ea2395c1f681e1041a368450c41d1809a0d9c029810b1445014e052804d03a2014c0408025053e013428a81cf055212c40db85150b62212459e84c504822d12154c5b1036e00941548b0c80a702940128053053f0f641b0405383a202941b384b100a60f942a78e7d004a156401c83cb053e233c12b806501ca07843218d3d1b9213b43978b011c8e1c9a14fc3cb0a9e39f40db855900721b6c36e8ccf02aa32c43a8870d0b5a0fb400483a7053e07841018e571a7a18ac3978f0b16022c240b58af8853f00942a78c9709c234f42b5820d0c563c2c744810501c9014e25881b7004a0e0c58b83cb1b3e014c57986db0dc203ec220815509563a2438683fb0c560e04004829f1cad0e0e0db802505533a8c71c429f83c23702127c3d9004a0e0a0e8c3bb096201340e88081014a0d9c127829f039e2dec59f81af10921314295424f86ce042c58c80a503a203140228b3e83a312c41b380a5049e0a7c1f2854f1cfa00942ac803916f60f2c6cf8b030bee03ec22086e109563a241fd862b1db226ac2768ca9170e14741548559007207445bd424f86ce0294026807f049e0a7e14f8d6c849f009414f83e5009a153c2c2850b07fa0ab40f0824e87fb153c1d38b7b16320f2c373810112062e1c28e8e890d3221f21ddc4a307b23adc05243479cb20fb2164c21f03da009403286df0d8a34a41d482ac855703ec220869e853f087c0f1c025030a07b438e82ad03c61b7a052c0a51509078e1d48d2e814b0d9c05281e3059109061e5860310ea213a052c24106ce153c02683cb053e029416482ab0d9a1b2c368815514f22a1c3a687610ea612e46cf877f0b5a29dc1d38a8f018a) (q (ReplayFast.packedGroup 6 0x3d32154c53308490a86766837f0766322c33542799de6033c4b340cb883a09e406541fb83f60804559429f997a0dfa148c2fd1d310a2e1ce850307ca21c455b40518a060f9455b89f51996172c46280508503036c613426f967a09bc5be42779d1e396c139c1a31d9909be2d58b6684cb0214774426387963bc40d187f4848b15941bb88c8848307c4156423583e236f2114c00d16d9084e00681f783ee084c5b441b183622cda113c59f1719084e2ca85af186907de2d985050b363102052c0a50fe6017c1e340719e8201c20ecc43f03b1079622785f282bf0e8c0af41dd8bfe09ba0ebc3e30501070e1eb81c2837708d40dd41d383de1ee20d1c3770d6106760f788f2831f0e7c3db418988d6065a097cb4d17422d2206ec12f059902c60cb8bd881330ecc028409385461aea03ec6c115561aea038c781066a1fca035c69d0d160c3c439405b8bfe3c0a029c28b1aa61aea026cb491762016c56c40378ce2131435f401b80360b3c16c892105a2249200dc34105960b3a006c01b001a01f200dc0370a9e0f9400d804d0b16013e34b846c809b08c44cf806a806f042c006804d143a006c4c1800d006e01c45ff8c171692013436981cf003601741e98d95009e2e6407e8b99169225840f282b300a501c601b8071003601742a783e50b1600344be81a319521c8a038c04f009a00dc00686d3039e006c02e83d31b2a17044b083e5001a2d24038811b16ca246c57e4071801a006c026807112fa153c2c581e10046017404986cd01ba1bf47db404f806e00344be804f003500de0068b270036260c00d8231133e01741e983e5041e395c30d8d95001a153c0c7809908ae0fcc1f886111a8a3a0c0ce838f099616142c082450d5602c45b4400d806e35d4006801b006e06244e5834e833723ec4998f3c8313006c02e83d31b2a153c01b8559007201ac1f2858b088e11246e48c4908ce2262035c05d07a636541f281d30a9e083c72b8e7d04ca3564284889e806f006c4c1800d006e01ac59240a58c4e0afa035c5590072006c1e9806b1b3e063c0cd8037003601ac2ac8039031e2cb42ac803903461412035c01b00ba0f4c6ca843907ca00dc2ac80390a9e0294281806b1cfa203c0c4820f17de34f472b877b01e218ac357853504aa01e40eb8b28831306240cd40a5806e2ca400d80a5009a01c400d832101e201741e98d95087200dc72b8d450c56075e0eb846119622c2c3aa88fb1655029600d820f006e02920ebc4a309722efa01bc01b130600da035c3e50a9e140c44f40378036156401c806b031e0f4c2a7805d07ce0f1c226828d006e00340eb8e7d0d4e22643ae864706d22cda0ebc01b001a013401b83d300d6017414685590072153c1f383c7089a25e451b418f87a6153c02e83e7078e0a341078e7d031d01ae01b800d00d60d3c5ac801b001a153c27888631dfa18ac1fd8b5b02d70c24771406b801a00dc5ac801b07a6083c72b862b001a00dc5a3806b1c36065a035c1c3020612e40358b5a8133006c107816a80d73a0476f4053913a211403588d2806f0134029801b0132066c01b81dc833701741e98d9507ca153c0cd418980ba0f4c6ca845308aa0f942a785031cfa227c35381891131073604284cb0c1a21e20c4c6470312357201bc01b00ba0f4c6ca8053006e113414683e50ab200e42a7858b1b9206240a8407187a635f41318070831f075c0c741a387ca153c73e805d07a63654226828d0dce19c42c081a50a1208a42e6832f0c8e1aec2f08898806f0f942a78e7d009a014c00d810b039e01741e98d95013217042ac803901ba13d41f28e7d0b8201740d1803700a20e3c7418e470c42186c3138587045209d4197860f0d7613242488315168a06bc4708505130d068e1f2819d0c42186c2c081a50b0e371c114839104ea0cbc3c4860f06ee1aec2648315168a06bc472419b9ada140c0cd81a300a106761f2827283370f94281880f07361884249418f8ade2004783416b821e35f2027c3e50a9e39f402e83d31b2a1cbc3918189009d02661f2854f1cfa006c02e83d31b2a114c0298559007205ac0c785090131063e1f28051051234dc41d416b80360f942a78e7d00ba0f4c6ca80530ab200e444c818902d635720c4c3e50a12137c0c4805082d717a415040999aba17bc2f68c7080a7006c026805317de043c02e83d31b2a156401c83e50a9e39f41078f070c3615bc2f3865b03ae115c1f9883b07e210e46a28e8305860e3c2c08663143e28445108a13013204d40b54099897228f2029c01b17de03c4085801b00ba0f4c6ca855900720f942a78e7d041e3c1c30d856f0bce196c0eb862b0132115c1f9883b07e2138421c8e830586009c1c78585043e063c0298aff16961bec0f58f4e831f12c42308763196205543aa870d1dc6073204cc54f1cfa156401c872e80a72dcc4498b4a8037014c00d8b2680a7006c006805316ad01f60068b5680a7042c04c80530036013403e89c90da6073c04089c907ca153c2c5897d0f623f5a03ec01b009a01f45b481b7143901f600d80531ae22bf45a48203004a03e4763806880a7006c541804d00fa073c00d86d30a9e00941e5808100a606740c78a6314a628bc0fc80fb04ae210441286df06161c046dd418f96ca02045b48b3903f21c7442086df0e022bf407d882506160f2c2a7819a81bb) (ReplayFast.packedGroup 6 0x11601a804900aa156401c80db0f1e033c2048dc5023e0384054827b0bf2279c0228df880ab00d40248057001a033c0758281006a003406780eb0e72012402b8d9100aa02bc2cb8c2c815f036c0244055988230dc61484a900a9015e6c8800d019e03ac2d880db0b3e3182024c03500ae1e3c06784091b8a3f9c08f84f5009202a413d85f913e2011446e4057806a02bc6188c2f08761284618800d186a0f846c88c33019e03ac61183710822363c39e874100ae1d0a057c035015e08a2075c3cb1b220e7c7668ef112ce00cc20284ed191a0e641718289082d02be6c8859916d101562088055015d02de5618597158d02be1b8843b08f21cf43b683850afa1212051c0db15ad00d601a80051681021e1ce8b3e806b001401a8b390362021c1ce8e8305161e82043c573167100d6002803514f901067918aba806b09bc0e68005006a12a47198751199e394c7b18a42806b09bc00281cd006a12a404181a11b8a0e7c48a4035800a29f40578041010e00144cf8b45016e01145fe85e30c9e0d6c26386bd0bf60494040814d014605fc7b080eb01da36dc30484030d0634fc01a888f11bd02de0578041039a09bc043800507b202dc0fc8a54838b12a42e840b7933e020425183d9016e00842b9839d11f20ab43de87510ab611e205bc11d1292168c52c839d0b2229741f288c50a0627d405b833d019102be0e68005038a010413781cd000a02ba0fcc4a900421742020c005008207320e2c0db157502f66988033073e396c13b83b3017a0e52020c1a10082396c3d0415b806a141c1cb404180820ee40e24087800a2d14137815b167207e411b808714fa07d411d81fb073a087442a423b83ea036c1ec8a51032e008425782ac846f2cd406d8dc51576036c5e28fb51c0507e60fc815b16722cd411b81f301b62aec26384a90b462b0c1ce8888846f131c0fa80af046e0e7410e84a9121d08de0fa81fb87b212a42d1883914b102be0fa80db015e29420fccb3902b637140d041cf8bfa0e620e2cef1073e010444083bf09aa19aa0d0c0db166d056e0e781f903422afc0ad80db15760e7421d83d9010239b43a887bd1bc1056e06d815b157506860e781c503ea2cd40d080af14a907160fc81cf0a2a2cd406d81a1184a16440e241f9839e3c7459a81a11e8d073e55e81f5166a30bc21d84a100a107360028b38834307d40d041c5986e396c61d41a18876128c028415b9cb6056a0a6c125098e193c1ad817f1ec21af419f814c833f214c550884082db16c4537416781b62a02086c3dd0e8903a601a8396816f0e4c73c8290815f336438e4005815e02dc00280d181b62d7a065c0db18b102be05780b7000a03a41ce8e83051611f2057c0af1b8a02bc3c580d0815f032c0748e5b000a02dc1378f1b1cb60f642cf8c1d18f600940fc80ae81d3001405b84fc8197032c068839d039a0012065c0b7151602dc0748b51000a032c13783d903fa043441c8a68821b2d441ec825b1d5103a606880b7019602045458005016e09bc074824f149903a61ce83d9004203a41ad82ad047a21a2074c24f183d03460658005016e09bc1ec85b115d21f7453740cb800a12a413740bd8d520a7a020c39f0066010205bc5ab000902ce46282ee8163043c6ae80e88147131c092835b008a2ff4757818281333b4c38e408b839e2102002c00516d50146082805080831ff41d983950cd60bf40d0808b07de01041bf408b838a0ffa028ce9719450116263864f1c1d01062dd84f6800b00142d28b68800b0014020839d1d060a2c1644041811609bc50e8b2704fe2d5a016c43b07ed0016002839d0b2601445b640058132022c13780a3000a2b740598c52800b00141e4845b0f1e102408f84c70a6a14c427584f306061f2c44a8cf7088e09740d789c3138a3332002c1fb005a2b3c6088c4b0d22034421d86df0db61b7438081551962328c5a4811d000a01041fd855f08b901060d78021008a010405f8d68800b06bc002803d04d202fc7c880a91abe2eb2016c02d0166150455940a3941229845238d93004a1b5c0588a6301461e3a058c5491db5028e6c986df09c23c6204cc26f011602c404381fb0132129c22c84cb02190266137808b016202643c78409014502c651c8aa3016202ce76980d0814713840fd80870132116c29a8531016e02fc05980a3017a2b3c01e8c10817b37c43308ab28147021c53080a308220e1c41b40b7895a1e1c05180c5103a205441081af08422acc608867d1731028e2568a0914c20d74517409995b2312c60b8fbf14c5022e0458e5b0591022e04582df0746022c13780a31d06116426584a11d92026449740a398ce2d9204cc41116ad022e2c9808b1cb62db2045ca830586033c63383a304de07ec161897d1302022c0658b570822026473a821711ae08dc11f88f7065e241a04cc059004e37f404c86d71b26019c60b80f1020a39945a4409987ba1cec1c584f90a7a18245b7408b8586032c04582a916dd022e13781fb0586032c16483a30116072404c833b067e160c297819f09fe1094747837f1c8e13241d98688813307241d180a31d1e0ecc1db83890131028e2998099884a1324339821704762434214888a811707041d180b7017a022c0b3816d014617c42028805084a32ec29780991d1d0b262c98b6c85530e8c3ba84c705510b0e1d1808303f6))) (q (q (ReplayFast.packedGroup 6 0x2cb45c383591e4a087c2af804b04a505660e0834c829b168c544412f81b604bc5468b07163a2d8425c8e3b02021b7465885a3170a0e745988207029a2d4c31b8d791f8213420a6c0db16c20e7403f8111105d04be06d812f1502065c57d8e3b02021b746588b2502b2053471e4159840e38ec36f86c50202036c4b98977168e06147928da706460ac40bc898b16b504be097895f0b462c0c45e85a7161104be22c812f058e04cc4eb81770f2504be0978133020225944da41338b46169c099412f80fe05642d385a3025e25c44fc8b4e825f0f9422c84b103560e74665812f10f106ae3c98ccf0ea223e436e876116322dec0468111018a37345db415988b2256453c8a7f0972044441a85a3025e2a22099c959151222f4547412f917a133a001c3cd1c36267c09781330392036c07b84b90882072c0018b890216260c5c28b53018a2cc47ec81b70d9a1b4436a874d0dfa1d84255846118d60fec17082e5134e3bf2001c00d00062df445d88111dc5000e006816b170616f402e83cd051a00340628b51132a0f9407b84b901b2000c43384e1165e008c7ec81b7030a07ac6f940038ebe1d8c64c81550fc2000c6fb4133825e04cc58e84b901b62d842d185bd170a2d4c1ce82dc8267267c099819702d63212099c4b901ee036c0ac897712e616f45a383330ece1d8c3b486c502aa1be45928c6b018a0d0c0218161035604cc54f415981ee12e4220899f02d6168c2de8b4f06661da465887551cda0ea415981f302b104be4cf812f03ba077e583800d1609077663681df001a077458d41df98de2e220eec3cd001a2d444ca8103129a0fec20684051b522e845be41cb96c200345af41c99636003458e416b873a23d42758e83079a017455b828b051a0772097c12f15e612e406d816b05ba168c57d839d160505ae2de8af8825f0f344cf8c6d025e0f541ec816b039607240ba81c283970f344b28b1d162e2534202840d1b5107261e684b905ba168c1ce8b7b02eb114418c416b825e0f641eb8c6d079a267c7008971168e2d3438788c5121104be4cf812f0c6e07cc0b5819702d2040c0c483010efd05ae0f9863718da15242d18175020607241e689b317e6253420283fb081a36a40b58bea82eb18dc636817483930e7447a84e10396158a0bac175129904be6368549133e26440f08b23004606142d1812f01e2344c12181f903be07245a641f9938e065c5eb86a117a904be6368991164606140f081df18da1bdc09741df8a92114473687510e120ec40ef41cd888215347e381eb0d8a0eac39041cb86da1d5a0e4ce6d1c7e13bc3a841c1856624720d9c1f3112106c6158857a82ff333c3a8855082fb3c946288a9918d606cc0d58029194d05e671d86d7020200841ec843b0a6e26a4016878d0bae18bc761837506e616da0bbcccf0ea21b746588e6d029b0fac66b414187b638f208cc685006903ae1f183a11d4200cc21640af865a0cc4765407588a21872017c09d005d015606d8ad080930f6c5a1404587b23e52020c0451b2201043428212805f04941e4837b08021dd42758d1119ea19140bb8179078600ba022c049168201142d38040809301142d98040808b2ce45b585a9008301040248045168a01d447683d31b6101160208119008a0154020405381b62d62026c5b10b562e0a020c04900820134006822716890136024804500820034026805301b630b4036c597049501361e5804c80a701b4019804507c6016c02480410ab200e400680cf00e20e846bf89ff08d23a8420a84130382014c64840718b3e1572036c0490082003406d859f16c101060248045019e01b45a2896b0dde010461c89d101b6309401983e3073e19ac4b38071072a3bcc20a8ef1076a397c48f8f4680830124022806d168a010406784c506b604740be814302823d944b580af03410106036896b168a011471680cf0092215c0208ac513aa2e9406d844118560f8c1cf866b12ce01c477984b106fe0fec2138dea808301b40228049168a38b442b80cf01b6010406d8b3512d607d403386dd19621644075803307c6016c03886c7174d03ae3638b9e815f00cc1f1839f12ce247c1ca84950ccd01b6057804900da036c63285b1190e396c45440af809201140368943019e034401983e3073e19ac4b3839500b610540578ef31de20ed472f81c912b501b62d5804880ab131403a80cf0236060c1ad806c8093012408c8b6f008a1314024807500aa0124036c075023601b2024c0491671014e280852f00a501260248a82809b0f8c33582791de10126026804500922dbc22287e280932dbc0228049009a1934262835b0d7a19d433786c11c5a04746c882a305890126022804d001a033c71683cb00920f8c33589671de63bc2024cb4915fa08a45b280eb03fa0122029c3550cea014a075c3df16ad01360268b3881c30f246958c48815f033c038404d809a2a0a038ce5b0ce200cc262839f12ce1e244fa8667082a0d5202ac35b00ad01365b78b6b0592011402680551cb60f9c5b2839f0cd60f24284888080ab072c5b2404d808a2dac026835b0d2a18ac100813f15fa110407d805500cd015e06783ac80ab152436f86dd06da32c42b184630b4a13841fd8b6907460dfa026cb490c6e116409f804d04020f9c57e8441043201c42a482b302b21da40678163110d01262a6822105ad) (ReplayFast.packedGroup 6 0x2e12024c99f0092090414341098cde1af2024ca851516042c377807f0f1e10240d5844507920f8c084851109ea13b40a28cb51b0a35dc2e680150f7e1f143208213084210bc237812b0f821eac2458dff101101160228048838b16445b0404982ce036c5ad81d116490116001899f0092082c022859116fd011601080450389082e10582418b22168c3c58aea8417011414380210b2231cc60d84a912250126024820b0475073e2ff81ce8417082c3c5824a841708344428f05077a082c11fc12b129d08f65c4859b1715012611d823d047e1e2c5a88021008a090402485970952320a125c179171108fe0858045047e090e28985970b5a2e3211fc021044238243258221079215b477d85711e0e082c23b80f11fc508f611e8aef0b2e1e2c574423d821610ca105c20b1c4508ee5ba810b046f2ddc2cb8b72845307b4594422786720bc432683128443127c32588ef1aa212047118f00843b094467f853a842711dc44b805b17a5082e1bb8cca809312a463e40038092000c105800d14b625244cf80db14a20f9410985a70b462d1452c86710a0623142c0421383c6296a105c003009229742f280030092036c5288a5d0216165c52c4049800601240d0415981ee11040f98158816f179c1c040498006267c02480b7001a2d042d1816b167d07ee0068573168102de0018b43124e042c15740878b3600d2024c99f009200341f28b4112da169c5a285a3167e140c46285810ce200d2024c20b14fa021c08580491c7a2f2a043c081016e00340fd8b41167a169c5a284b1098a168c0438878816f02dc105c7a1168107ee23d8b4103c7169c01a40b7821602dc02484b100420ab40f68b208007000c0f181ea83bb03ec22081dc83f311441f3831883d7036c50d41e3800605f20eec54d03e20acc1d586a480e70f941e6810f1f7a253418c8073081a0f0422882431cfa161428480b082fb267c0be81dd144e00a451285a3144507760068a26839b37947cc84f51b09024e106864d01260c5a0bec59102fa28920e0c7ad0fb61f343e787d104920a6c3e9417d8216165c511414199960502074ced91fba37e4053400381d2000a0a0c3cb09ea05f2052c2bf0c4a0292074c0e90b7a267c0a080e90b22077406b83db03c607e40e6810b03f607ac0e041fb841e0f3402e83e3024e26ec20684051b0a37242b741cd96a22cbc0e68b0483f3257c4b881cd12d107ae25c83db07da1d4c3ac81550df2031445d8043160606dc57a41e3961e2bcc0e68b0a83bb035c1e68c6f021e02344a68b1b16a20fec0818ba116fa0f8c22883068383165c5bd41ab880a1c9a0c4c597169d03a62c880e882ff0f8c4dd40e981d2082c074802107b6165c2588f85055905e62cb8b8281d305040858a8b096200841ed80e882ef2b3459681cd153505062c883db028205dc0cb80db02f215443a9815516ba3f6c592417981b6034454084f1041e2fbc77e856d01e20fec315818882ef036c0bb8d45150105de06b8ad4828305044cf819702f205dc2a88751199e1e4c08280db074a17dc5d783cb19e6136c27683fb080a05fc7168b4d13be154a0bfc4f50796036c2bb847b07d225e46c28ba10e5e03ec5d7417d9b0a1cba0bcc0d102fe1c740f084f10796036c4cf8ed9080a10344bc8de682ef036c62f40e59db2136c27883a481bf03140b086f10de61b940aa8df701bd02ce06d804b8b462b4a014c02907ca0e7466580b280530f9c1ce8ab70a06332c20a8413118a160419e8677037e33d429d40038052000c4cf80db0096072c0728a8d171205dc0858b8482ef00845c480db039612c40bb8b7f07b20ab40f68b3082ef12c4010899d1c5a2c1c22080fb0bee3a24370862b095616b41fd8b8d1db21c9c1b184c50d7a19bc6e440e5801a2a2c4ca80e517061a84597821f0962078a072c021001a12c40728b7d025f0f64074cf8305590396010800d1c5a2c1422080fb1d1218ac4d58fac8097036c0258a8d16c2008425885a3170a0e740728b7f07b21742072ce2d160e110407d80e90b4e2d4c5c6811d1b19012e4cf804b0b46039406d84b1004204bc59281c308e904be01081f5055a0f645bd89890b4e22f45c040b3873a22f405940e58042036c1f384b101ca110407d85f70b4e3a24370862b095626ac1fd89a116c62e1c6868727118a140c79c8cf481cb12c423d802101b63d6c72982070dba0ab465883a71946169c072812f02ee38b457d417787ce0e742e78ccb002e22f47758b08825f38b458140e984120142025c0db02662a02014c00300fe012c06d81c9039600a45468b891c761b6c0aa80c502162e147ec8b30805312e40068a8b131e264c0108e3b02021b7c36d86dd199e1b140aa87610ea239b40628a9918d631441d48161001200ac0148341063e0a5c0d482550e2a368a025c5590006036c4cf812f0882012c546899d163a2d8401080fb0bee12e429b86dd1d122dfc658862b0c6218dc1f1865d0b462e345a983fb170a0d64393839d06fe0dec67a83b5076e19bc35d86290c12322c15c80e88097267c001812f01b6012c540819712ee25cc01080fb0bee1b7c36d86dd0d8a05543b0817d1649012e4cf8003025e01fc09980210bee1b6c36e81551962169c2d18177097233f40258333169d05de4b289b0809717dc2d386db02aa1b7c36280fb0042110425c8e8919fa)) (q (ReplayFast.packedGroup 6 0xe609b803b00722e2409b803b005a0a6401cc003026e0514016808304c500b601680030072364411b4039805a04dc01d8b74805b00e409b803b012e01640e4800317121fd41fd8b3116fe07b40164059826e016404e80031b2228fa04ec059013704dc01d8b1a80b3025c0018039026e011c1cf8033039e01646c8818f0fea0f2c1fd859704862cb45bd8de5005a080c5a74059826e00ec1258097020212e40018039026e00ec019839f038e016405f8b7d165e009471c89a90dba08f431587611962059406a834107f60a8426586c0812f000c0cd813700762a2c6c884328073025c5bb8097026e00ec0e48137012e026c001839f00660f8c1ca84130cd6011c0e78101013a0f2c3f5837d024e3bcc02c80390fa9027609b803b012e2e2204dc00303362a3204bc09701360f6c09b8133165208a4419409b8006066c5424097826e00ec04b85971632139c00140978282000c1cf803307c60e54209866b046204dc01d8047039e040425c859b0b2e025c7798059017e0374596850f196e00941418e390dba1d840b28341049a078412587f507961c14106809d01363abc05281c081bb000c1cf803307c619ac04b8395082604dc02381cf09e213cc67a852700060f8c3358507073e00cc1ca8415033604dc01d8047039e037411e4097800604dc01d839f06fa0f2c125839f06fa0ee41bf803307c619ac0e380591b8e025a0a0c1370006066c1ed839f00660f8c1ca84130076011c0e7859b0b2e05b40b58ae915da063c1e581411bca05da0b5c003073e00cc1f1866b026e00ec0b68395082610540cd8047039e13c4279850719ea149c35180dd8f4e19bc0b586bb0c7e14340758b51043617ac06e416d8b2e000c1f1866b1b8e0e7c019819b06fa0dfc1dc83cb15d2071c04b8058826f000c1cf8033008201ec3da403b82da15640f18f5d02da16440c48b1d03a21454001839f0066071c02c80bf02fa138425c8101132e000c01d81f51d561b7c36e86c50ec205840b28b7f026e266c59882db03763c920c4c00303360624174419b873e01dc47a81a31d05062600180bd00ee2a320bec033073e23aa0b6c59116ee05b4001839f00660f8c33581450ab207d46e3817d0106085c69886a90f66025c1bf417d8b222c742c885a3170a000c023816d03ea3aac36e8761097204041f1866b1b8e0e7c0198395082610542ac81cf194207940e38059017e05840b281310682247c0be82a11752025a0bec53f09c233d426886790c56126c35d8dc282db16440018145151905ae0e383e30cd61404283839f00660e542098415039e09d411786091b1614fc10d8cf50cfe19bc4e64159896212fc5524145873e00cc1f1866b00ba23d47418ef300b2377c04b403981360dea001c0390b56000a099c4bf09622c52045cab70b96005201cc0390266013606d81ca80730514026800312a200e411885b314ea04cc539816d0a0623145f48034809b0514026808b028a000c01c816b08f901360268002811705140018231010208b410b808b073a21520a2c003001a042c038408b846208b410b8963011504ce2cf800281bf08c42d9800481730834113864d09863e62027c2b303e63e9a022c54902b1000e022899f01b6000c0278b3703f600561e485cf156e0e7400a85ff06f61a34145404f800601145a1859116820abc5a180db166e25b44cf84f106f2388c6a88ce8800701140018b3a808b011402781ea80e705147d5404f808a05f2024c4ed01d22f4c17e8d6a808b000c0228049009e267c039800d01b62f0c62c4073933e036c02985290b462d72027c049008a000c4cf804f017200341738b5100de0f942bb80730ba62cbc01181df03922df422180de817300345ba404f933e013c05c8029054902e6173806f00520f9403985d3190a168c5818b4f033a2dea027c0291005012602280030172014c06d80490266318c4f1804e8267036c5af8cef025f165c5ae40b9808a000c05c823b02521e2c5f7824a817302e47ae878b025e0b9c421859116a62c1c0cd8b7e825f01bc54e40b987c609f47ae405b81b6168c62b40458266036c022800d0006016c05c807f032e014c5af81f5097e003406d8b5f004215dc38e82ad0dbe1b6c1ec81c30d8a055454c85a7001200ac5b18dd90ce21304194887e8173000c022813300b6014c6758003008a04cc02d805301b60084006899f16be1b6400680db16be169c47c8b6301722d6a02dc00d133e00a402d8189025e2c6c5c18f83018a12fc010800d0e3a0ab436d83d902aa1d6c5be8c510b5a14945c5840b086904be01483c90b462c640fa80c5097e008438e82ad0db61b741ec875b0ec22dec2d38b870e6215fc098848d01e2058202dc99f00520084006818900b61bbc5be8e7b025d016e4cf802903121bbc2d1899f0052008402d8b7a8313003440f4133826601120bcc5a315c104ce0b3899f001a04cc54540df895e04d407a80de828b326c7e340318792083432b81250061016e66c8cec808b000c02280530092036c5b08b5f0b2e35d45ae404981b60712022c0450006267c024814504761e2c02d8b85166206140f681b70b12325a02dc78b00420f6c0bc820b07b600841f18189057a016c32b845b0f1e04ac122418983e20622105c2ad0442090a0a2c1451eb907462d18b8480b7016c4b280271c7d05162c885a30f16) (ReplayFast.packedGroup 6 0x49e3e38365014103ae4c18174817b03ac05e4123818a12d41c6410d874a206a07bcd391a450016347800481bf139401181b70e05024e1ac809281bb0dc4086403980f600e206dc3dd1bdd035607c8234800b08c400240d39306384a04ac28503ad01b62298094803b040c00e405789ea103476c4017823a0d5c03d801700da015a068c3cb0399032e1048068817702ec0388599009502ee4e580510173163403840b184e63bc201fc067010e00fc023812307a2386c058805b013a012c2df80b38b3a0132058c3d11c36012c056c59300a1000600082d4814b00041a840a380022d2204fc00112fd027600089808137000457e409780022db2043c001162501f60008b6680e300045b4406b80022c9a033c00116c9016e000897c80b300044bd405580022d5a029c001143901460008b6a809b00045b7404b80022ce201fc001007e2b646348bdd01ae1664617403f80022c4c023800107a2386c01f8b68808f0004541403f8b322ce201cc11f04c233c2016cf09054601aa00dc5491e95000606d8001005a15dc00d81ca800316ac000400382de1e92000c003007200b40008e5b0ae500e62d580010341007e1d18e8f12723a0a00dc02d00060f9433585091cb60e7c0008041001a066444083cd0105000600f8001005a0034001801b00722c6c59780251c72333c3a886e1008e2d4406d8b5f07ca19ac2848e5b17060e7c25c8101132a00fc47c85ad09562df45c583fb035619c4150867f1399011e000801f005a0034001801b00722c6c0808b2f114a333c3a886e1004a036c5af8e5b170600cc1cf878913ea12e44ca8459007e16b447c8b8b0efe12ac5be83a707f6105474482a10f4e012a01cc0031a92006c01685770099005e03d8357108e04740678143002e355200fc01b005a00342bb8b75008e013200dc5a30002000c016800d03ea006c1cf80331cb60f943c48b2d0cd615240c28e530a12371c2d386df11022e1c36283b903b6007c05d821f07ea014a00dc00103ea0144163801b0072065c0808eab01b61b7c36b86e1164a25dc4b986c5193200942a4818503b6398c191805503862d6c21d89a9056a18bc1ba800f0c6a0dcc3968daf0e4a3b0a02ac003000200e40cb80db164a06140fa854900363aac36f86c503b6087c02885a716c60d642d18b5d07461b74658836d12f2040422c802d04720f141db837d0c4618ac02a40398036000c2d1802d02be2d7401c85a7170d00e600185a3005a057c2a4805107ae0dc41ab800300f612c401c8b7b08f21db46f78131108d00e61ab89ab006e00e432488e680a70e7c72d84d70066014c3c44055805a19c400181c7007e01f463a852719263d5c112828f1cea062c056405384721062028c001000600b400680511cb6014c2d18901169e000c1cf81050c6e019c36f86dd0a920db465885630962138415d846480a701440238003005a396c40140518002000c016801b01b6168c5a38b5d03ea057c0cb816902e60e9c028401b80a6036c00185a318ce2d72000c02d001a000c000803b00362a2a01cc08706ae26ac26282668037000c01c802d000200ec01f801a809718ac03e40398006000401d814c802f005c238401b8052059a000c04b00e2000400180770c2200b4006892d032e202c00d8b51019605a400180770c2224b4016800d0aee072c5c1805516fa00e47d64055805a00346a08fbd160900e601680030aee072c1eb8371001a265403b861103c20f3421b80f1007e3ef45828441056600e44988736807301741e6828d07ce05444338555064d006e00180770c2224b40cb805b02d2006c06d85a31889006e00180770b4601147de8b02800300b40068a8b009601c40ac802d001a086c001803f00b200a41d181c7032e01540008f7d0136036c55882d3003600e4270853f1d7a1acc46c40398a9218dc08181910ac61bc43bc80390e0e3ca4126401b8c6e040c45888db003613840c6837f013e23fa00dc6370206000c01f802d0322074c37882b10072006c75e807c80b300b40068059000601c4025815902f200b400680b300660e7c3c483e50cd6371c284863b07720e4405d84d7007e18dc04b839f0066073c11c8bc7051e06f406989668137169c05140978b72133c49a4001955e0004564404b800601ec6a3800305be00b400680db0096000a043c3630ce21314340407180063714038404b95aa057c02540718006319c00180db0eca00b4006804b15a901665a885a31599011e6e28002805b01c40168046805f0e8c1bd802f19b500b606d807100b2021c0388003005a15d404b81a7032e12fc1ed82d315020dac1564097805a1024106823e810f021c0388fb2810f000c633802c80e3000c6e2802c80b3167c2c88059185500ee03b8f2a805b00b401d8559009a00b401d80db00063644097406d8172132202cc0030b3e01b201dc03b005a011e06d8b608077164401680d080730d041a9835f0c3100b601d80031b2200b401c80470ace30ea023c00300b200ea01cc0030072026c6c88137005a348400180390136364401681370b3e1b3a01cc03b00060e7c1e5837d09ea13b43fa83fb04c6364409b802d0072011c01981cf0106021c03880f7012d01c60388ba1187d025e07881031fbe02c45d54087800601666c8802d042100ee09b802d007200ec02c80df1885016601c802d010d)))) (q (q (ReplayFast.packedGroup 6 0x27477e80e509e201c40db86f5026a05fc03e400780ce011c04b8017010e12d408080070012028c088806b004a15340f680690dbe1b5c36288830562262c03e84cb0fb236fa004c067008e005c04380970012014400580b9074604ba005c209010e040425a805308fe3aac01084e10b1a1b6c36e807102aa32c462e8d79007a0152004c007002e011c04b806b00ce002c6c880710796015c046805f010e040425a805b013a10c401282030dbe1b5c36e87010d8a1cec658801300aa13ec6c7879b1b1201f40048027081e0c74015801907f610142328d850c5615ac2708fc88033114402b805b013a3b640368d851b9219bc31e81b10c51004e02d809d0fea05a41fd8d2300f9002e0438053004238ec36d815518ba0154085806b1fb601c2003c067008e005c04384b5000a025c04d800b000e006402880b900a2150c0338441010e04041d1806b004a081c009806907f61b7c36b837b06fe0db448583b309c2163c2b180551afe013431582a106b21b044e6848b099500660038097000a016c04e8fa300e2006420280d1011316540264019802e021c04d8067008e040404e800700b600147d18071096a025c005806b003201542e3807d09f60f7c1b8820d0796110476c84db0582378c01580d1011e0fe4607840f0e7a3622015c4cf10ea000449b4019804a1fd41fd81ed0025001e04d80a3012e001c023400b80ce11040238087020212d403f80530042031471d81231d121b6c36e83410c5605543b08cb118ba22ec0b0865d00aa01f409883fb001600640288631009a02e40d583e300a6008402d809d01120e74035837b06fe081c1da83b719ea19bc31486bb093a0bd428d8816803306ac1f1805b013a0f2c068810b1376133c43a81530099005e002809d00ce025c00b81071c5a01f425083e10032014c03d89991a92033c130807100aa05ec6c7841102621d043b888e88033025c00b8e2d00fa019c21d84a1008e016c04e8021005601442a180dd00aa024c05180b9011a039c076839d012a391c334850106fa0ecc1db8018812b0e74083808d1a060dec7ee80c90766056a049c105136d00ae03380171c5a01f42508107011a011c002805b013a0f2c01583571f460834035822703da024c43a8001046500ae21d84a1014603a408283fb08be365c3b44017808e001404b802b133201c400b80738b1a014200bc097000a011c0158d4900aa0f7c04d805b013a019c00b81dd014500ae033809b01f6110402d809d00a60084015805100e6028c1ab811d0b1a01c4044806b07f6081c0098069093e128425986d700fa0134485805502120e7404a408980e6028c2a180fb088201ac10380690dbe1b5c1b687011932242c02a839d06fe13842b180890c5634ec158831104d21b22039c54301f611042c686370412032c03886df0dae1b741b6890b1962158c02a816f08c500f61ce82ba8057014c033809b01f6016c04e83cb005604747d1820d00d600f420280d110ea00040f688ae807b0274035805b1f4601c40108ed909c207b403486ff11e100ae04d800b8146001e039806a800b001c0258067012e0014043800b0096025c0568067000a012c04b802b1b2201c42cc80968057260c05180870096014c752806b0de200463848fc6800b012c04b8041002238b403e800500a6012c0358599128e01c4385810b0e7e3b5402a40118096025c056809b0082014c08d804b012e260c051806b014a08ac07e81af11360acc4ba87f31165002e04d80ad014a08ac07540078096019c04b8047000e01540058083010e00440158053007a02b2008c09700ce001c02a800b010e011c025809b08820044028890b0dae39aa008c09700ce012c023800700aa026c0088053007b36442cc807080673534035400b808e012c0208053001600461ef8371088235ea003c0470096019c0038083010e004404d802b00a600cc1cf80b1022a0ecc05e836e8057023408084b5018a38ec09186dd068a1d840518161022204c42bc401188820044029839f0162098c1d980510d520804215837e802312d40628e3b0db61b740aa8cb119a6197403883fb073a0dfc270803d00d5001e03380470096025c0208053000e002e04d8e2d002201f2003c14f013e01640038071021602b2003c02104ae1b7465886db02aa1b5c64c80fb0372334c155869b018e030c0b18007001600ac69d83250c2a1b0c13886ed027236fc07b854b01dd05be1fd84e11a1905ae0658cb3066500460f3802107c210ec6bd8d650022352a09bcf5f026d057e1e685bd04c9013e02781b2823f0acc0e94049868a18dc175403180ae1bbc204878f023e00c4024409583560f8c67a837d06fe0ed42068e471cbe08742808095037d042631f8108828b0f9c338867b028a08e209ec15f008100d62d480348277033c0838d0f06c604f404680cf00f608c44cf813b1a2e09540b5821a82db10c46598ca282d7047413641698796385a0b3c0cd0de1049e225808d0f2e049a0acc11102a3085c41340cd8e9a18dc06684b6829b2064436842310d505160d28cbe814f0f242048113011a0e1c78a80a71fba17aa0a1c4450ad1050627281ef11e1007e1e6801e826f0edc2ab85551c8e0e02099c99f005104be104812f19663aaa097c0ff096a11fc7e08d7881d712d408780d313060f4c0518103116e132c721848f01d5) (q (ReplayFast.packedGroup 6 0x4404b813f013619c400f8051009607a41f3804108b2028c07e81b30c6e0acc3ef83410d0e02ac39440418dde019a01ece2d013500d62c7804c806716a4025402d8fde02dc32f402b800601fa012ceab19663b7a00fc011001a025a008c577000e002e005805100ce272c03380610022000c19b400b801601aa00cc19d0135002e2c9804b0006014c011802b00ce0b9c03780a3010e02ec053878b013601540058c5c8013000c029400788b20012001c0030082012c0438007008e020c0048067000a12d40808577001a014410085a91d56013436e87611962006400f809b0cba3c2c1fd862f005a11ec3388025104e20f42fa87a30f4a1c5c3c8803306820d2c12c829510520a8c1d182f919760dfa019c165105a02fc17d80a8804b000c02080070106021c0048067096a011c08080050aee012c0068051040216a400c8eab0dba32c400f809b1e1618bc016847b009a19c4019865d07f61d840128165017e10bc698803505fe0adc05a814c806b214c35b885a804b002403380030096001c0238041010e001400680510b520134041801f005a19c423d84b50136080475586dd19623c2c317865d0dbe1c042bb809f00b200d442f85f50f461c5c077825900d600942718186806b00240018007000a003410b4033906a216443f830505fe17d4432886f0f461c5c12c402d8136021c03384b500fa132c0a38135107d007e0438067096a001400680190106011c0258051040204040ac401980ce011c043804b00a2080475586dd19621d8436f872b0202028c74d8049066600d409882b100ea026a004c0030082001c0418047010e012c00480a3068a07f407f80190136044c4168127104d00660018041000e00240438047014603fc6e280550b8e01f4001804b18ce102403885a500a2003428881f7009900260018041000e020c0238087070e026c079812b0096079c4138217001a00cc04b40078006012c0048067003e026c06980510032000c020800900ce007c04d814b0012019c00f809b01a601440168117000e00f404b402d800601040048067003e026c069805107a2012c0a581f90b26025a00fc00900ce000c0208087005a0144375801f014500b60168003007f156401a804a805b00240338003009600b405186eb025a01440038097003200f6004806707a2000c0258e5b028600ea003c00900ce1bac0038050807716a4026402d8012019c0018041010e007e07a804b068a0b1c06c82b30252392410a800d012e08ac05288b5029222ca004c459000a003402880030096002400cc5a500e100260018459000a0034028804b079a017404e805b003e0a3401a40078006164c0254003800e01446c88071001a025c0028dc500aa006402380030fda102404d80f30b8e01f42888088800f01ac003800908b6019a004c0070032011c01282070006040403486df0dba0db43628cb10012028c31b8e930c4601f41db802b012e006c0268605198a0fec1d78f5f06fd006e00d8238805711642bb800480131164002800900e2396c02a82c70032011c10380250006040403486dd19621b7c362836d0dae001c04f80590a9206146ec8edb1cc6087c03e8323005601343188fc5198a07646ea856319ba10f42ed84e30b6d00ae1ac8239192619c41db837d08e6188a004c2c70032011c001854909ca081c012810100d21b7c1b685630c6a163436e8cb10d8a1c04118809f00b206143b78dd9032a398c0da81ad0a3e0c8c11184d30e26075438c80090bb9001e00c8047004a081c0018231013e01641d1807109ca00ac0518549030a00b425a81010b1a01a436f86dd06da1c0436287610ac616840ca81931cc6376431a804d052606a40d68323043e342c38a800701820592016c1850006006402383a300e200ac051854909ca0094103823100ce00b401c80690dbe0db438086c50ac606540c98e631bb216842ec81ad064638ac3cc403981e600be1c3809a805b0e8c05c402b8032011c1d1807109ca0094103800301fe032c36f836d0e021b14013c549030a171200cc57500ee0144035803b0146009c1d1807109ca0062013c06b0aea014401d80a300ee005c00cc78500ce18dc08f81d301360ac42ea8ea6802f138447a400380d6021c03d8003009a005c028800d002600641ab820d1f4a195c09282bd05e200b200cc01700a2069c0094017809a005c2d08071027a001200bc1a7013a016c00b83c9005d005e02685a100e1000e043809d013e016400b80670032127c262800500fa15dc0068051004e028c0908047027607d4012809b01f63524034800300a9009e21d816d05be011a00cc09d002e019c067836300f63e7c0c08183014604c408d8107008e026c21886df0dae1b1464c80d4802f131c01c400387ba1044250843b0dae1b743a58edb1962036c24285450a8e348c25284610656000c3094013801a0012008c14f007d002621e843f0e8d001e12c826b0f3a18542b082311b9e18e2002c005000e16f40038097000a0f3405180671c36021c25a810300120144008805300ee3ef40094011814600440354013808a026a008c6370a860f3470d8087020612d4011820505ee03343668c5d01be01541ce8070801301ac1e68e1b010e15d402980c518de026c02b820f0146016c04e8009080a36146998071036e010c005c0110d990026029805d00b6) (ReplayFast.packedGroup 5 0x1c051801f005203c400680510c6e0074026845900d6004c0238431004e1b7c043802b0d8a009403e801b04360edc2ab802d10b9004e009801701ae021a00bc02901e2001c051801f001a014400b807d094e0334378800917c6043c04d401780720d041e6805d0012008c00380a3003e0074026802901e20034028863708b20bcc24f80df019a0b7403886cd073a005a01cc0070146007c01480f1001a014400484b502ce31aa009c0a3003a01340018007001a0144004804b03fe04640028013010a0d1403581af042a067a014c0a30072021c0818003000e003400f80290436097a014c00900d6008c00380a30076007c00e804d0072021c081800d00a218dc22c805b00ba0f341908d130492152406f80710052015478b807d05e6127c0668b948077028c01c80870206000c003800d00a2012c04281ff104e344c10c4039800e003402880a3000a01ac01f8027008e01e46894027800e001403e800d00a218dc21881050dbe1b5c36e836d0e021b146588ed107f6001c0068051040a002401186370a92037c0138edb00e213846868054803b001c006805100660074043800500fa0024003800d00a218c402d806b0a92037c2e180710052015200ec003029e00740af8007001a014402d8009008e16a471d802100961b6c0aa85a100e200a400b401d8d0a001c00684590b72007200fc00d03e6014200ec0a3020612ec003800d00a218c4004801f008e38ec0108e89041205ac36f86dd0872026c3958761011a007200fc0a30692040c25d814f000e003402886310d0a116400f809b011a043c46688c1099a11440578db5054e0a74050401f800e003402280508003025c00f800100e5002e010871d00c6082401c80a28003025c003800b000a00ac033801f0a2a0014004803b00ae1024473806b197214440db8001109d00ee00280870012031402d809d0a2a1eac40d810d07c605c4288806b000206dc410815d1029007e003806700e2007c04b80070016011c0338037800a021c03880090f16334402a401f9aea014200bcc5d00a9004e04380058006014c0208017008e0084002804b0102079c03286df0dae1b1464c801300a238b404d80fb009e028c08e81508027010422c8012800b00f400b8047008203ec00180530042016c04e8459000a0034028854903ea339436f86dd06da1b146588831009a26ac035862b026e006a00bc0d7003e01440258017098a00ea00bc04b003e014401d8011012e005c1da83b70289005e025801f00a2004404b805d0006014c02d809d051a010c1ad806b004606bc2d280710d2a00dc31586490e06138400b8efd0a5a2fa466384968087))) (q (q (ReplayFast.packedGroup 4 0xd40284015800e019c00c80a3005e006405180d900290066009809700fa004402380190136021c07f8009004215346804019800e019c0438013012e004402380ff0056002450181130122031440940158026025c008802b010e011c03e800700ce026c0a3813501e6091a009c013008e005400c806a802b004c0238015009a003402880d70065004e035800d00a200240098e5100e1004e0068051040e0024010807d000e019c045801300a9005600a80710036011c035800d00a213941b3800880370054038806b0036006600b80a3010e001c033800d00a201f40a5801880370034028800700ce0f4470d85a500950056006807d0232006c023800700ce016c00e801500a90076003806700123b543a0877100de210c04386b50135006e03e800700ce022c02a806b001a014410380990011004e76a8d870e79001e0048007001a00740268013008e007c0438e3b00d6008c03e801b0231008e003801d009a003402880090026011c00f80871c761b7c380806b028201c43628f25043e19c42c185031f7e015200fc01f000e00340288013008e07d4002807d0012008403580650037001c00680510a9208c400486df0dae1c0476d814100aa04cc03840138026006c090801b003f001400e804d000e003408c401b8026005e001815e8027) (ReplayFast.packedGroup 2 0x168401b400f8036001c033800f002a016c04e8031001e0054003806702ae012c00980b3012d003e009809700a20064051801b006a001c03383c9002a131c727809b0012004c04b8011008e008407c80cb0dae326403e844307c2150c77f800f0566038a00dc0070812019a00cc00700ce00542038013012e)) (q (ReplayFast.packedGroup 1 0x19c2048003001e00040068051088a152400280870012011c015800b03ea004436f804d06da130407040118006003c000800d00a2001c0338785008e) (ReplayFast.packedGroup 0 0xc007800107ce001400380670012005c2e94009800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24317 : (runProg 6 (evenMask 217) (s24317,get4 s24317 0) p24317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4526,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,Z6708,Z1111,Z1111⟩,⟨(R u98 Z2148 98),(R Z7506 u82 82),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3052⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4901 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1385 91),(R (R Z6892 u7 7) u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z7845,Z2392,Z2392⟩,Z3262⟩,⟨⟨Z686,Z5443,Z686,Z686⟩,⟨Z1541,(R (R Z7063 u7 7) u71 71),Z1541,Z1541⟩,Z2623,Z3495⟩,⟨⟨Z828,(R (R (R Z6140 u7 7) u71 71) u104 104),Z828,Z828⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R (R Z7166 u7 7) u71 71),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,(R Z2853 u120 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4748 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1152 21),(R (R Z6743 u7 7) u71 71),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2226 44),Z7640,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z5078 u36 36),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1423 91),Z6935,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2436 44),Z3280⟩,⟨⟨Z711,Z5606,Z711,Z711⟩,⟨(R u27 Z1560 27),(R (R (R Z7083 u7 7) u71 71) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 Z2658 56),Z3575⟩,⟨⟨(R u91 Z977 91),(R (R Z6168 u7 7) u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1854,Z7337,Z1854,Z1854⟩,(R u56 Z2870 56),Z3881⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4784 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1228,Z6791,Z1228,Z1228⟩,⟨(R u37 Z2285 37),Z7683,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3192⟩,⟨⟨(R u44 Z572 44),Z5146,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1496,Z6977,Z1496,Z1496⟩,Z2464,(R Z3316 u120 120)⟩,⟨⟨Z757,(R (R Z5960 u7 7) u71 71),Z757,Z757⟩,⟨Z1606,(R (R Z7115 u7 7) u71 71),Z1606,Z1606⟩,Z2700,Z3647⟩,⟨⟨Z1025,(R Z6366 u82 82),Z1025,Z1025⟩,⟨(R u101 Z1901 101),(R Z7408 u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),(R Z4018 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z4815 u8 8),Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6848 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2353 u38 38),Z7792,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3210⟩,⟨⟨(R Z642 u5 5),Z5356,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1513,Z7023,Z1513,Z1513⟩,Z2541,Z3380⟩,⟨⟨(R Z799 u8 8),(R (R Z6109 u7 7) u71 71),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1651,(R (R Z7143 u7 7) u71 71),Z1651,Z1651⟩,(R u56 Z2768 56),Z3743⟩,⟨⟨Z1095,Z6588,Z1095,Z1095⟩,⟨(R u37 Z1972 37),(R Z7467 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2974 121),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4582 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1115,(R Z6723 u104 104),Z1115,Z1115⟩,⟨(R u98 (R u74 Z2161 74) 98),(R Z7513 u82 82),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,Z3096⟩,⟨⟨Z406,Z4955,Z406,Z406⟩,⟨(R u91 Z1390 91),(R (R Z6897 u7 7) u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,Z7852,Z2406,Z2406⟩,(R u56 Z3266 56)⟩,⟨⟨Z699,Z5458,Z699,Z699⟩,⟨Z1545,(R (R Z7067 u7 7) u71 71),Z1545,Z1545⟩,Z2632,Z3519⟩,⟨⟨(R u65 Z872 65),(R (R Z6152 u7 7) u71 71),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1788 u36 36),(R (R Z7170 u7 7) u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2857 u120 120),Z3837⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4755 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z6747 u7 7) u71 71),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2233 44),Z7656,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3155⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5091,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1427 91),Z6944,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u44 Z2440 44),(R u56 Z3284 56)⟩,⟨⟨(R u74 Z715 74),Z5735,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1571 27),(R (R (R Z7089 u7 7) u71 71) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2676,Z3598⟩,⟨⟨Z989,Z6314,Z989,Z989⟩,⟨(R u37 Z1880 37),Z7347,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2874 56),Z3886⟩⟩,⟨⟨⟨Z174,(R Z4792 u8 8),Z174,Z174⟩,⟨Z1241,(R Z6800 u82 82),Z1241,Z1241⟩,⟨(R u101 Z2310 101),Z7727,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3197⟩,⟨⟨(R u74 Z592 74),Z5171,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1501,Z6983,Z1501,Z1501⟩,(R (R Z2482 u104 104) u108 108),Z3341⟩,⟨⟨(R Z774 u71 71),Z5984,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1622,(R (R (R Z7120 u7 7) u71 71) u104 104),Z1622,Z1622⟩,(R u37 (R u21 Z2710 21) 37),Z3666⟩,⟨⟨Z1035,(R Z6386 u82 82),Z1035,Z1035⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7428,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z2943 121),(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4849 u8 8) u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1307,Z6871,Z1307,Z1307⟩,⟨Z2367,(R Z7804 u104 104),Z2367,Z2367⟩,Z3234⟩,⟨⟨Z666,Z5387,Z666,Z666⟩,⟨Z1518,Z7031,Z1518,Z1518⟩,Z2568,Z3447⟩,⟨⟨Z808,(R (R (R Z6116 u7 7) u71 71) u82 82),Z808,Z808⟩,⟨Z1655,(R (R (R Z7148 u7 7) u71 71) u104 104),Z1655,Z1655⟩,Z2797,Z3749⟩,⟨⟨(R u21 Z1099 21),(R Z6614 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z7477,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u121 Z2978 121),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4726,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1141,(R (R Z6732 u7 7) u71 71),Z1141,Z1141⟩,⟨(R u44 Z2175 44),(R (R Z7531 u82 82) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u65 Z443 65),(R Z5018 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1395 27),Z6917,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2418,Z3271⟩,⟨⟨(R u74 Z703 74),(R Z5471 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1549,(R (R Z7073 u7 7) u71 71),Z1549,Z1549⟩,Z2644,Z3536⟩,⟨⟨Z905,(R (R Z6158 u7 7) u71 71),Z905,Z905⟩,⟨Z1811,Z7296,Z1811,Z1811⟩,(R u56 Z2862 56),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4759 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z6775,Z1201,Z1201⟩,⟨(R u44 Z2242 44),(R Z7662 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3172⟩,⟨⟨(R u91 Z546 91),Z5100,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,(R Z6950 u82 82),Z1447,Z1447⟩,(R u44 Z2446 44),Z3300⟩,⟨⟨Z724,(R Z5765 u36 36),Z724,Z724⟩,⟨(R u91 Z1585 91),(R (R (R Z7093 u7 7) u71 71) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2687,Z3615⟩,⟨⟨Z1002,Z6334,Z1002,Z1002⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7371 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u56 Z2878 56),(R Z3986 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z4801 u8 8),Z186,Z186⟩,⟨(R Z1251 u120 120),Z6820,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u101 Z2317 101),(R Z7774 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3201⟩,⟨⟨(R u74 Z603 74),Z5219,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1505,Z7003,Z1505,Z1505⟩,(R u57 Z2490 57),Z3355⟩,⟨⟨Z780,Z6020,Z780,Z780⟩,⟨Z1640,(R (R Z7125 u7 7) u71 71),Z1640,Z1640⟩,(R u101 Z2732 101),Z3690⟩,⟨⟨(R Z1039 u82 82),Z6472,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1940 101),Z7432,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2948 57),Z4142⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4853 u8 8),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u27 Z1377 27),Z6879,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2377,(R Z7815 u104 104),Z2377,Z2377⟩,Z3245⟩,⟨⟨Z671,Z5403,Z671,Z671⟩,⟨Z1531,Z7035,Z1531,Z1531⟩,(R u98 Z2579 98),Z3470⟩,⟨⟨Z818,(R (R Z6128 u7 7) u71 71),Z818,Z818⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7158 u7 7) u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2803 u120 120),Z3754⟩,⟨⟨(R u21 Z1103 21),(R Z6628 u104 104),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2096 121),Z7483,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2982 121),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4740 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u85 85),(R (R Z6737 u7 7) u71 71),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2219 u108 108),(R Z7552 u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z497 74),Z5072,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1400 27),Z6926,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2430,(R u56 Z3275 56)⟩,⟨⟨Z707,Z5507,Z707,Z707⟩,⟨Z1553,(R (R Z7078 u7 7) u71 71),Z1553,Z1553⟩,Z2649,Z3566⟩,⟨⟨(R u27 Z941 27),(R (R Z6162 u7 7) u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1815 u97 97),(R (R Z7312 u82 82) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u56 Z2866 56),Z3873⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4763 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u56 Z1210 56),(R Z6785 u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2276,Z7675,Z2276,Z2276⟩,Z3180⟩,⟨⟨(R u91 Z557 91),Z5115,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1477,(R Z6957 u82 82),Z1477,Z1477⟩,Z2450,(R Z3311 u120 120)⟩,⟨⟨(R Z749 u7 7),Z5851,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u91 Z1592 91),(R (R (R Z7110 u7 7) u71 71) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2695 u120 120),Z3620⟩,⟨⟨Z1008,Z6344,Z1008,Z1008⟩,⟨(R u101 Z1893 101),(R Z7399 u82 82),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2931 121),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4806 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6825,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z7784,Z2329,Z2329⟩,Z3206⟩,⟨⟨Z618,Z5320,Z618,Z618⟩,⟨Z1509,(R Z7010 u104 104),Z1509,Z1509⟩,(R u121 Z2523 121),Z3373⟩,⟨⟨Z787,(R (R Z6032 u7 7) u71 71),Z787,Z787⟩,⟨Z1647,(R (R Z7139 u7 7) u71 71),Z1647,Z1647⟩,Z2753,Z3696⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6570 u104 104),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1960 37),(R Z7453 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2953 57),Z4163⟩⟩,⟨⟨⟨Z393,(R (R Z4861 u8 8) u36 36),Z393,Z393⟩,⟨(R u91 Z1381 91),(R (R Z6886 u7 7) u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2381,Z7838,Z2381,Z2381⟩,Z3253⟩,⟨⟨Z679,Z5431,Z679,Z679⟩,⟨Z1536,(R (R Z7057 u7 7) u71 71),Z1536,Z1536⟩,Z2594,Z3475⟩,⟨⟨Z822,(R (R Z6136 u7 7) u71 71),Z822,Z822⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z7162 u7 7) u71 71),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u56 Z2807 56),Z3810⟩,⟨⟨Z1107,Z6674,Z1107,Z1107⟩,⟨(R Z2112 u97 97),Z7487,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 (R u91 Z3029 91) 121),Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4542,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,Z6710,Z1112,Z1112⟩,⟨(R u74 Z2150 74),(R Z7507 u82 82),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u44 Z3069 44)⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4902 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1387 91),(R (R (R Z6893 u7 7) u71 71) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z7846,Z2401,Z2401⟩,Z3263⟩,⟨⟨Z687,Z5452,Z687,Z687⟩,⟨Z1542,(R (R Z7064 u7 7) u71 71),Z1542,Z1542⟩,Z2626,Z3496⟩,⟨⟨Z829,(R (R Z6146 u7 7) u71 71),Z829,Z829⟩,⟨Z1765,(R (R Z7167 u7 7) u71 71),Z1765,Z1765⟩,(R Z2854 u120 120),Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4751 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1173 u7 7),(R (R Z6744 u7 7) u71 71),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2227 44),(R Z7652 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5081,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1424 91),(R Z6938 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2437,(R u56 Z3281 56)⟩,⟨⟨Z712,Z5657,Z712,Z712⟩,⟨(R u27 Z1564 27),(R (R (R Z7084 u7 7) u71 71) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u56 Z2660 56),Z3591⟩,⟨⟨(R u91 Z979 91),Z6286,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1860 98),Z7339,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u56 Z2871 56),Z3882⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4785 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1230,(R Z6794 u82 82),Z1230,Z1230⟩,⟨(R u37 Z2291 37),Z7685,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3193⟩,⟨⟨(R u44 Z574 44),(R Z5150 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1498 u85 85),Z6978,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2465,Z3317⟩,⟨⟨Z760,Z5970,Z760,Z760⟩,⟨Z1618,(R (R Z7116 u7 7) u71 71),Z1618,Z1618⟩,(R u37 Z2703 37),Z3661⟩,⟨⟨Z1032,(R (R Z6370 u82 82) u104 104),Z1032,Z1032⟩,⟨(R u101 Z1902 101),(R Z7409 u82 82),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2940 121),(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4827 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6857 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2354 u38 38),Z7794,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3211⟩,⟨⟨(R Z643 u5 5),(R Z5375 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1514,Z7025,Z1514,Z1514⟩,Z2548,Z3441⟩,⟨⟨(R Z801 u8 8),(R (R Z6110 u7 7) u71 71),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1652,(R (R Z7144 u7 7) u71 71),Z1652,Z1652⟩,(R Z2778 u38 38),Z3745⟩,⟨⟨(R u21 Z1096 21),Z6596,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1995 101),Z7474,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2975 121),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4662,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,Z6725,Z1135,Z1135⟩,⟨(R u74 Z2162 74),(R Z7516 u82 82),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4956 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1391 91),(R (R Z6898 u7 7) u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2414,Z3268⟩,⟨⟨Z700,Z5462,Z700,Z700⟩,⟨Z1546,(R (R (R Z7068 u7 7) u71 71) u82 82),Z1546,Z1546⟩,Z2639,Z3521⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z6154 u7 7) u71 71),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1791,(R (R Z7171 u7 7) u71 71),Z1791,Z1791⟩,Z2858,Z3839⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4756 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z6765 u82 82),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2235 44),Z7657,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3158⟩,⟨⟨(R u27 Z522 27),(R Z5092 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z6945,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u44 Z2441 44),Z3291⟩,⟨⟨(R u74 Z716 74),Z5737,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1572 27),(R (R (R Z7090 u7 7) u71 71) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2677,Z3603⟩,⟨⟨Z992,(R Z6318 u104 104),Z992,Z992⟩,⟨(R u37 Z1882 37),Z7351,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u56 Z2875 56),(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z177,(R Z4793 u8 8),Z177,Z177⟩,⟨Z1244,(R Z6801 u82 82),Z1244,Z1244⟩,⟨(R u101 Z2311 101),(R Z7770 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3198⟩,⟨⟨(R u74 Z593 74),Z5175,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1502,Z6986,Z1502,Z1502⟩,(R (R Z2483 u104 104) u108 108),Z3351⟩,⟨⟨(R Z775 u71 71),Z5994,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1623,(R (R Z7122 u7 7) u71 71),Z1623,Z1623⟩,(R u37 Z2712 37),Z3668⟩,⟨⟨(R Z1036 u82 82),(R Z6394 u82 82),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7429,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z2944 121),Z4114⟩⟩,⟨⟨⟨Z287,(R Z4850 u8 8),Z287,Z287⟩,⟨(R Z1330 u10 10),Z6872,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2371,(R Z7807 u104 104),Z2371,Z2371⟩,Z3236⟩,⟨⟨Z668,Z5390,Z668,Z668⟩,⟨Z1524,Z7032,Z1524,Z1524⟩,(R u98 Z2570 98),Z3449⟩,⟨⟨Z811,(R (R Z6122 u7 7) u71 71),Z811,Z811⟩,⟨Z1656,(R (R (R Z7149 u7 7) u71 71) u104 104),Z1656,Z1656⟩,(R Z2800 u120 120),Z3750⟩,⟨⟨(R u21 Z1100 21),(R Z6616 u104 104),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u56 Z2019 56),Z7479,(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R u121 Z2979 121),Z4258⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4733 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z6733 u7 7) u71 71),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2207,(R Z7533 u82 82),Z2207,Z2207⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z447 65),Z5029,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1396 27),Z6920,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2420,(R u56 Z3272 56)⟩,⟨⟨(R u74 Z704 74),Z5485,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1550,(R (R (R Z7074 u7 7) u71 71) u104 104),Z1550,Z1550⟩,Z2646,Z3539⟩,⟨⟨Z906,(R (R Z6159 u7 7) u71 71),Z906,Z906⟩,⟨(R Z1812 u97 97),(R Z7299 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u56 Z2863 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4760 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1205 56),Z6777,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7663 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3174⟩,⟨⟨(R u91 Z548 91),Z5103,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1455 21),(R (R Z6951 u82 82) u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u44 Z2447 44),Z3302⟩,⟨⟨Z725,(R Z5771 u36 36),Z725,Z725⟩,⟨(R u91 Z1586 91),(R (R (R Z7094 u7 7) u71 71) u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2688,Z3616⟩,⟨⟨Z1003,Z6336,Z1003,Z1003⟩,⟨(R u101 Z1889 101),(R Z7373 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 Z2879 56),(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4802 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1252 u120 120),(R Z6821 u104 104),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u101 Z2320 101),(R Z7775 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3202⟩,⟨⟨(R u74 Z605 74),Z5315,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1506,Z7005,Z1506,Z1506⟩,Z2511,Z3357⟩,⟨⟨Z781,Z6022,Z781,Z781⟩,⟨Z1641,(R (R Z7126 u7 7) u71 71),Z1641,Z1641⟩,(R u101 Z2734 101),Z3691⟩,⟨⟨Z1040,Z6480,Z1040,Z1040⟩,⟨(R u101 Z1941 101),Z7438,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2949 57),Z4146⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4856 u8 8),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1378 91),Z6881,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2378,Z7835,Z2378,Z2378⟩,Z3246⟩,⟨⟨Z673,Z5405,Z673,Z673⟩,⟨Z1533,(R (R Z7053 u7 7) u71 71),Z1533,Z1533⟩,(R u98 Z2581 98),Z3471⟩,⟨⟨Z819,(R (R Z6133 u7 7) u71 71),Z819,Z819⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7159 u7 7) u71 71),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2804,Z3756⟩,⟨⟨(R u21 Z1104 21),Z6660,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2102 121),Z7484,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3003 27) 57),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4741 u8 8) u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z6739 u7 7) u71 71),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2220 u108 108),(R Z7555 u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z498 74),Z5074,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1401 27),Z6928,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2432,Z3276⟩,⟨⟨(R u74 Z708 74),Z5587,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1554 27),(R (R Z7079 u7 7) u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2651,Z3570⟩,⟨⟨(R u27 Z945 27),(R (R Z6163 u7 7) u71 71),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1817 u97 97),(R Z7314 u82 82),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u56 Z2867 56),Z3875⟩⟩,⟨⟨⟨Z141,(R Z4765 u8 8),Z141,Z141⟩,⟨(R u56 Z1214 56),Z6787,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z2278 37),Z7676,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3181⟩,⟨⟨(R u91 Z558 91),Z5116,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1483,Z6973,Z1483,Z1483⟩,Z2451,(R Z3312 u120 120)⟩,⟨⟨Z751,Z5854,Z751,Z751⟩,⟨(R u91 Z1596 91),(R (R Z7112 u7 7) u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2696 u120 120),Z3642⟩,⟨⟨Z1014,Z6346,Z1014,Z1014⟩,⟨(R u101 Z1895 101),(R (R Z7403 u82 82) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2933 121),(R (R Z4010 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4810 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6826,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,Z7786,Z2341,Z2341⟩,Z3207⟩,⟨⟨Z621,Z5325,Z621,Z621⟩,⟨Z1510,(R Z7012 u104 104),Z1510,Z1510⟩,(R u121 Z2529 121),Z3375⟩,⟨⟨Z789,(R Z6046 u82 82),Z789,Z789⟩,⟨Z1648,(R (R Z7140 u7 7) u71 71),Z1648,Z1648⟩,(R u56 Z2757 56),Z3727⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6572 u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1961 37),Z7460,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2954 57),Z4178⟩⟩,⟨⟨⟨Z396,(R Z4876 u8 8),Z396,Z396⟩,⟨(R u91 Z1382 91),(R (R (R Z6887 u7 7) u71 71) u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z7840,Z2382,Z2382⟩,Z3257⟩,⟨⟨Z680,Z5432,Z680,Z680⟩,⟨Z1537,(R (R Z7059 u7 7) u71 71),Z1537,Z1537⟩,Z2600,Z3488⟩,⟨⟨Z824,(R (R (R Z6137 u7 7) u71 71) u104 104),Z824,Z824⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z7163 u7 7) u71 71),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R u56 Z2808 56),Z3811⟩,⟨⟨Z1108,Z6676,Z1108,Z1108⟩,⟨Z2117,Z7488,Z2117,Z2117⟩,(R u121 (R u91 Z3038 91) 121),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,(R (R Z6713 u7 7) u71 71),Z1113,Z1113⟩,⟨(R u98 (R u74 Z2152 74) 98),(R Z7509 u82 82),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,Z3074⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4903 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1388 91),(R (R Z6895 u7 7) u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,Z7849,Z2403,Z2403⟩,Z3264⟩,⟨⟨Z691,(R Z5454 u36 36),Z691,Z691⟩,⟨Z1543,(R (R Z7065 u7 7) u71 71),Z1543,Z1543⟩,Z2627,Z3508⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6148 u7 7) u71 71),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1786 u36 36),(R (R Z7168 u7 7) u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2855 u120 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4752 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R (R Z6745 u7 7) u71 71),Z1181,Z1181⟩,⟨(R u44 Z2229 44),Z7654,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5089,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1425 91),Z6940,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2438,(R u56 Z3282 56)⟩,⟨⟨Z713,Z5661,Z713,Z713⟩,⟨(R u27 Z1565 27),(R (R (R Z7086 u7 7) u71 71) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u56 Z2665 56),Z3593⟩,⟨⟨(R u91 Z980 91),(R Z6294 u82 82),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7340,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u56 Z2872 56),Z3883⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4787 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1233,(R Z6795 u82 82),Z1233,Z1233⟩,⟨(R u101 Z2304 101),Z7701,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3194⟩,⟨⟨(R u44 Z583 44),(R Z5154 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1499 u85 85),Z6979,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2471,Z3326⟩,⟨⟨(R Z771 u71 71),(R Z5974 u82 82),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1620,(R (R Z7117 u7 7) u71 71),Z1620,Z1620⟩,(R u37 Z2706 37),Z3663⟩,⟨⟨Z1033,(R (R Z6372 u82 82) u104 104),Z1033,Z1033⟩,⟨(R u101 Z1903 101),Z7425,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2941 121),(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4831 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6859 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2355 u38 38),Z7795,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3232⟩,⟨⟨Z647,Z5382,Z647,Z647⟩,⟨Z1515,Z7026,Z1515,Z1515⟩,Z2554,Z3443⟩,⟨⟨(R Z803 u8 8),(R (R Z6112 u7 7) u71 71),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1653,(R (R (R Z7146 u7 7) u71 71) u104 104),Z1653,Z1653⟩,Z2784,Z3746⟩,⟨⟨(R u21 Z1097 21),Z6598,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1996 101),Z7475,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2976 121),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1136,Z6727,Z1136,Z1136⟩,⟨(R u98 (R u74 Z2163 74) 98),(R Z7518 u82 82),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5013 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1392 91),(R (R Z6899 u7 7) u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2415,(R u56 Z3269 56)⟩,⟨⟨Z701,(R Z5465 u36 36),Z701,Z701⟩,⟨Z1547,(R (R Z7070 u7 7) u71 71),Z1547,Z1547⟩,Z2641,Z3524⟩,⟨⟨Z898,(R (R Z6156 u7 7) u71 71),Z898,Z898⟩,⟨Z1799,(R (R Z7172 u7 7) u71 71),Z1799,Z1799⟩,(R u56 Z2860 56),Z3841⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4757 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1198 u71 71) u85 85),Z6767,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2236 44),Z7658,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3161⟩,⟨⟨(R u91 Z541 91),Z5095,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),(R Z6947 u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2442 44),Z3293⟩,⟨⟨Z717,Z5751,Z717,Z717⟩,⟨(R u91 Z1580 91),(R (R (R Z7091 u7 7) u71 71) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2681,Z3613⟩,⟨⟨Z993,(R Z6320 u104 104),Z993,Z993⟩,⟨(R u37 Z1883 37),(R Z7362 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u56 Z2876 56),(R Z3978 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z4794 u8 8),Z184,Z184⟩,⟨(R Z1249 u120 120),(R Z6803 u82 82),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2313 101),(R Z7771 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3199⟩,⟨⟨Z596,Z5176,Z596,Z596⟩,⟨Z1503,Z6988,Z1503,Z1503⟩,(R Z2485 u104 104),Z3352⟩,⟨⟨(R Z776 u71 71),Z6014,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1628,(R (R Z7123 u7 7) u71 71),Z1628,Z1628⟩,(R u37 (R u21 Z2716 21) 37),Z3670⟩,⟨⟨(R Z1037 u82 82),Z6458,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7430,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u121 Z2945 121),Z4130⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4851 u8 8),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1345 74),Z6874,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2374,(R Z7810 u104 104),Z2374,Z2374⟩,Z3239⟩,⟨⟨Z669,Z5394,Z669,Z669⟩,⟨Z1527,Z7033,Z1527,Z1527⟩,(R u98 Z2573 98),Z3463⟩,⟨⟨Z812,(R (R Z6124 u7 7) u71 71),Z812,Z812⟩,⟨Z1657,(R (R (R Z7150 u7 7) u71 71) u104 104),Z1657,Z1657⟩,(R Z2801 u120 120),Z3752⟩,⟨⟨(R u21 Z1101 21),(R Z6618 u104 104),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7480,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2980 121),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4735 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R (R Z6734 u7 7) u71 71) u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2214,(R Z7538 u82 82),Z2214,Z2214⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z5065,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1398 27),Z6921,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2427,(R u56 Z3273 56)⟩,⟨⟨Z705,Z5488,Z705,Z705⟩,⟨Z1551,(R (R Z7076 u7 7) u71 71),Z1551,Z1551⟩,Z2647,Z3540⟩,⟨⟨Z908,(R (R Z6160 u7 7) u71 71),Z908,Z908⟩,⟨(R Z1813 u97 97),Z7301,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u56 Z2864 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4761 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,(R Z6779 u82 82),Z1206,Z1206⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7665 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3175⟩,⟨⟨(R u91 Z554 91),Z5104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1470,(R Z6953 u82 82),Z1470,Z1470⟩,(R u44 Z2448 44),Z3306⟩,⟨⟨Z728,(R Z5772 u36 36),Z728,Z728⟩,⟨(R u91 Z1590 91),(R (R Z7107 u7 7) u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2689,Z3617⟩,⟨⟨Z1004,Z6338,Z1004,Z1004⟩,⟨(R u101 Z1891 101),(R Z7376 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u56 Z2882 56),(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4803 u8 8) u36 36),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1253 u120 120),Z6823,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u101 Z2322 101),Z7782,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3203⟩,⟨⟨Z608,Z5316,Z608,Z608⟩,⟨Z1507,Z7006,Z1507,Z1507⟩,(R u121 Z2516 121),Z3359⟩,⟨⟨Z783,(R (R Z6030 u7 7) u71 71),Z783,Z783⟩,⟨Z1642,(R (R Z7127 u7 7) u71 71),Z1642,Z1642⟩,(R u101 Z2738 101),Z3692⟩,⟨⟨(R Z1041 u82 82),Z6484,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1958,Z7440,Z1958,Z1958⟩,(R u57 Z2950 57),(R Z4150 u36 36)⟩⟩,⟨⟨⟨Z390,(R Z4857 u8 8),Z390,Z390⟩,⟨(R u91 Z1379 91),Z6882,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2379,Z7836,Z2379,Z2379⟩,Z3247⟩,⟨⟨Z674,Z5409,Z674,Z674⟩,⟨Z1534,(R (R (R Z7054 u7 7) u71 71) u82 82),Z1534,Z1534⟩,(R u98 Z2584 98),Z3472⟩,⟨⟨Z820,(R (R Z6134 u7 7) u71 71),Z820,Z820⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7160 u7 7) u71 71),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2805 u120 120),Z3773⟩,⟨⟨(R u21 Z1105 21),Z6666,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2106 121),Z7485,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4742 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u82 82),(R (R (R Z6740 u7 7) u71 71) u104 104),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2221 u108 108),(R Z7564 u82 82),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z501 74),Z5076,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1421 91),(R Z6932 u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2434,Z3277⟩,⟨⟨(R u74 Z709 74),Z5596,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1558 27),(R (R Z7080 u7 7) u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u56 Z2652 56),Z3572⟩,⟨⟨(R u91 Z967 91),(R (R Z6164 u7 7) u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1847 98),(R Z7317 u82 82),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u56 Z2868 56),Z3879⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4767 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u56 Z1216 56),Z6788,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z2281 37),Z7678,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3186⟩,⟨⟨Z560,Z5127,Z560,Z560⟩,⟨(R Z1494 u85 85),(R Z6974 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u44 Z2452 44),(R Z3314 u120 120)⟩,⟨⟨Z753,(R (R Z5883 u7 7) u71 71),Z753,Z753⟩,⟨(R u91 Z1597 91),(R (R Z7113 u7 7) u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2698 u120 120),Z3644⟩,⟨⟨Z1021,(R Z6354 u82 82),Z1021,Z1021⟩,⟨(R u101 Z1896 101),(R Z7405 u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2934 121),(R (R Z4011 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4811 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6827,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2350 u38 38),Z7789,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3208⟩,⟨⟨(R Z639 u5 5),Z5341,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1511,(R Z7015 u104 104),Z1511,Z1511⟩,(R u121 Z2532 121),Z3376⟩,⟨⟨Z793,(R (R Z6106 u7 7) u71 71),Z793,Z793⟩,⟨Z1649,(R (R Z7141 u7 7) u71 71),Z1649,Z1649⟩,Z2762,Z3729⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6582,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1969 37),(R Z7462 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2956 57),Z4182⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4886 u8 8),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u91 Z1383 91),(R (R Z6889 u7 7) u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z7843,Z2388,Z2388⟩,Z3258⟩,⟨⟨Z681,Z5436,Z681,Z681⟩,⟨Z1539,(R (R (R Z7060 u7 7) u71 71) u104 104),Z1539,Z1539⟩,Z2616,Z3489⟩,⟨⟨Z826,(R (R (R Z6138 u7 7) u71 71) u104 104),Z826,Z826⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z7164 u7 7) u71 71),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R u56 Z2811 56),Z3816⟩,⟨⟨Z1109,Z6694,Z1109,Z1109⟩,⟨(R u44 Z2118 44),(R Z7501 u82 82),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,Z6719,Z1114,Z1114⟩,⟨(R u98 Z2160 98),(R Z7510 u82 82),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3093⟩,⟨⟨(R Z405 u104 104),Z4954,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1389 91),(R (R Z6896 u7 7) u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,Z7850,Z2404,Z2404⟩,Z3265⟩,⟨⟨(R u74 Z698 74),Z5456,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1544,(R (R Z7066 u7 7) u71 71),Z1544,Z1544⟩,Z2630,Z3517⟩,⟨⟨(R u1 Z840 1),(R (R Z6150 u7 7) u71 71),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1787 u36 36),(R (R Z7169 u7 7) u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2856 u120 120),Z3835⟩⟩,⟨⟨⟨Z88,(R Z4753 u8 8),Z88,Z88⟩,⟨Z1183,(R (R Z6746 u7 7) u71 71),Z1183,Z1183⟩,⟨(R u44 Z2230 44),Z7655,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5090,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1426 91),Z6942,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2439,Z3283⟩,⟨⟨(R u74 Z714 74),Z5725,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1570 27),(R (R (R (R Z7087 u7 7) u71 71) u82 82) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2675,Z3596⟩,⟨⟨(R u91 Z982 91),Z6306,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),Z7341,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2873 56),Z3884⟩⟩,⟨⟨⟨Z172,(R Z4788 u8 8),Z172,Z172⟩,⟨Z1239,(R (R Z6798 u82 82) u104 104),Z1239,Z1239⟩,⟨(R u101 Z2307 101),Z7719,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3195⟩,⟨⟨(R u44 Z585 44),Z5165,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1500,Z6980,Z1500,Z1500⟩,Z2477,Z3339⟩,⟨⟨(R Z772 u71 71),Z5982,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1621,(R (R Z7119 u7 7) u71 71),Z1621,Z1621⟩,(R u37 Z2708 37),Z3665⟩,⟨⟨Z1034,(R Z6378 u82 82),Z1034,Z1034⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z7426 u104 104),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2942 121),(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4842 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6870,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,(R Z7803 u104 104),Z2361,Z2361⟩,Z3233⟩,⟨⟨Z665,Z5383,Z665,Z665⟩,⟨Z1517,Z7027,Z1517,Z1517⟩,Z2559,Z3446⟩,⟨⟨Z805,(R (R (R Z6114 u7 7) u71 71) u82 82),Z805,Z805⟩,⟨Z1654,(R (R (R Z7147 u7 7) u71 71) u104 104),Z1654,Z1654⟩,Z2786,Z3747⟩,⟨⟨(R u21 Z1098 21),Z6600,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1998 101),Z7476,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2977 121),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1137,Z6729,Z1137,Z1137⟩,⟨Z2170,(R Z7519 u82 82),Z2170,Z2170⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5014 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1393 91),(R (R Z6900 u7 7) u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2417,Z3270⟩,⟨⟨(R u74 Z702 74),(R Z5466 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1548,(R (R Z7071 u7 7) u71 71),Z1548,Z1548⟩,Z2642,Z3525⟩,⟨⟨Z904,(R (R Z6157 u7 7) u71 71),Z904,Z904⟩,⟨Z1801,(R Z7293 u82 82),Z1801,Z1801⟩,(R u56 Z2861 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4758 u8 8) u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z6771 u104 104),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2239 44),(R Z7661 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3166⟩,⟨⟨(R u91 Z544 91),Z5099,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),(R Z6948 u82 82),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2444,Z3294⟩,⟨⟨Z721,(R Z5761 u36 36),Z721,Z721⟩,⟨(R u91 Z1584 91),(R (R (R Z7092 u7 7) u71 71) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2682,Z3614⟩,⟨⟨Z1001,Z6326,Z1001,Z1001⟩,⟨(R u37 Z1885 37),Z7366,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2877 56),(R Z3982 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z4796 u8 8),Z185,Z185⟩,⟨(R Z1250 u120 120),(R Z6804 u82 82),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2316 101),(R Z7772 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3200⟩,⟨⟨(R u74 Z602 74),Z5177,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1504,(R Z7001 u104 104),Z1504,Z1504⟩,(R (R Z2487 u104 104) u108 108),Z3353⟩,⟨⟨Z777,Z6016,Z777,Z777⟩,⟨Z1631,(R (R Z7124 u7 7) u71 71),Z1631,Z1631⟩,(R u101 Z2729 101),Z3689⟩,⟨⟨(R Z1038 u82 82),Z6460,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1939 101),Z7431,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2947 57),Z4138⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4852 u8 8),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1355 u82 82),Z6878,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2376,(R Z7811 u104 104),Z2376,Z2376⟩,Z3240⟩,⟨⟨Z670,Z5400,Z670,Z670⟩,⟨Z1528,Z7034,Z1528,Z1528⟩,Z2578,Z3469⟩,⟨⟨Z817,(R (R Z6126 u7 7) u71 71),Z817,Z817⟩,⟨Z1658,(R (R (R Z7151 u7 7) u71 71) u104 104),Z1658,Z1658⟩,(R Z2802 u120 120),Z3753⟩,⟨⟨(R u21 Z1102 21),(R Z6626 u104 104),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2093 121),Z7482,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2981 121),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4736 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z6736 u7 7) u71 71),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2217 u108 108),(R (R Z7540 u82 82) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z489 74),Z5066,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1399 27),(R Z6924 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2429,Z3274⟩,⟨⟨Z706,Z5491,Z706,Z706⟩,⟨Z1552,(R (R Z7077 u7 7) u71 71),Z1552,Z1552⟩,(R u56 Z2648 56),Z3564⟩,⟨⟨Z909,(R (R Z6161 u7 7) u71 71),Z909,Z909⟩,⟨(R Z1814 u97 97),(R Z7308 u82 82),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u56 Z2865 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4762 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1208 56),Z6781,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7674,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3178⟩,⟨⟨(R u91 Z555 91),Z5108,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1476,(R Z6956 u82 82),Z1476,Z1476⟩,Z2449,Z3309⟩,⟨⟨Z731,Z5844,Z731,Z731⟩,⟨(R u91 Z1591 91),(R (R Z7109 u7 7) u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2693,Z3619⟩,⟨⟨Z1005,Z6342,Z1005,Z1005⟩,⟨(R u101 Z1892 101),Z7394,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2929 57),(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4805 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1254,Z6824,Z1254,Z1254⟩,⟨Z2325,Z7783,Z2325,Z2325⟩,Z3204⟩,⟨⟨(R Z616 u108 108),Z5319,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1508,Z7008,Z1508,Z1508⟩,(R u121 Z2519 121),Z3372⟩,⟨⟨Z784,(R (R Z6031 u7 7) u71 71),Z784,Z784⟩,⟨Z1646,(R (R (R Z7137 u7 7) u71 71) u104 104),Z1646,Z1646⟩,(R u101 Z2740 101),Z3694⟩,⟨⟨(R u21 Z1051 21),Z6528,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1959 37),Z7442,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2952 57),Z4162⟩⟩,⟨⟨⟨Z391,(R Z4858 u8 8),Z391,Z391⟩,⟨(R u91 Z1380 91),(R (R Z6885 u7 7) u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2380,Z7837,Z2380,Z2380⟩,Z3251⟩,⟨⟨Z675,Z5423,Z675,Z675⟩,⟨Z1535,(R (R Z7056 u7 7) u71 71),Z1535,Z1535⟩,(R Z2589 u82 82),Z3473⟩,⟨⟨Z821,(R (R Z6135 u7 7) u71 71),Z821,Z821⟩,⟨(R u98 Z1752 98),(R (R Z7161 u7 7) u71 71),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2806,Z3786⟩,⟨⟨Z1106,Z6670,Z1106,Z1106⟩,⟨(R u121 Z2109 121),Z7486,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3014 27) 57),Z4322⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4744 u8 8),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1148,(R (R Z6742 u7 7) u71 71),Z1148,Z1148⟩,⟨(R u44 Z2224 44),(R Z7565 u82 82),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z504 74),Z5077,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1422 91),Z6934,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2435,(R u56 Z3279 56)⟩,⟨⟨(R u74 Z710 74),Z5602,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1559 27),(R (R Z7081 u7 7) u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 Z2654 56),Z3574⟩,⟨⟨(R u91 Z971 91),(R (R Z6166 u7 7) u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1848 98),Z7334,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u56 Z2869 56),Z3880⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4777 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u56 Z1219 56),Z6790,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z2284 37),Z7680,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3188⟩,⟨⟨Z565,Z5142,Z565,Z565⟩,⟨(R Z1495 u85 85),Z6976,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u44 Z2453 44),(R Z3315 u120 120)⟩,⟨⟨Z754,(R (R Z5958 u7 7) u71 71),Z754,Z754⟩,⟨(R u91 Z1598 91),(R (R Z7114 u7 7) u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2699 u120 120),Z3645⟩,⟨⟨Z1022,(R Z6356 u82 82),Z1022,Z1022⟩,⟨(R u101 Z1897 101),(R Z7406 u82 82),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2936 121),(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4812 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6835,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2351 u38 38),Z7791,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3209⟩,⟨⟨(R Z640 u5 5),Z5352,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1512,Z7022,Z1512,Z1512⟩,(R Z2537 u97 97),Z3378⟩,⟨⟨Z796,(R (R Z6108 u7 7) u71 71),Z796,Z796⟩,⟨Z1650,(R (R Z7142 u7 7) u71 71),Z1650,Z1650⟩,(R u56 Z2764 56),Z3742⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6584,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1970 37),(R Z7463 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2973 121),Z4210⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R Z4888 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1384 91),(R (R Z6890 u7 7) u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,Z7844,Z2389,Z2389⟩,Z3260⟩,⟨⟨Z685,Z5441,Z685,Z685⟩,⟨Z1540,(R (R Z7062 u7 7) u71 71),Z1540,Z1540⟩,Z2621,Z3491⟩,⟨⟨Z827,(R (R (R Z6139 u7 7) u71 71) u104 104),Z827,Z827⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z7165 u7 7) u71 71),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,(R u56 Z2813 56),Z3817⟩,⟨⟨Z1110,Z6698,Z1110,Z1110⟩,⟨(R u44 Z2129 44),(R (R Z7504 u82 82) u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4502⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24317 ok24317)
