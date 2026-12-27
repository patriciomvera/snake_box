import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s34526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 1144021520621748288) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 1135009369001164858) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 107761535320076) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9740061028098481635332) (lf 3244363) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906349229) (lf 756688307798474776) (lf 15906349229) (lf 15906349229)) (node (lf 14966972559) (lf 1112497969007476748) (lf 14966972559) (lf 14966972559)) (node (lf 13429788193594314358828) (lf 8560289127390813863950) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564823) (lf 837755300114546716) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 13154803780) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 15972810788) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878293) (lf 878307491728326696) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021045) (lf 9297942731852075089960) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556818524) (lf 8191020976244990836744) (lf 193520556818524) (lf 193520556818524)) (lf 16980549869))) (node (node (node (lf 1597573) (lf 3457315) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1117009268907638868) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 9150620998433449492552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 5682263785514463297550) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 221195) (lf 3277149) (lf 221195) (lf 221195)) (node (lf 1071961176664227982) (lf 7084261378811794538524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 9530433550) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856700463) (lf 108861583835156) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429659287) (lf 139651063988235) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 1026906484464451612) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 1044943972181000243) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1040503) (lf 8560280145480326545468) (lf 1040503) (lf 1040503))) (node (node (lf 121506572181645) (lf 878307491996762156) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298010295745849426076) (lf 8486529186987256873000) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 7231970428395444469768) (lf 1876069) (lf 1876069)) (lf 17114816751))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 7046897705) (lf 1035953271707844708) (lf 7046897705) (lf 7046897705)) (node (lf 13490495625) (lf 9298185957018279116896) (lf 13490495625) (lf 13490495625)) (node (lf 1117020816129425608) (lf 8781343811501069385742) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927837191354310790) (lf 3457383) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 434227) (lf 9150341751067296202780) (lf 434227) (lf 434227)) (node (lf 134705007206549) (lf 1044916484390150164) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946281) (lf 8117414153830718210074) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 878294296783290396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751532957909018) (lf 7084306415907579953182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135028616763703452) (lf 15972810803) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8523849851) (lf 8707908145663846449220) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915351) (lf 107214061568046) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 9150449846254446313516) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 8707854069482969071624) (lf 130307766132963) (lf 130307766132963)) (lf 139654890193120))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 128654538801314) (lf 6346382606463792283672) (lf 128654538801314) (lf 128654538801314)) (node (lf 128657491869890) (lf 1112470480947937288) (lf 128657491869890) (lf 128657491869890)) (node (lf 16846282987) (lf 7305793436785970806798) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675520925874) (lf 7822203199355556839452) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122609976533143) (lf 120952453488676) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 8781650062872800903194) (lf 2023635) (lf 2023635))) (node (node (lf 837756402579759250) (lf 878294296917508126) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860077) (lf 1026907583976079390) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862875) (lf 8781280757807751200776) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 130856648556636) (lf 2072701) (lf 2072701))) (node (node (lf 6510092319) (lf 900827140340645946) (lf 6510092319) (lf 6510092319)) (node (lf 811075) (lf 9298194936729743179822) (lf 811075) (lf 811075)) (node (lf 61029808136231) (lf 8707529812508821061644) (lf 61029808136231) (lf 61029808136231)) (lf 3293449)))) (node (node (node (node (lf 155655) (lf 3227927) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 1026930679290298440) (lf 55528894341157) (lf 55528894341157)) (node (lf 47833655336967) (lf 954868681635692608) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129454243913) (lf 108861046964236) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9740205152083657170950) (lf 3277139) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1433647) (lf 7822284261949826400280) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 16577036300) (lf 1843401) (lf 1843401)) (node (lf 130307833233580) (lf 84672327663636) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023575) (lf 864776897878818844) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 990899678147739716) (lf 14967070875) (lf 14967070875)) (node (lf 16980582645) (lf 7305793462074738245692) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241624093) (lf 1008913530189774888) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138605) (lf 8265006128515753967656) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843421) (lf 7231817306008113594376) (lf 1843421) (lf 1843421)) (lf 16980484285))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1026938375871692886) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 8412724220483030745172) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 7305577264003856629774) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1206988891270258698) (lf 3277151) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7583686697) (lf 6346436651858344083484) (lf 7583686697) (lf 7583686697)) (node (lf 51132995510293) (lf 999897533097164814) (lf 51132995510293) (lf 51132995510293)) (node (lf 110621361578709332567834702) (lf 129752305074196) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429708439) (lf 878300893584719896) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 1035913683719208988) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 14764925020) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089207) (lf 8117459212916736180292) (lf 2089207) (lf 2089207))) (node (node (lf 990878240020267148) (lf 1026927928967725100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 9150620980841263448104) (lf 4362592303) (lf 4362592303)) (node (lf 55531981545509) (lf 107761266884616) (lf 55531981545509) (lf 55531981545509)) (lf 17114587327))) (node (node (node (lf 13221568645) (lf 3473719) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 1144039662764933220) (lf 128105521160329) (lf 128105521160329)) (node (lf 745551) (lf 1117018059967430756) (lf 745551) (lf 745551)) (node (lf 1117020815994978472) (lf 9529753614) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9530605704) (lf 3342697) (lf 9530605704) (lf 9530605704)) (node (lf 1482931) (lf 6641602571436743295004) (lf 1482931) (lf 1482931)) (node (lf 1098999269653364884) (lf 891797393312735258) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1657386792662171752) (lf 8117450182627737239578) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 101165338624136) (lf 878304192388087836) (lf 101165338624136) (lf 101165338624136)) (node (lf 16845873339) (lf 7084324430306089467934) (lf 16845873339) (lf 16845873339)) (node (lf 69825498701915) (lf 1044956071842349148) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523833403) (lf 122059079008326) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076303) (lf 878304193998700596) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 9150539918246993887276) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 8781695088973470040072) (lf 130307766132933) (lf 130307766132933)) (lf 138555109933248))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 7822122132363240767512) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 9127223304) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 516153) (lf 783712104586002460) (lf 516153) (lf 516153)) (node (lf 1108007568553853078) (lf 12616958003) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056371) (lf 12616957988) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 900827138461597726) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 9372080983420424912926) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 7231763262812585050120) (lf 140202833862815) (lf 140202833862815)) (node (lf 68726792364093) (lf 129757942218856) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6510092313) (lf 107214866874426) (lf 6510092313) (lf 6510092313)) (node (lf 1859779) (lf 9297996781644673400884) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 84671790792716) (lf 128108608643271) (lf 128108608643271)) (lf 3244301)))) (node (node (node (node (lf 286731) (lf 3244315) (lf 286731) (lf 286731)) (node (lf 88255274414894044026257412) (lf 1117002671837872200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1144019866925006912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 127552744914956) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11342520453) (lf 3359063) (lf 11342520453) (lf 11342520453)) (node (lf 7449600047) (lf 954846691403137048) (lf 7449600047) (lf 7449600047)) (node (lf 102157552558725185994768402) (lf 1112470481350590478) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1957999) (lf 7231970434992514236436) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 900805694897848348) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 1062957276212330564) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 8781532987974186729532) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569869) (lf 92366493474856) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 900812291967615016) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778806307) (lf 8191047997842755108872) (lf 6778806307) (lf 6778806307)) (lf 139104664395965))) (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1135024766928781398) (lf 2751782949) (lf 2751782949)) (node (lf 1477237857281671176) (lf 1035944470044786772) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 128108608659625) (lf 8707529813608332689422) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 7583834157) (lf 7084306414808068325404) (lf 7583834157) (lf 7583834157)) (node (lf 12544308438262509879316) (lf 846775146168942612) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 131407411994799) (lf 8781641052375011262484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1677910037) (lf 963877532842246168) (lf 1677910037) (lf 1677910037)) (node (lf 12416524441) (lf 1134992876326748188) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 16577708126) (lf 139103053766813) (lf 139103053766813)) (node (lf 1693419988264583272) (lf 127556503011396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 9372080988917983051816) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 8191246156226359771144) (lf 57731139018789) (lf 57731139018789)) (lf 17114833089))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 1144040762276560998) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 876635) (lf 9372081023002843512934) (lf 876635) (lf 876635)) (node (lf 8255283307) (lf 1062927584633061390) (lf 8255283307) (lf 8255283307))) (node (node (lf 5570207763) (lf 3260781) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 8412490002516081475612) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 103358119960612) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 120956614574106) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 963877533110681628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 8412499010814847860766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 5239505895649074839560) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 8781641079862801956934) (lf 16980599003) (lf 16980599003))) (node (node (lf 999886538786652302) (lf 1008913530995081268) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532537) (lf 1026915280557473836) (lf 532537) (lf 532537)) (node (lf 1099008067021611234) (lf 8117206980551277395980) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 4094009357) (lf 711652311524687896) (lf 4094009357) (lf 4094009357)) (node (lf 1695943) (lf 999897532694511624) (lf 1695943) (lf 1695943)) (node (lf 68727060930661) (lf 120955809267726) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371656237074) (lf 3473779) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564857) (lf 6862999529118679597084) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 990895284127760444) (lf 6241869907) (lf 6241869907)) (node (lf 9224480056518695862450) (lf 1062957271447273508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361947) (lf 1026927928028200990) (lf 6241361947) (lf 6241361947)) (node (lf 95507501207548606221221916) (lf 7822194198753371848744) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194702) (lf 8190993954647226564616) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14020088513050138345532) (lf 8707908158857985982556) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1297089473536032792) (lf 954870336271843392) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 11953940559313576148996) (lf 9298023806540972556346) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 882782497342259212) (lf 131407143526599) (lf 131407143526599)) (lf 3162383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 1008922877850550356) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093634) (lf 8486529204579442917448) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500738633) (lf 8707854071681992327180) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110512261243017) (lf 3490135) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 9150611964845915668504) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 891811142040076302) (lf 14698602707) (lf 14698602707)) (node (lf 69826572574823) (lf 107762072190996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84023517438318590189256710) (lf 3473791) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543129) (lf 9150539909450900865052) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 13288128563) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 127555966140476) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386186381) (lf 1144021519011135528) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971869) (lf 954855487496159272) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 891787497707962376) (lf 15369789603) (lf 15369789603)) (lf 69827243663455))) (node (node (node (lf 4630585349) (lf 3326257) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 123158389456992) (lf 2751766537) (lf 2751766537)) (node (lf 15638012103) (lf 1144030862041284692) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 7305604285601620901902) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105864873598986) (lf 3391845) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1369155863667130412) (lf 8264898035527627112476) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 121510330785941) (lf 9932529684) (lf 121510330785941) (lf 121510330785941)) (node (lf 1076488969238724782) (lf 990876586591158298) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3825410057) (lf 107212585173016) (lf 3825410057) (lf 3825410057)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 16577790056) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712114409) (lf 8707854102468317904964) (lf 16712114409) (lf 16712114409))) (node (node (lf 6375596055) (lf 900827139535339566) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 7084387488397454164012) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 127552476479496) (lf 64328208785445) (lf 64328208785445)) (lf 16980582625))) (node (node (node (lf 4764803079) (lf 3309885) (lf 4764803079) (lf 4764803079)) (node (lf 12550774947) (lf 1135043458626453624) (lf 12550774947) (lf 12550774947)) (node (lf 1925327) (lf 135805256138803) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 103363622961166) (lf 15906726115) (lf 15906726115))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 9297933718055750565916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 417828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 130852219371546) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 107212853608476) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 900806794409476126) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 76974940848136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816699) (lf 8781713137456840015942) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362330141) (lf 1116999922052169780) (lf 4362330141) (lf 4362330141)) (node (lf 1597507) (lf 900815590502498350) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611204) (lf 7305577262904345001996) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3178761))) (node (node (node (lf 40133852209159) (lf 3457353) (lf 40133852209159) (lf 40133852209159)) (node (lf 59927477723173) (lf 7379454317788934766616) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972615) (lf 98415686221836) (lf 14966972615) (lf 14966972615)) (node (lf 13429788193594314408036) (lf 130851414065166) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 99516071190675) (lf 3375481) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 8486313007608072929308) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 1044938479656304700) (lf 8255168603) (lf 8255168603)) (node (lf 8121131093) (lf 14764703780) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 1144021518340046878) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187757) (lf 774711502401011752) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918370892693662) (lf 666607514057605128) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980598973) (lf 8781713150650979549278) (lf 16980598973) (lf 16980598973))) (node (node (lf 10699552943005363372067) (lf 1035935129564659776) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 125907571875973) (lf 963872582355566650) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 1062926485121433612) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 954873085252239432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 900825486107148352) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498697) (lf 8117450174931155845132) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9740205143286557491204) (lf 3260747) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906218125) (lf 9150341748868272947224) (lf 15906218125) (lf 15906218125)) (node (lf 16040714383) (lf 9395658764) (lf 16040714383) (lf 16040714383)) (node (lf 139104127639781) (lf 8707863079980758712334) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023615) (lf 9150422815860589019164) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 13154312260) (lf 14832853147) (lf 14832853147)) (node (lf 7852564565) (lf 1062970465587003428) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241361941) (lf 900827139132686376) (lf 6241361941) (lf 6241361941)) (node (lf 103916399599773) (lf 7822257249148155150376) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321437) (lf 8559955857719852957704) (lf 15101321437) (lf 15101321437)) (lf 16980549853))) (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1135023667417153620) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 1117002666804641864) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 666610812592488462) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 3342685) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 8264852999531353325596) (lf 3154485289) (lf 3154485289)) (node (lf 51132995624981) (lf 16577052686) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826438324271) (lf 120956211920916) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671546515) (lf 878287699444989976) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 9150611967044938924060) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 1112518863621029958) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974951) (lf 8707854098070271393852) (lf 974951) (lf 974951))) (node (node (lf 121508719730837) (lf 900827139401121836) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808193998979228) (lf 1026913081534218280) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430972003) (lf 103363220307976) (lf 59930430972003) (lf 59930430972003)) (lf 17114816735))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 7046766601) (lf 125357412712548) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 1144037459111051360) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425576) (lf 846754799298052110) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1171597) (lf 3506535) (lf 1171597) (lf 1171597)) (node (lf 483379) (lf 9297915703657241051164) (lf 483379) (lf 483379)) (node (lf 134704470204565) (lf 1044933529773604884) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211053) (lf 8560136011600552755226) (lf 7584211053) (lf 7584211053))) (node (node (lf 84122707067016) (lf 878296495806578716) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819341499) (lf 8264898036627138740254) (lf 12819341499) (lf 12819341499)) (node (lf 1135030266232471708) (lf 15973376110) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615723) (lf 8781695121958818873412) (lf 8389615723) (lf 8389615723))) (node (node (lf 52228882915343) (lf 1116999921649516590) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 9298023798844391161900) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 8560289124092278980616) (lf 128108474425541) (lf 128108474425541)) (lf 139654890193088))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 128655344124076) (lf 6420169582758764707864) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695823) (lf 98415417786376) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 107761669537806) (lf 1958123) (lf 1958123))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 122052099334180) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023603) (lf 8707908122574102265882) (lf 2023603) (lf 2023603))) (node (node (lf 981871590655615122) (lf 878296495940796446) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860061) (lf 9298194927933650157598) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 5682236760618164142088) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727732019293) (lf 127558247841886) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 4362313753) (lf 954870335869190202) (lf 4362313753) (lf 4362313753)) (node (lf 1614019) (lf 1135002771931398190) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798886) (lf 6936669403027247153164) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326217)))) (node (node (node (node (lf 286727) (lf 3522841) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1035937878545055816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56629748359175) (lf 963875880890449984) (lf 56629748359175) (lf 56629748359175)) (node (lf 62129454243881) (lf 8707754992490189996044) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9740205152083657170948) (lf 3342675) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3154436111) (lf 864774698855563288) (lf 3154436111) (lf 3154436111)) (node (lf 15034073288) (lf 1112510063635562508) (lf 15034073288) (lf 15034073288)) (node (lf 138554371817644) (lf 8117261028144852451348) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361316282518) (lf 9298023790048298139676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 1112511166905303108) (lf 14698569883) (lf 14698569883)) (node (lf 16712114405) (lf 107764756545596) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 1026927928699289640) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138589) (lf 864783494948585512) (lf 106115557138589) (lf 106115557138589)) (node (lf 1859683) (lf 7305604282303086018568) (lf 1859683) (lf 1859683)) (lf 16980353213))) (node (node (node (lf 1597587) (lf 3326245) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 1035945575126450262) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 1008922872280514644) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 81373390077966) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887652997285959254020) (lf 3318163) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583834159) (lf 6420223628153316507676) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045589) (lf 1112511163281424398) (lf 64327672045589) (lf 64327672045589)) (node (lf 110620845065368920025317422) (lf 130851816718356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14429642887) (lf 878304192119652376) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 9150620974244193681436) (lf 12953526441) (lf 12953526441)) (node (lf 123709890978005) (lf 16577691740) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023655) (lf 8707755023276515573828) (lf 2023655) (lf 2023655))) (node (node (lf 990895282651873428) (lf 1035935128222482476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 9298194933431208296488) (lf 8523358271) (lf 8523358271)) (node (lf 64328745951333) (lf 8117450172732132589576) (lf 64328745951333) (lf 64328745951333)) (lf 9408965512754617893054))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 101166412513416) (lf 126456924340326) (lf 101166412513416) (lf 101166412513416)) (node (lf 876623) (lf 1117019159479058534) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 990869989521391630) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 6862963500321660567580) (lf 1532083) (lf 1532083)) (node (lf 1098995421161226388) (lf 10335182874) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007733) (lf 8560172040397571784730) (lf 1007733) (lf 1007733))) (node (node (lf 1269787) (lf 878307490923020316) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 8264916051025648255006) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690034719) (lf 1112516666074136668) (lf 53332690034719) (lf 53332690034719)) (node (lf 8255266875) (lf 127556637229126) (lf 8255266875) (lf 8255266875))) (node (node (lf 122608365592731) (lf 878307492533633076) (lf 122608365592731) (lf 122608365592731)) (node (lf 1581121) (lf 9298113870836938735660) (lf 1581121) (lf 1581121)) (node (lf 134705812644037) (lf 8781713103371979554824) (lf 134705812644037) (lf 134705812644037)) (lf 3162371))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 4094009381) (lf 8264843990133075312664) (lf 4094009381) (lf 4094009381)) (node (lf 7449862223) (lf 12013600776) (lf 7449862223) (lf 7449862223)) (node (lf 62129722712165) (lf 8191246159524894654478) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 974871) (lf 9150368772665060474908) (lf 974871) (lf 974871)) (node (lf 9076798001593970114710) (lf 12617932860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 990895278289027108) (lf 1859795) (lf 1859795))) (node (node (lf 1946378261) (lf 954870333990141982) (lf 1946378261) (lf 1946378261)) (node (lf 68723839311917) (lf 6641602578033813061672) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612375) (lf 7305550239107557474312) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050675347548) (lf 130857453863016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1297071879068287000) (lf 1116999922454822970) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1613893) (lf 9298023803242437673012) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 8117261023746805940236) (lf 131407277777095) (lf 131407277777095)) (lf 3260685)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608580) (lf 1135017070347386952) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768159698950) (lf 954873079682203720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 129751768203276) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11342651529) (lf 3408215) (lf 11342651529) (lf 11342651529)) (node (lf 7449468943) (lf 9298113859841822457880) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 135799215783950) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929895) (lf 103364025614356) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 9150485866255372320796) (lf 3825639449) (lf 3825639449)) (node (lf 53332555817045) (lf 1112518863486812228) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549845) (lf 108864268189756) (lf 16980549845) (lf 16980549845))) (node (node (lf 86322065875085) (lf 107213658914856) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472861) (lf 9150485872852442087464) (lf 139101174472861) (lf 139101174472861)) (node (lf 106993846205060452603936802) (lf 8781343808202534502408) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 139104127525053))) (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 1144031966183538774) (lf 2751782921) (lf 2751782921)) (node (lf 13490512069) (lf 9298194957620464107604) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 8781316789903305113614) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7583834153) (lf 7379454319987958022172) (lf 7583834153) (lf 7583834153)) (node (lf 12544308434414017740820) (lf 882786895388893204) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203773452463) (lf 846761396367818778) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 1008913529116033048) (lf 1677910025) (lf 1677910025)) (node (lf 16711622825) (lf 1144000075715706908) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 15570108467) (lf 139103322218709) (lf 139103322218709)) (node (lf 1693419988264583224) (lf 129755526299716) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2080595983) (lf 1144021519279570988) (lf 2080595983) (lf 2080595983)) (node (lf 8523341871) (lf 6862999537914772619308) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 8560181037701221892104) (lf 64328745918533) (lf 64328745918533)) (lf 17114800353))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1006706695) (lf 1006706695)) (node (lf 127555698237576) (lf 136352529055856) (lf 127555698237576) (lf 127555698237576)) (node (lf 12175328519692063621130) (lf 1135043453861691504) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449960547) (lf 1071934784022020110) (lf 7449960547) (lf 7449960547))) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 8486276978811053899804) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 103366105989156) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023669) (lf 122056126218266) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 1008913529384468508) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1548349) (lf 783713204097630238) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 5460866824533992112136) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980598971) (lf 8560289158177139441734) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552459926) (lf 1026927929504596020) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575613) (lf 9298185928430976794668) (lf 12953575613) (lf 12953575613)) (node (lf 1062977070778040516) (lf 666609713080860684) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365933) (lf 6346436649659320827928) (lf 7315365933) (lf 7315365933)) (node (lf 1827023) (lf 1112511162878771208) (lf 1827023) (lf 1827023)) (node (lf 62129722662957) (lf 122055320911886) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 83418980840616371454885892) (lf 3506547) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515687) (lf 7084360458003596869660) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 1112510066856788028) (lf 8255152219) (lf 8255152219)) (node (lf 2007157) (lf 13288128548) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 107212987826206) (lf 15944730714125) (lf 15944730714125)) (node (lf 95509714830349899919622172) (lf 7895981175048344272936) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8265145767599913156766) (lf 8559928836122088685576) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14020088509751603462204) (lf 8781713149551467921500) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1335331) (lf 963877535526600768) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 9298059835337991585850) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 891789696731217932) (lf 131407143297191) (lf 131407143297191)) (lf 3211535)))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 1026937276360065108) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 1026930673720262728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 8560289126291302236172) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7379454317793297612932) (lf 3539287) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819226767) (lf 6198817663272125448220) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 1112497969141694478) (lf 14430134419) (lf 14430134419)) (node (lf 62129856897071) (lf 8117450179329202356244) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 9298113862040845713436) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 13289021510) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 129754989428796) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572230797) (lf 878297596391964716) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905906333) (lf 9298113868637915480104) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 9127100424) (lf 15772475619) (lf 15772475619)) (lf 14093884496544902529118))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 1117015865977405536) (lf 7046766629) (lf 7046766629)) (node (lf 13490512009) (lf 9372081013107238862932) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899561) (lf 84671925010446) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671480967) (lf 3457381) (lf 10671480967) (lf 10671480967)) (node (lf 1369155863667130408) (lf 8412471988117571960860) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 117112149942421) (lf 12013699092) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696787118) (lf 1062934181702828058) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624193450011) (lf 6346436652957855711262) (lf 67624193450011) (lf 67624193450011)) (node (lf 1135030266232520916) (lf 15839158380) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16712016057) (lf 8781641078763290329156) (lf 16712016057) (lf 16712016057))) (node (node (lf 4228112399) (lf 954870335063883822) (lf 4228112399) (lf 4228112399)) (node (lf 12953575583) (lf 7822257251347178405932) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304280644) (lf 129751499767816) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 16980582593))) (node (node (node (lf 1543626759) (lf 3326269) (lf 1543626759) (lf 1543626759)) (node (lf 15772000419) (lf 1144052856904466556) (lf 15772000419) (lf 15772000419)) (node (lf 1794243) (lf 806221308240166920) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 8117414147233648443406) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 9371720694350722990108) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248573974) (lf 1466404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007219) (lf 8560280126788628873242) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 1116999920441557020) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311931) (lf 954849989938020382) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664186910) (lf 8117197971152999383048) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 16846250171) (lf 122060555403356) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509813789) (lf 1135014320561684532) (lf 6509813789) (lf 6509813789)) (node (lf 565315) (lf 954858786031042606) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (lf 3211529))) (node (node (node (lf 40134925950983) (lf 3539273) (lf 40134925950983) (lf 40134925950983)) (node (lf 59926403915789) (lf 8264898033328603856920) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 135799081566220) (lf 16040714439) (lf 16040714439)) (node (lf 13429734148749317144620) (lf 8191345238716696985614) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321931657349) (lf 3408249) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466535) (lf 7379535384781250838556) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 891820486345408580) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 14898937892) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 878296496611885096) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187741) (lf 7379481348182792060968) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 6936642379230459625480) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139105067180253)) (node (node (lf 1368227) (lf 107215269527616) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 9298122885732774887482) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870067985174806694) (lf 7231970430594467725324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 963880284506996808) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 9298059838636526469184) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 8560172032700990390284) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9740205152082650513412) (lf 3293515) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884109) (lf 9371702677753190219800) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695945) (lf 12013633548) (lf 1695945) (lf 1695945)) (node (lf 139104127590573) (lf 8707908115977032499214) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368215) (lf 9297996768450533867548) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 16577495108) (lf 14967070931) (lf 14967070931)) (node (lf 7852564533) (lf 1071977664975962148) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093878285) (lf 954870334661230632) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021037) (lf 9297996775047603634216) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 8707529810309797806088) (lf 15101321437) (lf 15101321437)) (lf 16980549821))) (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1144030866671910996) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 1135017065582559304) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 6936642382528994508814) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1206980094170578948) (lf 3162463) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7583686701) (lf 711654510547943452) (lf 7583686701) (lf 7583686701)) (node (lf 46734814781461) (lf 990890333842407438) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438291503) (lf 122055723565076) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 9298185919634883772444) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 14764703795) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974935) (lf 8781641074365243818044) (lf 974935) (lf 974935))) (node (node (lf 121508719730829) (lf 954870334929666092) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564735) (lf 9150611973642008690728) (lf 1564735) (lf 1564735)) (node (lf 59930162520133) (lf 8117414143935113560072) (lf 59930162520133) (lf 59930162520133)) (lf 17114718431))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 1117018065000661092) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15638012041) (lf 1035953266137808996) (lf 15638012041) (lf 15638012041)) (node (lf 1049465172316979368) (lf 882783596853886990) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171593) (lf 3539303) (lf 1171593) (lf 1171593)) (node (lf 417827) (lf 9371702679952213475356) (lf 417827) (lf 417827)) (node (lf 1098999269653364932) (lf 84665818185754) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7584211049) (lf 8781496940485470027802) (lf 7584211049) (lf 7584211049))) (node (node (lf 101165338640532) (lf 878297595318222876) (lf 101165338640532) (lf 101165338640532)) (node (lf 105016045559963) (lf 8412471989217083588638) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 15972884590) (lf 1826911) (lf 1826911)) (node (lf 8389615707) (lf 8781713136357328388164) (lf 8389615707) (lf 8389615707))) (node (node (lf 87421577519247) (lf 1135014320159031342) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 9298059827641410191404) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 8707863076682223829000) (lf 130307497681093) (lf 130307497681093)) (lf 139654889996480))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 128655344107682) (lf 6641530511643681980440) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989319) (lf 846751500763291656) (lf 6375989319) (lf 6375989319)) (node (lf 1925347) (lf 8560172033800502018062) (lf 1925347) (lf 1925347))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319124) (lf 8412499009715336232988) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108007568553951382) (lf 882808893070671932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 882808885621522468) (lf 2056419) (lf 2056419))) (node (node (lf 981886983818403986) (lf 878300893987373086) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221977645) (lf 1134993975838375966) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025162911) (lf 639585916293333000) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 129757271130206) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509797401) (lf 1026927929907249210) (lf 6509797401) (lf 6509797401)) (node (lf 1630403) (lf 9298276001523035996206) (lf 1630403) (lf 1630403)) (node (lf 108203214755541699262988326) (lf 7231817308207136849932) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178765)))) (node (node (node (node (lf 548871) (lf 3162395) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608610) (lf 109958679560259) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98530627489893313900199942) (lf 1008911877164236864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 120955675049996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268778631) (lf 3391829) (lf 10268778631) (lf 10268778631)) (node (lf 7449468967) (lf 900803495874592792) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1044933529236733964) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930598572) (lf 882786895388770324) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 8412616103305648078876) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 1044942877702815812) (lf 16846119067) (lf 16846119067)) (node (lf 16712114389) (lf 8117450201319434911804) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237020685) (lf 1035935127954047016) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472885) (lf 8412616109902717845544) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 84671522357256) (lf 6913040483) (lf 6913040483)) (lf 139104664527069))) (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 117660831318102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477237857281687620) (lf 1026937270790029396) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136904835916005) (lf 8117234003248553295886) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11611119757) (lf 3342687) (lf 11611119757) (lf 11611119757)) (node (lf 4362444841) (lf 6641584557038233780252) (lf 4362444841) (lf 4362444841)) (node (lf 64327135043605) (lf 1062947927880466446) (lf 64327135043605) (lf 64327135043605)) (node (lf 110621361578709332567638062) (lf 8560280123490093989908) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7895918115861830975622) (lf 900827138058944536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 9298194926834138529820) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766869) (lf 14898937907) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023639) (lf 120959433146436) (lf 2023639) (lf 2023639))) (node (node (lf 990895282651873420) (lf 107213927350316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228341807) (lf 1116985074618597416) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971973) (lf 8707745983091911983112) (lf 59930430971973) (lf 59930430971973)) (lf 17114833145))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 127555698237606) (lf 1117019164512288870) (lf 127555698237606) (lf 127555698237606)) (node (lf 647179) (lf 1135033558256975974) (lf 647179) (lf 647179)) (node (lf 7449976939) (lf 999877188910350350) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 9003002017000365523092) (lf 16577151002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007699) (lf 108861986488346) (lf 1007699) (lf 1007699))) (node (node (lf 32437673631771) (lf 900827138327379996) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 8412490003615593103390) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 1112518865097424988) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 129755660517446) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365592719) (lf 900827139937992756) (lf 122608365592719) (lf 122608365592719)) (node (lf 532543) (lf 9371900847131911159852) (lf 532543) (lf 532543)) (node (lf 134706081079493) (lf 6936615359831718608908) (lf 134706081079493) (lf 134706081079493)) (lf 3195139))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 6198817661073102192664) (lf 3020201997) (lf 3020201997)) (node (lf 6375989263) (lf 16577003528) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930667) (lf 8707754993589701623822) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123072213014) (lf 9297942725255005323292) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 12617441340) (lf 1794139) (lf 1794139)) (node (lf 1859763) (lf 1062952873400696868) (lf 1859763) (lf 1859763))) (node (node (lf 1946378253) (lf 963877533244899358) (lf 1946378253) (lf 1946378253)) (node (lf 68723570810925) (lf 7084324435803647606824) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245099679) (lf 78074452492296) (lf 122610245099679) (lf 122610245099679)) (node (lf 14020088513050675347516) (lf 130857722298476) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471254331416) (lf 1135014320964337722) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 55531042054213) (lf 963869283820683316) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 8191048000041778364428) (lf 131407277777063) (lf 131407277777063)) (lf 3293453)))) (node (node (node (node (lf 548883) (lf 3293467) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 1144024269602144328) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 963880278936961096) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 130851279847436) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594819598) (lf 1008889886931681304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698586323) (lf 1112492471583473678) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574827) (lf 8117414150532183326740) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 8412670146501176623132) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057755) (lf 1071964475467087940) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549813) (lf 120958896275516) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386186389) (lf 1116999921246863400) (lf 103914386186389) (lf 103914386186389)) (node (lf 103915996946589) (lf 9371846801737359360040) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 846751500763168776) (lf 15504023779) (lf 15504023779)) (lf 9335178535360133824700))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 1026943873429831776) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1117009263874408532) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 693632410356760590) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593097067773902854) (lf 3342691) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1369129474180087848) (lf 7822176177757792567324) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12544308438262509764628) (lf 882803943187972116) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1144045712696983758) (lf 891797393312612378) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1677893641) (lf 1026927927625547800) (lf 1677893641) (lf 1677893641)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 15570722920) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872496543863466164280) (lf 130855037943876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375596059) (lf 878300895061114926) (lf 6375596059) (lf 6375596059)) (node (lf 8523341855) (lf 7084360466799689891884) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918501) (lf 120955406614536) (lf 64328745918501) (lf 64328745918501)) (lf 17114800321))) (node (node (node (lf 1543577607) (lf 3195197) (lf 1543577607) (lf 1543577607)) (node (lf 11745468579) (lf 138551552344176) (lf 11745468579) (lf 11745468579)) (node (lf 1695939) (lf 1144052852273938544) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 7231970431693979353102) (lf 8255299691) (lf 8255299691))) (node (node (lf 5570256915) (lf 3342701) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 774704905331245084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 107764152565796) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 127553684439066) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957988797898440714) (lf 1026927927893983260) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026805) (lf 9297942726354516951070) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 630578717038575624) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 8781650087062056714310) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581552459918) (lf 1035935128759353396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559225) (lf 9372080991117006307372) (lf 12953559225) (lf 12953559225)) (node (lf 1099005867797004484) (lf 6936642381429482881036) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 6420223625954293252120) (lf 7315234829) (lf 7315234829)) (node (lf 1958095) (lf 1044933528968298504) (lf 1958095) (lf 1958095)) (node (lf 68727060930605) (lf 127552879132686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980840616371656237060) (lf 3539315) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515671) (lf 7379508363183486566428) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 999902477677985843) (lf 6241869851) (lf 6241869851)) (node (lf 8389599349) (lf 999907975236206628) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 1116999920575774750) (lf 33537051025429) (lf 33537051025429)) (node (lf 95509714830349899516968988) (lf 8264916056523206393896) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194654) (lf 8781289765007005958152) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980599021) (lf 8707908159957497610334) (lf 16980599021) (lf 16980599021))) (node (node (lf 2617548835) (lf 1008913531800387648) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 954865383100809274) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394310) (lf 9395535884) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 1035944475614822484) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139051561) (lf 8707863078881247084556) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 106507) (lf 3178845) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 6420178592157042720796) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 9529876494) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826572574799) (lf 8560172037099036901396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 8412724189696705167388) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 13288529990) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298276040562678857908) (lf 130854501072956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121508719730843) (lf 878300894926897196) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 9371900844932887904296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 999873890375467016) (lf 15504007331) (lf 15504007331)) (lf 14093884496544902529086))) (node (node (node (lf 2483134469) (lf 3391797) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 1135030264486920288) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1008923971792142422) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 8117261024846317568014) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222791) (lf 3359079) (lf 11745222791) (lf 11745222791)) (node (lf 1369155863667114024) (lf 8486258964412544385052) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 134705007206597) (lf 9933086740) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712428351662) (lf 7231970438291049119770) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84122774184073) (lf 1135014318682636312) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751533025091634) (lf 6420223629252828135454) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1008927827197329564) (lf 15838666860) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1121531563521933496) (lf 8560289157077627813956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596047) (lf 1026927929101942830) (lf 6375596047) (lf 6375596047)) (node (lf 17114341567) (lf 9297996777246626889772) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 130851011411976) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 16980385985))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 15772115117) (lf 5829873772398985314328) (lf 15772115117) (lf 15772115117)) (node (lf 1925315) (lf 1112466082901360648) (lf 1925315) (lf 1925315)) (node (lf 1941739) (lf 8560136005003482988558) (lf 1941739) (lf 1941739))) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 6641611578635998052380) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976631495) (lf 974884) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 8707854079378573721626) (lf 2056439) (lf 2056439))) (node (node (lf 120409073885339) (lf 1135014318951071772) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064504365) (lf 963857189192777758) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 8190984947447971807240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846119099) (lf 127558113624156) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362330137) (lf 1144021519816441908) (lf 4362330137) (lf 4362330137)) (node (lf 581699) (lf 1008901981559586862) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 8117234002149041668108) (lf 61029942616135) (lf 61029942616135)) (lf 3227913))) (node (node (node (lf 40133852209157) (lf 3162443) (lf 40133852209157) (lf 40133852209157)) (node (lf 59927477723149) (lf 8412471985918548705304) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165199) (lf 1112492471449255948) (lf 13893165199) (lf 13893165199)) (node (lf 13429788193594314407980) (lf 8560280120191559106574) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466519) (lf 7822257242551085383708) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 1112497972765573188) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 15570108452) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 878300894658461736) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472891) (lf 7822203205952626606120) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (lf 139105067180221)) (node (node (lf 15235080355) (lf 1116999922857476160) (lf 15235080355) (lf 15235080355)) (node (lf 954873085387358340) (lf 1008908578629353530) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 103363488743436) (lf 1908841) (lf 1908841)) (lf 3391763))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 1008916280780783688) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 9371846814931498893376) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 8707745985290935238668) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129754989961356) (lf 7822194189957278826520) (lf 129754989961356) (lf 129754989961356)) (node (lf 1843407) (lf 9396215820) (lf 1843407) (lf 1843407)) (node (lf 138554371817700) (lf 7231817312605183361044) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023591) (lf 9371783744745506291740) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 990899676335603763) (lf 16846151899) (lf 16846151899)) (node (lf 7852433461) (lf 1071978764487606308) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241361933) (lf 963877533915988008) (lf 6241361933) (lf 6241361933)) (node (lf 139100906021021) (lf 7379562412976084877352) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 8781316786604770230280) (lf 1843423) (lf 1843423)) (lf 16980484317))) (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 1008923977362178134) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 9372081006510169096264) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 7231790287708884205582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1206988890263601156) (lf 3211615) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362461225) (lf 9297870667660967264284) (lf 4362461225) (lf 4362461225)) (node (lf 64327672045637) (lf 1112510063769780238) (lf 64327672045637) (lf 64327672045637)) (node (lf 61029808201775) (lf 127553281785876) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10671546503) (lf 878296495538143256) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 9371972895929856196636) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 14765416540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2040055) (lf 108864805060676) (lf 2040055) (lf 2040055))) (node (node (lf 846763051944411276) (lf 963877534184423468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592315) (lf 1035920280788975656) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520101) (lf 8560136001704948105224) (lf 59930162520101) (lf 59930162520101)) (lf 17114718399))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 1135032463510175844) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044945627757707400) (lf 9150621013826612281444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129196200) (lf 891790796242845710) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1155209) (lf 3309929) (lf 1155209) (lf 1155209)) (node (lf 417811) (lf 6420241642551826022428) (lf 417811) (lf 417811)) (node (lf 990909030104334484) (lf 846775146571595802) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7584194665) (lf 107762474844186) (lf 7584194665) (lf 7584194665))) (node (node (lf 101165338640520) (lf 878300893853155356) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685107355) (lf 756691606333358110) (lf 12685107355) (lf 12685107355)) (node (lf 53332690034775) (lf 16577839214) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389615675) (lf 120959567364166) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014032031887) (lf 1144021519413788718) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 8412670155297269645356) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 8781650052977196253192) (lf 134706081112293) (lf 134706081112293)) (lf 139654621561024))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 128655344124066) (lf 7084252369413516525592) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449731143) (lf 1112492471180820488) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 8707745986390446866446) (lf 2056427) (lf 2056427))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574676) (lf 8486285986010308657180) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108003719927611542) (lf 891816085010481203) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056403) (lf 891816085010481188) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952621714) (lf 878304192522305566) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977629) (lf 1144001175227334686) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862863) (lf 6936615357632695353352) (lf 140202833862863) (lf 140202833862863)) (node (lf 68727329366077) (lf 130856782774366) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6510092317) (lf 1035935129162006586) (lf 6510092317) (lf 6510092317)) (node (lf 1728707) (lf 7084387492795500675124) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 7305604284502109274124) (lf 131407277777123) (lf 131407277777123)) (lf 3195149)))) (node (node (node (node (lf 155659) (lf 3195163) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 109964249923656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9371954901322555981888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 122055186694156) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228243471) (lf 8265096191712208519192) (lf 4228243471) (lf 4228243471)) (node (lf 5704933395) (lf 1112518859728715788) (lf 5704933395) (lf 5704933395)) (node (lf 138554371768492) (lf 9932406804) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 8486403079600620503068) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 1112516664463523908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114357) (lf 8560172059089269456956) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569877) (lf 92366493253643) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557073053) (lf 8486403086197690269736) (lf 106115557073053) (lf 106115557073053)) (node (lf 7181475939) (lf 8117261021547782684680) (lf 7181475939) (lf 7181475939)) (lf 139104664527037))) (node (node (node (lf 873787397950718084) (lf 3440943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 1477237857281687560) (lf 9298185950421209350228) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 128108608659657) (lf 8559955861018387841038) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 94568470126724) (lf 3440993) (lf 94568470126724) (lf 94568470126724)) (node (lf 7583670313) (lf 6862945485923151052828) (lf 7583670313) (lf 7583670313)) (node (lf 12544308438262509879364) (lf 81367283302420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 110621361578709332299202606) (lf 8707854076080038838292) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1253401) (lf 954870333587488792) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 1116978477548830748) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 14899634270) (lf 121510733455517) (lf 121510733455517)) (node (lf 2039929) (lf 122058944790596) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651824268) (lf 1116999921515298860) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228341791) (lf 1134999473396514856) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971941) (lf 108860778528776) (lf 59930430971941) (lf 59930430971941)) (lf 17114833121))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 127554691580040) (lf 1135033563021803622) (lf 127554691580040) (lf 127554691580040)) (node (lf 876611) (lf 9298276032309361573990) (lf 876611) (lf 876611)) (node (lf 7315742819) (lf 1044913185855143950) (lf 7315742819) (lf 7315742819))) (node (node (lf 1812111379) (lf 3244397) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 7822194192156302082076) (lf 1466515) (lf 1466515)) (node (lf 1098999269653250196) (lf 1044919782925033498) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 811091) (lf 8781541976481743814682) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 954870333855924252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16845856923) (lf 7084333437505344225310) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 1062971569863491678) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 130855172161606) (lf 16980599019) (lf 16980599019))) (node (node (lf 855771350710796430) (lf 954870335466537012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532541) (lf 1008900882047959084) (lf 532541) (lf 532541)) (node (lf 9003074085041039229124) (lf 78074720927756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227907))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 7822131139562495524888) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 990866690986631176) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478821) (lf 8781541969884674048014) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980732527781374738436) (lf 3424627) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515699) (lf 9371729701549977747484) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 16577429564) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 13153894436) (lf 1728691) (lf 1728691))) (node (node (lf 4093878299) (lf 1008913529518686238) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 7379472340983537303592) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 8117206978352254140424) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020088513050675216444) (lf 8781650099156684619868) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1297089473536049180) (lf 900827140743299136) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 11953868501719538221060) (lf 8265006138411358617658) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608413863) (lf 846753699786424332) (lf 128108608413863) (lf 128108608413863)) (lf 3326221)))) (node (node (node (node (lf 548899) (lf 3326235) (lf 548899) (lf 548899)) (node (lf 6912548903) (lf 963886881576763476) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 1008916275210747976) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454227497) (lf 8560280119092047478796) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13490266249) (lf 3473751) (lf 13490266249) (lf 13490266249)) (node (lf 11745419407) (lf 9150593950447406153752) (lf 11745419407) (lf 11745419407)) (node (lf 14295916691) (lf 891790796242968590) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929839) (lf 7305793440084505690132) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 954848890426392604) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 1112519962998456388) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443547861) (lf 122058407919676) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572230805) (lf 1135014319756378152) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905971885) (lf 8486457129393218813992) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 882780298319003656) (lf 15772459235) (lf 15772459235)) (lf 2089087))) (node (node (node (lf 2483101701) (lf 3309873) (lf 2483101701) (lf 2483101701)) (node (lf 3825541157) (lf 1035951072684589152) (lf 3825541157) (lf 3825541157)) (node (lf 110514274869385) (lf 1135023662652325972) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 6936669404126758780942) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593105863866925062) (lf 3375461) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369155862459154472) (lf 7895963154052764991516) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 121510330785989) (lf 1112496870032703508) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144045712696983726) (lf 10335059994) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410069) (lf 83570400452632) (lf 3825410069) (lf 3825410069)) (node (lf 9150449853405299277976) (lf 9372062967922403770396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 15570231400) (lf 139103322218653) (lf 139103322218653)) (node (lf 1693419988264484920) (lf 8560280149878373056580) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 2080563215) (lf 878307492130979886) (lf 2080563215) (lf 2080563215)) (node (lf 12953575611) (lf 9297969755648862617644) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 122054918258696) (lf 59930162274341) (lf 59930162274341)) (lf 17114603713))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 12550791341) (lf 139651063988336) (lf 12550791341) (lf 12550791341)) (node (lf 1794255) (lf 2023475) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 7305757407988951777294) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 3162479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 9150359765465805717532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 135802839924772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007267) (lf 129752707727386) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 1035935127148740636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738222026797) (lf 864777997390446622) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664186958) (lf 6936606350433440595976) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816731) (lf 8781695123058330501190) (lf 17114816731) (lf 17114816731))) (node (node (lf 999903581552427150) (lf 107214464221236) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115624304824) (lf 7379562416274619760686) (lf 106115624304824) (lf 106115624304824)) (node (lf 1099008066820260036) (lf 7231790286609372577804) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3383707))) (node (node (node (lf 22541666164743) (lf 3408201) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538124849165) (lf 7084306412609045069848) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695887) (lf 1112516660436992008) (lf 1695887) (lf 1695887)) (node (lf 68726792429613) (lf 129751902421006) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 2023609) (lf 7896017197248293535772) (lf 2023609) (lf 2023609)) (node (lf 6376087635) (lf 1044938474622779443) (lf 6376087635) (lf 6376087635)) (node (lf 8121131109) (lf 1062958370958917668) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069845) (lf 1135014319085289502) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557187765) (lf 8412490009113151242280) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 5682263782215928414216) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599005) (lf 8781695136252470034526) (lf 16980599005) (lf 16980599005))) (node (node (lf 6644080675) (lf 1026927930309902400) (lf 6644080675) (lf 6644080675)) (node (lf 117111478853765) (lf 9298113878533520130106) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266394278) (lf 990868890009763852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3391779) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 116561319690324) (lf 11342766215) (lf 11342766215)) (node (lf 8486466154191170060422) (lf 1035937872975020104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 8707908114877520871436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 122891) (lf 3195229) (lf 122891) (lf 122891)) (node (lf 16040452239) (lf 6641539521041959993372) (lf 16040452239) (lf 16040452239)) (node (lf 1744981) (lf 12013649934) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 8707745989688981749780) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893319) (lf 116561319460875) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 1008892085954936860) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 16577511494) (lf 68725718556701) (lf 68725718556701)) (node (lf 991351) (lf 8191345264005464424508) (lf 991351) (lf 991351))) (node (node (lf 103914386137229) (lf 878304193461829676) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401697948) (lf 1008898683024703528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 1062924286098178056) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 14093884496544902398014))) (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 3825541129) (lf 1144037463741677664) (lf 3825541129) (lf 3825541129)) (node (lf 15638012101) (lf 9372081014206750490710) (lf 15638012101) (lf 15638012101)) (node (lf 136904835670185) (lf 8191048001141289992206) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11745353871) (lf 3408231) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 756690506821730332) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 16577101844) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372022478413690945710) (lf 103364428267546) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715094446217) (lf 878288799225069596) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 6641584558137745408030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 16577822828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056315) (lf 8707863109667572662340) (lf 2056315) (lf 2056315))) (node (node (lf 6375858207) (lf 1035935128356700206) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 7379562415175108132908) (lf 12819325103) (lf 12819325103)) (node (lf 107598678058756990325784612) (lf 8560280116893024223240) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 16711950529))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 102266259734690) (lf 6198808653873847435288) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925339) (lf 806222407751811080) (lf 1925339) (lf 1925339)) (node (lf 16040943843) (lf 8781496933888400261134) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571348) (lf 7084333436405832597532) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 118211661586583) (lf 2023460) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 8781641055673546145818) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 1144021518205829148) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 1008893185466564638) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 8707493781512778776584) (lf 123710025195735) (lf 123710025195735)) (node (lf 9372081034554964132026) (lf 129757136912476) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6509813785) (lf 878307492936286266) (lf 6509813785) (lf 6509813785)) (node (lf 680003) (lf 1026916380069101614) (lf 680003) (lf 680003)) (node (lf 61029808365639) (lf 8559955859918876213260) (lf 61029808365639) (lf 61029808365639)) (lf 3260681))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992653) (lf 8486258962213521129496) (lf 12684992653) (lf 12684992653)) (node (lf 16040845519) (lf 1112496869495832588) (lf 16040845519) (lf 16040845519)) (node (lf 13429788191944845590572) (lf 8781641049076476379150) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564839) (lf 8486340029205837201436) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 13153894451) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 15838576676) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946329101) (lf 878304193193394216) (lf 1946329101) (lf 1946329101)) (node (lf 103916399665325) (lf 8264925063722461151272) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338141) (lf 8117233999950018412552) (lf 6510338141) (lf 6510338141)) (lf 139105067049149)) (node (node (lf 1859747) (lf 1135014321366990912) (lf 1859747) (lf 1859747)) (node (lf 1026930679425286276) (lf 9298194943326812946490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 8117414146134136815628) (lf 62129454243941) (lf 62129454243941)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p34526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ea1fec3e307f9378e7608de302e237fa760c16d030e3b0287dc243011143e63ed87e792121f9a87bc3e708c143d601990729f270b2c7c948a19142236c43350f389fa14f2878c7690cf943be0198243014e3f7c15e5069806641a2876cfdf057143ae14d830aa19f14fc29e87530e26433a870c3bb21c2075a1a8c2cb07820d42874c3d705ea074a873c18502de06246f54f91853e3e42872c2cb06a1438e14f866304c1438617a83d689cf1cb427350df8de2428c1f48460a1bb0b4408650dba11207aa406c80d01de241c3ff50d9879e0ae286bc6670de120e642e8838a1ab124c378507384863ed2476c8ed0da12c2e8398b0aa1a7012c0c980db021d427e14f8663213d43461f184432095433e25c90cda15e1bc2865c8db0fbd432601f85ad0fa1431e2448c02a0ef072483b480181de1f6c045c9091001022604580010111431621f848aa1870c041eb50c18846122a85fc28715a942f608e8f8ea1771c7437850b98fd642240f850b78e5a04a427350b581e6200e47b8802a16723f445750b1901a241c430489591fe2252857c3e90cca1182856c6670cca1bc2855c135089a42a60f590a7901a241c40c5081853e4202852d0a308c140b6396902ca147198432f86f0a1430f3c0f7509f84ce0094060509d86460f5a84dc0cf01d942660ff8266a12f1e9435d50958e121e52849c3e90de121564848854a1230cb41eb503785a2084a226c44d089240da847c01d02c942361f184412095215e46d88568fdf21743f7508b8f421aea844c8db1039421e3319085850e098a841c909113d420633186baa0ff198c230507d83121492803c0db200d41ee19c90798cc6099a83bc0db20eb14240b15073815a2f0a838c033014d41be39687290ae141b617d86ed0bed41ae01c85b1047a231e46383f0a0d302943f287e7120e242440687db02a20024042506780660212832c10907160432831c16d2092033c818481391b6204a3bcc7790f0a1bc2830c5af1ddd417e11d8fe4a0bb0d243af505ba0aa029a82cc76904fa064433e8f990151415e16782cd005d41567cc867ca0a708e4105505187aa0c2a7f1c03304863f8a827c5eb086a107241bc8ab106d40ae01f902aa09b092409f809aa097013c25f83fca093027401d817f0149411e10b8f7aa08b00ec0558f990cf5234e45588d28af30cc40a345758af2115c2ba5043824a1392199c33304a141063a087210d3e1e723f8c7f1120e1f62443c88708a540fe3f480850fbb23dc3ee5019893e14ea489d019122523363f9833f921223320a6c2c3029a0cfa81ec2c3067d40ee17a82f1039d245648a8912a07313ec0e18150a06f033c0a85035a052029a819c7f310c72424431503182a240be7ce87e4a05740ac052502d8926139a815c3ef20531fbc42e886aa04f21bc47b87f4a04b03a416b484f922a213a743c17b1d0d408e11085f8a0431704378501f83aa0b5a448c71f0df203ec39a8841a03222423eac7d510810b5e16082d6a03b23ec446c90f1119406e164838d06461c541715019922a23e2416c8e9105923f647f88fc85cf0b24173501785920c8c17141d5862223ea0e8c1d10602075280ac1ed0fce404e484881a9f533b6c0b68e1691d7225c460c8e911811f5e3eb88eb0da120f62ca85f88623243c41e423586220b0411e82351f520b62421c7d710860bb245ec9151179239e47488e6a0231d34378500f8e320b92806c2cb0e521d6437842e185920b82172c2c905c90cf6161833ca01703bc433880591b62012804c4930995401e281816285bf0b2416f50058e5a048424984e4a0071c9c3858feca0031c443ca8fff8dca17427fcc7271ff13ff638987949fd31c9c7f445d98e5608942ce85f68ba71b5437384c88293174c36b85d88287052417a81429ff71e1c3e4853b1ff30ccc386873c9fef036c0b14ff58e2e173a463c8690c4e1f4e3e988c69fe7233c432c8f710c9136e39284da899f01341ff441d87ca1072263c4c70db2133a7f8c6d50dce13127f7c121028d094e3d285870d76117c2b8424f849e0bcc1294fed86661cf27f5c10309953fa619a873c9fcf08a42ca85f69fcb00f41368fe3814e3f8615b8fdf8fce24244194fb588523ed27eec6c71fb13f6e1ed85ad00720fc23e8c0a70fd21f4443283f09fb316b433d4fd78fd63f5646d88a09fa70f6c2db804507e1088e11282230d713f4638886f09f9f00dc11e80849f9b19742304fcb8cae11827e4c1ff0de13f1e14186889f8b01141ed83f104223f0e4348829915620a27e0c5050de13efe32b86889f7b01747ddc293016d3ee628484609f2f00f47cb80a7813a029a7dbc0450472109c7dac059010902de04f80b69f67011411d85b1041d3ec6199824a9f5f135c36888931f5b243c476486d920e21b27d5c6c30cf53ea6176883b122a210a7d3c13503d93e96016801f07fd3e8e02e80b69f431f947cfc9070fe13e76483880c9f37203c48487f29f33234c45587ec9f2f083c3f4882591ee2092458c8b3116103ee24684d681ef03dc07d802e9f2b1cac110830a9f270f0c3ac83509f23120c0604f8f865a051a7c6c7290d663e2e11485fa9f133e24625861717513e262ff860517593e1e2ff860318453e1611085f69f0702b40d74f81815a0a1a7bfc30f058208241b282d49efb04842724f7b8b1a178a398c71f0e61) (ReplayFast.packedGroup 6 0x984132821d077e0a827c3c47b1f0d47862f58644a3bf0a0c05751dda052433a8edc26d014d47660ff859e8403080407951d78b9241b28ead1cb1f45474e23681c301714746083871b0211473e01f826d0b62029c8e6d02907e1472e3f991c98fce029a8e3c65b0cb21bc28e2c10702121c6c17051c38e320b9a8e0c1ff0ba946fe2078289237b176c35c5037893e0fb481b801c8217042c10551bba2021bc432d8460a373186456051b7853e099a8dac3e308c146ce286834f02c946c689a87f10101466e236919aa35f037424e51ad8cae446a088c40f204e3e8a085c2d1003b044400e810aa35709b411c907121f2419a8d4c033047a45ac88e9066a34f17142e683f522021504341c68308c1469628586f0a1ef22fc44485bc8ef71a1c3c6877b220243dc37851a382e645528d0d0f90149467e1368fb721f241c28cec18d095224228cdc1c30169466625480eea32f3e847d151958f021bc28c9c7870d0d464625483ee8ad712642b584e4a31f1d5c3d5518d8ec21a1a8c5c7e5015546267d080aaa30f1d343d5518587861d643d550218b8e40828c1c6c51fc546062ca85f6a2ff16f4455887ca2fb230440f517b904a1fa405551798926139289ac46f226945de4098452a2eb13d40aa517389de148a8b8c86b22df1fbc052516d8fca02928b5c5b108560fc28b4c3bf21c9459e0ae850b0a1a3f2413251658b9a1a343898402a2c721b43ec5153a2a645728b0c04b021d457e3d28570a2bb033c0bb8150a2b71d741a841278616048e0918127005d45667cf80b4a2af204c3fb80b4a2ab033c0a85153a162433a8a8c6eb0bad453e2f58418a29b07cc83c514b8b5e189a7dcc47f1f71452633682bca28f0ff48a2c7170ba1450e020821301e6168424f8402a283019c017513f8b42083a89ed11d07e144ee19382e0a273109c1f75137913a148a89ac0531f7544ce22f86b4a263229445f512f8c2a185c042512d89de221a895c47d00da0a24060512989ea054a893c4bb0de14496429891ca247063401d80aaa22f013c20150cf89520fca864c5db0c8142ae46e86aaa13f033c0aa50978bba103a845c0330149420602784bf080541ae27d88f2a0c7014c05a504f84ea41c2100c2010f95413623e806d0181411e06d8108a08b0c2c116c5ed045940e61498fa2a063070c46b902b801202d27f5c64d05261ab27c3c5eb0839217e036885e9ef70ce4487c483213d243616590ce918f0f6c4634909813a40aa483c0a120c523fe215906a91ef05ac85548f5813a41123e8c03f0fa123ce01d903091e30f6c864425388fe094a477c3db222d23b6330908a91d3011c82648db88fe425a46bc0a1207122ee391904691731c6c7f548b58e463dea2f2c7230bc9178e39185e287df0f6c1f743f387b60fca1f8c3db07e10d06161834089af1c9426b40fb8e4a03ea399c71f0e651cde38f87368e6b1c7c39a44d98e4a13623cfc7210f3d1e6e390879a8f3b1c843ce441387ba104a0abc0a102ad053e050814e82ab02840aa41538142054a208c3dd0821103e1ee840e916718047c341518142054205cc09f01710b5616082d485b30b0416c40b3813e02ca05ac09f016910361ee840c814b027405240a9813a02a2055c09d015521fe241908090bf11ec827485390be214a405c85f1015217647f887e901323fc404485b90ba216a415c85d1055205e42e8816900f217440347fb90ba1fea423c909108d0066484801890472424411489991662262447c8b3111d07e647481f8915723a445d487991d221e2452c90f11d91f3648787cc81af243c06b488b921e2432444c90f1171216645588589097236c425411991ee04623e7c8f70f9d21be47b886e9043241c41047cb920e1f2a442c90711ad220e48388a48da323d4368488191e61b4243fc8ef0da121f647886d08b2722d42c9449191161242425c8890921114e441845290932204229484790fe114a422c88508a5208643e845285db212c176481f90920bb2404c84705d91ff642282ec83f320840fc47cd903e07e208cc8090231035e3fe80d680331f3400c47cf8f9e00623e5c7cb00313e8e234809f1f4541b602483fea0830ecc82050238e56408a821c49b208520f6395883c9fdb1c9c7f64fe78e563f9a7edc42b1fb510861f2842088330f9420c47ab8e521eaa24ec3e709391cf6393873c81c30b3c07042e385920b8a2fcc72b0bf13e2e3958f8a8bf71cac2fd45f58e5617d27bfc7051efd3e163958f848bef1cac2fb441f87ca107a20dc3e50835167e1f4859e87f70f8c1fd440387c6100a200c3e308010ffe1f183fe9efb1cb47be44e38e5a138a275c72d09d5139639684e489d31cb427446e38dc641b2825c3e32095400e31d9002899f0f8c2675121893e14f2454c8db115140c604e8173019e40c4055511f805209640b2511d90c61f6a88dc47b08c14406280910091bb22ac46e51198b86172c3785117807e09ec2db87d0a22b1d4c132511380c6019418551118c9a1ab2887cff30cf51f8e42e87e2a21b1da4292510b80b2419a7d6c2ed0da23eb442251098e221e52883c3d7220b0c8c1968106a207125428741c5838a0c2a880c4ff0de1432e124830a909b0bb442f884ca12b1f1484a87c6901f2424407481da196207287fc32b07ad42663329098a02707c444fd013113d43f632486470b2a)) (q (ReplayFast.packedGroup 6 0xdd29adc46925f14d660e19062a66309dc0554e8583460072727c6f90e652f0e5e18e451c9e16b47284bc3978616c42db8e849787399c2d78e64977306940574b9388b60194017804902910246032845b043602425c7d3311726181c5c7481380a614840424155819e00ec4098154976f2ee45e18bb706aa2ef25dcd35917720d7c5da535986b60da45d953579e663d342138dbaa6733e4c35d411f82064ce208dc11f023600ba9aac03f014d458616482cf22c14d4e14c829d06154d463c58542a69f08ec5d1534d8b86179c8ec50319f3a3e7c2369030a69708ec1698212a6930b4c71353478b5a0fc29a2c097049d4d0e2e09100a68344747da51eb807e47aa99fc125005d4cf616681ff22014cee22f84570bce1ae247fc3db11fd204e40987eb01553bb6138826d1dd937e61358df88123024401753398e360b9299bc7830e2e150a99ac05301654c66386873ca62b4c6498a4def84ea09bc1398deea4a31bec92853338c1e2ca2998c6210c1630825d4c6090c3e188c5d4532f807e40d41f7532d88be115c995c72b0e521ad2994c05301094c9e22f80af003e0992992c17901514c8e037841c8fa30f6c3e8532188b60bf40399056a63f18cc39e531d819e05d48e9531b85724a147d151d3a3a6235e7cd88d6a6334c6498d86230c2a2e9298dd319175a187462453198c3e189430c8ba2a62f444c04d5315a62a4c5c60d861b18454c5e30b862118394c565c88b930c262e32741c4651d054c4e3f280a6a62311d4245515980a645643f2530f84ea1b0c33e530d836215ca985c28911b54c268158150a60f063497393059fae148a981c05d081d48ae0b5922aa60305b413a80a8a5ff117c0af8266a5fb00fc95252fb8fde237a82ad05501554be602e840ca2bb13d48ae52f785064bd632e826490b72284293466b90b6228a229c6710cd6114a979c81711454bc61f788a10a454bbe09f82db020d4bb63f687f9014e000405a52eb82ca4ba60148264a5cf00ec0c680a4a5cb016420652e382f648b601f80a48fff04d40b580cf01de1ffc7cf8f9d24594b8606d92df868e05927f6c63f1fd91d4637b87308e9f1d3c3a8846087670ecc3ce52dd887a019c7c352db8f8e1f143848feca5b300f42d79292a5af1d2481e52d5876e4392969c6ff0a3e1dba968c7410f394b3e37f831906d24092966c6d30dc2132a965c15906a14b2632b868aa4eb027c0e184fb24ea02d2963c4fd08fe1182962c03d258709ec05352c18002029295fc5af1f2d4af631387d310e14aee1e487aaa57344c42f152b78c961d8434552b59042232c33e52b38cae1a1a920d2411fed4ac622f8688a55f1e1c3e452ad88be14f2955c04b034202ba8f4c03523d1449e2619126a55314240c98ff6a54f00cc952c1870149457e23f915e8a4345643ec445388a63f5429052a38e4e190a950c7cf0fd14a7e22f8686a53b06cc05a529b9056235206bc0d70ff94a6602c90978066425a94bc7870a754a562408572a52719ec948cf99014d4a3e27a8846a51b00ec053528ba3a21bc2944c1d905714a1e15b80b9250b3e7c418528387ca16642ca802f083e107423c9042a50320dc15e527f88da06f405c525787ca495a93ec5ef061549ee7cf925ca4f314240eb5277919e23543ee88251072083c15e800b03c6020293ac7fb110d40ce01c8469084e418c81983f0a36f1c6417050ab8cc646da422d0ab108949ce1f8886910d620a43f19271841e49be0058084a27b109c01c913ca4db1d4c872526b9f86083a934c7e3010944f67db85b72279499e0048080a4cb165437852318a0e48c2931c5070a0a48da930c8d3108924164268904a4bf01142db83f2a4bb017423480b4a41b0fcc24f920ca4b715fc0f751d78886475a92cc55909a2106a92bc47b2149495614980b89f7711bc7dd5253895246444509172a4a30c5439a524f90ce21ac40287e32497492c0775245808601642139244a49b14fc29e87130e9e1bc2925c0090105492606791a0a48f014c0219245a3d244748c8524383ae49061e08164a323010c8c8523f91161db291ec4930991207640e81eca47706f42bf91fca473143428592378b8a1734378523580b200d4214888f22c647a2919d17323ee1fec45152318cce1182917c6ab11ba1fe2916c053089948ae01a805323d21f6c3ec880f1f3e1132914c1b320c5489e2db8faaa44b0b4410552238fde02aa865c12909d13eae3268faa848f091c86552218e22174290fc4fd1f9948762358820a4370c9c1715219a39a02aa403c8071145485e1f689f6a42b05641334fad89aa3eb2875c4b9238d0a5e14b90ea8937126c27351738afe45ca909c1972423036c0b2520f89fa14ea906c0cb0026043c1688210a41720ec16a520989f6241a429c8530da1481e17881d2a34306d427d8150a12f05fc8d091e880d701a4035830a911f119c84b41c5838e0712440c88f110148168e38460a407123426b84b1111a224a900c4f50366054485381eca3ff13d40d9915702a146b61f291aca3fb47dc0f691fba1121fda823c197208d47de23691f6889b06cc22680b4a3f3033c07751f7837a02d28f6c42523d947d602e8469036605b48f9c0b51f4202923c6c78d098215028f8c6571f7147be11e8fb4a3db00fc2d691eba39a02928f4c1350105479e2079027016947963318fb8a3c7) (q (ReplayFast.packedGroup 6 0xf94238843b068a11842848d2c99831a8c2ae4c59a16a32e2578c34725d205821a2d2fd24b21f92048c09f012231a46738345088a10ec6904345a05e42d428883eb07b6061c950922d00a21fb442c834525ba34621a2c475199e330462c8d21008e036c9df841b0be617c46648cf7032a137c06d8047057e0b0c16092ef06160d140b28af10a1a142c16e86f089bf048426f93c899cf0f6c04f805d19cd31a61ed809f18d2014c673c1872541315e21d8d188123061c048917523d502460c3922d0fda20a40488c5719b13326138947298af00fc16282c10b6209dc1084091830e027c1ed92a100a631a42118187013e0f6c950805d00a217f481790b508ea0afc65c8091027e04f462b8d19199633a49df841b01b606542f9830b068a50dc0b281cb23f90246023809b01224efc2f98ccb25c633a2048c0471992339c06d819525de4b84048824ca5c7036c0ca92ef049945d62d88cd8a05f05ec971902f058e0b0c8ba52a1858e0b1401f92a124593e162ca86311f0942d601f82c705824b9c25490b4a3bb00fc8ee92e6a9130b14160803d042142d60c690b50fd144869cd9121245924261ed8908a90f12a492f5485858e0b0425480f2a90701340575481858e0b04a3fc13501d9401e0cb9006a8fb10dc836547b888241b2a3cc5890915414e16282c120a551de16282c1007a082aa39c2c305820614a3954758d8e19eaa39c3cf06e14efe23893bea44f09bc91354718a0606742a052538306494a813c57f09de4c1a486c4730b0624327dec05d08d2409c7de48c78bba231aa37c471083551b60168260a8d711e42305469a1f20222a33c0f9005d519632e8688a8c7014c8fb546189de1492a2fc4f728bb1f5c485876ea8b709d4478509387ce424aa2cc42b048649a47ed54578342012c06d850321a604242a0913b8e2a44ea924c16b2491515609a91f982d647e2a29d1bf0fb15146040800b041d42961f184b70a564292a27c03321ea43e49ca544d87ba13bc2328820a89716841fd5449887e17241ff54478cba0982a22c46d24b1510e2388fcca2b7012421b83fc82bf057c8ad526ba4d60fc297cc42725f14eee0de846d0afe13bc9dd5441809602ba934d26910d550fe24984e2a43b13bc90e543d8852223aa1dc64d0d8219eaa1cc26d015547f62858f7ca24b06f48fe46bd87621d2419e91250f391ade35e84590d6d509ea1381d524a150de06d8160a86b1d1c3b750e78dfa1d1c338876c9bc7439c6f1521b8e36040c90d543384321a6c45a54318dee186ca17c31f0e69393e1908e4ea85b1c347f6542b8dea188439a54298e020b5aa13c6fb05a9509619194238e2a0b82a10c0fd034d4df637d937ca83f1d043cf5159a2b2422aa0ec31105a9506e31986b4a833222c47d46ad88de1ab2961c03f258640a492f53af89ea4ebc81780a8a82f1d243cf5415837a3b4aa09c325201d50462d091eaa81f10e47c3540d8e1e5032a03d40702a10b8e19482e2a81b0ca439e51bf88d246faa05c3970a81502642b87eaa80f112405a54058e36041480b540382da061c768540182da05fc74453ff8f121a2a9fec7dd01014fee0d981b51ce54fe63c9868aa7ef05dc6f4484990ca21229fac00302a13f7e15e8fdf01513fa63868fe8a7e708a41505027a04e223a9ddd3bb0ab122b63fd88aca7e302e494282b8a7df061c05453ed856e0c5c15c53eb84fe2ee29f4c26b21b14f9e01e91daa7cb140c96f47918f221bc29f1c23904da0af29f0c34702c14f7e0ca92e0a6df01549b753dd80aa02029edc06d005d4f6629f853d08c21e443bf84b9212523de89a829327ad05d60ba81b3079e04d447b535988da4d629ebd285056d23de47b81eb23f6418a9eac27f015d3e9e0c18fa6903b060c40e8080a7a70c1412553d1864e0b7a35fc6630d7d1ab635680b6a79f04bc0f853cd88ba00ba9e5c05b036e02d2290c52101054f268e884c502114f1e1e581ee8d5b1fe446e86aca78b00942ec841ca3df00dc8f753c388ce4e5a9e0c47108764efe033841ca77b16542fa53bb915a1fec05a516389ea06cc0a94fb580b210a47da9163111d4ee67f080a8a76f062485053b580da3e1a9d9c19520ed4ec606c813d02194ebe0bd8150a75b3f5c05453ab88e2111a9d4c2c3075e21322f2c2170b1a17929d3c1bd102506ee0dd9062a74b0d1c131530d88d24c329d1c4390916158c8a751bf80ba3e7c43691bf016d4e8627a817102a14e7e0c4857f09de44329cec18501554e6e01f83ee8887110c836539988660fea898c58d0b5a194489888b4a4b313bc4418f9f0afe47dc0de805124b14c364368f9f00ba4be405a84d1261946a6215805323514e5e02c840ea72b09d4053512182d2448233cc86911a619e29c9c493272304a4272538f88660ff29c6c18722df14948b788a2a717037c24e53898b0e122a9c3c71309914e1681780a4a70713f42c29296a703061c982d3050151045e08b80fa896b146437f84b4a6ff1d043cd537d862a1cca9bdc70f06520b829bcc093066205029bbc09502854dd60bc9030a6e70134201537180b2109c041536f80ae210a9b6c029003e04329b5c0c303a14da604a8146a6cf1234258511b87ca446a532c13505a629929b2c16d24594d8e036847d0835453e23d914ea6c30484273535f86020bc40a34e8388d23a0a9aec205040e) (ReplayFast.packedGroup 6 0x7cc85554eb8caa13e441054e98c362c82a73c16d234153960ee82b8a9c71c442eb54e18252537e24984ea9fc33f849ca54dd86460c2a8a9c4f522a553662358cd0a68300e47ed824326811ace3598642a5e75364979915ca9b7124c08454d989ea12a40bb8522a9af09cc3b4868082fb1da40be8524a9ab045407d54d3843a0932a65c039026a0b4c0c094cb1f89426e0b7813505a6426aa68cff30cfd533e326921ca99b15fc9cf81892025532e00980eca15306d48549248a4df1c5c262526b8c9a119c410524f80723f4c2db826f047221ac93587e324dd3ebe25384a11f5d3dee0d88f7aa32300e409a91910952060c927466b8cd60dd2a64c1b509f615725d9c1b103ba2eca662c483053e21fc66280c09fdf410c0878109064e3fbaa63c2391dfd53160f482bca98713442ac4bb397664132a60c33906e52206246888126cd48460c99210a1ef163487b85e2a97f04cc3fe48bb914a22fc45d46bf89061ca4395829f0d7d443e32686c3221d41ee01480cb20f552f64698680a9770eec1c783d6a9730da49ce510f808a16dc137910ea96f069477454b580064e8226ac047027a03640844131827e0b6c742411985fe074a02fc0cd00be04c426a8118a96706540b250d984e64362a58c13d01b204b2a57c1b5295552b60d1853ca4fb10f4474927d083944ae15c81b1225552ae0b790a09e3f11f478f54a98f4a21faa52c2d306e146660b88039026a033c8cc50f184e643c28aac16b22a941ee83d8156a8af13d4a5252b58c9a1b0c95a514d8672453240ac13524922054408945190521f74a28540ba1a6064c28192ab2816515aa53d3270d0152960b88522845b07ec116513789de15fc0c184a9226d528e0cd94a18a061502a4fc0450b6e489c94d820e901b04d4924816b019e2032a4ec8d30cfd15660da84fb0ab1526e05084fb22ee4922008c8250022083a993d49b0579423e13f834703324c9c84780aea9370cfc4195173830645caa4cc0db032604228b9c4a922e533460508cd0a91b1424a4654978b6e09bc33d5495a49a1182a48c3bb07ad523e0c99436a8e706242bf939f113e4282909c50324250186030806d088d3a2e0bf816d030e3a2a8edc45f0d153c7e395872d00da1082760c169030a05fc7608f1f20ee3a528bdc493098942d6055902907dd42c68c890b122b940be69384a919754066395842099c7061c8b94ce188ce4b92668c4fb104133263f487dd0fca21b4232910b0c0a4e5a564c4fb036a054a1d0c2c905960e821ccc2cf05960592048c091193a0e64134803f014e1fb414088591591319632e868695932b241cc8269007e029c3f6882920a6476c0628c64998b06c43cb855c873302441cc8c9c995f140c9ef4c6f8e2e132a578c03f04da45ec7d94399807e0e64a3285a1068a2bc405287ed10b22b22578c5a1068a06146684ac9999233421ccc3990b422b243c9834515e200fc662816d291e02940da87e919c621942c184fd18d340641f94af18b420d143c9803f0a0651c424f83f310d61fbc82493df195d2b261cc85a1068a40bc1cc85a1068a338485a83990b420d1465781950cba4e9405f8af0873331a41cc902f073252443f58fd519c2061c5644bb385120aea564d0b5195e065483b947319c50e6616182c104da4f9c3f6882920a61a3c637818715920e1c1cc8bb295930b0c1608ac907022b2a637c0c518dd51ce277857f28e61492a49c50d234940be662902f19c1524697e8ce0a2d309948b4826095e31974578548f858e0b0c01f816d270a053aa46c0db02cd522e36a86e50ba95226396812906150e8e1ce815907454a8e39592a2a90b19748e08264a9031c442ea54738ec21a3a26fc12509bd49ae022926aa74711c49d1534b80824d2a941c6df250549d62369274889b05ac22651ff82e247fa8b3c45f22cd454e0219152a40305c490053af82f64eba9d3c46d274d05560b98154a5b309ec96c4feb8d863faa82cc09d20b1510e0219484a84f00d4a405053806e414a97cc46925f14e7618a9426a2c705c48b1532580664e723ffc0350ffd2ea613e9324971f2ea45c752ef808e4bba776c2751dd94c8617d9320a2d700dc8b5519d87b646722c9c3e10b2507e616281f88f9b0b143e6449187be1242425c3df1095433e02190cea86717fca1953b1808e4ec2a12c3ab283d4c0e2349302a82f0ec4a0b45e58c0a1792a02c47327114c7e386931ea69b19949a652d787624b5a45dc6051175443e88783f0a7930e2ca0253bf871a5092974c04d07f9476633291d8823f0c9c08f52e3824240b2821c72d20854b8622c868aa3fb0a043c982be812347f4140865d27f202421a2c03f068947f667491db807e09c405387ed10b233228bac3e508c134b62818cce9a4304740eb4cf788f20f9490f4cf58ec21502048c0911a49339e1dc82a099971e4ca384c698cba31663c9868c98af1b0c3554345a3b609b43f6882929110afe32e868a812331a41ed809f030e4a8402e8c57205e332c04f83db030e4a8402e8d1918b2036c1a284ef09da027c1ed81872542014497e87e51f3e1fb442c8c69008e02446a083e508e24efc20d802f0e564f1411288e919ce059c15f93df069a0c2c2708cc919e9339e23781b124a9333e1f29442868b027c1ed81872542017497e87e5205e31a40488d4108de20843258ccb1a32)))) (q (q (ReplayFast.packedGroup 6 0x5836363905eac170e3cb04c37b04c9581e73484251ce9581613682751e0540a62db9028a9f7549ca7d43bf877e0992b01c3c50541580617e86ef09c955de01f9577015545c601f917107e54f5e9eb80b6abff060c91d540b897e502aafec503032e14f2358c6b10452166aafdcce3030e48cc45180012bf31fbc952434b8a1a0d2a1c0c38128e157de9b994830d0a1502afac2832591576e32d845900ce456caed8493083557ce2119404a8d714241f2946a97730a145dc55f18096477aaf7cf9f1f75575e01f83db013a13d4aeb54ad8b0652b2aebc8210fca575aaf6c01b00e246041ff46658cba19942e850f18c9a1b0c87852658a0a141c22f847f0f4a4b2434486b50f024992af5c2852bd31e2496455e78b0e4c42af2d47d228a456a8bfc1a30a7d1d0e2c7866f0e8645faaf1c03301551676112859d0bf157860d9925c8703068c06d8381242548f6386923cabbf0c4c07482d891771c8c2c688baabbb1bbc36d84c49c4305e40c58e20abb748dca3e4e1787c64b1a6efcddf1c2e05fc7564ddf8306061c6ef45678e920cf22b0c5670ac21182aecc7872591575e0bd80a4abab014c0d991ff00061482ae9c06d08fa1072ae8c80f02a14f6e265853a955b03a455642cd859a0b3c1f293daab9f195c96355cd8cba54d2ae5c6ef05fa346c272936298f309bc63c55c9859a0b2c8554cf18f561f02663c5c90d0d32c6165818702fe05b46788cb12426331a942d2850569571e13492f4ab8b0a0497ac2cd05964bd2ae1c6850bad570617d82f9059a0b2c12f82650cc60a82adfd28521b14bde16682cb25ed458625f9160ab7b3e84916557f808255faaddc04f097e53c21d0c1a3074149e617c82fd05960b3c0b09279073149ee93d87e4ab7304d465d55b7897e349a1d0c7930741450616682cf07ca45028b0c1a122c156be0ce95aeab6b0bbc17e8146ab67051c08355b1819e47faad7c503073156b60848327021d563e2e391ba9be3563c6f854b382da52caad5c16d1b1956a63f292fca9673e74a6c801523410d2e06d834b2965569e3bc87a98f921f1439d87a90615166e2cd85f6ab4b1c6437855a38306380a9a1c5c72685365e01e8d96ab43115c2a0517789f645dc564559f893e4ba2acec1c9018155deabb87e8a52b14240e49294ab371d84294543d80b250f2abcc1b5249213ecabc55998cba46d20d3c1a70a85565e0da906aab2b109c94c5591806e5642ac9c0db2965164e0fb8592ab2308f47da5223a446235295ec5dd0d8210a411e85af257a4f0a8aed17722b9563e13c8dfaa9970d1c0d748679fa6219c40285b704f2532aac6c6d909c9562e428903c91934a6c33d482b8c4e20ac4645331807a4cc2ac4c99d040e26a2ab6c5af2ad9561e020818105a603b2ac2c12109d1560e1bc8164ab0309f413d8ee4aaff0b4c1084e8d807a00ec746557d9c121094708557b87d2117434594810d1155e640788a70ab9526e235949a918f16c4463557790ca0fcaaa9c1872aa555d608e91c4aae71264272439da01e0e72760c1871d8155c608e81d2aadf175438c871726d9543e3c9950eaadb09ec32686c111e92c463c5950e8f23193447a477f8efe1e420d3c503034d2c3e5888b0f0c0e2c4aab5c4b901ba0422ab4c18702da363a611cb8f1846307c3078b90aacf1c5c26286eb0ba947a602991e8aacb49e40b2546f872a04329d0c4a91ebd4486a9285830fca2184890502b836640ac9d04f23830a061c791541180ce10eca3751db8d1e476ca08853eaaab1974aaa556389e614929d5d11522d145d69d59175088d55869bd810caa4b11cc2c19524aabf011c26a810f059e0c2a64ccc9919361bc2aaec45f0a81556e0fd8266aab317ec321555788da1482a08c169282155561a3868b0f1e5212879c58321e5554e0b68edcaaa306cc9d043818702043aaa7c43d0835553628493dea5634ac42859020aa971dd43785549877a1aea8e4c03f2391551e0bf81851c4953c616794f09fef06547fb55458e561c9c3234d7b82fe06146bd53e5833a4f926bfc18702fe35fa6d2c185030e3692aa1c5890f89550621c953f88e251e2a6ec2c929b954f621c848aaa773384a9cc86d0fc91e7e48a879eaa6f3d9c0e48ed8aa6b0b2c1668266aa6736dc2138f48aa6336d42138f46a2470bfc2fd5029a24640a4867552f9eba10947a3552d88563d72a95d52b2a5a10946d7552d9b7254ae21584271e954a469488680aa5311b441054bda97a1fb263bc067083d31d663b8c75061514860298520aa4f16dc2d68efca3c310e48f0552589fa4c32a91d40906e5548639387290f8d4a4601f9290aa3f09ec6cd551d91de366aa8dd49302cd545ea8b87110c91546628b8820aa2f192432385950bad54563f388632241544e2c49310a16b00fc29d853f093e05a485a55118e421c8c354550f8a06067429f54a1832e528286bc2672132435a907c583241d54362d891eaa9b7536c272410b8016042aa85cf93121d05ce0b994d9231551a611c946927cd15662358558aa13061ca30c57f28c1541e13682751dfd54168cf8f4c866708741995503a39e3bfaa80c1a30a8553fe1368efea9fb065c83b54fb9ed216c477f54f983464d427ecc64d0d823f62a7bc427221533462328cd0a9eb090c7da54f3838a41329c2c16d270a539aa78c2c9021953be1a38286a9db) (ReplayFast.packedGroup 6 0x2bfe48b88fd0e61186e30d8aff0c3a46e257fcb230c4a2aea07ec0fd15fd2c36281853a92271cc448994168c37186c5864affad2a3e241dd8ec284b73e241dd969502d23b0c12d46158c2a306212dcc290f7a05a4b4c969524360c9c6178bdf08ba096c057801b003e5a5a12dd21b18521ef40b48bdf2aba11741938f89236e4f4457f825b28cd2bfe3df8aff011a59ecb4d4bdf864e30a43de87bf1f122f7c8db86871e364d7c5d280930c924c540b78ee297bf5a54b4c8263064e486cb4a8bad2d3230a43de8c2f0f7e3e241dd8589090e1aec193921b1d923af48db826905a2099c0f9802501822f7c62081891d7131062db8fc508465a6c063824a97bf31047628e371d661b0c14985b717bd31060b8969f1d72396c36185b703662d82617c1691bc6557484291b7232530a60b48f8907765a5490d8327156650dcb4e8df11bc51476614851b0a3a30ba614cc290a3e3102b4fcedf02de3c9275cceb902de3baa764d1b726e53af675e818902de3b2275ecf0d02e23af2b4ec327018e051ab4dd3150c922e3a7c4c3271f115a6619383b91f133e24a6e5697a8ce4f42ac0c3bb03a555966798baca6674a8c69c40fd81fa4f427c4c6d305c13c8622d853c9db705c471b4ec3a86e4f426f8d4230a85312e79995811be1045e2aa811698930fb47a04c4798ee106c23d85d898471c9c39487c0971f2e3c76181711e412e3e0c4816f1db518463088c23171e18343128ba6988b17cc32b847b175a1aea60fcc1f18422af43038abe984318849994c1f95822cbc3058b2a983b0eec0e74aff811e051a57dcafb0c1a2bfa60dc49d0ebe1bc25d6c729077a5372459c3b90e5608a4a6e461198462e3c62586111759073e0b081ce8c2b22cc30a8c210c26307a5d2c0951f1d2c4e2d08f8917492ace19381448c372acc30d8b129833306460d8c450c3e311a60dc60d0c12312260ccc1d1832181c60d46158c2a18646254161aaca0582679c22519e53e2630d861313252e964ca8a530c2e29125d0cba11f1231245d28c46ad2b0edc19383d69433147c28e8a1899e708aca334c8b84fa1da456c4c7d99e6322c0c48c7c99e7061c0c28cf2a5ab1d4c96a5603882a139aa33c10128cd086e10f821aa7a7087405f9602a6f30cc49bc809327a5567e211959eabf357e4451563189c258c493e5233830648ca8c0c5872189446e20c841b0b2a08ac37891810a1a198488d569380a64eeab48c7fb28c5555e0de9556ad1f3e848fb51cb807e472c8fb4cc9999247aa890c4fd22415a362818ba2a39b00e48e69070ac7301742349638a1734a9c0c390b8ad1706f492a421b843600bab44c6f70c261cd2b30c5b72cc14c1e2549306a43300fc0c89218a82b10cc6d74fd9807e488c7ec4fcb89063f2a9fdd3fb282a38eab43c6fb24a248fe91f88faaa97197413142138426471c3c085c70d1d084e344868b0b8e1704aa5420d806e0202002c213000a08328b4c75d22d15a0e2db85af1e6d41861f283e3088d3ffe8308f3096d31b547ff46e58dd61b942874b5596ca2d5434f8b68974b182c5d24ba387ca5a0a5d0cba12d0e2e8c3008ba6ad0f186c3078c4497431884303861317415a163a4879cad0711c423056818c6a408ab3fd52b1e61105e821802f082e04ac274567d8c3a081c77e5441833e5102b3dc2ff05e2092ab3cc2832555516601c9458a40b0f8c9319204acef233c7d556758cae11fc8da5673809e0f8c239844128f60ff438b926309764812b38c6bb0d6a08a42fc566f89a24966236818724b159b6027923707fd59ae0b6966aaae34d7cab8566ba0621f949b25669836a05b480a9364a34f115c8d35667909e50aab32c5832cc711cc245566184f655dab2fc4a9204d5976014816687c30f840fb87caacb714342859118acb3125c24a8164a8830a14a205657a65259563ed886322d5594e19294228ee31dc43658772aca30b24192830aa30f0eec0eb4be7878e461a1b0c36d06c22f9ab27c47709150d3e1a790d6a03f1bec80f925097d30d5c1b5836517d159361798305028d58ce6f78f1aaaf7012421b8067013536566ca8da78472090c77e4d959b4e08ec6ca4cd1830e05fc74a429987c655ea116c3dd19a106e614c822c80bf06e402f480d806a20327f5c46f1fd5577e23a9632a483036c9204cb1830a32c2a58c7072bbd50ae1d885669d1b00fc746406380c652c224dc31f28550496092849aa7b3068c9ec420180820802486c4fd121944c62d99130a06f011481b51a787c6469a834c0a120d13feea908ffaa49700d4925524d88be4932b25c7e5245943de25390f6ac931f4c3f056478abe453ab22c2390066590e9f38f970fd2002c9fe52c18976446292cd25927761f949605641893e57eab1fc7a10d6958f638b84c8ac7701743d2847f2c731aec35a82890bb60442b1bc46d013e3e7c410800d23ed3e6e7cd9248ac6b161c78b527d80ce49f2935c3dd24d558ce1f1907eac63072c1a6948cac5f00dc11c8084ab1f1704ac7562d87e2228429252618c9a49847d5562b8dd61742b14c26f041d589e7db842728a558960269448a61f193498756238d8a0a4c82f5621884e46fab0fc269057d587637586d70991586e21f9310ac3312fcb0bc04f271d585621c9310ac2710fc825525588de495286dd0db0fed43ee21590faac231064b07d32322f1)) (q (ReplayFast.packedGroup 6 0xf4c0818377071a0d4c19382c9075a023c48b88b3155e147c5cc8c310b0a2aa46094aaf875a2ebc6268585184a2aa63068730922f2aa428f8baf17c631546008f95122e3132554cb9917b630e45fa8f951862245e35286bc811f03f41c68103075a0c7c0fe87b707a60c9c0a28147285e189430789170a3e304c0478c30922f1edc07e83d302060e343088c36875b1be437a8c36863f1edc07e83d302062acc1c4838b06ee0e341a9832705922abc18f8b3312b20eb457486bd0d4a2ca439594dd19e605121d6c0fd06a60e2c1e982c9064e0e341bb83891566040c3db8aaf063e2cbc5998b312cce23e437a88b3075a2afc10e89170e610eb6610942e863f0b2419380fd06a60e341bb838b07122acc08183d30f6e2abc1d68ad715b22b6c37a874707620c7c47c89150f3a410434c8ac711662b4a18fcad7063e2b2c55443ad958a0b2419380fd06a60e341bb838b07122acc08183d30f6e2abc56a8b3516362ce45ef83ad11f22b845618acb9f2a161456543ad8e920ec44278915075a1e74576869911662cb256ac7470cea1db45ef86f516312b1607e838d07160e24559891111fa2b141578ad495c31edc07e83d302062acc1c5838d166a184458d4ad595ae126c56c4ac592162454164832701fa0d4c1c6837707160e24559810307a61edc5578ac515862ce47ca83b10e921e7434c8b2c958b242c42782c9064e03f41a9838d06ee0e2c1c48ab302060f4c3db8aaf158a242c48a82c9064e03f41a9838d06ee0e2c1c48ab302060f4c3db8aaf1f2a161456a8b2b166e0ec434c92d095ab244447e86f515971cc430f8b0e955f2b2c5808b05160e2bf458186750e822f7c3b6891111fa126c5578f950b0a2bec3984ac5a8562b121d6c3ad06792b4607e838d06a60ec43a4814d25ae505c3ce814b0a8a56045aa8b6511661a645b1461181fa0e3419386f9063e50bc312860f184a31340a28147011f023c57f45858132051a0fec327028a184407e87b707a6040c046871907120e2c1c683272aba16140a393f903fa1b7c2e890d10bad07f607e838d07165684aae80f90202023438c8327059207f48808aeb0ba12b3e1fe85d48c230c9c9b48611159b0c9c60c461181fa1edc1e98ab3064e0b240a38d2b22262bfc32386111eb92ace07e8ab301f204043938ae08d1f02bc064421f843e568c6eb44019d162b8a12fcde51c0605dc6eb408d823e5a745678ba51566040420080fd011a1a3c1c4838b071a0c9c1648c1915aa097c1e987bf262a2bbc70f8efd1c0a09bc5668bc70a3e2b4256ac68f011a03f45598ba50202100456a80f915c30e241bb83d315c12b566478c7b0b6e31fa567cacf01fa2acc07c808d15ce1a3c1c4838b06ee2b540628c1d286e031c6e88deb03662c845a64ad5959e03f40468ae70d1e0e241938ad5018630646fb8d5b164208e45bb4ad5ad3a0322567cba51566040420080fd011a2b9c3478389071602bc70c8e030b6e37da566cbc517960fb45e9408d864e02340a2421f830e05fc74d408d843e02345d28ae70d1e03f41c4838b06ee0c9c08080f918322b543248401159a2c9caa94acd959a2b44567861b18912b565d28101080203f410f808d15ce0e241c5838d15aa061c58a864901fa0b7407c810101460e2c1bb8327025e0b246a58efd15ca5a0cb229437163a36fc1dd81fc962b2e94046931495ab2b4456c867115a9087e0468ba501fa0e241bb8327162a2acc08080f91836024c10f4c1b8716186c324826d1df92c560c3827516292c9ea1b9593183a117c05f8262964b09ec8144b1595ce1a3c07e838b06ee2c540b6817f07763b74a1b8eae962b2b9c34780fd07120ddc6a694dd02fe3abc28ec1010a3902367c78ba501fa0c9ca06814507a61ed4049808d15fe1912570c22729b9147607c822684bf14745704227962a07ec113825e843f092c10f8b149643581470c826f1bed2c76ac9834b23492c560fd93cd04c92bfe07e82dd01f204041bb838d05921caca6e822515fe4f343af909319e52bfe22d802e95df19247ca864095d703f416e80f902020ddc1c68327059207f493e958518352b9e2c48ae683fb0fa416494dd222607f40174ae781fa0e2c1c6811f0a851a3e07e838d07121a3a081c32702060512572cfa902e23b52571cddb27ee3832570cb25162a146458e40fd864e03f41d7c2ff07ad05361d7814c953b0d8ca1a41c19292253c4af895b0df2244a07ec1c10bfa50340e080fd122f17f4193824c8ea32554017425b929a00ba07ec25b01fa5a74a1081c1183e17f4b4c9695064e0b8436b85f70bf2311484341c1864e508c0e043b38d3e0eca0e0d37b175a1f0419391b701fa5a74a10825b1f120eec1d29699175a5a5490d87bf0ea207045708a9d15de2bac5728ae90e0630a4555942f11f22454a0f92d10a8a1554348869915c62b9c7be95850dd6105432485f683830c9c90d83a5236e1d440e08b27162a2c84591904117be2bfa0e0c327074a46dc3a886fd122e2cbc5808aa5166607046148abe83831d1c16181c0922f0c9c1d291b70ea2245c61482a9158930be03a81469853024cb3d49178ce21a7c820891911ce1b223a8cb0516722bb45928b31166a1d2434f879d122e23f43a84c198126051a5efc6f90dfe2cd218fc621285d070610a8721063e50bc47c884f122a210c1a081c1283d) (q (ReplayFast.packedGroup 6 0x173a743c01300163e747cf8e869f1308f421596569f0f019caa743c780921414836963d07f90f0e1e183c704cd3b8e0c593309dbb140c8d64ec989fa0f8c25e84b718893b1601682649d870d1c14092ea9d7b195c23a86ba816b119402e81bd016a3ae68fd90a09d6714ec082853e9d0f06cca034ddd82fe3a1c74d4c49989206140c481811bb93ab623a883d989a20f435a4d49a3d63842661c243274d32366a48cc3191a46746864e8b978e0ffa035c483053e01aa1a1c6c304ea2b0c14980011fc10a7614e866304ce09841a182869c3f5a3c8244e0398ca0a1a3b9c035095210ac978476b886a453a2bcc0930af10b7e47d888b111a19c43e487730ed60c8c1a986cb01c60b7a6fbc2f105e602fc5f082a10a8a1a449bf4df18e824b4a6f5c3b9212133463a98794989333446248dfe9bcb4bf413895229baf12542624dd18dea1cca6adc14b2079353628c87709a9703ac7564cf3ac3a4512554c3311551323e342910898ff14e47fe43c182b20f0457e4c7b872e594a63bc62115f3080c9ce4af786460e241eb489989fa14fa26dcaf9080e2bda176c72505da226426d406b80d6030263ac3132851318e07580e7125131564a08947040e2552629c0c308013146a008e00920b24149284c4fa0765242626c6b504521aea624c18303123752622d231219931062ce85f907d200ba456c8ad0ab930fe1c18266987712e426090de987344d4149846f245d30d63ba868698670f3c0c28fde986301241fe4c2997963f2a613c1851d7d309601f939483fb1e4c0fe478d9f0e453c00d8fee83fb4fe43c681fc9843456c25b84bd28fa019c21b804908ae1404600914125061bc2575c49f15d5307622d845f17961a1a463c23b118d306e331828127f1304e880949498031cb4395841897ff447487d4bfb88e254f25fbd3951f423eea5f2c4ff0a0244641fd84bd17c92fce136964497cb115c22f91010bd2167c012841c97c7440425b90a323692f8617a82f103ad2f6e0cd936a97ab03ac16b49138df215344894bd385e20bd40ac81d2979b51bc0844381809e12fc1c04bcb89fe115cac74bc98f120a049644bc7a4c659d25e2c3b70772099a5dec315203d2eee12b875e97631dd43c09092975f00e49394badacf643fa170c2e1064a0c8c5b64bab847200dc3f84b9d8d161a243b085a12c592e6e2b6939095f7086435288b4895f22344458afb095d2e5e8418847256e1492420c4ef10812e16326949a9707127ca2546c18c9a1b025c0c2751f56232c46a8f9f0fde3eec000939496fb13bc8b74b77832e140c803924103ad2dc62ae82890f2e1aea21ec067087a026a5b2c26f04722c625b1d3ab0d152d6e0c995f0829b1d1c0a64b55865608741254b39817e032259bc8d726b12cd6ae887f2966311cc28284608efb171c3be868a8f1b117c3c690ea8e871bf43a14b2d892a46d2594c03f165123de362824311ed2cae029945880e301c42f9841c965346fc9894b278b42464a3f8c05326521fc47dd4b1b8bd6584258cc6c311ed2c5625e90a4961f51ec2ca95e48d831b0496c4b07887e0ffa3bec77d0de1210604f9528822f1be408b88410e65049e1e28126960b1c041b482d48d971b2c36684b0923715541da8117283e226448d42e38e1e0b8a581c159017e0742580c70f06520b92095c12b267d2bfe386900895fb0e1c9364afb8d9a1dba576c4710876122a575c5a1122d2b9e29a84c495cb14cc2624ae3884e4e5a570c0cf24012b6e326846f110d2b663d2909495af48acacf87fe95ab0a841334ad38066416a568c51524d52b3601994f49597139c2ba4ac78866574a559c0331566029a562d0711f323eaa561c29308de4f5a559d0f929ed2abe36d84c8864f0174af7411fa4d61f9207ec433099d03e63068a44811f369c17d82f905de0bf463a823b18c502362e6920480cb3e3c07e808f1566023438c8389071a040407c8065175a1f02080c3e908ba0c7a07cc08d064e403c07c8101005e166408f871918320254567808f156603f41c687c12aca191a48bc03f206a0fca459c3e707c614fc26646118cca098a2c2c75f21250eb617f824c863f0f8c34585d683fb55749fc4103a8322a72047cacd03fa0c7c1d6851f011e1edc07e810315660e241bb83530b0a0abc1528b9d17062df445986bd0d322e5a2c2cb71179a2f245dd849b0e821bd41d888f911f62454445879d0a3b1b0c3b643ad811e1edc07e83d302060ddc1c68353064e0b241d68bf7187614745cd8f9518661a6435e451d81fa0e3408183ad07122f2c157808e875b023c07e838906ee0e341d68bbd0a3a0abc5c2451d81fa0e341bb83ad13da0f4c046832705923e54a09858517fe040407c8bf304365374125872d18ee245c5fd43ad811e1edc07e83d307120e3419383ad17aa1474a6e872d0e5630fc62886110b0a092c6138c77122f101c68f4611855e2ec228ec327028a03f41c483770a390eb6047831f0f6e03f41e98353075a23e435e8ab301fa0e3434f8699122e18445f288b3189d245e07e838d064e245c5f08bab043a2aa6049824a922f0b244598f9517010eb6427891515a1023e18f81fd0f6e040c55980fd06ee0e341a983ad011e23e44278915122e147c62a8ad11801245e61c8bf50e924b5ca0b814d02961514ac08b5a875b314c28f8c34811f0c7c0fe87b701fa) (ReplayFast.packedGroup 6 0x2f340804df79bee1ecc50a4df79bee1ee45094df788aa11744c195810f2e1ad45078a0b0d321d84b408a090d0e19c47b64983941e260c6fb8a110f7e0acc4f74df7941e260c22d83e700560f94b6189ef0f7a1edc5098a15093623e448a904113720ee42c384e3140a0abc4d1941f12d202fc6fb81d107ae52ecac1541f876a1554a0f56c393060acc5074cd199a2505c4e64cd186a61c441aa836513c2268c3428cd095cb1cd437c8ae514052b9e1f183e70e2e2b9ab60ca2114220fb4522463787d20f9431b56bf85ee508ab5ec2c90e2a1bc2b5dc365133d5a16524968513c95ae62a68a2cad6f095c4f456b58ce6274a08bc9af136626944b189a70636045a6f1c3e907ce1de46f186f0ad6727cc2a68a00ad6313ac4cc5105804200ac88256a987d20f9c6f196af0de20bbcb5456af85ee0c0c1eb4de388b600ac3a9877702ca378a572c3e307ce2b92266c71309995ab6389922e899b0f8c1f38539099940464eb820313591a961f483e72d2e2c4c395869f0e22404234fc3e907ca5a0c2fa469b8d3e1a6c52b469f8d3e1a9452541cf877604740e744eb89d615444b056ab860e0bec5d856a985f20f5a99fcefd1bbe4cfc1c78c54ad4f3bf478085dd1de513ae2a2854d09d6261ab52c5450aa215344bb84eb14615a8e1f183e70e361312b50ca230ce2287ab4fc4c5142d5a76acf895cad3711748db8686aaa711741f183e70cd21a1c2e395530ee11e7e3cf8a54ad330e3cad1558fab1e2502b4bc60f131a292c3108a4c9fbf43447ef555daaba183c4c65695ad1e081c4eb867113b55a3e4cb867113255a0e22e8021004e115401583e5189b313462086b4ab4b18e4936559f805a0084013802b0ea219c44ac541787d20f8ca0b54b987d20f9c16495a497a715a45e9542f93420da44ce50d1ab3e43426fccf1b1dda37e28a0c7270e521f0a300d14114a645045258601148541868308a4b13f6294c52194b913ad41868a0942f20c145068a085ff0c0e2912b40c63b24d959f61f483e521bd18de11086370bf1599e1f183e50c1a3d8c7988f4b1eba59fc203840b27760314b03565788b60f9c22a83e509c6139c094857689d70f9c1f2812909d5591622d802b2922059ab1ec7010dea2762b1dc075088d52e630094b8ac5b14647ad560b81f24b5c50586191499581610e8ce6abdf00b40108027005629144e98751177a038c200433d8e8e0e9c1ad833cabcb0874b3d82a0a16f0f9c1f290b6a0c3291c4fb8a452972274a04cc09920c14f3633b89b1279a26b233bc6772ba319d43398a46ab4711741f195a18d160522a17c6711ed1259e50889e1139a0d7c5de496592ce0d7c4b24a338a9e28ca34dc69b14a126fe34c89be8f3f28b45298a5712e61bd4a178741076a15543cf88f8ab3f0da41ad89c8ab27290c3058a40aabb557430786211495563e4ad862112b116161de85849d0f05b47434ec38cba3b0a9b8c03926e130d632d8c34a6cf1be49b34bd58e0e2f52598c3e7166140961899024988f019c6235415888250521b0c36b06c152b627e94aca30311cc8c04363807e0fc20a6c363029952660259498986311046184b9b89322e6a038c47b00e11ea6a9087a8902b00d440a558988d258ea8bbc0a122ed5556140955482e700ec0b951318c9a44c2950c3db254143f6aa290fc98f309d463c547f806a51faab7c5992add53ae23594eaa13700dc84d50a982d642a2a4fc26f293d4d2e135934aab030fa41f29680aacb0594200555d87d20f942fe860f0bf22932a36d33f131625f4104897a820b0f8c1f381050a6a51b2aa9c5110999161622e845b06060edc2c248b987c60f9c45c554f880e3d3aaa4c407145154f651183ed148d54a638b85d4aa47285452483ed144953761f183e70a6a4fda4dec9bd07da26eaa4dc97107da25aaa4ad029080151be52183ed143d51b638d84cc98c7318c4e780e5125d516651e81db12ed512e133827f1f2550ae38983e307ce131296fc45b00564b7a12fc3e302d200849ea825ea8432594075896aa833101c525420587d20f8c101820513b6291ca0bc7190bad4fde38684c4a7a319cc9e853d788ba11541dc9548a7a3082477853cd8ce226a29d5c45d28d9428e4cb8a13148e59f44ed4677948619dc52a4b139626428a6eec3e30291097e6ee825ea7231174016960aa6ff1174016828104c94dee1bb8264a6d70a84130533fab12080c10289d2a23b11741f483e3223a1a1a572c71315c94cc622e863b0d0d4c4e22e868aa5e30edc13352eb8c3a189452252d787d20f9452090231315450652686131481183e8a0860f14a54ade30589808c0b17fc3028992a45f1ca43a69092960b0c3c58240f9a45e03e4504522f8c0648ba939c51912a549b61f483e3223948be3008a108c1f183c4c9521b942218844c152179326081c4eb5205837a47ca900c953091225328fdc45b004200acac9819506fe043a8e5c957080e25428dcc4f524d5469602e91caa283181c3058994a23b1c2c2ea5109a64a43e488550df844217ea868c9cb06be277a866d21713e1429629a80ff098d428e521898b0c422912850c0ad04c940d681a89a106ba272a81ac35706aa2672762c45d1d8940a601093d4a03f4454849500f855e2682804c01304153f8612187f09fbf27fc4ed835513d93f1637c87309f53108c9884f8f8e22))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3461f8f80820b04141f18021004e1dbc04d90a50bd91dbe142845d073e1a1c032822f049253ec96b85890b0e599c5224105820a17b614283e300420f9c01585890b0e5a8c2628ff1098e1eac8e8876f0c9219042f68aa88edf0a1422e839f0d0e019422d802b07ca54bca9580c7018a024c09e8b1303ae3da4851952702c61da4af741058f6e0194142839f0d9a15f424f845d0d0e0fa41f18021004e0f940b48105214a14d47f88587287e1eac3b7952f2a56031c04d957d204648b430a87eb1ed23f54b3090610a511dbe14283e9004e00ac1f286490c822bbc2f68f8d025a092c39ac45d005a031490a81d08d9b1b6c1f183e70c1b1624262456787d20f9cb5e4285850a0e7e22a87af09150dae3c485d6850b0fa41f3836b05a2096c3db85670d9a0a145108717201a2b9c1cf42858d9a159c1a9806506d60f8c1f38569177a0a140718c6f144515a61f483e50bfa1894306861f0e6a264a142c06506d6096c3db856706a61b343b783e907c649445de88fb01c6222c14288b90ad2175c1558717143d0a161a985a108ba0f8c0a486690d160a143b891dd1c2115a692888fb111623e44278bbd01c60b441f483e307ca22e42eb871713763e343239379125e318c0ee894f12d615a4581833d13c522e61f483e70cd2171caa9892d201a1d1c4f1476f87d20f8c4ff89fb13e2187c38b9251177a23ec071888b0bae554c2ea46cd8ace0d4c032836b04b61edc38386cd0ede27f44fd861f26fa2ef447d84a901d6222ca1a87711296277c33a838313411dbe032836b04b61edc2b386cd0e0e0d4c187876f14a64df447d831111162c1416b8bd509522564a1a877113d20e0c13789ac8edf01941b5825b0f6e159c36683e907ca0aac15982b10ede26bc4e189951f1a08745268aa9093e008401583e5179a24ec07481dd12ea42dc51784071d411dbe38383530c3e4df45de88fb01c612a407480eb111650d43b79379124e248c1c1892a8edf25ec4a0838312fd1b361a98a5514b227fc30f8bbd01c603a449e82b326f2265a2b3c06506d6096c3db85a10ace1dbc52a8a5913fe1b341aa89ed04ae0aac4e2476f8f6e0fa41f383e50ede294c4fe83690b0e138c5178f13080e0aac5268f8d138522ce1f183e724dd1dbe16885a107d20f9c366836906de43444fd894b201a187c38b925113e2240447d88e7111a0f9c1f285890b0e138c7c1918513e6038c34893670ed21b22366c58907ca3c4c78a8427084a368c5de80c723ba37f22b3c36b04b61edc22e868b0ace1dbc78d86cd14a619d44d7476f85a20db4a1746cd80ca0dac12d87b70ace117434583e907c600b41f286cd0292191c3accf8d04c11b361f483e50d9a17f4306861f0e6b408c52546cd88ba1a2c78d83e924a24e745de88fb06220c7c38b826f01c61c044d2902526f2249a2b3ca5513fe0ac44d844b188b6159a1b5c4550ede1ca4258836b0d9a272a1b5c4b11166276425888b313ae019430f836a8d9b0fa41f183e529721c643d091b70baa0bcc19290fc86d722f4258836b13ae0c6c37a873511f2213c15589b504ae259a1b5c9d708ba1a2c4ce867506d63c6a258c8bd0eb2272c4eb806513b2187cb1e831b0e6a23ec445888d11f2213c1a983e907ce22e44c187471392403438b89cf09621dc428f894707060ac44ce44b1939e1d1c4e486cd0cea1d8c4ce84b10706038c4a3937918c5260e1a983e907c624b43348675133a175c38b89cf25a6251c1c18967867a272245cc9d7056625f23acc72929721d6445c492d8dea0c6c91f8734917b1ca44ed94b90eb222cc45cd37f282d22ce38c83e907c622cc8db85d5064a191a459c72929721e841f483e50bf60bcc8db476f8f6e122a2b3c717116514de92f8ff3292d0ec64f183ed13c90d964a783ed12a90cc6388922e84b71154245412187d20f9434886991f16282a032c4550916260c6fb8a11066228540bb831b06420c544f7892d139a1ef445c80651426280c090811d140a246c4b441779422283c50a92cf005a0084013802b06ca27bc3de832b14261bd43a0873511f223ec4278915111641044dc83b907ae0d4c3b7876d0cea268c57b8379071e27844b3825b076205dc81e43659422283c50a92cf07961f0c57288f9117a213c2b3835306ca594c4e6436586ae27843a98353142a11740168021004e1154015836706ca096c4d1853704ae323c35d89b9141259f457d8a0a86af0d541ab89cd18f6268a2b3c3ab05560ac44dc89a304ae159c4f04331941e260c6fb8a11259e00b4010802700561ebc3db8a1313de1bd418d873511f223ec42783111c9e0bd4178832506622734496836918ea0774072896904b615a45e981d313c2052c3a383a720794b3e1f483e50bfa181c8118a0a9c9f260c7278093141e1edc4f7824b043a504a727cdf71422260c3db89ef06361ebc4968e4f14064b3ca0f8df714221ebc50986f50f6e27bc18d85fd0e6a23ec44588f9109e15f41f483e70e2e40344f0874706b650d41d3903d0eda07749798669282e259a967ca130dea283c1f483e307ca408c50586070e6a23e445e92cf2a522822967c3e507d2408c505943329a626e2727c92d13de284c5088a0f08ba127c72788fb06224b3c4e6810114121a1c338941f0c263da2a0fca0f07d20f943208f8d28270aac4dc4101804200ac38c9413236e) (ReplayFast.packedGroup 6 0x34bc9298cba8d9b1e2436687c712c65abc5d8496fad2e32322e7c3e907c618e42e7496b85961d4c4a5495393ae5ad44ce494592b2250415489449267254c49981e313e9258e17783d692971c9c3849092929340d44ef96bb139123a63218f8d2a691e7e1f483e329c5191e4e5897d054e26d21d7c39b1f010e666318e9303123a8a1acc399128e0d644e4439986ce0d544a44365a42e290a174c39b1f05073e22d84550f4615c208bc989130e153c4b0410594aa27fc159899682070d9c5ea40f981f20414032845d07d20f9c22a83e50206073c1d785fd022e191c1b287c30f821a2c1cc85fb0d764f5c1eb85870b120bd419188b309c60ba43cf80bf230d1e7e47482af0f3d23a64d989b1134e258c48d89a48e830acc80746d39282252c159895886cb0ebc08b9545039e0f8c3699516822f0ebc0e7810301f2041403283e907c618c408b8249236e0d9438885d70f0e22cc366874107ae1f1a3a0c093004200ac08687870f7a1d045d8902f143e27c415889a48e83024c010802b021a1e1c39680c7035e23a2366c30305f22ec21b2c0f9075e115422e81050c621ad40e7802d0f861b34130411781f20ebc31881cf02060414032967b0e82594c1b287c707d20f8c38885d707ca1e1c1f388b30b0e138c474877507ca25ac4b6903504d626844cf92cb022d25b66758cef176125ae6cd84271de523a6010802b07ca02bc0878c492396250c78982711c111d0687f87c28b0b0be42c243af839e03e422e83e3075e5682369d2f517610ebe1f183e9290203e2174c3e312f626544be81490ad2545c4cb836d05d1073e07c83e907c6073c38895c2875b0aa415989b6863f26144f882a71375073e081810508ba00b43e181cf178a43fa0e7c103020a1f0c3e08399039e03e4032845d08b60084013845500560f94323831f013643f435d93d715ee0eb408683af0a821b4c3a0887f0b0e54c49fd896b127e147c4bb4741817e313a369c45b0056095c0b243af8b123e0a1d6c3d705de5abc22e845b07d20f9c38b8bbb0de10e6617983ae863f11741f4845507ca37ac84886bb2245073e08287c3020601943b881cf050b0cac1d690fe839f1f0c22e802d0042009c04d8deb25e24242081c0f9020a019422e845b07d20f8c01582850f861f041e9831f0da60e3c57b8379073205943af810311d21752081c38f00420f4c57b81cf06f200ac22d816507aa0f9c2fe902106123064083810307c64b320e7c3790056116c1c7816507d20f8c2eb81490e2e17f4081c103039d1b4e3e1845d07c6115434581490c621ad49d586cdac0a03145aa431f820a0a143e087c301f2019422e83e90da61d0436d831f07330b2422d838f07321b340e785690207040c37a86f914451b4e1f483e30da655142ea4741820a0a143e183d301f2019422e845b07d20f9c0158741071e2bdc1bc81650ebe1bc4474c6f30e2e073c2b48102839f0084015810f08b61504a4a895a82070de41c7814d139e276c4e489471f8a147c081414d871e0084015810f08b615041bc816506a62ef4928831511f223ec427831111161d245ea8c6318a6278c51181cf029a50823a4c949129e257425494348e83041414287c306a603e422e845b07d200841f3802b2b46084c2fe9417063e1c5c762837b0a82043c057836b25be10044ac895b128231dc4a3436b934a26bc4ce894301d62ef2174c997133225ec4be89930e8219d4b43428581f20fa41f1871106d503e64b38749018e031403280f9050a04141f1802107ce009c22a802b07ca122c2c3942b0d9a131c262943f0f8625b432482e911d2024c9eb8aef23a20f5c031819503a125b622e942b0d0e127c1f2957d1ed219dca93891692cf1154a3c492d9ea63ddc7ba8e811c3609d445ec2930f3b00fc8ea474988aa51e43a4477187ca54aa3a4c285020a01941f2942b2a561f0c324864106560884125461fa8da3bf207cc3e907ca17f497580f92c164b5c8118619132917b62f68a3f146625e22f6c5ed12de15344b645ed8aa2155451343b1820e131a1cfc995177a25f218dc45b08aa595c2b84285820a548cb60806508ba1154a378569050a0e7c866831b075617b4348932b0d76187c1f6968911f223ec48a83110f3a1cfc3a485670762273c12b8f7f1349187e1d58a1b1f8a23e448a968504ae0ac44d445ed820a548cb60806528de0e7c3e3856907ce0f94174869f0b12161c27185ed07da599c52045ed87ca287450b8699080e3d5a1cfc28506cb11543de848a85d31924b3e8640850b0414a9196c100ca51bc2b4845d08aa1a1ca9e82850d6a19047b4867114821a647b54285ad820194a9e86f5020a548c3a0946f0f861a7c324832b2cfa1a449eb83d706a60a1450d86710eda244448588fd122a5a2417492d0850b54f437a87410ad23f1447c88fb122a222c968876d1be20ed49e683652976526a082c065050a0e7c08296c104b61dc4a9e87b7219a187ca3783e907ca3e342f6461fa8de1174343861f1ed219c439483e907ce115445e86b90f420acc4c5821d049a0bbc19290ba917b11743438f691ed61b0ca3748b9ad1e262a3b8c25b050a0414032946f07d20f943208f8d0f6e43342f6c2ab1379041622a810509150f0e51a81db12e1041622e802d07860a141cf845d0d0e01941f483e3005a0f94082952b26ae19042f693cd0edf)) (q (ReplayFast.packedGroup 6 0xf8c0a4861e865b0b941f183e511d20cb43da80f9012a111a474c2e50f6e4e4447441d58a3212a451d89d126fa0c540ea942891d3023c47487858f0a288c4ae851b147923a617287510f6a023c22d853b07c623a40a4808f04ae291ca938f7091d30b943a887b5011e116c29d88e91bba567c12b8f7091d31d441f1814905ca1ed4047845b0a76095c8148dde8f0b2864939894e8ea30b94047845d0f6a03e49a2875105061a2a3a8c2e50f6a03e421183bd011e117422d802100561a1c3458af70f6e14ec3698751021a043cb4c90908ea316846ef8d488da72bdc22d83e9004200ac1f296970bf20bcc1eb969906f2043cab2958e85cb0b94323c7bf091203e2275ca1f134a0abc4c243c1804200ac086832d21390e2e9d08ea885cb1154172848a863f0bd48614313ab26262a172c313011e1f0422d853b063e0cb4197845d07c60b94a06873d22ea1a7c88e870b012e031ca7d8a4313162904305933e85cb023c211831f065a0cbc3938639088a18fc39c82e5065a0e2c047845d08b62244a368c5506f2318c3af8cbb21250e2e1c5838f28da2242196c0210056419218fc72708ba116c1f1802100560f9404a8143174a111c17e873921261d7c1bb837b021d0c4e189809506590c4e047845b0a76108c3e0832f06260c7c0d59645076e0f5a18fc02100565582189c08f0f820cbca48802b0042042422d816306260b8c4744313927e248c0ef920084af0fa41f2860120462c4a0e0c96d00423bf4a36845b0056269c1d7810f0da62e3c0b28257063e191c28d8d4a811f00ac0e087150e2600841f283e7011e4d8408684eb01f21224b2b84e30f4a139c094830506021ec43c1878508ba00b418981af018602b49b54313805600840868399127e24cc0ef8922811f13ac07c81c10e261e0c3c2871508460f8c010802b07ca0f040868751018e111c2fe808f015a0e64900895b12a2248c4a38313129d023e3a880c70056070438a871300420f0408684eb01f21e0c211808f1123366c74791911df1023e01081c10e221c543a880c700561c4c1e0810d09d603e42448785011e51b44488bad122616dc496cdbb125304d47544913946a07a44fb48919252249c10489348ea300ac0e087150e2600841e0810d09d603e43c187850e22108c0168027035e31244a7920112b2256c4a887511246251c3098313822a0c4c07488910afe3a8a1e0c02103821c54389878509d603e404a8489065a244c3e387830daa009c015814326be043c0d680c9252a1eac4b783c11f21244e22e802d004200ac0a1935f21a6043c57e90a0838313ac07c848903821f1c91784eb01f2023c1c68445084631ac69d924f19b50e361f282fb0042009c015896d1882180469a41c189d603e4244808f08ba116c1f483e307ce11541f287b12cae15c40e0869f2d0645d44b68601018a025c063892d266617b469a877921c1070627580f909121ec4b2b8423011e11741f4845507ca11140e081690726244c1c691eb0b42250c2f68b3929221aec179832b2ab1250e27580f90912116c3d884552cae15c41f28db71e92467c77d491388b61154b2b857108ba0f9406180ad21c217b47b28f491e2e39ccb1c82731ece1b0c4d6438d89d603e424487b12cae0704222845b08aa15c422e802d1c1e17b41e08b3904cd0cb6196935f07ad070627580f9088a17f424487b108460e340e084eb01f2122422d87b108aa595c2b889130bda0eec85e89430eee1e2c4b1909306123224061918692871ec427580f90912108c1f4802107ce00aca1589750212406c6318cbf0ef20e62489c45b07d20f9c0158d2f1c1e34c406187792126438478b877702c6267a0e0c45b08aa595c2b8895f240225442a68d2f1a62424c3a98777285607021c6c4eb01f2122422d87b108aa595c2b88423011e0e34489895f240225644a891eb0ce615347b2491381465aa422d802b06fa1e2c0b29402871b028c27580f9088a17f43d8848908464cbc24f8f2112ea244c6f18c7d06a60e341c8836a922713ac07c848908464cbc24f8f2108b61ec422a96570ae20f2c3b0895f2402256c4a889430a9a244c1c88f5b1bca3c5a4b6c3e907c63e3a275c7bb0f5a13ac384872707d20f9c22a87b90f161de424582ef084625e439e44eb8f72115424587ad0e12116cb2b857112da3fb44c189a11e2e269cb5996b109d60acc52b49a7947227d4159898889d713acb59854d056628b24d0c45b005625ac0b2870908aa122c7f686d3133f06240b78ed0930725ac4b7c08f08ba00b41d7826492db1c2404787b908aa122c2e7896b0e4e1ddc4a5856705de1cf431f896d075e51b44a48cd292db1c243dc845509161ddc4a5802105de1cf422282fd08b60f8c1f3802b0a7a132c0a391c491d3318c366ce8902de3a4a174c57f1c19023e04784890f7203e2047c6cd0e9a1ca42b383e907ce11543d887ad0f0e1e043c496ab1762122c806808f285609444a4868511d225b481782e906b227c24b6c2fd004215e4a7848e988ba0fa41f288e884a31e244b6408f88460f8c010802700560f94620808f012a025c063942b29e225ba047c0210056009c1f28c4105de0944b4b8cf9011e25fc4c0835512f91b363ba87810d9a252c177873d0eea1b344a584550916108c3c38979888a25d622d84552cae15c4a1582ef05fa00840a394f11a4e) (q (ReplayFast.packedGroup 6 0x15542449522839f3d940de8e76822b126c04782df0e76045407f81cf06d65a841f6936900c90dae17280e713ee0eac1598a42839f045407f83e50936023c07382df07ce4d8439c914105ca0bf408e909306d6291c51489711436073c24487b31236548a0e7c2e5143628a40478a4708b628d40e7853b0a9e58b207fc49b011e0b7c39c845b07c60f9c26284cb01fe162429f436b8b6e023c073849b05be1ce48a082fd2126045408e83e507ce4d8409782e5279a116c1f4802b2d420fb403284890f8a073c29d900d02ce0dac28f80ad1df237d477d8eb70afe59a21b5c08f06d6516208ac08f0936039c16f873922820f9c1f2811509c6139c17e90930f46161c3e243ab85ca023c45c4115811e039c08282e5011e4f3424d80e705be1ce41f183e708aa1d44347968f0b6e19c44fd8a2d0c0a1a4c1228115042e292c319806528f21314a37424587d20f9c1d583a714ae40344f44115822a1c9407389fb063a126c2fe881f105a091403f8065091207a451c469385865ada347c2e501ce27dc52186478566262a302c0e7075a15c615389c08a3f0b94047969c86270c4c3028a4b0c2e263224dc49b09d7117422d83e300ca45d404a848905ca023c34394fb05ca039c489893489370b94073802107ce009c1f2842301f2096c3d985870ee21a7c271809b1fd20ec41ccd46f0566433217cc2e5143a0fb452042e585f20b9422a88b305be18e4a3c42f985ca023c22e83e708aa0f9416f86390c5a400c032825b0f66161c35a84e307620be45188a4f14aa0e6452d43b188ba115435a83e5132626644c3898d07331a64aa742f988ba0b9416f862d08aa039c31c825b0f661ad42c3947900ca0be41cc83770672039c1d882b313f10ec61f383e509c6039c1d882b313e50ec61ec83e5080e3d3c7a38f490d3211ac349851f0a2e12a4490895f104245dc75087e51d9a4bf40c98e0887330f9c1f284e308ba115435a8a1f14ae28b4525840712363d3c7a389730d36147c4e08b0312b10be622e82e505be18b422a808f01ce18e412d87b30d6a51e439c873b2282116c016802100561d7ca5c909305fa0be417d8377205e04340a380c515a90dde50f82b313e10b7e04780e705bd0cb6073808f1fbd0b9604780e724da0b7e07c82a589121f22104c20313a9081e02e93ba829b116c29f83e3004200ac0a683b081cf023c103864704b608243e083bd0846039c22d83e30042115401583e5029a0a9436a871705be14fc2638107220a4b8c04a964d217a111c2b987ab05ca42441bc832d2b3e0f0c1b5c6711472076c4b9432d86a6116c01581630042041c09780e30a7e117434387c104961a442fe963d004e11541f286b3073e030419683650d92239447188fd1116126c3b6874713d50cb677b8f031b3e3aec7288e832ba90b96010802708aa2aa434786b301810b7e22e808f01ce0a9438b86870c8e053410487c1077a0b649e6802d05b21174b0483d7065651b477f42d9871e3e02152c08f01ce191c0a6820704b608243e083bd0e52108c24f845b07d20f8c1f3900d098a132c909853f034606840b489631212424c3d18dfd1c1e37a40da90e912c9082632380e7011e116c1f183e70e1a0cbc2c284c5099614fc0d183d6840f191c073808f08ba116c22a8a3d04122964386832f14aa096c98f942d0f6a1cf40a68a4f132e595c52d85710d6a18e44ed96a50d32291c1038f068413023c39786470f820ef452a80e708ba0f8c010802b029a276c37d8315054a131c45980e30d0e291cb44861311f62ef4188835305b2081c104899713620cac7c0909123890a9604780e70c8e28f40a689db07ce0f9428882a51462138c2a2937d21661602152c0e7093e1cbc07c842308b6191c047853f02d224242888a3d029a276c18a86fb14aa1ccc48188b10b0215142a7897717b60b7c4cb809706562ce4a5d89c5054a26c216fc08f0e5e03e452a86211c22111459c82a9138907561f383e50ade138a0a6c45b279214fcb5140e785ca1edc38e832d0bfa0b941de808f03aa1e140a6832301ce288c510894f0dea1cc447d888b153a278c1bb83d681cf0b94196871d011e116c29d8933077a0f040ea8785029a3a8c2fe83e907ce12b4073895d12b625647e288fb05be222c4aa8719201a405c1a9874881cf039c49d89391f8a24f447d888b07d20f9c37f82df126a2a7438c900d125505360ea82e5077a24cc1e0808f08b614ec0a683531d460e64102c94f18c6248c0748946829b0cb438e808f08b614ec49981d5040a0b941de83c10bfa3a8c78a8c63129e256c5ef814d128d08162fe808f08ba008434580af16420daa0eac2e5077a24cc1e0808f08b614ec22e802d11d25824196871d01f2023c22d853b05ca0ef449983c111d20f5c191832b088a023c22e868b08b614ec07c8423112208140ea8f5f1e2a3a8c4338db4840b26c4102899683ab023c22e868b08b614ec275838b0ed20752499c2e5077a1174016802100564244499893f12864dec087494388ba0b941de9091126624fc0169608927f00840158af7071e043a499c71d26ee03e2474c38f1f051d4649c867112691c763da82e4865b0cb43a882e5077a023c22d8021004e00ac1f287b521220f5c3db83c105e60c8c195853b1882557430f8f8308b60fa41f183e70056052477e871d18aa40340b28b8e8c3f) (ReplayFast.packedGroup 6 0x24c449d892f091a102437c8fc5120223ec43c888d086212cc01a95ff1cc6030c70092a721721fa415993fc82030fa41f285fd0ad218243118a4d2046265203ec3e307ca0194793825b0b0e3cbc23285891e5a13bc04780e7025a07542be83d91e6201f448f8a21142e0c842038737143a240443c88e7086201fc4c2967d0c621a4450d84530d9101f603283e307ca3c9c12d85871e5e11942c48f2d011e039c096807d145e101c2048a4d020236a406280c71cc638040de8eef030e00f48f9410180ca0f8c010802b00ea01fc09a89951d3208840868325049501f603283e31e620f94793825b0b0e3cbc23285891e5a13bc096857d01ce023c010802b0df23f1448088fb10f22234218807f026a01f403c8e9909660424086848d02d25a4c4c38e63064a030c70092a722de1f943b0886d0202432420941d580ca287c5298a2d127215a437c8fc5091a240447d8879111a12cc09a8430825b0f9412d83e70b0e138a090c69b13821a6c4df89c681cf1154245808f1406075450886f9141e0b0c09680e700ca11741f483e307ce11541f28d011e4e1cc484988f911f61cfc48a888b05b2284c16f89e1201a28541d989b902423cd49689639076a398c05f896885bf284c39f806508ba116c1f183390ebe1edc3d089ef1e6a0d6c28e42d9825a039c03283e303aa34048498a0f05863cc41f483e717621de43a987770f7a3c2c4f089ef19a20d5c32441d588aa37dc24541778c5a1a7a096c6db0daa04b44a5870b05b104b6508812d062a273438a871905b104b650782c314221b5437980e7011e280c03283e30e6623e447d884f1e6205dc74c81d514260b64a5c85c7139a3ccc77780eb05a6253425785110ec604b216cca13141e019422e83e30d0e28243388f3282ef019450886f30e660f8c50782c31e6223ec44689011156039c0478a0300420f9c01583e501c612cc367848d05b2281450984e326c212d40868a070e32158c0bb864885b30b0c36a86f30db601941f4802107ce00ac3888bb10ef2159c504810f0b7619cc7c089a285872844967921a83ab1b5436d806507d20f8c1f387830e222ec43bc856714122734075894d1f064f444d1412dad0e19d44d18f8311d202b41c189ef035227841d38d5a822b1ddc84940ffa83228b2047c967011d03e63a8893c81cf283c032845d07c6115439587292656282c50a80938d32345a047c06508ba0f8c1f3942b1166131426396a30d0e1c340478f3301264f3422e868707d200b4010802b07ca093c320822104962aa419591d10ede1f0a049c45d0d0e01941f183e5262a192477e967f1e825a54504408f87c60f9c262870d1166019404793150c923cc2047c49f285622cc1f195dd098e0f9c262870d004200ac04991d108ba1a1c1f4802d07ce11541f2848b018e03142c384e3011e408cb3e824901ce4f5c16c960907ad039e1f283e920460924b3e8093004e00ac3e18f8d0e6a1e9c0968f94811f01941f186410c2a399479e8e052bf63cda032c3e307ce03fc047809701f2096c2c493f708ba03fc047809701f2560422a825b0f661ad42c4858700ca0b9406283e505f251bca9186991e9e3d9c7b08e79080e102c9dd408f81fe1174172808f0d0e0f8c1f3845507ca039c03280f904b61dc4ac087b30b0e162439c86b526ae138c26282f928de54f4a9186990ce255247a740e7891203fc04780e704b61f24211863f09d503fe24d80ff011e039c16f87390f8a045422e82e50d0e450422d8d3b212607543d1853b1eca3d7c2bf89a683ab0fa404780e709360b7c39c83e701fe1f14806811508ba0b94343914108b60f8c22a84c509963acc9ec832d1e3503fe0ea80ff0585075607381d505ca12241cc806485870454047845d05ca1a1c1f18021004e0f94244806501364d5a0eac1150936023c16f845d05ca1a1c22a8993131607543d98999058626141f680650c661ad44c686991ed90b0e07382df03aa260407f94dd124a078c4a041d5811e265c172898b0dfa0dac4b080e71302264c08a849b05be1ce422e868708b60fa41f183e704b61f14319900d03aa26344bf89870e461634161874706b63c6c873891110ba12344c284c522fe132a1b5c1150936023c07382df0e72117417286872282116c1f483e307ce11541f281b106d60eac3e2900d0a3e138c2bd8377132e25fc08b898506b6353c26284cb27b23c6a2bdc57b0a3e0eac08a808f01ce1174172868713ea153c7b243778af6147c1d5825b08460dac08a849b011e039c16f873908ba0b94343845b07c60f9c1568377134e4cbc26284cb0a9e14fc0d08e1c8af7039c1f383e50a3e138c51689f30566261a28fc0e7011e0eac3e281b109360b7c39c914108b60f9c22a83e50ae61e8c27382fd21250eae04782df0f660dac0d8811509361ce422e82e50d0e116c1f183e708aa0eac268857b1eca15543068a248757126c16f873907c60f9c1f285870b12138cb4f436b85ca0f9c1f2836b0756161c24484e300ca0fb451443ab86d6127c047845b0a76039c3e2811509360b7c39c845d05ca1a1c8a083e707ca3d7c69d90930f46138c5188519144d0dae0d881150936023c07382df0e721174172868708b60fa41f38455005613441b587c50ae640347b28167036a3b5a1b5c4d1093e06c408a808f05be1174172868708b611543d9857b1eca)))) (q (q (ReplayFast.packedGroup 6 0x1224134842300ca116c1f183e51e5636b402c81171c0e040c9cb93c3082211947a284d122be3cfa08bc3e307ca0194795805900fa108c0618e67260621cc3f1962f1de1040ea9c907081d70b2417c87c881d301941f182571e81024e08180e908ba1a2c03e80e9012603acb4d8323054903ae04980eb01d3024c16481030f125afc5d840938206024c16f878905862ec4b579520812705940748103012601f422e83e907c600840158687022e0cb404a952902190cb61f183e5088e01f208bc45d0d0e01f4010802b0b8e0cb408b810d09121f241c785852121045e22e86870b8e0f9c57387c90f82045c1c78729204216144b1411788ba1a1c03e863d0b8e02b403283e907c600b41f383e50f921f041c7831f201a1e8c064902d04ce02fc7978eef1b5208e408b432d888a01f2192c033207e578a074d3130205024e081832502ca01f403283e307ce024c65a8e9d196e2ec4109848908ba1a1c2e3845b07c60f9c3e493db11d1024e081816508ba116c1f183e701261a1c34582df0f9223a4637853a8127059426681030f121e1c049807d035e02b44ce89a501d24ddc493410380ca0f8c0818f3282cb040c16c8164864b17f403e93450c1d0b6603e806507c60084015810f09123ccc22d83e307ce0c8426287870a7d0596081806508ba0f8c1928cb5196e3a7c5d882d902c90c961f1810300ca3ccc1f183e705b20814265832188ba1c4c38b8686840b318c10242d9a6ee01f20b2c1650d0d040e081807d07c60f9416c863d05cb025c22342d9820619a43cf81030cd20fa41f181490bae1c5c12fc07d00ca116c1f18489088a14ec7968eef1b5208e44cb89890a3226120eac45b0a760f04474416580fa1224032845b07c60084015853f020e12c43c28f2c8207024c2ed81d502ca040c9e682d90c860b7c1f180651e1e19a422d8287015a14fc12f8f3685b301f404b967b091243fc3e4425f8ed226c4056818912b9040e0b285db00ca0f8c081825f19ca0b6212fc10305ca059433485db00fa019422e83e308aa122412f87b10d6a345416c425f84be024c4d689fb0f8e1d342b389d706ce3e044ac410385ca05940ea86690126176c03283e314a6290c4d6858d0dee040c32189931a1a0b7ca188901115616fc1b293bf05f31c5491787c682071a4422e8c7b13ae0c5492888fb06223e044ac82f9024254d43d896ad13f6040c50f42f980fa025c5aa93d313f607644b942e58d860b92096c07d08ba116c1f1812c85cb176c0b282c305b301f4032845d07c611542448f0b1e6a1ad43d2922f0f623cbc3c18f2d079e15fc4fa411587c60f9c389811509890b0e03283e31a0105960ea806507d20f8c1f382c302ca1b0c12f8d010ef1097e032845d07c611549958d1682cb01943c583530126116c0158a53135a0e5c1cd838513ae25640b28bbd01c6097a161c5db03aa019422d83e300564f3416182d905be1f241c781650a7e3b2c79b81712d390b7e244807c85b30b6403e42c3a79a01f416182d986f20a92161c64300fa025c22e802d04422d541334221854a01f2075c07d07120a92049c269012603ac110867705310abe03283e304de09cc772429987c601947994221812609a4075806507d20f8c1f382211a22344c3bc8f1b04d63bc212dd1150acd0886139826f040701941f483e307ce33547728cd70ef107562ed860082ef01941f483e307ce343c6868f410ef23c3c13c8efc81d71174344409384d21174075868b01d6024c03287890eea09a422e83e307ce115414c95c720420cc417b932b1a2e335ca11820320221a644ee40eb82ee024c03283e3282e03ac13582731de103ae1578a5315f2275a049c09300fa0f8c075863d029103ae049879f03aa01f41f483e31326265c4ca867504423c6c2eb94170e2e25f41cf89852d0e03ac3a3894112fe12241bd87c884431e7c4cb836d282e25f2049c1d504d201f4032845d07c61a2c049863d1a1a343c5d8409388ba09a434595c71326176c032845d07c611541988bb10d6a024c4cc41d584d205dc2fe829882ef17f46ee412d812e45d2082c06507c6380207fc06507c60f9479340e787c60194797408f875a15c44fd407d84b6039c03283e3025a01f43df87b30f721624796808f01fe36a2080c187240903fe22e845b00ca0f8c6808d0507ca3c9c2148f310e72424c3af80ff020a0404799876906923c2a080c06507c60f9479384291e6203fc22e868702ee3bbc11c83b081ff0f8c1f280651e4e117422a958126621ad408080fe811f023c032825b00fa1ee43d9812d07c60f9479380e708ba0084013845501365604b4086b501fe1a1c080cf350d863cca047c25b00fa039c04781d5025e161c1f180651e5e01941f1858902023cb20eac3e300ca0cd409787b90f660f947938d011a0a15f422e845b1b52050c0a385890b0e10a402c811d1e5a3cbc79881d50e7244948498e630ebe030c19c8e01254e42e43f283cf1f3a3c2c5648ff71d8d01f61f183e500ca3c9c12d857d011e01f409785890b0e3cb479781011b52050c02c81d5224a398c0618e01254e00cc3f487dd010208e477741d580ca0f8c0108169030e06240b88e011e163b1c8fd80ae82030f8c1f280651e4e03140638e631c0201740c3923a80fb039c047825b025a075408083e307ca0194793857d0b12161c7968f2f00fa) (ReplayFast.packedGroup 6 0xf9c04984cb098a026404a84891d65026601086f300fa00b401386690b9e024c9e680970e4e019422e845b07c6115437e87010ece290c52489d305920ca4849931f0ebe1ad4520837f0d323c4204bc0210de601f401680270cd2173c22d83e307ce1ecc3d680930996131475980950dfa1c044e940938042024c52387031445024e01086ff012502560108a470e0a276a049c6fd1435009e016807d08ba115401380970f5a506cb41402780ca0fa41f183e50126025c07f81030bea009c04a4097812611743438298812701f4ad2802c8057008401687270dfa1c0c52a8115143d009e016807d07c60f9404b863f088d0086016806507c6024c01087ad0f76039c07f8a0113f627dc081869f2d0627e434c85ff1e850086049802d0e4e01f4032845d07c6008431c87390c661a1c6808f33212600ac79a86c313f61efc3da80e90636595c52b96b91e5d00860168021065e1ed434f802d0e7a1b540134021812600b403e806508ba116c1f189fb281a45d47988021012e4adc4fc409381260c3418b8319061e03ac04c802d00fa019422e83e30c7218fc343898b2d1e3cca04cc02d013250344be4099805a01f4032845d07c61154ac0809701325a0419980f912721a1c35c8f410d8a3d12075c02d0e1203fc081873c81270f2c016807d00ca0f8c04987ad01ce03fc081869f2d06041468680eb1a29041604983e7005a1c9c03283e90ef22ec407f810312d60f8ca068f0b075e0d62081c26900ca00b43dc87ad0ec21c9c03e845d07c60f6422a86331a020c6cb2b86b51762252c7978f351e661ddc23585ed02423cb405f84ef1cc6027c95a40ff805a25ac76240eb8626048404b833281cf00b4384896b0e4e01f42e7877504a21a142b389488127024c164802d0e4e1c3c849807d00ca117422d83e307ca039c31c86330d0e3c9c67f8d031e6600ac9e68f350d8603ac79787a317760482075c3e707ca151427182c9005a1c9c38790930e7e292c1228a2d0bc2177c2698fac81d328e451e86711469039ea06802c8127024c016807d01ce1c2c88e85ce81cf01f41f183e505ca008403283e3012b0c4c7984093805a01f4032845d07c618e431f86871e663bbc1b296950c8d00ae22e84552c7d009e016872700fa019422e845b07c645d47988d01012e0c4c3859092804300b4393807d00ca11741f483e30042009c01583e50c6e1a7c62085f505f61e84849870b1e623bbc34383650d8e3cca047c3cd108500b6016808f044100b6047802d0126094404a89f901ce0b2416589d506aa279a073c093012a0b7c51b802d00ca1e0422d83e308aa2ec4917872d20de2944515854d1a150256016872b0129023e047802d0f125abc04ac2c31761023e016807d08ba023c34380e701d203ac04a93452d2d0256047845d005a019434380e701d21a2c1de87b70e5219a403e845b07d20f8c010802700560f942fa8c410f420c1417d82f321260c8429d80ff0f0a0b6474d8205012a0502075c08f08ba00b4032868701ce03a434583bd0f6e1ca422d83e907c60f9468680eb0bea1e8484983210a763cdc3c280ffad3242440ea40eb805a023c073845d0d160ef43db809307d20f9c52789d501d60d4c1b7835f2122255c4f3900d06420752075c093149a0194016808f01ce275492888fb11160c4418a8a4f0dea1edc51b845d0d0e03a4345866907c6353478782d7143a0e3c07184b081d300b4334809300fa0fa41f385fd0b8e18bc8068a4d149e27544f3874706be5a1a073c32308ba1a2c1c4969a811f01f424487c0805b024c03e808f01ce00b431e8637149626ac5208673053100b6073808f012601f4016862f149626344d580e90cea1e7c52740e980fa18bc4d5806507c6505c1048ef0805b039c047807d0846019422e83e907c611541f2864301d24f34795802d27563e2cb1c829f1ccd00b622e83e9005a0f943ac40e9811e00b407392a300ca11741f180e91de2096ca3640e9811e039c951802d08ba096c04780e7254600b4032845d07c651b466a901f011e51b4101835312a6039c2fe8713055e26bc4d6897b134a4944154874111f6266c6f583112962249a073c08f00ca0fa41f183e5025a377458980e901ce343c30f93cd0bea1a7c3d0856681cf024c04789ab1496095c07481772ba1023e03e806508b60fa41f18489011e025c22280c701ce03ac4b68ff50f8214ec1de86d31e6103ae047807d088a025c03283e316263cc2073c08f00fa111404b848907d20f9ca9080eb0f8e1f241c686a50ef25ab491787830381023e049810301ce03fc0478a4b0d8601f4211806508ba0f8c22a8e011b523cd406180590d72398c14484690221023e03e806508aa03fc244842308ba0fa41f183e5011e3e2c7c696390f8e1f041c882870186398a047c45501ce11741f483e5020a053404782ff0bf605963d386ba829b02b4061845d08b60fa4016845500560f9417985fb11b61aec5f081632895023e03e84890126040c196863702ca25140a6825f134e023c0f3898084bf0e441eb414d80fa18bc032863709120f8c3e48af704be053485e83c32d2a3bba0b2c06501ce0f8c0568e0081cf01941f183e501ce3c9a08bc6c721dd039e13480e707c601946d440e780fa1224049842300ca116c1f1805920e21f9443693972786104423284d101ce457c79a410380fa)) (q (ReplayFast.packedGroup 6 0x11bc914425f82e2097c40391988f0700fc9c646cf8d9e3b0a2aacc4316be155461e47139e3e53ca128c17104a1110e27a87128743141c221409389fa024a0fec3a103f90d3e373834e82471cb4091425788be095a035d5c900d51df604e92a08ee31c1c812476f86fa4b523b3c5c10ef90b1e392888081af0b1c06b475f8e4a3eba0fec1a303f91d661388c32869f1b741a747538e4644c2035c6bf00d51d4621a8be48e9f027c56d474d961e4f023a4c19119151d06a938ffe8e7f30345e782ad173d1aee01c8043007e354a1bdc65706f518863108b09157e0a9c57446218c420aac1548ab08c432aac1598ade8c2f1cb480c45858b0a46543e1461587920f1435d43618c2a0d8431094e886c32cbc30b8b2286bb1cfc5db836117d60d745f8473f87962fa45db4209a2c2082234dc5b10d351cde09a8e968e6b04d402995fe8e63012c0c980ae8e5f09a45d7417b82f613d4834471d80a6040238cd13f07d11c4e0b881b308da15fc38794ae8d371a6c867470f903620644078f9f26111c2625e8be28e0b011c31b45698ad20ad2380c26b1e251bfe17983d68df700f4abb8211093e437237cd0cf1142097a37bc70b0e7912ce14484b28deb09b41388ee681e70b4c0c580f28de701c4802957b049a0bd427246d782fe388471243778d0e1d841bb46d38a060cd2079d00901e51b3e28692b08d674d4c83c425188d2017412846a5858640c4001918a8d3f0b3c16482fd05de56ca34dcfc32695133614191df003e1332349c68715d614ea347c5a123191a0e09584e88cef08dc153880906e20dd44288747068119d625284ad114919ce21192988cd7007c8ef46478a161434810463f807605fc8c491f684a306cc128463d884a467231cd48b0dca143c36c85d481bb037406d850e8c6f036c0174633a8f630c423a86570b9a2cb42644623a4720b7a30fc1db03b22e2230acabf1576184c560460f9aca09ac6b3460d807249a41f84609a32e4122302c18702fe3aba300c187030a3c922ffc4c121d5090612083d1057917e698687d920e505f627a817c891b196c24640e981d231022f6c49909c5179e32e82812749178e1348b968bc316841b145df966a49722ebc50105bd173e39284128b773b542188f188b570b4c0c580f08b3f542c43f45858eea1f0a2bdd59b0d0d15c68358e988ad308bc15993cf0135159e9a991132089059ea6581668ac71f9497345618cae236a299c66311b5110e28291190885147e2998cc68763423c1d8451d8fb24dc2275c0391f11133632e93f9044913161b38ad889670ce4aa544b18082063c13582d3201209ac16991428587017416144af9f3e578476b449b89da0b7a110c47f0441123628382de89071204ace44619c66064c720445d8a12566222dc4830641115609a8dda8407120c32b932b040510c6281843088a7140c172444f8cba0a0462c4431833a3b0a20bc1351c55102e2818320881311fc27e906f062619840d08c3b25590fa632b919287cf13f419043e5901e49221f1c66306250f6625c84c121590f1e1e790a88433086407d88eb0bc50f0e1358b788783398c8eb8e74876713f424082de87630c6c78b43af8cc60dee23f830f06f50eb6009957e875704d4aab439fa0720a4cadf4399826a3a8a1cbc5a107090e261c48e00871b40848c64389a3ae38421c2c65d1f8d0dfe01c80451b350dee23f932b1f820b7a1bbc1890cd651821b7c33929490db60c48eda86d7526489d90d286d30284947436788fe0c3a1b2c5cb0b860d7e880832080430084341435b804231121acc0211825049e010812682570084095421b8042086a08dc02102350d5e0109466866b00847e543338042105a198c02123e10cb60108560865300848dd43238042487a190c02120fd0c6e01091e4862f008482b431580421d3a189c021258d0c3e010923085f300847dc42e580423f3216fc02108c103de01080f6805f008401742d9a0b62b443f242038042195c7e5820317961b5c2f3933d0b3d0b2e01095ce858b03a42fc42c391ae466a157c4bd0b964dca152c017089e232410742998cc6562212fc4a90a45096e282902084af45a41324251a2ae44a20eac5af04760752122c23b229508ae02288c6844b19745b142218f4a20f2104d04b097e068484091a72bed08160c8910c8407008432b848318521dea0ebc021269a41fc28084ff2202446425e937283ab1a0400283690579070632e826682ef0b1416387ca829b451c836412d825a2d045a782a916ad04b60968b3d05562d1a096c2a705662d4a091c71721a90486a0893c128f630c47c290052af5045627a8906820b068495585030209044601c83f2820b008406d804b02c649040eb911f0245040e269884a81eb19343618c3881e303d400180f081ff017423491ff000647d207cc4372bb651aa075cbe12aea075a074c021044a08ac01740e789023b2204ccdb90476366a04bc4fd078d0256a3d8cf31861024e01084730b061184857906f249901f61a3826680cb11c4219841b2bda1062016d0f308e63b22015c26706fe0982013d1c104c1008601086f3005a01f403283e3004e19a42e78097012603fc081869f2d0600ac5218a4914821a643638f428057025c049806501fe040cb41802700420f8c2d58d0d1e861b0c015409380421bcc03e802d004e19a42e7845b07c6) (q (ReplayFast.packedGroup 6 0x26bc6d7952b1f7926be32e8cf7174636dc281968b1f3636324d6cda900a600dc89a82830fea4aac3ee8833924a02023f8cd9b1dde369c01c842b0fe11c0638088331b763ccc4d5c42b17551c0677f8d9b16563bba07ac691009a031c07a8bb9132a1c0477e8db91e3223ae1498239226a0f3c13592848e032ee447582930d8a26ac47b95910e0126ae6d18daf079e09ac98d48eb9b363bcc2148fbc81eb031c348899501ea3da44758db881eb03d4419823b1b763d3401b8fb481eb1a446cd8eff2d4e03d24d4cea91dae3ccc6dd842b245525be6cd8efd1de610a44b74389871238323ddc43b28221eec9e049a7a3ae03224d2c471083a584400d938e93470c142fb93229343046c0a3499f97b22dec1598bd69327162458843e5837a0f921c4c38901911dee21f85c907f50f960d98dec873f37d4ac88e088713373c1f28445073e59941c4847128224f0460096010ef50e261f2839f052617f46428c891bea0e2470480451f461fcc431865d0b121e1c8c985a1268631a23bdc5e90d5b197417293430ef50e7e1f28293133e32146448df51c26382432686c300ba0e7c4c986ad1bfa30c4a3d85cb0f2e12dc2e186f1215a44043bf905c933f1114a9f49938d8609bc326829300ba3e8c1cf931b0d5a1fcc1e58797067e525c6fd878b2a850f966e786911c2237d4362823b1066384c32e899f1c1211c4a0893c1087633dc5d193c51c1e140c4c9968b1bd2011c3f983e51bb5267e02e8ac304d209ac9fc8dfc906708ec362826f10660004561483384760a4c362826f106522662c188988a6f1b0c29b499d887e5994090499b9ab238042138e0893332eac6fa49978f0e1a2a4cac471009a0194219938f278a12dc095966509c9264e67b8332931738042158d5890672b0c15b800b131620ca049d0f30972024a4c6c0fd00ca01349c785d3ac3a174a315c4fd08e60b92043c23d0b5e021cb24862a90b73c7c6404279a78a1c120c7c2790952063c42d498b9046125a4c4d08f1e39255e2548956930f39149a48e5486b702b4970429b8e2e0d6a0e6c1cd05364132400c03510020222475cda71dfa23ac73a4923849e248a4c2cec71d3224948fc4983851214ca4c0c50905bd10563d288db0d6e117c20a915e92ff04d4755493d8bd624f24bec5eb08f6453c99184e492974d940d9894a92f709b46cf4979a11e363a4bbd12b03d5042e11c962f021602224bacddb095238324b9c26d1e011abe39087230d5d25c64888d91036635c20bcc1791b1925be747922b1d6d096e246838504b60b924b6c16902e241dc6f3496789d63c023a8c04d17721974141896705ca459499e8256886b12dc1a1c43518021d441a1496b89f63632396c1351d1d04661828118883f1cb420f4969897e54024b3c04d23be0a0c32e82e522ca459a0b1d04309ca142c0b149658fce203ca5a92a492c736e43608d9a922306f4488495b836604523b5cc010ed5232602791172b5a23223adc75b12b51dae2e691c70c450d9e09a8ea0840b09f41024123886a133c2e192e90ed6212c1b3812292c31424172495f89de58da4aec65d28d5256e3ae82de873b5714140865d0bce0d1c132802903f607fc1508ce706060bc41e2951b0f1e0e7434648cda44e233492a4959808a48324abc0cf008613d40b886f9219e454c0ef900a92ab1b0c878829311aa20e486c485b8ed216dc92f885b10d21144a4e485b90b6497a23cc4792c623e1a4a8c1890afe25421cfc6c3073d0ede1db83bb2919254e11d85af294d25460de8eb92d15159e02d891a83170b4c0c580ec848f091c2b3494f84ea245a4a6c27500b6029a4a5cfa124a925268e88dd70211213e13982d3047616bc427405b8fda016c3f2422b884a08aa4a3c27121da02a22f1c5e30fe519e633c90ce928b08ec0024943a32a1a1a4a0d5212b4d24fe2db8ef2927b198c35a47a38d8e16b43d148fd87ba23f221bc6632672421a017c04923ae10dc8ad947d0b9a00bc264493b807a50e249cd4931d8524d61de8cf0926749ec05447ad8f5a21fa498d0a71f4d24be3cb94c8925710d442592e8924f44bc33f488b84f6222c9d7441f8e56107a492c1351d31248e6d38b90924300cc6cb46358c6a093a2a8c5511549016e41b88dd1f3e016a48fd3011d8d246e13a928c922b3c2c489d3750fca2ea2488c1b51ac51c3e23684fb02de1c3ca5545378c9a14da0eac6c703a90bee17e82fb00e60c5a433c4192646219a481c16b23a51e9e1ed87a72d1524063f980b8877b1f241de87c091fb1e9c81c48e38d8e238a47dc46d0e3b00cc38e41d584e60752475c26f1631125e11d85af2c5100be03384970926311c01748e9826a42a2473c073005d22ce82188b3021d08160c893ad0409239636c962a91c716bc9a748d7837a51ca464d1b7021d231e27781870afe4c1245cc3cf2999086e10d824a91674014083410b825e042a450c64121be1922008cfab24c200444674891826a2fca445c0131f2d22060d994aa90e709d411d92be86b3130425c835890cf410ca6d484fa9ae4a6c002484b886a17ac23d960f0ed5174e2e98122905b18c421e4807896e42b21a1d0ad2369016e13a86c30c9a0a4c2378b8106863eec7f5903924aa4fb435582170bca016c1da917c8f774f1419947b5a4aa1e9e3fd874e8f4700fc13a94bd27291e7e2e686868f0b) (ReplayFast.packedGroup 6 0x31c32b847505be4cac27e89ed26e64e3c9908bc693db12543cf49eb87d21e1c2c4951307ea150a4f4c7110b2a17524f3c65708ea0b7c29880ad25911bde24a83208dd711d42c386eb11b20322375d4050b0e1e9437b87890f02195c06487a50b0e11d45769671098a1bac3e3873d05ea40ec56546f788ea195c35a86870f8a1f04317832f0ded2796a0883332781147e23a86570ef6147c86246f398621104379941093c710eca8944cb8a7e150c99b8495099527867aa95fb1ea11e7e9c3879f0991277e2d08fbe817311b47cf88830172157414487971d79270ea3d8c310b9a13224dec76929810f160cb8b7724f2024a0b0c0db032a4bbc93c834702c250dc36f81ff21320f144e143b78096036c1db8193220d0dae7fe836a8813102406444c588ea0c7c62787a50b0e579c2ba85770932580c89944098096161c26281a10d3e10224d5c5870989212e583932d223101ce025847501b6064c057832112924d7cb268d2113be01ca3b3d61701fa212c4de8766903306f4a228819276d227e13a82731aad1d9eb0c81230ecd22060cf804b27a917ce0ca83470be650da26ac43b00e211d4600941101b6065493c92ef0492135418581cb20e918569a988ec8be7065406d866327be18544d544d5808e4f04a08872b0be6137c272830b0a1649021afc4e32b0a55aa19bc04708ea4f04a08843b0e5617c4b3281a31166580416e835e84ef1b1c13b417d82fa227c4404249808e04f426a91d122f504fe09f873b04920b6c1ea833693bf0964a4749dd892e35e24edd64118612766295832093af160c57649d58b0610223c6c4390f1a11d421c8b1a927b157c1904867a74624f23b3c475009a03f42198c01271e239438b914524ae1b942ca81930ece3df443349d3809a03f4679938e8cc3198432f912708052746027843f160e4b041fe43af887e2c1c1fe8717075d102e23a840a939f4b743a643af8b860eba4e6c4452621272e7eb93ee939311cc12d427988e210ec0338278883f56f4b4543bf8502571432e93c10876019ca08841f199e126411585d9288e0efc9f949b797f626dca0849c784e62a1a4e2c4ef0f4d270e8898704938313b467a48d9888a122a076c17f00760a4c23786c304ea246c5fb88d90fd20024357880301da0b042b349bf888a51e24c6c04d289203f44c6938f0b9a1bbc26449bd8dda451204bc0972b3126760249411133a174a4ddc4ed199d26e60279448936f157c6674569830e0f3c138894727de1fb43f58837211215a246fcc3109761104a3d804f289211c49e0812118021b8c04648d991b2237c46e87e710724bb494480a8824f036c0ca93df068e2e4c9779437024e099a0b0c0db032a0d1c93c8b1d06120c0c0b0498188e62602075ccaf200e484c06d8197069a024c075412b809a512407e847108664e3c03293c5097604ac04684e488bb11cc22e49b5aa6236aa4d9c55f2cc526c67cc943a935b524c5d149ab9a4225222e9c433271e174c1ff471ba3860b9c38d9372828f0c2417b814680e701cc31b49a5951a122454a496188e625824a9c473061d24362398b31011923ae1b487f32539136e26d8af48547193462b421585460852085c0370215021e01b80868d9f0a04367427784de254a079c27701e51d4697b8750909f1b1c427425f89ea097a466c43313490d3e374834e8cef142c9c54215842a19da3b3cc01223503ce01d80f284571d9c344411b8d8a08aa039c11b00e50eb61ed846f013e19341d64853acb20d1c624484984f650ea3bfd0210d111c56362823b08de027c13785af24c20a9600382a48b571734261911687731f1c5f387c8875b212492f434190a60d021aac0df0efd062e13b8ee30fda1fa441488030b562e0c1d6803d0315053e1c480c7029e066c28189ad06aa423c0cd86910e2a0a4c1dc8239226a26543fc8135106e3a4c37fc3cf04d60ad21dccda3077235f21aac5030336337c1aa8105121a48421aacd9b0526066c34881431d1e1cb484786ff1dd1053e06380f5029e012cb09835527d60a4c95582690342233411c8bab226a265421187f9106e599415a93fb03a2078c0f48589154523360d08d8d135606cc46695f11b750d5695582690342012c75b835527d63ba21aac293036611bc1e793f10d8657c477f414f829e0d540d288eb1afa2d942668ea891d71e141498d8d019e05ac8e98db709fa160c3c5853e86ab0d546be88eb1d250d561aa8785826a26521aac29308de368c6c683cf04d64c740d993f11b6e1b0c27e847305ca36ea0a7ceb71d1e366c0d98785026a033c3ff816b0fe61fdc59b849f0116203c8448efb28fe053c0f590f306aa52da4d7cefb1d6e492474743b983020b4c1e78af307722b724d6c105242211cc2c1906f12191bfe1e7818114ce298c1dccce707721bfa4d5c293255609a42378d891b4206cc1e793f12cf21b0c6d64995806e014c11c91b08e2b0b9c38a871b2945200612180cf10011c061e781b302de1c023f8c03908563f82380d0db24a903d607a8e750e02031c1278d6d1cc6392411d842b2b22443c7348e770cba33dc238828305be4aac2818143082e07449fd8a6c8e0339d40638691132a39a46b695911c9103d606380f51dfa36e4029823916ca00dc89a8f690fea1f74040813505064aac75340f581ea1c043f8823b135a26ac14192ab1afa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c70789752466383223fc05d08d2010c23a8657016227f49fd847f02fe47ca23fc0b108ea195c4fe93fb24ba1fcc40783e5018e0b7c6c684ed0bbd0f9670792491bd108662be84750cae06f424d80b882c712a4430889d219e1a3c294407d82c601f474c4199885217e203ec07d006a06640b18053124a0864798824301021f6c3ec880f1f3e113418d8ec68433161caf3961508460a64793419982c63a6403e8163006a3cbc1d587350846544c7964163843206640b1807d00ea3da418d89a88433058c754819902c601f403a83e523d2491c3ec8f5f2a4a282c7a6419982c63aa40b1807d00720664a898f650e6a3d7a0ccc42307563d920b1c19902c601f410c83e79d4e13ac74742198432493c747421988fe108c21393110a423a820ccc07d0332058c02983e5212d066610c807d00ea050c1f385110952131c0cc842b248d0666708813503061ffc5348ed5015a066454382731e310f9e10c816300fa0f9c7ed842b10d61f8c8f443e788fe0f9c7ae48678146032210cc16300fa086492383e58846579a10cc07d02c617f423f821910ce0f92290c93d229d0f960b1847f07ce3d1a10cc5450d22109c2348039026a47a429087db0fb206dc4318f9f10da0fc41f78fa325f22b8c2d2821882c7058c752816300fa0f945958ea687cb058c1f2807d1d4613bc23684750afe518c0de87f70cc60c84454856b0aba3a843cb84272c71058e4e38163144a12a49618efa944b058c1f28f5a94472cac7b14a19885646424e3c07d07ca058c7ad84a900ea131c7078143026a060c3ff8a691da6066405689c71e2d1476b10851c82c70f9403e81630e6a2cac7ae416380fa0f9439a816328c61fcc40792491da1058e01c8a23143211d4245857d00a602c47a381350bd6503c4be914f224a4c8c011849902d2490c0b14a2388460eaa1f2c07d00ea2cac1f28a231d4e282c7504a2380fa0f9489e8e8e87cb01f459583e514463d8a1f2c07d07ca01d45118a0b1e91288e01c83ab1443108ca894a1f80ea287605880c887cb01f489e83e51df5286e067816b166d286621383aa87cb109c01c83aa80fb0f9403e8da8942b387c6db407d87ca01f46d783e51afa28541f28a191b6a017423495b10636363250cc3e3142b0f9403e8daf07ca35f402e83e5142a285e6da8db7095248ca50ac05d07ca36dc8fb87f3101e49244dec40b1b19177e067816b0366177a1f2c07d07ca14cc7938e9900ba412470f87e50f463cba47acf17210e0f3c4de4533818e38021f2c07d07ca14cc47a8ea092af11b40de857f09de2dc493f48f59d5209d48d2879d13063a92471c40b1da914ce03e83e50a663d340bf88e31e8e12a4b308ef291c711d447183e71e91238eb35840b1d9914ce1f290490fca3e7c0588fa324ba0a244718533039d238e82487e51f3e3e8c144853302fe41243f28f9f00ba387c92e80b127f6102c7ad84a92cc23bea427cf65095b0c6c76b43e580fa031c6ed83e51c1a3824709897500ba48cc70784ad219e21843d1cf9f13063e8a256c5b71be90f960638ddb018e11d4331840b06420c4c2768e0907ca49743f9880f22aa37a2252c3cf0ed20dca0aac09f09ea06cc8ae407d80fa36a403e81551b75063e2d891dc82ab063c0aa807d05490d162d08a092a4d0a966be8d9b164a36d20aac07d1b5201f46dd818f07b601f404f8d7d1b3609ec2db8a0b184a36e43f687e510e608ec36388d3106e002c15b867b08160a2422881551b1901f60c7807d1e664b744f182751d1a027c7988e991dde3cb43a0823b0d8e4e547cb818d109e4ee447a82a50fca002c0f98f0b05121144325815504ce07de1a38ec680fb063c03e92dd01623bfca7d8f691d5209b49f3823b23ba1f947cb8f5f1f3e3e74205800b0026275c76b940127f6501a03ed2dd031e07dc7478ea7258a21cc11d86c70fca07cc7438fe50eb24b6474482891d26192c03e41f7a5ba549c0c789e311c6309413a894f068a47743f684ad094a34a47ae88d3106e20a443987a328ea07540fb865128b9238e77c91dd1d1d063e50a8da9142a36ec50a8d7d142e28544718d9b1b6a16dc0c78da3211e255c6c648e391c6282e50484392cca282a471cd9b0292093c4718db8942f356450ac0c71c02031c70980c725ba05244f195271c2225d426386c71859284ea229136942342b44fe4a0f973650da466c5eb1199174e2e9941082ab00ec0678155229a1f2a505c97d0db24542504c43900e217ac8f08fb10c81281e8939616940b514c8f74a038cae11d48da804d265610cc07e938f09163a2c31189f513d9274e23a88ed13a1048e07e843325d21c5c4e984c90dde048a2b5c4750bd610e420c86b5264615aa500c55f13c927fe26289aa924f00cc3b4892720b127560d0804b13aa031c34f44cd93ce27f426649df93ce13321b1c36304d2277a4fec50305bd27ee05c87e493f3195c23a932b20423ab24fbc475064127d623a865705be4cac10486e52c4a27d4b3887af2be927d632b84752656082416f96170976143c3ba95f493e7475ca3d844113e20cb61969310907b157c8d6432d88ea195c196883c93e311d4a08893d15d922ce32b9411278217c43c4868b0d0e0e54ab393b12b1a1752124c0470cae50449e0843b208622cc12491790be20b743c48acf0d0d132e3c385890a7e132c94f49ef809a) (ReplayFast.packedGroup 6 0x11a47b281011ebd04c6058813127f6006423a82c309a7148479342c3a4ba1fcc3f392c5064213b475b925d0fe6203c8fa816d27e904c603e86690162102c00c80a308ea09d41618131037a3cbc7ad92fd0f3a061c33187ed0fca0a2442c96211b6e011c2f988f4858711d4103cf271e921c747a34131926649740c387f323923cb200cc019026201f44ea820708ea02c444084c5064226ac13ec66325ee0a0c9959264840f0c6c00c4157910227fa098ce09003202d6af9829880e7108cb314019826200640ab807d00e63ccc7978f2d16b651040de857f1d8e1c3c785407382ae11d403e80b10cc601cc05a8f491df6031cb138db6816b11d419084ed00fa2204331827d018e57c40b480b51e8e3b342218f12816b06f410380b50afe36d4b138ef884fb3d7c78d84431dad081e92e87f50fba1fcc84187fb08d2027c78a8ebf19da33a46d1857f040e02e40b880392c4e40cc839852509a61d0a0abc07d018e59e47b28dbb1e664d5c01c94c7274d04c600c8e0f1c12384c0de925d0fee42240988e0d0afe4edc5e48dfc826306f492e87f31046195c700847508a637a48fe8dfd02de37d4161962704d6004c6ac89bf1f66384200cc01900fa04c411a81571e5e3cb446b88811e1508d67a48f4711ae22047894157803211d403e8881064213b40ab8efb227a031c6db415780ba11a41ed813100fa038c04f81bd23ee09f43f987f510c6211c437864f0ca20dd4063815706fe3f4c11a88d71dd10dd676888d71d7d09f6098807d016201ce0638072826301f405881a1020a031c0e893fb02623b1c6d488811e163bbc1e7816f04a308e45508bad153504c603e92ab04d2031c05881050342012c0988daf1e923b34a3187f31046218c4408f131de605bc2db8959166d04c6058807d020a4fec063851124ba1fd443787f310c611a41ed847500fa038c04f888106420dfc27688470c9e1944098823502ae54ca11acfd326b60fc41f78cd90b660b1a0abc423084e4c446d1857d0e1d04c66c6913d1d6d006623a809f1c02383c704846d037a01748fb87f70ff622a400c8e0d09de15fc05c855d0c961e5c098899b2c7104c670780191c1a06f4a398dfd09de11b4704805d23ee1fdc454857f0aba11d403e86910162011c35e82510be637a200cce0f1c1201748fb87f510de1f740de8e0107b6320c23a80b1081607446f49275064217b400c899b1ab214cc9ad8039265240cc26982330ea500667008e0900ba47dc3f984fb10c606f403e8063003237f4387816f0afa0b0c4e680031c2255f49a3401980fa011c4318823101e38041ed8c851912027c0d18df5008a09bc2db925f12b2127c00c8157026207cc19c86b283774a9c3f58fd50fd21f743f28f9f0fda216446981870066014c13e8769124e112c228915903764f2c102852703c2077c1ba80810e0e08d238ec3db0e390d8e21583628bc715fc2f1468f88ea195c34745e3830e017423483dd013e06f427791f70bc624ca38ec6b52b511bae30184128d6b220c7cf88410c96255a299c46900ba479a28ed2c311de08e481b44cb9bde37e21f3c4690852204a12fd2810ff1058e1e7876904ed045601b93a681730f6c896407d80fa097c19880b91d8e3a6408a865706263cb4492922b02c62b8212fc0b91e5e3a6408a851d0e6a3cb208ac07d04be0cc405c8ec71d3236a40d983e7007604548fa8f2d13ae3c9a1f3c0b90a6636a212fc0b91b5202e40638e011e5e3a6403e81bd07ce097c79643e781723cbc74c807d08ea195c4fe8ec709f6177c4f18f2684bf13bc3d792e6843315fc45640b984be01f410c80b90cae11d416f84cb05323a842b583e68997108c215842726223a9cb238ea086c71f94430836320e1097e03e80b904320cc423a865705960b7c12f922b23223b4212fc657084610ac21393110afa132c2b58ed504be3d72265cf4704be3b3210cc0b900fa11d432b821909963a94236871d2cd63a8c4fe8e888bf309a4af444cb843202e401c807d08ea195c7528ddb08da0b7c2769463037a1fd43fb886f1152132c751857f0aba1e5c35a85db15c63a842b58ea70af710ac66144cb899601f21d5c74328c1086605c807d08ea195c28e82df0cae04d410c857b0ad60eac7ad8a191ec50eae01c87352a5a0eaa2bdcf490e6a3d1a28ec07d143e132e4f384ca843311d432b851c817302e403e85f9066215ec05182188d1f2ca48df826910c217847df45f9817201f434785f91d4a1bac75147af8afe27ea375c57f037a13bc4fd92fc8bf31a3c01f80b900fa11d432b89fd0dd63a248fa85f88dd73604b358d768d1f02e42bdcd7d018e376a24dc0a30dd5058e2be8fa8817301f405c833102c611fc0638db51b1a06ccaf990b088ff0cc410cc0b10dd5058e165807c817301f423f849b017211d43478657209205fc3f287eb1faa058c7ad8f490952477457685a10afa15ea0b1c8831f3e11d432b821912ae2bb47a340b98cae36dc6da81bd0afe060c27780b902c51a3e0638e0f1c1a382421d8a12893711fc03e84750cae27f424d85f91b6e59ac6c645f980fa11d432b89fd13c614867a4966b1d99126e03e84750cae27f424d89df1ab1126e06389e31c1111fe03e805d08fe126c50a805d08ea195c70f90491eb61f9431e91dd1f3e3d8c2d08fa311b21a1c14487af1d79126e02e8a1700ba)) (q (ReplayFast.packedGroup 6 0x9541278099046a220413f8b3b04de26ba12ac019009a577c276843f2c362c1c974857d0b96127c24a84c911020954291818928ae3afa12aced10e1e3c52126c1fd0032577c058908f0432026411ac24d0cd20064a3188d70e6a1fd478c8ee91d261f743b391ef0469093677c8f5d1e2a09bc3639463079e097a10cc50d0a16013449582fb109507f600c95df09da19a46da88d71b46423c4408d8d024635f42ef8dae8387081c50e411588da06f410c946281cb0064aef8207038607f412780192bbe07f404c804d27d6102c05881d127f603942118b470d8e36e477e81151ec50396974904b0a5e050c38d8a9b14da2cfc07286cc83fb10fcb0d852b25d1070e2058207003237d47078de91ab211b49ac81c3006e08e43f98813101e108c82581fc840f006410382498882579a103c669003202c4aef89cf28f630c438b849f092a031c7078e0900ba47dc3f99083101e081c70684c9273e15fca2b8dfd02c237a2103c0c7081642340fec3e51bb507567688f5b12263c520e5c4bb07f906ee00c95e708460a64a0a41578cc6055a0cfcfa503fe45120abc26120f20a1c1a48347220504c6aef866307fa0fec00f8b6911ca098483c94ef0a1d03fe32b932b0c4501f60d58a9a803303fc058807d0662126c038801901fe01f423d82c31c0101f6038801908f63cbc03e8e0102623cb447d8da9087659bca08413180fa006405895130876032203ec0711e5e03fc03e8b5b288259e47638f0b08863cb207fc0711e66006409881571c02067c6d4803303763b1c0b681b3014a1f947cf9335051203fa0ddc0711e6604c40ab8e01033e36a4681801900fa038c058840b1e5a0d1479881bb2a9a3c2a0cfc07100324b74798819f1d8e247c3f28e8710e63bba0cfc07100fa006496e8f310d8e02c420584d51e5a3c2c0c383cf20b2251c325930a82af04c403e80b113aa0c6c0ab413180e23ccc797846d037a04c4700819f1b5223ec8ac8f2d02da102c763419f80e23ccc0988e011e5e006423d807d0876504426892591e5a102c7638337122904c60388f2f037a11b403e80c71b52418c3f987f9067e208c41b81311e62220478581d51ddd04c60388f2f037a11b400c80c71b5201f483187f7115211ec2f584392c2a1e341c684190afa067c0d094c306e901c610380710137028c50e4071803210ecaf38131040e01c404d81cb03fa006432b91ad0ad609341248f62849b006423d94630e3a3e7c1b18f5c83fb006423d8db70e3a36d20e5cdbb1eca23ec7af409b803204c4103807d0816026c03881fd0fca3e7c0e5966b1ec636dc124d1a91df5072e76994631b19026e21c951280e3081c051801900fa011c21d92dd282209540e5824900e206b426f9573235901c6038806725ba46b428584e51efa0bd4126809a84ab0064098941109a210ec103847b1eca59ac92c8ed708163d7a103c131003211ec12a8409040e0b0e13e91ac840f09540988207058636ec7b484eb1dfd102650e82c3803210eca0880c71c2620f49884255840e04c403e8255058610245ad94412cf2131401c84d309ce090c21584eb274e3bea273cf631daa110c78c44d380723d742bd8f5a898b36dc6c68da3088636d2204cdbb1eca3da401c857a858735647078e110072262c6614255803211ec03e843b018e384c70793110afa095470688191bfa0926459824884ab383c0de80191dba306c6f4870f1bf9081e09880190872579c00c8439229e1344a07801b25ba01f44be849309323fbc8d68e131b763d940d096931ebd04c609880a30162032400c89f1026200fc9ca87e51f3e028c00c847b01620d1410384d328c636e4a2d84232cd626f4161420781620064334813101460d1413a807d008e50444f290430e8205244a7849f081207449fd8b4d050e09545e68b51027a15e427382a9040d102633480b1003204c4051834500fa05243a0803f272a1f9413a83db08f6102c26a828717a21b1c7b186b51eb90d1696e80c8858736d4a228db684b3497c0979036826319a400c847b00fa02c409882c30cc62204190856b068a052412782590132139c262840889cf02c40e893fb168902666d3809884b3006423d807d06fe0d1433183210ad6012c05880db0816064c18d8949015e4d7c690948f04b218dc4d080512b5a127c1f988611f3e47dc269ca231b6d0e360c984392c2a1e348a7856525510b0e50e81318cd20064058843b25ba031c70885ad0d8e04c46f481b3280a081e0e8814916c1072e4f180188263006406392dd1c221b1c03e80b1081613547068dfd1bde37d43b483cf0476529a07fc587082a579a05cc09f08da5a4405c40b3a33e3bfa00cc1cb0262006407f8f271d9a06cc9b287e51f3e3e741f18f472aa200244c180b281ff0f8ca0182071e5a03fc7634207a45a1e8c3f241cb80fa102c0988509066211d4aa685870f4a457c2bb812909ce072c36c86e70f2a42543e0832f07ad04c609880190162081c9fd84d324ba1fcc3f3838d280648b4161438d81624fec92e87f30fce01f40fe8f331e5e3b1c0b686a504d257620fed365245a4d5476b8ccd030a09a40fe8ebe840f04c400c84750816081c23a82c3007e040432b868f26560b7c211842509da143428593110afa148438e87831a5e0e347b145219eb6349ca9791a504d21dfa161cf331e5e178c796410180ba) (q (ReplayFast.packedGroup 6 0x219440187ef0fca0f6c2fe817f00ba50442688075080a510c8ce91dd085e21dc43c8167013e3bfc66e874f0b4a16cc0c7409f89520f6c237809f24be16a42dc8d3d031e208432a88a501a212420c7c4f109e621f20b3c05d17f615f44dd930681f303b402e941109a210ec23880f902ce256c92c91dd29f6063c7b1895d1da9063e0c78eb712ba3bea0b3cef92c463d7207cc0e300ba059c07c8f2c82cf00bc3a640f980ba4f0437180ed2822134423880670c2e10ec4ad925902ce588c7988f6301f23b520b3d3c10dc611c403386171dde3adc77d80f981f21d32076c05d2822134421d847101c63c040768f6124b23d9c26e81671ed6063c79a89c30e99059e02e843b08e2504426892591ece142401d92a50fd221946a18f0101c6267479a84a924be333c7b6410182022a6430e8a82820318643128a7c81e7220c7cf846f04ed017608081670076017407680f31e8e47d476840f380764a944ad87e5064e3b32076cf6112b63b6202ec0f3020203b47a7805d1c3e25847b340ed82ce03b410a8f4681db0a4c07980ed00764a943f28f9f1f463c9c22e820081e703b4124810102ce00ec145805d049a2fdc079803b00ba09345fb8e1f1ece2604284864b04bd0a2e7a78d1d1a3225347a6425f88e605fc01d846900ba09345fb8275123647cc3f687e50362234c4368587230215cc9868f6b09a21baca3a424d9eda3d7c81c8fa1254904060b3803b00c609347a691f5095a0402126c16701c6028c0fcc0190c6628720b3c16708ea07e432b89fd0032093476681b32bbe47f427686f511e5093601d805d23ea18ac8fe8ed31d7e09c431f41f982ce018c01d8f4d23ea102c76b416783f2059c100821585261822100c17f00763d24b4587f30fce02ac1368ef283f3059c076803b03f2347468c894d0c563d320fcc58309fa11cc837817f007601748fa903917ee1fcc3f380ab04e207e43158d3b1dda3b5c0ce802c83f33b1c799950f1e15059e0bf82011e9e07e43f28166840300ec7a78f6700ba47d431f8ed904e2264c78e41f98b0601cca924167807625cc055413788825012079d1f51db103b682487e51f3e0fac038803b01da04dc07984a902ce07e47b98f511ede47d432e89811dbd07e61f5807120921f947cf80ed026e059c16182890fda216401d81f923ea49740d88f6d02fe18ac1008ee1079e0852100c62b1e0e3b841368503042a0dbc12f40f381da41243f28f9f07d601c40798167837a49747a740f382ce05fc824803b026e0b0c147828907d601c40768d410fca21b47cf81f908d201748fa93cb06ea3b641008f0701e60852100c62b1ed907e61268f5882cf412407687e51f3e0fac03881670a8a06f492e89e082cf04dc16180ed20921f947cf83eb00e200ec0fc925d036247d40b341f99eb20a644f0416787d601c482487e9007605fc8b8828f0512350440187e510da3e7c1ed80e30146027c234805d27960dd476c81f90402032c0798167042b3de42f38f1681e71fa440187ed10b220a4169821501e507e6147828b1a82038c04f81f901963c1c0b3d0750a12059a0fcc7cb0b2207e209bc2c3051e0a2c1f5807101da350482487eb21121fa443287e510da3e7c1ed817f0076027c13a833108d201748d291ed27960cdc1f791712586108c2d285b306ea07e41b180d1069e104c26b889311362254452884d115e194409b83d1104207c42798580869f0a2c6a0809f116a0d3c45f8821114a13cc78243758e46173a1b1d6651e0d0cde1988275234a0fac03880ed1ece12a419883eb00e203b419b8f60869f193c32892b8866f4484211966486630fac03880ed1e9d0b0e07690490fca3e7c1f580711f463d3a14cc65d0c562604767895b1ea103b682487e51f3e40e4b45894b01da09d413682c31e9903b682487e51f3e49544a5968b20721fb441b829905863d3414986c329ca03b2161c65d1dea260475a4299929641243f28f9f2d1640e43f688d3244e3d3476689611e9107e640187cf01de07e409b881e84ef15fc27781bd12be330493f425facba070212ac6d5069d09363158f54849300647998f351a0633fc2b342358d8a2e7a10cc03d040f09ec2d789b1015507f6138932483ab0a0c0d5866b04ad070e1448712837708e401b87dd104a49c20cfc1a1209612fc211810a82c31b0c87883cf264d053615a86970579049e1e7876c81cb08e413693e30d2e0ad204ad5df0262067c0ab4063816a028c05880c90032092405a80a3016203240728063016a0064aef80a30cc619a4024947b088230c404a814d093e067c26186df0dda1b940ab812705120a1c800916702c21d24afd8f1682c33be4b068f5c81cb02d4051801901620324220951280c702d400c95df09da11d405186630cd202c4b0d88cd019215f499585ed28f630c42e5849f092a14ac264827500c60a1cae0965b03aa500c982406382c204fc0e8850f00c61ba430a40b58162006433180e51302385c33489ff040e070c33180e500322cc44a9804d2bbe02c413f95c11096093c44081430132260470b8669024625bc1378a73037604d405a8ea0837706ec072c20701ca070c00c81fd1b6e3bec7ad82191da62b5c75288811e2e1da41e7817d04ee15f4b0d84e684333bec00c95df01620ec410c8769079e09dc7b141fd816207f412681d127f6518c3f99083101e) (ReplayFast.packedGroup 6 0x1bfc0db8ebf28823a220dbc0b116b60e7474941af812e3adc5ad865d018e3a3c4c08d9b0e6a3bea0aacea7026a36e208dc18903063a4a075d48304ca459c12b8349220502e60638096816f13bc422409781d6046c0038c851c263854644864d012e383c0aa8e11035e356439a80b9001a02dc6ed8e011bd237f41a589d0835f001c04b8e0f09de03ac709811b1c2a06bc700812111fa38220d7c007012e383c075811b1c2a27147094155800e025c70784ef01d6046c70a8e130e2a37d204bc007012e380423980eb023638547098df502aa35648c093891c2210cc95e8e0882ab001c04b81371c01025e00381551bb6001c075811b1c2a11bc709864d0526255404b8dfd2a9a37a20aac00701d6046c70a8e13095205541d68df482ab001c075811b1c2a384c361800707d6144407184c707b603ac08d8e151c26193423781550306320c64384f309e212a407185110b0e30ac58b8515035e19e461b8353070e16cc2d2839317ea217460483a72b15046e00380b51c2503ae075847f016214440758019134e001c6448c850cae2874220947b186207e401784bb049103ae003811b1c2203ac0db8423088a26646ac41b7800e06dca028e0e8237001c0db8e0f08e6322464280eb0a2219741878b310236356489a87f111ee1fd4700826910de2434a1e868d1c12016c9c393988237197400381b71c1e3224642811b1c022434a3d411b800e03ac0e5811b1c11072e00381b71c1e11cc32e82df087626cca08411b823637d20dbc0eb0222001c4a88dfc8223197414093fe81d7001c70a409f8b424084088849f0ced0036075800d08de027c075c4f50c9a11bc475874f0012205caa840b7a73e257c44e4097812e003404fc01523fd026e21383f0812f06cc1b4890080e302a47cc930e80b710cc017c04f039659b2003c09b00b6001c1f58071005e197404b8ed913023d9c780826d27ce1f9404f8f4f087611c4b4694451ec1027e8d28006812f001c1f58071005e025cb358f66812f001c1f58071005e00fc03391f51e9d019e21d9404805f001c01f805b005e011c4a5806727ce1f947cf925504da22f4b1180b1012e3b5476689b727f5025e149846f000e00fc02d802f008e252c03393e70fca3e7c05b8051062e1974b45826d117a588c1f58071016203ac4c08f5b1ec63d242228bfb077e15f42b48f1680cf02c466d8eb70cba03ac4c08ef9013e3bea017c05b000e00bc1f580711d561974058894b1d120e744c08e931d4a061420f405b812e011c003803f07d601c403a802f00b635046a38d431a8a3db4a8393950fda1f943f5882921123c042db92c311de127c12f8f4f00ce11c410a8f9704223ecc1178231046e0b443838f6b085e10f49d8887510ee04bc93e8311074a0b5c42183cf030a06dc0f5425f807e4e543f28f9f24ba06c41f580710fda21646a180b123ea469476c8f6701d65234aa686011ec20ce42528f1c842b07cc74387051db1016e04b8007007e0fac038805b042a0a2ca7f88bc842b016c69f8d3b008e0fac03880b108e2504421d84d112963b5c13c80eb08f23d7c92c8f6480b70a4c237803f07d601c413a805b117a176c9e0828a812f001c01f802f031e3aa465e8cb91299016e61292fb0545001e017800700b60804a3d8c310e2e025c2e282151d5632ec1bd8ea4842b30c425d821513e611d432b932b28f617148eb8d2f0de648dc126c7a12ce108566a38d432ce63d9a04bc201005e025c0c7420180323cd204bd08d28f61684a83809700c63d847b393ef0fda1f944698f9f1f3a46047b594750896192c81589811db1025e2208f6d2bce3d9202dc00700b6025c79782011e621114a024201ac463bba04bc02f088208047528473012d080634888df23ae080477d8cdb19be59ca100d3e72c461f941938f4a80b700bc02d947b186216845c08ea91a7634fc7b284bb08e60a6c1d08f692c463bfa02dc02f19fe340c799805b04ea4b149f78200831f3aac0318ea8800f15140178007042a018c00c8475031e1104a3d8c3123ae195c98885c5093e4cacafd824d19762c54751424d88ea4cac618947b2b6e12ec89382498de61e847564215805e3cd47558c31211a127cafd8f60831f00bc79989db0429001e0c795072d161fe446e88370fe60cfc3f38293037a11b401793ef042a1b0c5c09395261e43647f582a30d5e168400386fd0f321634a3d87b519fe517a10acea91e6642347af418f805e5a2c3f987e702ce4fbc0c78201005e24ec11d816d030a08548eb8e991e163cb46578ec6831f5a2c3fc88370fe61f9c0c786c502ce00bc14993ef056a0f3c100893b02d205b410a91d71a02341478586cf1d8d08562dd8f5c84033a3c777908d1df1063e14981bd08da4a1c0b3c26904da09c407ccee90cba4ffa079c2750a3903b68f78ef8813f4a9407987e480bb43e4952402f8146287402e80e3282210ec04f801925ba1d348ad802f2622124c2c186f2813f027c02e8471087651e204fc05d2822134421d847101c603b407c809f02ce256c92c818f1d8e3cbc2848ccf0491063e4ce8c310dde2aba0b3cf2d1a4e267204fc5fd00ba504482487ed0fca1fbc4698f9f013e3be46948d2502ce3d7c5fd8ccf0abe5a2c7ad416787b601749e085db00ea1014326874f04f64b0c2db88ef0cfe164c21787450cea21da04fd0490fd2)))) (q (q (ReplayFast.packedGroup 6 0x1d8429c878b18620e24003816909163bb403880b91ccd052e29f853d0eee1e2c57686910296053c0a881db03ca05d487092bb18222a2c2a692e3181505d65ab8a710f624b8c5b3854d16b9054660687b121c20c7ca6f8554829f001c1e781e703b2078c6e68b5f152a551c0e8811d0789052e3c58b1f02962c24003814f079e37320a7ceed217d052e3d890e10aa22cca08dc0530b12122c06386c50d860e2405c80ed022b001c1e040ed800e39da05cc0071cee02c63c3845908ae4b841348692812f09d47ec406384761d62029c019018a36d200cc0071ce1003639d8648800f0034003801900c63d840a881751b69001e00680070162053c00c8063012e0064031811500a606840cd81a5018e02e2029c01904de018c0298f6708e613f416f864b1a8e350c44c90f30ec2127c076802d040103b62db94d124bd014e00c806308da03b40a58053022a05f40d092ab037a09a483187f30fea208c43187dd0236025c11c962f006e067c04082591e69046e08d817d82960064031800d1ec205d65b28ef88297052c076800d022a05d400c8063211a046c6de414b822a031c08a80ed0a8a0064031800d016236d46d48dbd020a25ac3d340ed8296046c0a5818f1326045406380ed0032018c6de8f1d079e06040be418f822a03b400c8063018e063c76c8a1b1b79063e08d814a82fb06f409a90db28c5052e00c8063001a3d8400c8063001a1b0cb4582930ff220dc86c8f1502962d9404b414b82a20454076800d0526052c4bc4151818e04520a5c0cf1205045600c8063001a001c05883891c2903b60068ea30032018c08d8eaa803300640768151029604543c380b588ae0d6c29f4019803204540a580c701da054405a800d000e02c40a78dbd047200dc86093a70c563d9a00cc14b01da00640a841158b1203b200cc115003103b6076814b001a05d60638db481db05440a5800d02ea006423a86571a4e58945018f5d1e8e03b4214945282eb02d4006817502fa1e14751417d82fa518c3fc883702ea05440a580b5001a510478a829303f105f60ba80b5001a3d6ca028423175505d60068f6082a3052c0068007016234ec69f8f5f029e3db400c847502ea3d340a881d71ed105d60068f5f0162001c0a78f6d003210cca894151816a052c00680b1000e3d7c0a78f6d08ea031c6dd8239006e0f9c0e7858309fa06620a5c0071c2602d4006800701620e247068e15003211d432b851f13fa38440a58dfd02a24c442118433088238245028d5882a3001c6f4800d016238342be85831c1e4fec387414b800e003470680b10712306c70a411b801a001c058814e817336f478e8eab02ea3b6205ac0071bea3bfc05a80b9012e04564f389ea8173003477c40b58032025e006800701623be40a78f0080fb04d407740738cba26045988fc90449003604b800d016a01cc0638dbc80e7003404b807d016a012c28880731db2064c06d80af04d202e47b6888123663c741b58189079e235c3b48b0b076e3d9a05cc09700fa003405a807316b63b62039c00d012e02d46a18d47036602e47b581151e3a110c7b3847300e6096c7b64073801a02d46a18d47036602e47b5807d022a3c742218f671e02254c4e8820102fa493c2be8072822b025c440807c8173003404b807d016a3c0411c80371a86351c1f38f4f017208040958f6d02c6220478e40b9801a259c05ac09708ea02d432b82df04fa025c23a80b50cae0b7c27680192c4a01f45ad851113ea1b9498884332ce21e5c08d811501723d2208dc09700fa02d4a2080c716b6144426240b9816a11d432b809700fa00640588b5b13ea4c4421193fb0a66176c35c8289237e20c416f85110dca589421996710f2e13b4a2081151e2e3bec6d386fe816b001c05a809700fa02c405c80c71eca073c6dd857f28c61fdc84493b7036d02e604b80c7000e02d46dd95e700a6001c05a8097003234ec03e804b075e3da477f842308663f3c18d8f4d095e1f6203ec00d012e001c05c814b016a006403e818f1b761cd456b884e80fb025c0a58019009a11d405c85110162195c4f7962526560b7c12789ed271e4dcc17d92392bd64fec0e88099023601f20a5c0b9001a3aac6de814b001a1cd47b38053026a3c0411c820d0fb61f6432e880f1f3e26042268ed8829702e40068dbd00a63aac09a8f01012e3db411c820d0fb61f64045880f1046218c7cf9487089a080476c804d09622622006c1af09ea06cc0a5809724aa1fcc4079155001a04440a884430e0204bc0e58cdf19b63a3c77d865d050608942398385121a096cab741cb82a2025c0d781b324aa003408887f9106e0a4c05c814b0a221bfc04c823918d631b44e484c482a3025c0d7817109ea06cc92a87f3101e4554006811102a2000c00980cb22c60ce441180b902961a440588da31dd23a4c11c8bab0096108c1c294050506552c11385a103a25794673820f168e0ac45a0400d835e13d40d992550fe6203c8aa80b9001a025c7548dbb042a06de4408f1a835f025c0d781cb1d6e3b5c5b281b6839706bc04b81cb042a423c78d8b651dd1085689a87f9106e0a4c4aa82119dfe07e611c86fe839706bc04b908f017236ec4aa8da2835f025c0d781b70d22025c0588b5b073a19740638da3130225446db41b7818e36320d7c1af05261a4404b9135132a08e43fc8135106e) (ReplayFast.packedGroup 6 0x9dca20854516b607440638911062e0f3c14192c907ce2d243de8b4a82570624af5836d16b60e2207ed5eb01d713bc2bf8545004e197414182772be22d6c0e880eb06ea0f940ed83cf036a09ac5a48b4b0f7a1a2a075c65d007214441f5847506423efc5ce8639084e15ac19b407388560792013c45700e619744c08b5b01fa0a0c06380eb07d6369c127865d0d221a24345871113d25214013834d230a0a8418282f30282104c5428a7f0d322a0207ec4570cba01cc8478b5b25ee03ac14186890b8e17048e180fd03ae08e4095826b04b5075e14b8299135a075c9228997039d04ae8478b5b16d604ac14b83b105a60e1a095d08f16b6197497b9493135a0b942428b6f084e075c1a582d304b103f632e82830d12171c0398981211e4bdc06386912bca478c5d6863b2a9600a400f9185043602bc17b91670f8e121c17240738222115c14d823900e60f3c12d407380e614441418225003e02bc0d580eb0cba1a2c1c2871103f607cc01485a101fa115c01c82e10256083c14d41b7884e08ea095c829104a21a441a83f3056a127c144810d2a962aa43b78b6c80e703f432e92f708ae0a0c063812b050a06dc1a781cf079e08e40f3868b0f021dd403941e78742079c0e881b516762eb45a44285850619744cb4161869e09ac0e7412ba3fa006207ec11104b609ac14d40eb818e072c07580c725ee03f4b128da7049e058414d86c5050651043489591078609641d8812a81fb197414180eb009602bc0b487312882038c23483cf0d121a2c11282e30b421d840f98037047209ac1078827104a215c41a837309660ad2075c28504620a0c075959108b20a0c075959129060cdc3488ccf0a5e2632075c04d0cba459497b85fd0d220a5c14c923503ae11c4667843301fa4e3c9e2875124c603aa142c1610461001e1718239050a08dc003826b085e00120b0d62503c90006326828b05361b0c137800108ae00dc11c816108c63eac23088cb119e234446a88850fba20947ea883920a6001410782bd001607d41e883cd010204d40f4813308ba1dc441d81b3108511a611b88810509118e2d085b7099e08c2230c239006e09bc36192771f55117629485232852112441d9511108501060208239026a499c03e4459809a4e3c19b434997fe3f6a145c28b05350006211800085170a2c2fe80f500310a2e1a480c701460a2c00c81cb0462013421f961327d64ba413b825b093e03c21a4c019018e072c8878423084e54fc19b42c18e3e0b04482400188ba000422c843308820d240eb826f0b5e06ecb3b445d83ca10fc22cc231221e0a6a145c28f01ea0a2a122c27302c108ee02c860c80031b0c2ee8001111e21c43e98245053500062ee86c300b2000406382c280030004005823b0b5e20ac24b4457818e072a00ac4e309d21b6417a873c801f005400794ce889b45cc0e2444380320a3c11891dd04ed10f6afc8ce2887709d4acb420b8e12197c4fe40f185a60604020826b047204d421780f10416201400587df010110be09a8827105220143f095870012083220fc57f249206d449844178ec201c2003c007130d104e00384168813001c36b43e7800e183a1f2c00708c10db6003836c878b001cb0343c1800e32621dfc00717850ede0038cac8763001c64a43af800e32a21d6c0071c750e9e0038d748743001c71e4295800e0a521cec0071cd90e4e0038e30871b001c7164389800e38921c3c00719210dee0038e6e86eb001c72f436f800e38da1b5c0071c810da60038e3886c7001c71a435b800e38fa1a7c0071cb50d2e0038e288693001c6b54337800e39a2198c00719350c9e0038d6e862f001c6b342e3800e391216dc0071c850b0e0038d648537001c7244299800e388a14bc00719250a4e0038d50851f001c6e7428b800e39f2142c0071c4d09ee0038e2e84f3001c7194277800e38aa132c0071cf1097e0038e7e84b7001c72c4259800e395a124c0071cb908de0038e548463001c7314227800e35a210ac0071cd508060038d7083cf001c73d41e5800e39d20f1c0071ae5076e0038e5283b3001c72841d7800e391a0e7c0071c95072e0038d6c838b001c72641bd800e317a0dbc007194d06ce0038ca0835f001c655419f800e328a0cdc007194906660038c9e8327001c64e418f84761b1415e417d83e648949b641758afe1562015c2db052e00aa031c6c500c501ae35f95c9038a01aa0acc1bb106905460a682bd0d4220820a5c4a1094e1f5a03ec03500f902e628880c70712001c2458459029602e48c9851100ea046c22b8aed0d2202c473481150bfa17749de8e4904762e9c08882851ff502e628880750236162405c414f800e39ca0a5c0072cca39ca05cc48b08ae031cb32814b0172053c1c480070916115c29d9665018e118c0a5816915da1a4404e80ed0c9a09d405487ed0fca234c46e8fab2a22168437e906d02a205d427b84fb09f20564a1f8c3d0aa6444462186a9052246142c6840717fa325c1a041598a8e05620bac0070c9a49ac41083db1cc105662d0906d0c9a122c231951108ae14ec576966509ee13ec27c854b0a92444435482910b1a0564a1f8b5c82b307440ac819d032e43843e482e315fe2fb45fc82c1068105465068c171042152c2a38b5929c230520a7c0070916115cb3280c7029605a41c48e7700e309d403840b9818e)) (q (ReplayFast.packedGroup 6 0x36dc2be94ae83cf02646368c6b0426368c0e583cf1b3609c40bc803f01561fb442c80a308ee0b7c8c98e03186a143c6da8761280a4d742119218835b072c07c829f0512368c32e847705be009c6ac81851b3609c401e80ab0fda20dc9f481e70ef617244dc849523261e7a031c0270cba072c23b89fd1b6a35640c389811b6e15fc16f850b0a1a0a7c6de84ed18da31ac6cd803d22de1d8415f82811b46018c6dc902118c903e66d1865d039611dc16f8d9b01f206c40af954b050635641e7818512761fac84481ef035a27f44c08db50afe36da0d6cda30cba072c23b82df01f2057caa582831ab207040c281b1079e366c49d87eb211207ac09781ef0fca3e7400f8029213213b46368c6b1b1a45546be81ad1b6e15fc6da910123261ab42d5956e835b197423b8323015a2cc40d6928a81f3366c6d1865d039611dc16f80c10046006c01280c304c207046ac826906721d741e7818512761fb43f288591f3a0dc416882d31afa03e46c690e515920bc49af8db7238a0c8c0d640f9839611dc16f9007130205746da8db7021e127c46340618486018495387e90fba03e4af9808881f3018495387ed106e090c03380c5015a12042fe813501f20964127865d2b9a260416f827d1de63a8468f8f2700b7090c02d86c527c607a40178489046909f603682852099016e7a78d4700b625fa12cc24300c203e495387e90fba00cc0c38067090210ac0428051090603040d8827c83073a3c1048e9880c3096403382970306018214bc0670a22030c42d8243018a02b42fe8293049e3824642806d2ba6016c13c81430352100452f429388663822030c51100c2501212cc067018638543628e09190a216c05681351bb6016c0c18e0104b2574c2ed88ff1be909662888061818a17f4127806081f3019c0c380f90d8a3d3ca02843304b2082478040f985121d6482f8fe304d203e2030c4890186090c2fe8075088e0184056865d199e26041428111035a2ae455f8a9b0d8a077c70a813b1e690a1624080bf0ada10842ec81c1288e0a041a8427d848608240bd8eb684b317f403a844708464a9c3f487dd0fda20dc12180891e6a2494362875917663c2c0bd93b31d8d060e033802704b2060a13cc9810d62120a0c1c187030625b46ec4259830e009c0b8895d1bd1019e12c81cb00ce0cda12fc5b10856001c147803307e221ac3f792a684b301d40734253a39e0a6a128d2270535092687c9072846f1e9446d82530d6e197c09282c4844f00fc490422587b61fa443287e50066027423395192271085e01c842719c21044885907307de0fc410b90f684370a640b58362841310aca8641bf847204d401a826d02fe24ec3f687e910521f7440180810082002c24f820f029b16849cc413ba45a43e487d4127830e13bc25484a709420f6c04e8783245a1fb43f287eb106e2164a2694eb2112194c36887d70faa202c48581270eda07c40f794af04e2044c0df8341029a0dc418e94b1047204ea0fdc2df1662141c88c41e79b721b146de41e389261394b0e89a283b73c7c2e285c91fce268c2fb86e3209a0bfc31181d283af231c6da41d59b86231c6df41cf8da60a7c43f859f1f260f240e983e903820474ab741c588ee114a05ac1c5087e02d46d441c5ac9e039e00380c8816b108c05a805317f6039c04e818725fa47ac3f285a10d0e36bc3258467289a575c6db89611b19039e07381bd8186356205ac0b50846072c0618d590357476c1349355216a1fa422f88650bc21a1a05ac48b2c9e02d406440e7800e0a4a016c0e7005a483c0b4841683131624a3c8423216906069f78fd728c105be87c92fc82c34a7c19a4141a89e0cda06ec2750d86193404e803301b904ae23b84730afe053a082c4ef24d503ae2938b830cfd037616c904e815b120424640278186001e05680c7004e195c23a82df09da037407582f913fa041400383171e2e0d3c11b857f0306494c3b986f9084e09242d08a0904b1041601384750cae0b7c075850b13fa02b4071879f009a009c23a865705be03ac285850d2656031c9b9938f01e30bec91b4007804e11d432b80eb13fa037406380ad000e058419381cf04720b4c21783970009001e1e780ad0302009c32b80eb05f2031c00382c3038a0b8c22681350afe404a003c0dd018e02b407180f1044e0e5c00340f184d602b416983cf004e11d432b82df01d6142c28682f92656031c254869b01e2078c0de820120420dda075c0dd004e11d432b82df015a038c075831303a903ae06e80c7015a038c07583850b42470c08282c306c6071416d8135078d04160e880e3020a06041698a9f028629944b8410583a20c5c1b78f17047204d40b581b5102a42a41588aa481d7037401380ad01c6279c0d540ddabd6009a056c0dd015a053a06ec02708ea195c13e82de804f009c13240ad804e099407582770462031c0e5865708ea0b7c2a28b5b2656082437289b9018e27d498884332ce21d5c06e94412206232405692c90f62093c082857f01fb369c39f8b7505622e22075c0eb01fa11d432b812b099a0e32095c12b018e59e4193412b850604162a28b5b28824aac1a783cf00ea073c0b0823903cd03f62a2802704be09e4a2081050342031c1ba81d106d6076c1d383cf02de06d412840eb804e03f413c944106ea062407580c7074d03f62bf812b01fa) (q (ReplayFast.packedGroup 6 0x122405287ed0fca1fac46990891faa3e740d8826104ea05cc15894610afe09543b081ef25760f2c3e24063823e11dc85780b504c2018c06793bd08664d8c4d188e509c9033e01d80b500a6061c08f81ad0cce11dc85780a1000609840318ac7019e053406081b1257604c41fe8031014a199491087eb0e164224b2787c30afa4f1a098c66725761224098870b0cc90536333802300360ff42448683093a05349108934829b1c9c385873d05de42b2098c9350f8e1c441be83910c21033e08f81ad0cce11dc85780b500060984031801f07fa199491080ce823f00ec05a80a100060984031845f11ca2da4287834704ce426400f92210ba20ff4067c70b091224d205ac0a1053e198c01d84770006098403180f9016a04c412784330d72167487190ab068e0de41c195690c4102d607c80030076577c35f829f0cc6572423b961b087e274c1fd86b910fe35fcb2d86310f6e06a431040a180c602d401dc589023e00ec001853b0ec214f40b481791b7a018c0388dba8077047c067803b08ee03e427685031b1a02846ac811f019e00ec6d48063044e05b477680ab0fca36f41ed806329b219346dd40a1814236a4130806301f235746e28dc7044e05b477680ab012e1f946e1926b28f210e46d8411f819e11dc03180f9053e102c21b40cf8b12000c9a882611b6e06746c68169007636a407c80cf0d76018c08f814d0386357c6a98d55249216dc408886514420fc20e1c4fb036a018c4838d851af23ea4477414d80c603e46e58d610876361a08fc3db00c603e408f8d5f170a354a08fc4fb036a018c08f864d120e361208fc3db29b2592a067c00301531624a7c403b80c636ec05484770006018c07c81792a3e033c01d91170b42363498087ed11a63eac6de829f086d033e067803b807635f2067c00320961224a7c40a9807611dc001826101f2102c28190af029a047c06781c30152317462d8d53222e585c06d90072942084c865849c8387000cad7838128e24f946308354815311dc4fe864b0a06000c130818911aa1fbc9ca80a9006205a40c28d7b19624e3c201835f0a82319c8d78212831319ec33e85a10ec20fec2448b0c829b000c0318d852bfa122482540cf81f231e413a800301f23174067889e807700ec07c81712a3e356201dc063007636ea067d47106aa4f9201dc4770006033c20589fd0c9605e401d817f023e41543b085891619047e36186c71b92162486240cf82f202740bf928d0fda1f944698f9d023e05cc4b580cf0006364c9358fab029a362a0b9c00304c2371c7d585a107f6367421f82191b85033e0678f9d013a539c00182611b8e49ac7d5814d1b61047e0bf8477064213b46c6909f1ef6468a001c1cb023e000c0b88179044e075c04e81d5272a1f940b98d7d18d631b46de84c1097206249354173850a05e408f822702e24e543f28f9d02e649246c6418989da070a0b9c1d51b7a075c2818179023e089c0b893950fda234c6d4847704ea4c3c3b08188823f018c6dd811f03aa19346de411f83aa36f40318dbb039605e413a811f03ae12dc25e84bf00060f7423b8c6b18da35f40b982c2823f075c25b84bd097e000c0bc809d03aa098403182011b8a31c46398dc71b0211dc13a90ad236a4a34276811e838742b40d640039b5e09846db82a100c636ec0eb81c31b5211c42198c01096e12f425f817904c209d40e593632c020d0c85689fd00050b0e5088d8c8387072c0bc846b093e09840b8864d0d8609d4612932f0fda1f9421188dd2966574c9b18d8d0bb6580424984e50d560bd418281c2857f061c02942a183aa36f214bc2f7060e092caa241d582f207540eb84bf052e098415095ab01521f947ce8db7056336349248d7c8543102c0eb400384c256ac6c680a90fda1f944148f9d1b6e539c9248013000627746c141d782f20a5c24f81d7050b09846db41d5839605e414b849f04c236a41508285265e245c21185ad03aa4ed4a9988c713690a8624f81791b5211d414b932f08462764988429780c6547c4bd424d8dca0934881428584c2018c6e288c71b810a0e23b95df053e12544768157003e212a130c0f904c23562140cfe7158d09861309405087e36a4211951d02e109ce7d58dbc84c3072ca548dbd12c605c212cc65b0359049e2bf8126846b061c4e5852484270c547e841ab8b121e1c0d541e78872574c2f493631746126427281bd0c5a044418f8584837b30d44a141ad88ee0b7a0c8c28128c905e607c8d58816b36d46dd80b51b4505c60318dba816b03e46ac8353039611dc0b880b505bd05c60b8803d1b3505c60c8876904e6192c82a86c30cc636f205ac0630396117c05a817102be098c061828682e302d422f85111b46018c6dd8273039611dc06080250186099c6ac83391b4a4fbca0484a4816b368c0318dbb03960a7c6de90f111a23f5405a939f1b6d02d60e5845f130236341d980f9016a356207cc0c3039502d60318dbb03960a7c6de86c3051236d40b8827526024ee43f688d31f5602d46d49181013102d60318dbb0b6e366a031c111039606f46d181cb01f209c40318179035a36a401f80ab0fd642243f688371b1a0a7c6de82890cba11dc16f8d9b0dfe02d428284ff1b6e36d42bf94ae816b02640e58da304e205e401f80ab0fd642246c6847705be31b4635821303ce40843428507016a) (ReplayFast.packedGroup 6 0x161c024c08b009208c413b814f0952597c14780c701490126024814e80d709d47d5404980860064035804901f204841bd80af051e001c000839c815f0d2c07c8c31093e409a024c06b033202bc00183370092010c2e940af80ea02bc0648043000e048a057c06b066d022e021801880d701ac24f808b014b000c021801904ee104c4069027075a0a3c00380ed1172423c12d408b8086022c23a806b28f61c5c37b84c8811701ac24f83dd008600641328277011603b4003828f031a338c003828f0536228c3f7893a81170004147809d299e158a035c199186203e413b8c31000600d402c8465008600640a1857f026a01ac0f280a50106269404587db0fb21f9c43692a7272e0a3c305860726e629ec8018a96811730c400180830fb61f9c953828f09124ba2035c19f1862000c21f83fb083e0eb4b2d95de8087010c05c847500d6586c21f8199033e03841b283fa80df0ebc0d786f080d701bc19b806b00860794057947b000602e4052805904ee038484b9373051d01ae13b806f066e010c05c81e5015e51ec037800300d64c442119299051d01ae021947b000601ac05c804d26e60bec13b808b093e11d41988215041620341b4408b806a127c23a90730fb6022c078819f101a082c1d640f1806a127c23a81af041651541ad40af8b1202ba070c4750332067c58a40af8172198c02180b908ea122c220806f07f203c44fe91b509fe093c057870b0ba21cf42cc82f505e6038447340af80d6010c05c84750916110400180af0a621f241e58277029e23a41d640af808602e423a848b0882000c1fc83f50b4201ac2a192210f16165460f8409051e02bc10d8269047a09dc0a78815075903c603780b908ea010c32b932b236a13fc28095130882046c1fc80f082370fa405c4115849e0d82037c0b9008601bc00391ad18420322037c043086601ac05c847500de4ba408a406f8236006c03783ff22f245142f884188237300420d841d2c0217c438441158172010c4e780c88173010c05c843308e209942888115051e001c07a828b25d20abc1db8434822b010c03580b90242219a05cc0b90006099408a8337246a09da08ac1e50172099408a8277023607541478003006a010c21f841300d6053c14d80ed0316069412d41d5934e010a0d2c28f04ca19340ea89930759046e28881ec822b144413b817f03da0a3a05cc337008601ac618943f28f604542fe93bd04ee099402181150bfa03d4147817f186212f4220806b029e046c076829b034a096c17382d309b614d405c41a58bfa03d4147826d2b2e10c41d6411baada0a6a08ac04328f61684220807504ca0fac28881a503da045414780ed0536046c0bf826d0f210696021947b0b42110403a82650a2209ec2e4829902360e4c13780010c9a0a3c01e9292814b10a40f2409784ea09b40ec404384ee08c40358097034a099400180430a22053c0f6828f02fe565419b80a508e21f943f48f9d10ca49241d68503199e03b47ed81e5087251e20f6c007051603b20d2c097000604d40a1806b029e102c0e893fb075a13ec0b5924914ba20444018907051e069412d909b0535025e0358097029e07b407680c7051e09d4acb840b075907b60a78475000e195c14789fd27f648241d640978462025c003828f02fe02c4003828f084611148f581e50b620a6a04bc231012e09940ebc4450b1202e204bc1d7051e05fc13280ed012e07920ebc0f504c9034e404882f052901ae23984fd064203e403584412cc901ae11884fd01a60a3c0f6806a81a7034c001858308e623640f2827707c6075c82487ed11a60fac27e83c504ca333c1df829b109203b20ebc4730646075a0f6c4730641075e0bf91eb03ca16b407640d38b0613f403a80f92cca108ca8a87db082609dc01f808300a24dc41f59049066e1fa4a07886501a607920ead4b322d902c62c480b10915072e1538b9081af213427a84f309e2035c1f086d0838f161c0a741c38eca16d433f40798012061c278873305da124425085190b7e07b403c862882f313c41ef8033013a02043e581e9091e4e020b9c28d04660ada0b8c2a7029b0f443fe813182664f72095c0330fae229445b85bf0486460c877808105220a3418c94be823f21d421640f980d60322069c29b22d608c2067c57d0256122a05bd19f046102d635186951fc902863ad90d680d70994000800701d9018e2158033254a061c66440038006072a007c57f036a4c0411a8965275e1f9440d88a701a603547ce800f03de2b2419e86bd10a253242ad889508ca136201dc43f009e0ff2001c0f91ab2000c01d8db48007047c6cd817100c6089ca8f80ab0fda234c6d4803b244e0a941308db709de018c1138da902e20284001827501561f947ce8dbd0cc60a7c2bf80b51b1a0d1c0ca80db2156243caad801f2b5a071c03540b5853e198c0da8ac92cd241ec19c812f2156098c00f8bcc80c705c401d80b500a6018c08f8dbd04ea000c05b843f07f60ff42d0803124463eaa05bc6c30c9a0a2404e8003019e04c41308d991b3a3bf41ee84650bba02da098c64d013a098449d82190fca36cca268dc2823f00ec15f40cf85024e62031c03b016a05c40018063087e0ff401882bf014a1fb44698003087e0fec2d0827504e5018e01d80b500a605c423b800300c6445c20183fb057e006c018801f0182))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c78c8efd0b420f3ca57803d03e23b540979239018a3cc4001809902aa48640fc817d206e0a240ae81c081c30064708827102223c62065c001295200047ae80191c22031400192a70fd21f743f688370fca00cc2a28187013a34dc6998f6b01963da413a86c300e2012c0b987650ec63bf412780990e8253ec9f18fe50b4e04c41d483d102e20a2442688a5123a21ec278942524d63d2c216843300ca41342b78b9481970004a02842308ee12347ae80191c22031400192a70fd21f743f688371dfa02648858f4b02222584667827d1e320a240fc40c98186384205dc00108ee03140618003017603247048e0f1bea0164214959108ca47bc70a87d9053e198c43691bd081d032600080c50006030c05d8243019603247668429159a513c8848ed91dae2f2475f40c9849e05b406440cb84da09d41388eff1de63ba45668bc91e0103260018033048602ac3f687e50fd220a47ce87dd20e63d2477981b52b2e468454d8ea10196004cab8804f244a041a05dc001049e000c7088f4b1ec63b5477e809900b209b40b681b52bc6565c54d87e50fd23a9c05d90cb1f3a1f740278ab7234258bc065840701d22af2063c2f5240d02e63d587550bad02de019843c816312f440340af80b21042052ce091e9200cc2bf8b7c812f000428682588117350c6428d35159a346a037cde908aa2002033c001018a000c03780671d4e090c27e80c31bb600cc747808b1d423ed48cf944f1d563a64b3a8ea881170004747806f00ce3a9c0618ddb2cca108c21991cf1d3101be00080c31bb603140018ea3030e50142118e8f2356016475084330872060c753406b8b92093a033d6650002030c6ed80c5000610fc21c8e991d42467c74740539e9a1b1c7a5404da9520002024c003049e369c55d4043800201b413c95d2807f29bc54781e1151100d61e99050805f0314000401981860002003c4fd08b50006033808b005e000402189cd0afa11d432b932b006a26e4003828f033208c401f83ad08160b7c00c84ed0a1614343c190210ec24a7a01fc001000e0a3c01a802f137208c401f808b008611144e6857d008e4d94b3493850fd604bc06580b121123f5400c94af19c6096c24f8bcd2bd1010e132808b00ea01ac02980670002001c1478049007e024402686690366010a035c02f03ae022a033c08b005e1114a02814e809300040178035137208c2017c04d005e07942128001000e094c147402f805e08c401a908d011500be02482310116000401a85ab08ea195c995804d080a001c147947b088230c475685c5093e12ec19687a1005e01bc0cd95c7118d01261188001000e0a3c01a8199033e006407c8c31093e0a6c13696730091013602681e5066e000403386570ad646b2033c337009a079407c93c10bd2000421c94052822580401a804708e2300432e8ccf09323df441681bc809b01ac0338035009a08c2039d1012b3101ae039800300d611d4000865700ce27f4003828f075a05b4104829a80e701ac03389e3066d019e033826500e608c40008007051e006423a8035066e0a6c04b8003008e5044576818715e207cc5008320812f0a6c12f800080e7000403585fd00e6039a045c0e7000101ce00089f3000251ec2e28035186212ec32b85ab0de63ab43d083c080d70994033c33708e21a442fe8001006a03e403380470f750136b0c8336809709d45624001809a000401a801901da4234b09800303ca01ac147940b00964fec0e8824f0d8e090c5a3406b806a013400080192c26079425f809701d90136000801901da08c4026828f00e601ac0f28a2128b501ae0398475000200644df806a80e703b41328001046201341478c250fda234c128406b846203b400080c9009b006401a81a1018e07b4001826513aa013419b878d00e6493c14d404da27a0a6a025c03501ea27541324001809a0a3c076806b03ca0a6c01a800104ca031c0018475033e066402588810cc60c8412d856b066e44f41188b072cb607ec0a793fb28e501ae026828f01da17f436380c70006090c14d824f04de058c5bc827f04b50136051804d01da08c413a93ef0fda234c04581e5012e127c463814f01921104a3d95e70b4201ac1324097806a013c618938f0282000a045c0350076460424f8048809b025c0768187245a1fac7ea87ed11a60134051808b04b64e7c87881c704ca0d1419b80a5139a000a052d19f0535022e0c3922d0fda20a4469804d07d6028c045800301f20a6c05b8345066d022e01a813f088a00d4023819f0332028c14d92270b6e4b0c132849f08ea198c045822f014a00a40f982230df604f49a9816506150296023829d22264c5c0dc80f706ae557a045c0a31f2e00140f982d1053a4ec4123404d830e00d4071922d0fda03b44698837105209d40f2819303661b1c2d682411fba253ca6b92910ca2193c0a5883b053650a44a24049918e053a021c127087900d60218019006a000c02681370091013601a8003018e0a3c0268049008608c413b84430c7a16b403380ec809b022c0f240358116079413b8075011601240a18a19026a00d403a80f908e608c42c387a50916108c219833700b2020c3ed87e10fce20dc953828f000e013407682370512090c36382bb15020f2c96d408b81161114a028048811709dc0248473000603e4045961b0916108c8c882308117) (ReplayFast.packedGroup 6 0x421f847728f1007e00a85c9003e0194b098f5e80cb007c00a85c91dfe00bc00a85c9125a000c01985a1047209b4b21405b8fda51443f4401f887e00bc00180150b42016c00f951300bb0e645f98ef8803f000421f802f00b60a5c0018275002a170c2d084770076584c77c82391f2e07cc693829f003d016e0178003002a1684025805b2c263d8202dc02f000600542d0804b12fe2fcc7804031800210cc9b18033002a168436380a70fda3f8c469828928ea41343258b9b035900560008031000e030c00a947b000602c402d8e150d8a0174840814308aa093c540405d8002030c00a805b1c2a02c4018800728f6000c02e84551bb6036c91a829280bb000406180151c2a00c4003947b0006013c1ff8433073d016e00080b10062001c00a947b000611dc05e80a100ba016c1ff83fb009e3a8403381e300c9016e000805d014251ec00180150062001c05880bd0066030c21184330116347c7a78f471d424a9488b84bb09861fb43f4849f215a20dc3ee80b7035a02247a48507049e3bcc02d86c11e990176050947b000600540188007016202f401980e3026a036c2118433011201747a340dba8f6050c0188007002a0fec127961d14fa29e40808603247a29fc03285f4814351ec00180150062001c05880bd2102036c05086c501cd028600090810062001c00a947b08ee3a8465d8cbf00ce10ccae99399022a093c17a83052632166c4fe80a12802186a073d47b016200c40018135049e51ec84081431501036ea3d8003002a00c400380b1017a3d3c75581bf1e0102f6019842922163ed43ed87e7289e4a940fe8f6d1ec2113c78e40b181ee00c600080c3002a51ec0018477087e2c1c1fd801b0062013c24f80b1018246048629479272615f4b0e936311421ce439d8b010f7e1ee405e8645045e092c08c81b101b611547068e091bb6016440e40db81b6061c0bf8ea281b731940d880e6817b0004264849516024e4c9b1961d0362050c24f80030bf618d408c9599017a036c073c0e704d20e8c26540e7815603b480a40db9bea115470a8e1304721b0c54040bd82d2214a058c001087e11dca3c8001160e013c21f83fb002a51ecb0e918101623e2c1149363022a48f417a824b0c9102c63228641043a1cec12540a1800202c429781ac803f12ec26180a1224d005600c80e72c3602f4a3d8003262210cc00a801f01f2036c074911701e903a600180e9210203d60a180f514fa2a0c5408613000d03a600080071742167414f815708b5036e07380e8818b127c05b401f8002039c98884332c3651ec0018477066a195c0b08789049e0a7c43f86b90f6216748558f9302be05746d386210c3e04b200ac001002a1eb40b04015800202f407393110866586c00a940d0e4e0064a3d800308ee007c840804f222e3fe47f4931905de0cbc33081ad049a036c286810702b606540ae828718fe0d7478b8d952c6603f45b9854f1675007e00087ad01ce586c00f9319065e3fe4988947b0006006421980f50286000414f8da714ea2a041558a76803f0004073961b00324c4421980bd08ee100c00d801f0192380c14f845b215603141c180ba822b0004219939922f24d8a07cc0e72c3603dea3d809881eb24a422a8007289e0d9a078c3090606074a073c0010186039a076c399026a231c75240e781ce198c0008589035a125424483ff009e1e7c26486db0e1a000405e947b0506093c98a8006817b161c05e40e789120fea05ec31b28f6000cb0d80bd26e6445c127814307c606a4200800700ce090c0738a5f156a2c0455640bd81c210ccb0d83f7000211dc3d28237017a02fc2bb857508be049462640e9a8f6586c12740e7822a001a070d64f000103268718000818b000497f80c0805b000405f93e0800f00040648001000e3bf4136803d009203147b184fd29fa3b540b680ab0fda234c0738f69005a3eac07040e7809203a4062c001018a001c02480030132039c7b580ed1ed200b402540ed80023bf4136803d009211dc2298ed502da02ac3f687e510523e7432e91a100262c9c10740e780023bf4136803d009211dc0738f6908a63b540b680ab0fda1f944148f9d2342004c38c40e7800e3bf4136803d0092029c3f28f9d005a3e5c009840b29ce3b52016c5a121021d02003cefd04da0124753802d1ed6001c7b1959711c5001e0008ea7005a3dac0038048805b00040738f690d86193477e826d007a012423b8d391a6a029c3f688d31f561d040168ed513fa02c40c4402d8002012477e803d01ce3da413680a70fda34d469c88d31f561d0401695971ec5039e77e826d0092039c76a959701d318ac7b140e78002071402440e188b63daa065c00104ea48b43f590890fda20dc46987e507b602742358fab0d8601c4a7588210b4a16cc4bb84f7079e5172024c001003238447ae80e11ed209d40658f630afe13bc1028f19030e003c76a80e71e621d040a4965f1d4e0654062804881cf000400c8e111eba032c7b1857f09de03847b482051e32061c13a800f1daa0d1c77e803d27de1fb441480c50006026407385a10096083ca768f6a81cf000406280031eba032c7b180191c2203847b48275118e127c88b939907f63a9c3398f4a81c3000400c8e111eba03849f787eb21121fb4414883701963d8c0c381810ec2231c24f857f1a7234d432e8111035a)) (q (ReplayFast.packedGroup 6 0x382470991ef04de1b1c3f08b9f106e5312015c019002200bc0018da7049e004c00a843301fa010c2ca9221228a483cb0b84010352050c22a8a5e805303a407e80650cba566409b8b9b022900860018e110852382200fc01507d60fd42448b99173e12d480e8dd080270044009802f0131005e00a806d004200aa009c037002600bc00a806d0052007c01d83f50e2e12dc04a8143000601ac2e28017026a56e465f8328802f17142d08a79085218ac00b81010ed6347c194403b805e00a40098003014600542d0806d007617142e6804f1996014c00bd401002e337c66d8072802f00cc136801680a704d4adc8cbf00e5013e2c492970f0e069a01dc029003e0252018c011002a01b447284e309ca019421980fd060a04a405e8595016217da014c013002200bc001904b2c3212fc211802921e652b49c18169007500a601880132096108c25f802f000600cc00a806d005204bc04487db0fce07f49ca81472b6a00ac0548f1a805712fc2e285cd00b900a60188013097e5864825804f002a01b482395bb005217142e6802b00a6017688091af0651014e027801500da0c2417b83030dba1b8439387292d5e46dc0e989f9021a008c05e8489077100ae8258793091225a2014c0132b76013c25f9047002200bc82584232c32000c00a805303463a1408482dd005203642e886df0b2e00aa029c03b02da309a01dceed064a016402987591e2500c60098021802a01b4b0c803105be165c01084bf00222394910920f09c500c627e85ec804312fc825801500da0084244853a8027005403680310b8a173401d80e7086603f40748013009e585c07c84bb224e471c046875b026e4e4c05f40138026005401780030b420172009c013005e000c01b818700760054018806b014601b466d80ad0e5a050c52f81a9150203fc3628f00815b005466d80e70b8a00bc0019617140e127c05680b71df5004e0178003007610cc07480fd01ce00c400a85a100da09b44488bf31f2e004c0f980bb009e585c07c83330976023205dc0e7002a17342e2802f000600ccadc81410cba4e144d68e8880770044003802f000600cc06290730fb61f9c9528ef9005e000c01980c520e61f6c3f381fd254a00ec0278015006217342e28011127605a434f80db0a8a3c5405d8d2b1271036e08880da818b3d1c01d804f002a00bc00180330b424a943f48ef304da06ec211940507fa03147a4403b802a00c401780030b4200ec0758ea1005e000c00a85a111223bca075c03320e653d43ed87e7254a07f407588911e0a2f2477540eb9d622f2474a403b802a00bc0018033014600442d08ddf1dfa09b449d815500b500c601d8031012b00bc00180150b4224a45f98efe80770044003804f006200bc00180150076019407384332506585c07c849f224e3d7c05b89531ec900ee0198f5f1e9a09249524031805e000c0518011002a16840368275209e012c3f688d30fa600dca2780310d8e51d47a78fe30c960a2435c8221012a176c2118626806f0044003401f803e00bc0018275289e00c4750401f805e000c82787e90fba09d40198011002a168409a88910102016477e80311de5005e02d893a802300bc00180110066007c95287e5013a00542e4843f0b42005c22580371dfe012c08c4037805e000c008801f002a17242d0806d17e600dc0178003002a1684008801f17e604d409c823904da00cc95287ed105200143f481bb002e112c22487eb1faa234c0c3843f0bfa0fac03680eb03861da416b848b107e15f443c9305085a127c232803b02810466780918101823beca268ef2802f00bc00180110066007c95287e51106144400c80150b9210fc2d0806d002e3bfc66d804b1e0243148c0813d13ee15f477d83fd09da006c08c4017803e004400a85c9005e000c2d0806d17e6005c01bcd3f1a7624a44e8803b061e127c05b8f64802f00bc00180150b42004400f8bf3026a09b401992a50fda234c025801708a213b427a84ef0cfe27dc07a81410ed23c747fb8ed8802f007c008826d002a1684017800304723e5c00b8bf3026a00cc95287eb1faa1fb441b87e5030e02744108037028200ec24f85230a4e07a48a4414180ce3a92000c1e7000104fe0d68000827b0a0c000413783b60002056c0ad000104b60e78000805700ac0004127839a0002092d0ab0001048e101800082431b4c000411b8b3e000208cccc5000104567c88000820f4a540004101ab96000207ed5d3000103e6166800081ef572400040f5aa6e0002074d3630001039e78f800081b73b0400040c3a09a0002060d3b5000102fe4878000817b0304000406980d20002058c29f000102860e48000811f02fc000408b88fa0002036c477000101960368000806f007c008826d002a1684017800304723e5c0fa8bf3026a04e401992a50fda20a400294770fd21f7409887eb1faa20dc0c388c7273e518424f87710cda00ec41d93e3197a023a008c01f003200542e4843f005e000c2d08065006e08e4709826f2302383c277808b1c120f7423280a100223852050c0010032019400a85c91c2609bc01780030472007c8c08e0f087e13bc0458e0908ca11dc862857d19123214288828308b621fc01d965b0f2e376cabc8de8811700042e48e130b42217cae98e150c621b0c2358991131e4982032c0191be9007e00f80191c1a) (q (ReplayFast.packedGroup 6 0x1f9404e944f24d6001c01780b12675036602980c701b2036c13a801520e21fb4469806d00d2045405e802f01ce270498740698046006c03495ad185e0422073c275002a41c43f688370fca02740088289016200bc361918324d6436478795411e11036e001801900da018c26083d905be4cf4143825681b3000c049801900da018c047858901e203641ec92ac81b30b7c0af9084818f000c0368503215e1624afe805306b103164018015006600444c240c1a65e108c03940bf80023b1c2b88f2e8177018ca8340b9823a30ba056c0111d310266003842b0131018e8fe862b00da1e1c2c480630f820ef495780b907ae0484063811a80c7162407080150f0e02b40088c650e16007c2ea84ff0b2a1cf417a84e500c658ea056c073015a01b400185890f0e308c35685c123b102b639580ad00da000c35640ad8cb218bc8c94027804e0002030c141299e3aaa00ec7612565000e00180bb01c2108c00c80f700c200040d5801c8007005400c800302d202b405f843900c2336c0008209000d02fe07080bb80320054056848901d2161cb0040ad80c2336c68d919f000100760308d3b1a86443c66d4003859e0b2417e82ef002257740018019002a32ec17782fd059e0b24aee8003028a0184817800102fe56e45344003803a043c6178002813310a47934095872a0a1a046c029000d01be13a90710fd21f748858f4e808b267c02281cb1805011615482ab170d0016a2d8604800337d400a808d0002384c13780111c0216dc022806f1c1a321c6418239036e38240148e151f561b0ca4f8537048a233c46a800b03ea1f744128839041a001415b82bd0ee20ea41888170811b000470980111c0201bc00a803b249d000603780011c1901be0088c85002a023404a8e1302460484165806f1bd2383c6fe83cf11d204b46ed4095802238042c48015011a3ea404a406f802a37d411c808d0b1200447008c850246048498887930596001c6f4963b2592383c2d8806f04d2150c40a81a31bb502360398423011a00540088e0123fa384c04ad24f1be9023670a8dfd079e00540088e0100da32146448df504d6023400380730846443c70982e50f0e3072046c42b0b6205640c7406f9a5a16245fd8015000e127c6428c8900de17fc09f852d17f6005400382430022380421586870d1637d42d0872e80df0044700842b1bd2376c0b5806e80eb01d40a1404780ea092a001c0470005022e8cf8216806f061c01b400f82da003a043c187030101ce036947880d7039c691406380ca022c21040618022340202ec0111a05016e00880e719f9014e0088d04809f039c68f4049802233fa017c0111e69000600c80111c0214440178003000200ec02440018cba04fc00c8c8519121444017801100da0124211899b01d2030424584990abe13940008301231d012600880191c0200bc0018df5047232141bf8c89249e384c0248e091f6e08ec3ed87e10b42420c42a8863106e0fbc32e819118ca013c3448dfd0ec215fc28d8269079e1bfc707837305122cc419c90990379013e32e819118ca04fc6fe876109da41f2024c019002238046fa802f0006493c7098239190a3224036806500921074074804f0bd2014c5d785a10cba333c24c81bc80a73214644826904d637f432e8ccf093208aa027ce011bea000c9278e130472001c12785b1171a2ebc4f4961e8093101400c80111c0237d40178003249e384c11c8439000e16c45d7826904d619746678dfd0d161a245e4878f0baa555403086e4808724a422a827511e2249201ec347032a283c9ef403b8856012201bd2a70fd63f543f2809d00c60eaca2640319f3a1c0c232822d159210342c7874b058d00b6381805908ca4e5c20688210b1a13e4163402b832a00b2014c4390181008621c80e909a2155c3cb865d0001007e32e813e802f595487d40138026006470440138026005601780028027004c0369469084651e2009c011002651a4211823900ea00f41368011254e016c79383ed016e5014a99401380ea3ca4a98946880230064008802f0006369c009806d006e00ac0148021002e02243f087d9106e21b400f8031002a37d47078e1304de119436382b700764e5a00ac031003e00bc0088013003200a401080031b4e005c04487e10fa620dc01b80150b4201b46f98e0b04de1b1c15b862700770a2433191bc806300bc00980190052000c0188036803f00a401b8019005e000c009801f006337d470495911c29007e00a85c5005e00440098019005200840018da7002e02243ec8883005601b432b96710f2e27dc99685cd0b8a32147048e0f01fe44042328de905d2532200bc029005600dc00c802f0006004c008801500da11546fa8c851912382470791ef2b2211943ec8e151106007c2e2801701fe195cb3882e9125e37a200fc02f000600dc0148019002604d400880211c26007c3638922805310cc074802b006200ac219801500da00a2015c01900260054036802b0076039c21980e909ba3214046403b805600dc00c802f0006004c00a8df5190a32247049591178e3852015c0370032004401780031b4e093c009802b280a122401d804302862a043638e128087038c00fc02f0022004c00c80210006369c1278037091200ec04487e1106e1f6c19f80150b4237d47048e1300b209bc36380870d02090400f403b9bea) (ReplayFast.packedGroup 6 0x29c3f2809d07b604d41cc8093197a32e4030808900bf00a47504057805a015c494827501d9015e03a8a9100ae00b47af8ea304ea253c338817f079e2a1c5498a6907363c5202bc03925fa061c21e87e902821f7440180ef0566499a020c009002a015c1e7804102223a4a020d2fd0fd2200c3ee81870952597c0208efa80af0f3c016800b82223c52004c01100120f3c06d4009805a0054002800b04ea00cc0538079001200a421c80fd006217bc07487e5013a004400c821f079601d401780710d861d8449b80cb0087533c7974031805a00447964009805a0044796802d0062002c13a80150066029c3f487dd00f2004400c821f07a20f3c1e68803000a17f406980570012020c11c80431d2e0334a3f807d085a1c1ca0e8876808700b401882eb001609d400a8033014e1fa43ee80790022006410f83d1079e0f3440180050bfa034c02b80090106108c15382b304721f943f688dd008602b402f807a8063004474c802d00223cb402e802d002a002c13a8033014e1fa43ee87eb00f2004400c821f07a20f3c1e68803000a17f406980570012020c119803108460a9c15982390fda23743f287fd008601cc03dc0552bce00ba039cfd5013a02dc2bf944d01a212ac00b864f114901560088f2e806300440184009805a08cc11c80d30012016402a807b1e523a5c67d8843249651fc41d84ab05a9015e098807300ae020203cc0150022249202bc05900ae00c667d8843023d002e00c80111c01001600c8001005a00540038005079e004400c821f0066002c01892a50fd21f748398f26806300b401982431e1a3ca402c944f085253d479c83250bf23cea005c02d002a00cc0038243000a0f341e783d10022006410f80791e1a3a6c6838d09026a04448458f390fd21f744018081001600249b7887328fe00c403e4079800a0f3c008807901b73ccc0888f0a80f300b40088015000a006410f8033254a1fa440180d300ba01e2069d427196501e6016800504ea001c00a86c71fc60a2406181b1048600cc95287e90fba04c420280110032087c03c8833079a0f4402b80d280f309d43638fe3048600cc95287e90fba04c43f590890fda1f4c41b87ef0fca02741e683d100e21934025820702e61d943b185a302e2210c45288890f9a23e41ef84f102f2533c41086a700f1010e02c8275013a01c4025926b08ce1d943b184f10546163409540178ec6558a002c007003200541e780050086005c09a81111ba9005e021842b01b6464400b8dd281b700b40888dfe808700b42158455069238648c88de0800b00b400a842b0032004406d8005008604ea06dc02d002a006406d81111891036e21591cf0e5a04ea068c4ef0946034408140cb8006161c27087a8818f00b47b040c189da007a05dc16f29ed022695387e910ca02dc01984a1233e00dc04d4085a18e2a2c03f8b8a80e7021404480590e6d018e32680ca80631c1c905402d805a0064063803102d20054000922d02761fa400387dd2a8201cc9b8842328d23bca016c0c7003200540188169000248b43f4886500c600b4003842b239e3f6c77f402d8032005400080c700c6550401680b31e9900b603984232a82031c00a924f1de6006400a8001006205a40638073084647ac2d2806301b6068c77680c10e0616842fe8197245a1fac84487e510da027409a81330272162401c83db0a2201645598177045e08cc016920319c210442ed8723116a190c45f88c3118a230439d888d1162213448c86cb0b020e941e6879b03de0f5c60793a91f262fba016c70310da00542888465005a02ec97240db818e006400a803102d2000491687e910ca1f94436809d026a0f6c03185111252024c65c82751fb60304003954100e60d9c211846523d600b497285b30b4a02ea063c011018e006470040d980223cca063c01100c63ccc00a80330062004482787e50fd23e7440180c7034606747638e9924925154797849f0f16483a063c0150022031c793805900e6035621191ab1ddd031e00a80111e160f3c0629541000d031613a8116817719441634093826a0502018c093015200540318073017610e401895050062018c77f403180e6122405480930846005405d843904ea4cbc24f853d0a0643cc83887e510da473447785111de63adc77d8cd900b256540b68030817701cc21180a90126005403180bb29f6473205dc0bb015102fe2f480fc8153006400040938032000400c8011002a024c03a8925018e314405f80110152031427e8f2e818b15f406380930a7e1e2c00a8011003231442be853d093e018c62595e3018a1fa2063c0150022024c49280750032000c03680630a0627f406390af017e15f429e92cd249a037cb2c93e504ba312c53040a9802a0044049892500ea018c05485030816031c05f857d0a7e3ccc20b802e818f00440bf818513263a4205fc58914d502a600880a9036a3b1a054c019012600442a280631e6609d405f40938022018c7998003002a0044036827520e21f947ce80c700a603642c4878b01520d6429f83d9012607fc27681b1011e099c19c8ec7016305b40a9409381b20d4c00a8053018e000c049806d09820f6416f852d2202162c0588275002a41c43f28f9d006600442888f2f009201747638f2702da06d49c28ac900ca2a9c06a8747022a517401786fd009502c6276827520e2)))) (q (q (ReplayFast.packedGroup 6 0x2e400183c9077600143e2400b801200c4213924f001d0026004800b004d00160028084807f001406240118022026201ec0052171000e0019488807700149f14035800a07ba019c0111e4d00b60088ec68043001415c401f800a0af200ec02d1e8d004e0088eee801f00b477c400b805a0044004800f00263cb4002802d07b602747a3800b0fda1f9441b801d087200a4a028f611eb611ac77c80e50182208200ec02d0076001c8e78ef88027004c004800f25fa1fa4432801f003a090c003823f047208cc11787eb21121fbc04883db006600841f8939b094200d421c8ef2806b00142d08187013a03840678649217207bc3df87b90f66044c8638c07180a1c841da85170e86210c44388e10d3a1b22010c005084601fc06790b8803f059c004401d800a004497e87e910ca1fb441b803301460af400f818700420264b1d800707e2501436285a1014a00747a74021800a01b400192fd0fd2219400f81870fda20dc15a8289009e1fac84487dd014600840d880bd003600940289067084650147a480a50d0606d43b08ecd012e027c6324021800a061c0f780cf0afe108c7a4817b12c23b3200fc00525fa1fb441b82b50512030c0108007087203a45cd801e8043001497e87ed106e0ad414480c303620af43f590890856473c362817b000a030c0d8818703de15f42bf80e101ea105477d401380220014004800f00b63c9c0c392a70fda1f943f588371106422400980070486059c87782b50d8a0a2401780c30ac206c492d8f2e8027000c008843900525014067802f1e5e11ac2778020801f01641ee8033013a002400792a70fca1fa443681770fba219487a8013084e467c9b8808b013644e409987250e06022407d8897115616f42c693c31e02013477d4013800a01b40088003254e1fa43ee90f5000e1fac7ea90890fca061c04e805300263cbc2bf944d2a1207bc3258761036a0b7c34386471d8d004e008805901aa5012007c011005a3cb48cf8ef8801700b40fe800a801302a400480b301b100267a68009011a00b4002800900d602a406c83db013a004c211803b01fa03a47af8f6d0bde4bf43f687e5106e00f401a8f65243a039400740358006138401a8060807b00b4001800501523bb406c8f5f25fa1fa43ee87ed106e061c01d842301fa17bc0748033014600f446391711eca168409384e106160c3439d800d045e594419582b502620a1c5da828d05220b045e0403d805a01b478d80a91dda03647af92fd0fd642243f688370fca061c03283db013a00f40d880bd0512084201ec00503d607bc03f851302a20ad2009c02d000a004c0548eed00663c8c05587eb21121fb441b8f1b000e10e41088289018606c40f7857d01c1004e0168f5f005a0014054801301b248b43f487dd0fda20a441b89090716127c01e82690fca0f6c04e8f6d000e3bfc072810b243a0e3c0308f64807b001405480071dfe10e4136823901fa2efc5b785ef07aa011a009c02d01b202a40b480330026029c99787ed0fd2127c1c588290fba042c0c38f02802700b405181871641002605480d90856540a002c011000a3bbc1e780051dd200b400c8001002a0f3c0028cdf0012004c9aa87e910ca1f941ed809d0796044477c8ef31dfe3f6c003802900c23c04a678efa802709d4774800f82223bfa004c02d003200040028015001202ec77c4009802a109c00c8001079608bc15982ad26aa1fa43ee937103d207740048489008a023c5ac40058032000400a8005009e467c0294005805a005411c8019000209b41e78011001e3cb478581111e6600145f9804b1f2e077401781f3024a222c0fb4005805a003c008801500320004019826d04720f3c7858f2d254e1fb40888f330fd21f74098883711a61f940c3804900ba0f341e8809d000a038c1e587410b6a169c009802f00e21b0c3b18173007e053479388a500c20f7c0214013805a005400c800100223cb495387e90fba1f9404e80291e4e442c21195e71e5e021c337944c801f005400c8001079e00148cf800f1e26004c0ee803d02223d3201ec02d233e004c0978f4704da4d543f68829047216dc079888b032a3b32007c0190002005413693550fd221948b580070fda234c1e78005079610e401480e90082015c0318f1d1eda01847b384ef007a003c76c40638032000413693550fda234c00a87e910ca45ac00380290082015c21c80e909a21f9444183cf000a0f2c9138f1b007a3b5c03081751ec9018621c80fd0bde03a405f800309ba1de40654057805a3d7c9138f60808300b41e7800b0032000400a826d26aa1fa4432916b000e2fec2be843901d2134401487e507b608e41e781111e3a58d444184ef013a487423580b50aad00fe1ee805902ee193493581730386035a004c009007e0acc0478b5e807f023c5a1400980120acc1558b7e80132f741538b9e800b00b400c801500220f2c2638075008215142c38067012600040bf8005007e29a405081a8800b00b400480190082000400a80672b2a161c0028003079612a41e78f151e8e10e405f80e901fa137427085ef1281010601680150022131c0048039000a0064000804100ae0e2c13a80a70fd21f74039937100be00b47518d291eb634947a3817f0052018c7b0405f84ea00e405387e90fba01cc9b887e5013a0f6c254805f00c101ce01682750072) (ReplayFast.packedGroup 4 0x3bcc392809d0012413c3f2801f0fd63f543f487dd1f3a001402c93710efa04cca6a875f11361d8c2798017109a01c40ef8ed9067602c200fc00300120014016802f237200ca00ec42301c1003600180050012134400e800d0002413c13a802f00661fb436180dd106e00f403f801e803b134400180090016109c0008f4f127e012a005c0050012493c0008275030e4cbc00587d1094e1284007801d0a3201c4780401d8012413c3f58fd50fca21b42c68723000a061c04e803907b600f400b807702ee21f445d88c119c21792007c0030012413c3f6883704ea01bc361801e8017000c004924f209e1f94436800b27863bca006c00100060024827802f2a7600ca005c003005e3d3c21380ae80070024001881b0fce413c05440038012000c13a80a88007002c014800d001202a482787ed106e00ec0018f008017002c054400d800a002436386c3001a061c003802900323852006c0190002003421c80e90052001400486c3209e1fac7ea802f001e3d9c821857f118e4e7c01a805f1e3a06c40da80c300563b62007c4392809003600486c7000d001600c8001000a002e004803f000d0016002800b0039001601480190012031c00082750007002432686c3087203f42f780e9209e012c56987ed0b421d8441b801f004208bc144800d0186)) (q (ReplayFast.packedGroup 3 0x4e00180091e9244f477d400f809a002a006c00b001a013402a400d800600cc00480190002413c3f688370fca09d404e8005010e5134336803b0025002e005801900060024002800d0002027482787e5002e0f6c213800e801b00040018009209e1f9404e8005001a005e0178033020a0152006c009209e1fa44328275000a0f6c7e9932f239a128400781870019003e0018009209e1f9404e80051e9e533c7a4400d800a01643be800d1ece351401b400d8012413c3f688d3000a1934112930e8017000c00480050a8a00642c3800d020e0074000809d209e09d40c387e5001e08cc11c823f003e002c99791cd0b4a) (q (ReplayFast.packedGroup 1 0x4d047794001800a0024334800b0032000482787eb2112061c006800f002602dc2bf849f00be00f401a812f03620454011801b004a01a408680950191) (ReplayFast.packedGroup 0 0x54006800300020044004924f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34526 : (runProg 6 (evenMask 217) (s34526,get4 s34526 0) p34526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h44 h72 h80 h82 h85 h102 h104 h108 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z892,Z4552,Z892,Z892⟩,⟨Z1762,(R Z5703 u120 120),Z1762,Z1762⟩,⟨Z2649,(R (R Z6994 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z162 u8 8),Z3665,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1130 85),(R Z4948 u120 120),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1999 101),Z6068,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2779 u38 38),Z7163,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨(R u91 Z1388 91),(R Z5134 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R (R Z6542 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),(R (R (R Z7550 u44 44) u82 82) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z683 16),Z4272,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1533,Z5338,Z1533,Z1533⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6759,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3483,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4612,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,Z5780,Z1817,Z1817⟩,⟨Z2665,Z7037,Z2665,Z2665⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3746,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1199 u88 88),Z5062,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2122,(R (R Z6143 u44 44) u108 108),Z2122,Z2122⟩,⟨Z2816,(R (R Z7258 u44 44) u108 108),Z2816,Z2816⟩⟩,⟨⟨(R u91 Z548 91),Z3970,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),(R Z5179 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),Z6585,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7719,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z715,Z4328,Z715,Z715⟩,⟨Z1551,Z5403,Z1551,Z1551⟩,⟨Z2541,Z6829,Z2541,Z2541⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1007 24),Z4676,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 Z1857 104),Z5841,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2694 u120 120),Z7066,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z352 u69 69),Z3789,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5085,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2162,Z6217,Z2162,Z2162⟩,⟨Z2860,Z7347,Z2860,Z2860⟩⟩,⟨⟨(R Z612 u80 80),Z4128,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1473 u21 21),Z5197,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2380 u102 102),(R (R Z6645 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3106 57),Z7763,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z737,(R Z4408 u120 120),Z737,Z737⟩,⟨(R u91 Z1591 91),Z5461,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,Z6871,Z2568,Z2568⟩,(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4906,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5964,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u101 Z2740 101),Z7128,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z455,Z3826,Z455,Z455⟩,⟨(R Z1355 u82 82),Z5106,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2214,(R Z6377 u82 82),Z2214,Z2214⟩,⟨(R u121 Z2937 121),Z7390,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4192,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1509,(R Z5299 u120 120),Z1509,Z1509⟩,⟨Z2411,Z6729,Z2411,Z2411⟩,⟨Z3158,(R (R Z7821 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z787 16),Z4476,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5579,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2613,Z6914,Z2613,Z2613⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3425,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,Z4568,Z901,Z901⟩,⟨Z1774,(R Z5721 u120 120),Z1774,Z1774⟩,⟨Z2653,(R (R Z7002 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨(R Z166 u8 8),Z3703,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1148,Z5003,Z1148,Z1148⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z6076 u44 44) u108 108),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7181 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z507,Z3868,Z507,Z507⟩,⟨(R u91 Z1392 91),(R Z5144 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),Z6547,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2973 121),Z7688,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4288,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1537,Z5366,Z1537,Z1537⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6769,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4628,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1828,Z5796,Z1828,Z1828⟩,⟨Z2672,Z7044,Z2672,Z2672⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3754,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1208 24),Z5073,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2135,Z6150,Z2135,Z2135⟩,⟨Z2827,(R (R Z7275 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z557 91),Z4072,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),(R Z5183 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),(R (R Z6631 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7735,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4348,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1558 27),Z5409,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2551,(R (R Z6841 u44 44) u108 108),Z2551,Z2551⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1035,Z4692,Z1035,Z1035⟩,⟨(R u37 Z1879 37),(R Z5857 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2699 u120 120),(R (R (R Z7088 u44 44) u82 82) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3800,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5089,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2166 u108 108),Z6257,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7356,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4144,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u85 Z1482 85),Z5211,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2385,Z6658,Z2385,Z2385⟩,⟨(R u57 Z3118 57),(R (R Z7777 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z765,Z4424,Z765,Z765⟩,⟨(R u91 Z1598 91),Z5478,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2579,Z6879,Z2579,Z2579⟩,(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z4912,Z1095,Z1095⟩,⟨(R u37 Z1971 37),(R (R Z6001 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2753,(R (R Z7138 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R u27 Z1363 27),(R Z5111 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2221 u108 108),(R (R Z6505 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2941 121),(R (R (R Z7515 u44 44) u82 82) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,Z4216,Z671,Z671⟩,⟨Z1513,Z5312,Z1513,Z1513⟩,⟨Z2418,Z6738,Z2418,Z2418⟩,⟨Z3178,(R (R Z7827 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z796 16),(R Z4500 u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5596,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2623,(R (R Z6925 u44 44) u108 108),Z2623,Z2623⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,Z4580,Z908,Z908⟩,⟨Z1789,(R Z5749 u120 120),Z1789,Z1789⟩,⟨Z2657,(R (R Z7018 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u72 Z179 72),Z3716,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 Z1157 24),(R Z5025 u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2086,Z6104,Z2086,Z2086⟩,⟨Z2806,Z7238,Z2806,Z2806⟩⟩,⟨⟨Z511,Z3876,Z511,Z511⟩,⟨(R u27 Z1396 27),(R Z5153 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨(R u121 Z2977 121),Z7695,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z691,(R Z4299 u120 120),Z691,Z691⟩,⟨Z1541,(R Z5378 u120 120),Z1541,Z1541⟩,⟨(R u57 Z2497 57),Z6774,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3203⟩⟩,⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨(R u24 Z990 24),Z4644,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5807 u120 120),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2677,Z7050,Z2677,Z2677⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R u24 Z1216 24),Z5077,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2140 u44 44),Z6190,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2845,Z7281,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z566 16),Z4092,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1428 91),(R Z5188 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2365,(R (R Z6636 u44 44) u108 108),Z2365,Z2365⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7750 u44 44) u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R u27 Z1566 27),Z5417,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2557,Z6851,Z2557,Z2557⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨(R Z1040 u88 88),Z4708,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1885 37),Z5868,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2708 37),(R Z7092 u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3814,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨Z2170,(R Z6357 u82 82),Z2170,Z2170⟩,⟨(R u57 Z2929 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z640,Z4160,Z640,Z640⟩,⟨Z1496,Z5229,Z1496,Z1496⟩,⟨Z2392,Z6713,Z2392,Z2392⟩,⟨(R u121 Z3137 121),Z7785,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4444,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5495 u120 120),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R Z2589 u82 82),Z6895,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1109 24),(R Z4933 u120 120),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6010,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2764,(R (R Z7152 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z482,Z3839,Z482,Z482⟩,⟨(R u91 Z1379 91),Z5115,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),Z6510,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2945 121),(R Z7528 u82 82),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4232,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1521,Z5318,Z1521,Z1521⟩,⟨Z2429,Z6743,Z2429,Z2429⟩,⟨(R Z3182 u64 64),Z7837,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4520,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1735 u38 38),Z5661,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,(R Z6949 u82 82),Z2632,Z2632⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z954 27),Z4596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1812,Z5774,Z1812,Z1812⟩,⟨Z2661,Z7024,Z2661,Z2661⟩⟩,⟨⟨Z187,Z3722,Z187,Z187⟩,⟨(R u85 Z1187 85),Z5044,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2102 121),Z6134,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2811,(R (R Z7250 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨Z534,Z3884,Z534,Z534⟩,⟨(R u27 Z1400 27),Z5162,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,(R (R Z6573 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u121 Z2981 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z705,Z4312,Z705,Z705⟩,⟨Z1545,(R Z5386 u120 120),Z1545,Z1545⟩,⟨(R u121 Z2523 121),(R Z6797 u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3225⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1001 24),(R Z4660 u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 Z1850 104),(R Z5813 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2687,Z7059,Z2687,Z2687⟩⟩,⟨⟨(R Z324 u8 8),Z3776,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5081,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2150,(R (R Z6205 u44 44) u108 108),Z2150,Z2150⟩,⟨(R Z2855 u120 120),(R Z7314 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4108 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨Z2374,(R (R Z6640 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u128 Z3089 128),Z7756,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u16 Z731 16),Z4384,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1584 91),Z5443,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,(R (R Z6865 u44 44) u108 108),Z2561,Z2561⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1073 85),Z4724,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1896 101),Z5938,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R (R Z7121 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,Z5100,Z1331,Z1331⟩,⟨(R Z2194 u44 44),(R (R (R Z6373 u44 44) u82 82) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,(R Z4176 u120 120),Z647,Z647⟩,⟨Z1503,(R Z5273 u120 120),Z1503,Z1503⟩,⟨Z2404,(R (R Z6724 u44 44) u108 108),Z2404,Z2404⟩,⟨(R u121 Z3144 121),Z7794,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4460,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1659,(R Z5547 u120 120),Z1659,Z1659⟩,⟨(R Z2593 u82 82),Z6908,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3351⟩⟩,⟨⟨⟨Z150,Z3656,Z150,Z150⟩,⟨Z1113,Z4942,Z1113,Z1113⟩,⟨(R u101 Z1995 101),(R Z6046 u82 82),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2774 u38 38),(R (R Z7156 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z488,Z3858,Z488,Z488⟩,⟨(R u91 Z1383 91),Z5122,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),Z6518,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2949 57),(R (R (R Z7546 u44 44) u82 82) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z679,Z4252,Z679,Z679⟩,⟨Z1528,(R Z5323 u120 120),Z1528,Z1528⟩,⟨Z2433,(R Z6750 u82 82),Z2433,Z2433⟩,⟨(R u128 Z3188 128),Z7846,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z852 u21 21),Z4536,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1754,(R Z5683 u120 120),Z1754,Z1754⟩,⟨Z2644,(R Z6956 u82 82),Z2644,Z2644⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z4556,Z894,Z894⟩,⟨(R Z1763 u102 102),(R Z5713 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2650,Z6995,Z2650,Z2650⟩⟩,⟨⟨(R Z163 u8 8),Z3666,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1131 85),Z4949,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2000 101),(R (R Z6073 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2784,Z7164,Z2784,Z2784⟩⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,⟨(R u91 Z1389 91),Z5135,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),(R (R Z6543 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2954 57),(R Z7554 u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z684 16),Z4276,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1534,Z5354,Z1534,Z1534⟩,⟨(R u104 Z2463 104),Z6760,(R u104 Z2463 104),(R u104 Z2463 104)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4616,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,(R Z5783 u120 120),Z1818,Z1818⟩,⟨Z2666,(R Z7039 u82 82),Z2666,Z2666⟩⟩,⟨⟨Z247,Z3749,Z247,Z247⟩,⟨(R u24 Z1202 24),Z5066,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2124,(R (R Z6144 u44 44) u108 108),Z2124,Z2124⟩,⟨Z2821,(R (R Z7272 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z550 91),Z4052,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z5180,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),Z6592,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7720,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z716,Z4332,Z716,Z716⟩,⟨Z1552,(R Z5404 u120 120),Z1552,Z1552⟩,⟨Z2542,(R (R Z6832 u44 44) u108 108),Z2542,Z2542⟩,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1008 24),(R Z4680 u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1860,(R Z5849 u120 120),Z1860,Z1860⟩,⟨(R Z2695 u120 120),(R Z7084 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3791,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5086,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2163,Z6218,Z2163,Z2163⟩,⟨(R u24 Z2863 24),Z7349,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4132,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u85 Z1475 85),Z5201,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2381 u102 102),(R (R Z6646 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3110 57),Z7764,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z739,Z4412,Z739,Z739⟩,⟨(R u91 Z1592 91),Z5462,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,Z6874,Z2570,Z2570⟩,(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4907,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1958,(R Z5974 u82 82),Z1958,Z1958⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7130 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z459,Z3827,Z459,Z459⟩,⟨Z1356,Z5107,Z1356,Z1356⟩,⟨(R Z2217 u108 108),(R Z6381 u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2938 121),Z7392,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4196,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1510,Z5305,Z1510,Z1510⟩,⟨Z2414,Z6732,Z2414,Z2414⟩,⟨Z3166,(R (R Z7823 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨(R u16 Z789 16),Z4480,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5582 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2616,Z6921,Z2616,Z2616⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3439,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,Z4572,Z904,Z904⟩,⟨Z1775,(R Z5728 u120 120),Z1775,Z1775⟩,⟨Z2654,Z7006,Z2654,Z2654⟩⟩,⟨⟨(R Z167 u8 8),Z3706,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1154 24),(R Z5008 u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6080,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7182,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z508,Z3873,Z508,Z508⟩,⟨(R u91 Z1393 91),Z5146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z6552,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2974 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z688,Z4292,Z688,Z688⟩,⟨Z1538,(R Z5369 u120 120),Z1538,Z1538⟩,⟨Z2488,Z6770,Z2488,Z2488⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4632,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1834,(R Z5798 u120 120),Z1834,Z1834⟩,⟨Z2673,(R (R Z7046 u44 44) u108 108),Z2673,Z2673⟩⟩,⟨⟨(R Z272 u38 38),Z3756,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1210 24),Z5074,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2136,Z6152,Z2136,Z2136⟩,⟨Z2829,(R (R Z7276 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u91 Z558 91),Z4076,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),Z5184,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2356,(R (R Z6632 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7738,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4352,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1560 27),Z5410,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2552,Z6842,Z2552,Z2552⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1036 u82 82) u88 88),(R Z4696 u120 120),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u37 Z1880 37),(R Z5863 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,(R Z7089 u82 82),Z2700,Z2700⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5090,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2167 u108 108),(R (R Z6265 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2915 57),Z7358,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,⟨Z1483,Z5215,Z1483,Z1483⟩,⟨Z2386,Z6660,Z2386,Z2386⟩,⟨(R u57 Z3123 57),(R (R Z7778 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z766,Z4428,Z766,Z766⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨Z2581,Z6881,Z2581,Z2581⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1106 24),Z4914,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1972 37),(R (R Z6002 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2754,Z7140,Z2754,Z2754⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨(R u27 Z1376 27),Z5112,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2222,(R (R Z6506 u44 44) u108 108),Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R Z7516 u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4220,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1515,Z5314,Z1515,Z1515⟩,⟨Z2420,Z6739,Z2420,Z2420⟩,⟨(R Z3179 u64 64),(R (R Z7828 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4504,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨Z2626,Z6926,Z2626,Z2626⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z4584,Z909,Z909⟩,⟨Z1791,(R Z5757 u120 120),Z1791,Z1791⟩,⟨Z2658,(R (R Z7019 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u72 Z184 72),Z3718,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 Z1158 24),Z5027,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2093 121),(R Z6116 u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2807,(R (R Z7241 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z5154,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2330,Z6560,Z2330,Z2330⟩,⟨(R u121 Z2978 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z702,(R Z4300 u120 120),Z702,Z702⟩,⟨Z1542,Z5379,Z1542,Z1542⟩,⟨Z2511,Z6777,Z2511,Z2511⟩,Z3204⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z995 24),Z4648,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u104 Z1845 104),Z5809,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2681,Z7051,Z2681,Z2681⟩⟩,⟨⟨(R Z321 u8 8),Z3763,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 Z1219 24),Z5078,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2141 u44 44),Z6193,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2850,(R Z7309 u82 82),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z570 16),Z4096,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1429 91),(R Z5189 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,(R (R Z6637 u44 44) u108 108),Z2367,Z2367⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7751 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u16 Z726 16),Z4368,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1571 27),Z5431,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2558,Z6852,Z2558,Z2558⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1041 u82 82) u88 88),(R Z4712 u120 120),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5869 u120 120),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2712 37),(R Z7093 u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3816,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1324,Z5097,Z1324,Z1324⟩,⟨Z2181,(R Z6358 u82 82),Z2181,Z2181⟩,⟨(R u121 Z2930 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z642,Z4164,Z642,Z642⟩,⟨Z1500,(R Z5231 u120 120),Z1500,Z1500⟩,⟨Z2394,Z6714,Z2394,Z2394⟩,⟨(R u121 Z3138 121),Z7787,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4448,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u128 Z1636 128),Z5497,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R Z2590 u82 82),(R Z6903 u82 82),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3326⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨(R u24 Z1110 24),Z4937,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6012,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2766,(R (R Z7153 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z484,Z3840,Z484,Z484⟩,⟨(R u91 Z1380 91),Z5116,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),Z6512,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2946,(R (R (R Z7532 u44 44) u82 82) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z676,(R Z4240 u120 120),Z676,Z676⟩,⟨Z1524,Z5319,Z1524,Z1524⟩,⟨Z2430,Z6744,Z2430,Z2430⟩,⟨(R Z3184 u64 64),Z7840,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z830,Z4524,Z830,Z830⟩,⟨(R Z1737 u38 38),Z5670,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2639,(R Z6950 u82 82),Z2639,Z2639⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z4600,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,(R Z5775 u120 120),Z1813,Z1813⟩,⟨Z2662,Z7027,Z2662,Z2662⟩⟩,⟨⟨Z191,Z3724,Z191,Z191⟩,⟨(R u85 Z1188 85),Z5057,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2106 121),Z6136,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2813,Z7251,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z541 91),Z3885,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),Z5163,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,(R (R Z6574 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u121 Z2982 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z706,Z4316,Z706,Z706⟩,⟨Z1546,Z5388,Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1002 24),Z4664,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 Z1851 104),Z5816,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2688,(R (R Z7061 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u72 Z331 72),Z3780,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5082,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2152,(R (R Z6206 u44 44) u108 108),Z2152,Z2152⟩,⟨(R Z2856 u120 120),(R Z7317 u82 82),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z589 u44 44),Z4112,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1463,Z5193,Z1463,Z1463⟩,⟨(R Z2376 u102 102),(R (R Z6642 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u128 Z3096 128),Z7757,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u16 Z732 16),Z4388,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1585 91),Z5445,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2562,(R (R Z6866 u44 44) u108 108),Z2562,Z2562⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3604,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1075 85),Z4732,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 Z1898 101),Z5954,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),Z7122,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1345,Z5101,Z1345,Z1345⟩,⟨(R Z2195 u44 44),(R (R (R Z6374 u44 44) u82 82) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2934 121),Z7384,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z648,Z4180,Z648,Z648⟩,⟨Z1504,(R Z5281 u120 120),Z1504,Z1504⟩,⟨Z2405,Z6725,Z2405,Z2405⟩,⟨(R u121 Z3149 121),(R (R Z7818 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4464,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5555 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,(R (R Z6910 u44 44) u108 108),Z2594,Z2594⟩,Z3352⟩⟩,⟨⟨⟨Z151,Z3660,Z151,Z151⟩,⟨Z1114,Z4945,Z1114,Z1114⟩,⟨(R u101 Z1996 101),(R Z6048 u82 82),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2776 u38 38),Z7158,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z496,Z3859,Z496,Z496⟩,⟨(R u91 Z1384 91),Z5128,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6535,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),(R (R (R Z7547 u44 44) u82 82) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z680,Z4256,Z680,Z680⟩,⟨Z1529,Z5330,Z1529,Z1529⟩,⟨Z2434,Z6753,Z2434,Z2434⟩,Z3192⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4540 u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1759 u102 102),Z5685,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2646,Z6982,Z2646,Z2646⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z4560,Z896,Z896⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨Z2651,Z6997,Z2651,Z2651⟩⟩,⟨⟨(R Z164 u8 8),Z3668,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1141,Z4951,Z1141,Z1141⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z6074 u44 44) u108 108),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2797,Z7167,Z2797,Z2797⟩⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,⟨(R u91 Z1390 91),Z5136,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R (R Z6544 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2955 57),(R Z7555 u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z685 16),Z4280,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1535,Z5361,Z1535,Z1535⟩,⟨(R u128 Z2464 128),Z6761,(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4620,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1821,(R Z5784 u120 120),Z1821,Z1821⟩,⟨Z2667,Z7042,Z2667,Z2667⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3750,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1205 24),(R Z5069 u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2126,Z6146,Z2126,Z2126⟩,⟨Z2824,(R (R Z7273 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z554 91),Z4060,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z5181,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),(R (R Z6629 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7721,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z717,Z4336,Z717,Z717⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨Z2547,Z6833,Z2547,Z2547⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1013,Z4684,Z1013,Z1013⟩,⟨(R u104 Z1863 104),(R Z5853 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2696 u120 120),(R Z7085 u82 82),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3792,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5087,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2164 u108 108),(R Z6237 u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u24 Z2866 24),Z7351,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4136,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1476,Z5202,Z1476,Z1476⟩,⟨Z2382,(R (R Z6647 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u57 Z3111 57),Z7766,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z761,Z4416,Z761,Z761⟩,⟨(R u91 Z1596 91),Z5471,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z6875,Z2573,Z2573⟩,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4908,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z5985,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7133,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨(R Z1357 u82 82),Z5109,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2219 u108 108),Z6494,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),(R Z7512 u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4204,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1511,(R Z5308 u120 120),Z1511,Z1511⟩,⟨Z2415,(R Z6734 u82 82),Z2415,Z2415⟩,⟨Z3175,(R (R Z7824 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z790 16),Z4492,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5584,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2618,Z6922,Z2618,Z2618⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,(R Z4575 u120 120),Z905,Z905⟩,⟨Z1787,(R Z5734 u120 120),Z1787,Z1787⟩,⟨Z2655,(R (R Z7016 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u72 Z172 72),Z3708,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1155 24),(R Z5017 u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u57 Z2067 57),Z6086,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2804 u102 102),(R Z7205 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z509,Z3874,Z509,Z509⟩,⟨Z1394,Z5151,Z1394,Z1394⟩,⟨(R u101 Z2322 101),Z6554,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2975 121),Z7691,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z689,Z4296,Z689,Z689⟩,⟨Z1539,Z5376,Z1539,Z1539⟩,⟨(R u57 Z2490 57),(R (R Z6772 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,(R Z4636 u120 120),Z985,Z985⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5803 u120 120),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2675,Z7047,Z2675,Z2675⟩⟩,⟨⟨(R u72 Z287 72),Z3757,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u24 Z1212 24),Z5075,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2137,Z6158,Z2137,Z2137⟩,⟨Z2830,Z7279,Z2830,Z2830⟩⟩,⟨⟨Z560,Z4084,Z560,Z560⟩,⟨(R u91 Z1426 91),Z5185,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2361,(R (R Z6633 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7748 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4356 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1564 27),(R Z5412 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2553,Z6845,Z2553,Z2553⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1037 u82 82) u88 88),Z4700,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u37 Z1881 37),(R Z5864 u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2703 37),(R Z7090 u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5092,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2168,(R (R Z6268 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u57 Z2924 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z621,Z4152,Z621,Z621⟩,⟨(R u85 Z1487 85),Z5216,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2388,Z6664,Z2388,Z2388⟩,⟨(R u121 Z3132 121),(R (R Z7779 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z770,Z4432,Z770,Z770⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5480,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2584,Z6890,Z2584,Z2584⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1107 24),Z4921,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1973 37),(R (R Z6004 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2755,Z7142,Z2755,Z2755⟩⟩,⟨⟨Z480,Z3835,Z480,Z480⟩,⟨(R u27 Z1377 27),Z5113,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R (R Z6507 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 Z2943 121),(R Z7519 u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4224,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1518,Z5316,Z1518,Z1518⟩,⟨Z2421,(R (R Z6741 u44 44) u108 108),Z2421,Z2421⟩,⟨(R Z3180 u64 64),(R (R Z7830 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4508,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1726,(R Z5628 u120 120),Z1726,Z1726⟩,⟨Z2627,Z6927,Z2627,Z2627⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z4588,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,(R Z5764 u120 120),Z1799,Z1799⟩,⟨Z2659,(R (R Z7020 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u72 Z185 72),Z3719,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1174 u21 21),(R Z5038 u120 120),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2096 121),Z6128,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2808,Z7242,Z2808,Z2808⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z5159,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2332,Z6562,Z2332,Z2332⟩,⟨(R u121 Z2979 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z703,Z4304,Z703,Z703⟩,⟨Z1543,Z5381,Z1543,Z1543⟩,⟨(R u121 Z2516 121),(R Z6795 u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z4652,Z999,Z999⟩,⟨Z1847,(R Z5811 u120 120),Z1847,Z1847⟩,⟨Z2682,(R Z7054 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R Z322 u8 8),Z3774,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5079,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2143 u44 44),Z6194,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z2853 u120 120),(R Z7311 u82 82),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4100,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,(R (R Z6638 u44 44) u108 108),Z2368,Z2368⟩,⟨(R Z3076 u44 44),(R (R Z7752 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u16 Z728 16),Z4372,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1572 27),Z5432,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2559,(R (R Z6863 u44 44) u108 108),Z2559,Z2559⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3599,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1069 85),(R Z4716 u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1894 101),(R Z5871 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),Z7118,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3817,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1329,(R Z5098 u120 120),Z1329,Z1329⟩,⟨Z2188,(R Z6362 u82 82),Z2188,Z2188⟩,⟨(R u121 Z2931 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z643,Z4168,Z643,Z643⟩,⟨Z1501,Z5233,Z1501,Z1501⟩,⟨Z2401,(R Z6717 u82 82),Z2401,Z2401⟩,⟨(R u121 Z3142 121),Z7789,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4452,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u128 Z1645 128),Z5508,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2591 u82 82),Z6906,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,⟨(R u24 Z1111 24),Z4938,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6014,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2768,(R (R Z7154 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z485,Z3841,Z485,Z485⟩,⟨(R u91 Z1381 91),Z5117,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6513,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2947 57),(R Z7534 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,Z4244,Z677,Z677⟩,⟨Z1526,Z5320,Z1526,Z1526⟩,⟨Z2431,Z6746,Z2431,Z2431⟩,⟨(R u128 Z3186 128),Z7843,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u1 Z833 1),Z4528,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1752,(R Z5676 u120 120),Z1752,Z1752⟩,⟨Z2641,(R (R (R Z6952 u44 44) u82 82) u108 108),Z2641,Z2641⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z4604,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z5776,Z1814,Z1814⟩,⟨Z2663,Z7028,Z2663,Z2663⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3742,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1189 85),Z5059,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2112,(R (R Z6141 u44 44) u108 108),Z2112,Z2112⟩,⟨Z2814,Z7253,Z2814,Z2814⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),Z5172,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,(R (R Z6575 u44 44) u108 108),Z2345,Z2345⟩,⟨Z2998,(R (R Z7716 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z707,Z4320,Z707,Z707⟩,⟨Z1548,Z5389,Z1548,Z1548⟩,⟨(R u121 Z2529 121),(R Z6801 u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z4668,Z1005,Z1005⟩,⟨Z1854,(R Z5819 u120 120),Z1854,Z1854⟩,⟨Z2689,Z7062,Z2689,Z2689⟩⟩,⟨⟨(R u72 Z332 72),Z3784,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5083,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2160,(R (R Z6207 u44 44) u108 108),Z2160,Z2160⟩,⟨(R Z2857 u120 120),Z7343,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z593,Z4116,Z593,Z593⟩,⟨(R Z1469 u21 21),Z5194,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2377 u102 102),(R (R Z6643 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3102 u108 108),Z7759,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 Z733 16),Z4400,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1586 91),Z5452,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,(R (R Z6867 u44 44) u108 108),Z2563,Z2563⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1077 85),Z4904,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1899 101),Z5956,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7124,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,Z5102,Z1352,Z1352⟩,⟨Z2207,(R (R (R Z6375 u44 44) u82 82) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2935 121),Z7385,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z654,Z4184,Z654,Z654⟩,⟨Z1505,(R Z5288 u120 120),Z1505,Z1505⟩,⟨Z2406,Z6726,Z2406,Z2406⟩,⟨(R u121 Z3150 121),(R (R Z7819 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4468,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5568 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,Z6911,Z2600,Z2600⟩,Z3353⟩⟩,⟨⟨⟨Z156,Z3661,Z156,Z156⟩,⟨Z1115,Z4946,Z1115,Z1115⟩,⟨(R u101 Z1997 101),Z6060,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2777 u38 38),Z7159,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,⟨(R u91 Z1385 91),Z5129,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z6536,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),(R (R (R Z7548 u44 44) u82 82) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z681,Z4264,Z681,Z681⟩,⟨Z1530,Z5331,Z1530,Z1530⟩,⟨Z2435,(R (R Z6757 u44 44) u108 108),Z2435,Z2435⟩,Z3193⟩,⟨⟨(R u65 Z872 65),Z4544,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1760 u102 102),(R Z5689 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2647,(R (R Z6985 u44 44) u108 108),Z2647,Z2647⟩,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z4564,Z898,Z898⟩,⟨Z1773,Z5716,Z1773,Z1773⟩,⟨Z2652,Z6998,Z2652,Z2652⟩⟩,⟨⟨Z165,Z3670,Z165,Z165⟩,⟨(R (R Z1147 u82 82) u88 88),Z4957,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R (R Z6075 u44 44) u108 108),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7178,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,⟨(R u91 Z1391 91),Z5137,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),Z6545,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2956 57),(R Z7559 u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4284,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1536,Z5363,Z1536,Z1536⟩,⟨(R u128 (R u104 Z2469 104) 128),Z6762,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4624,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,⟨Z2670,Z7043,Z2670,Z2670⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3752,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1206 24),Z5071,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2134,Z6148,Z2134,Z2134⟩,⟨Z2825,(R (R Z7274 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u91 Z555 91),Z4064,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z5182,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),(R (R Z6630 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7734 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4340,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1554 27),(R Z5408 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2548,Z6835,Z2548,Z2548⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨(R Z1868 u108 108),Z5854,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2698 u120 120),(R Z7086 u82 82),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3799,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5088,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2165 u108 108),Z6250,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u24 Z2872 24),(R (R Z7355 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4140,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u85 Z1481 85),(R Z5204 u120 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2383,(R (R Z6648 u44 44) u108 108),Z2383,Z2383⟩,⟨(R u57 Z3112 57),(R (R Z7776 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z764,Z4420,Z764,Z764⟩,⟨(R u91 Z1597 91),Z5475,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,Z6876,Z2578,Z2578⟩,(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4910,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z5988,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7134,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨(R Z1358 u82 82),Z5110,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R Z2220 u108 108),Z6497,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2940 121),(R Z7513 u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4208,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1512,(R Z5309 u120 120),Z1512,Z1512⟩,⟨Z2416,Z6737,Z2416,Z2416⟩,⟨Z3176,(R (R Z7825 u44 44) u108 108),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z793 16),Z4496,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5587,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,Z6923,Z2621,Z2621⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z906,(R Z4576 u120 120),Z906,Z906⟩,⟨Z1788,Z5737,Z1788,Z1788⟩,⟨Z2656,(R (R Z7017 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z176,Z3713,Z176,Z176⟩,⟨(R u24 Z1156 24),Z5022,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u57 Z2074 57),Z6092,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R (R Z7208 u44 44) u82 82) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,⟨(R u27 Z1395 27),Z5152,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,Z6556,Z2325,Z2325⟩,⟨(R u121 Z2976 121),Z7693,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z690,(R Z4297 u120 120),Z690,Z690⟩,⟨Z1540,Z5377,Z1540,Z1540⟩,⟨(R u57 Z2493 57),Z6773,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3202⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3539,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,Z4640,Z989,Z989⟩,⟨(R (R Z1843 u40 40) u44 44),Z5805,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2676,Z7049,Z2676,Z2676⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3760,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u24 Z1214 24),Z5076,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2138 u44 44),(R Z6177 u82 82),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2831,Z7280,Z2831,Z2831⟩⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,⟨(R u91 Z1427 91),(R Z5187 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2362,(R (R Z6634 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3052,(R (R Z7749 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u80 80),Z4360,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1565 27),(R Z5413 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2554,(R (R Z6849 u44 44) u108 108),Z2554,Z2554⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1038 u82 82) u88 88),Z4704,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R u37 Z1883 37),Z5866,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2706 37),(R Z7091 u82 82),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3813,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5093,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2169 u108 108),Z6277,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2926 57),Z7368,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z639,Z4156,Z639,Z639⟩,⟨(R u85 Z1493 85),Z5224,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2389,Z6678,Z2389,Z2389⟩,⟨(R u121 Z3136 121),(R (R Z7780 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4436,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5490 u120 120),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2588,(R (R Z6894 u44 44) u108 108),Z2588,Z2588⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1108 24),Z4928,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1974 37),Z6005,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2758,Z7143,Z2758,Z2758⟩⟩,⟨⟨Z481,Z3837,Z481,Z481⟩,⟨(R u91 Z1378 91),Z5114,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R (R Z6508 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),(R (R (R Z7524 u44 44) u82 82) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4228,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1519,Z5317,Z1519,Z1519⟩,⟨Z2427,Z6742,Z2427,Z2427⟩,⟨(R Z3181 u64 64),Z7835,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4516,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1734 u38 38),Z5656,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2630,(R Z6948 u82 82),Z2630,Z2630⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3449,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z945 27),Z4592,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,(R Z5770 u120 120),Z1811,Z1811⟩,⟨Z2660,Z7023,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z186 72),Z3721,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u85 Z1186 85),Z5039,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2100 121),Z6133,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2810,Z7248,Z2810,Z2810⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),(R Z5161 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2335,Z6564,Z2335,Z2335⟩,⟨(R u121 Z2980 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z704,Z4308,Z704,Z704⟩,⟨Z1544,Z5385,Z1544,Z1544⟩,⟨(R u121 Z2519 121),(R Z6796 u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1000 24),Z4656,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1848,(R Z5812 u120 120),Z1848,Z1848⟩,⟨Z2683,Z7057,Z2683,Z2683⟩⟩,⟨⟨(R Z323 u8 8),Z3775,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5080,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2148,Z6196,Z2148,Z2148⟩,⟨(R Z2854 u120 120),(R (R (R Z7313 u44 44) u82 82) u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4107 u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1446,Z5191,Z1446,Z1446⟩,⟨Z2371,(R (R Z6639 u44 44) u108 108),Z2371,Z2371⟩,⟨(R (R Z3077 u44 44) u64 64),Z7755,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4380,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1580 91),Z5441,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R (R Z6864 u44 44) u108 108),Z2560,Z2560⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1070 85),(R Z4720 u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1895 101),(R (R Z5926 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z7119,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z429,Z3818,Z429,Z429⟩,⟨Z1330,Z5099,Z1330,Z1330⟩,⟨(R Z2193 u44 44),(R Z6364 u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2932 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,Z4172,Z644,Z644⟩,⟨Z1502,(R Z5264 u120 120),Z1502,Z1502⟩,⟨Z2403,Z6720,Z2403,Z2403⟩,⟨(R u121 Z3143 121),Z7792,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4456 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5532,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2592 u82 82),Z6907,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3341⟩⟩,⟨⟨⟨Z149,Z3653,Z149,Z149⟩,⟨Z1112,Z4941,Z1112,Z1112⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6016,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2771,(R (R Z7155 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,⟨(R u91 Z1382 91),Z5119,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2287 37),Z6517,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2948 57),(R Z7536 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z678,Z4248,Z678,Z678⟩,⟨Z1527,Z5321,Z1527,Z1527⟩,⟨Z2432,Z6748,Z2432,Z2432⟩,⟨(R u128 Z3187 128),Z7844,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R u1 Z840 1),Z4532,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1753,Z5678,Z1753,Z1753⟩,⟨Z2642,(R Z6953 u82 82),Z2642,Z2642⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3479,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),(R Z4608 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1815,(R Z5779 u120 120),Z1815,Z1815⟩,⟨Z2664,Z7031,Z2664,Z2664⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3743,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1190 85),Z5060,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2117,(R (R Z6142 u44 44) u108 108),Z2117,Z2117⟩,⟨Z2815,Z7254,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z546 91),Z3938,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),(R Z5174 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,(R (R Z6576 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7718,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z714,Z4324,Z714,Z714⟩,⟨Z1549,(R Z5399 u120 120),Z1549,Z1549⟩,⟨Z2537,(R Z6803 u82 82),Z2537,Z2537⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1006 24),Z4672,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1856 104),Z5837,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2693,Z7063,Z2693,Z2693⟩⟩,⟨⟨(R u72 Z334 72),Z3786,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1254,(R Z5084 u120 120),Z1254,Z1254⟩,⟨Z2161,(R (R Z6208 u44 44) u108 108),Z2161,Z2161⟩,⟨Z2858,(R (R Z7346 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z605,Z4124,Z605,Z605⟩,⟨Z1470,Z5195,Z1470,Z1470⟩,⟨(R Z2379 u102 102),(R (R Z6644 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3105,Z7760,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z734 16),Z4404,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1590 91),Z5454,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2565,Z6870,Z2565,Z2565⟩,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4905,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z5958,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2738 101),Z7126,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3825,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1354 u82 82),Z5104,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2211,(R (R (R Z6376 u44 44) u82 82) u108 108),Z2211,Z2211⟩,⟨(R u121 Z2936 121),Z7386,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z660,Z4188,Z660,Z660⟩,⟨Z1507,(R Z5294 u120 120),Z1507,Z1507⟩,⟨Z2409,Z6728,Z2409,Z2409⟩,⟨Z3155,(R (R Z7820 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z784 16),Z4472,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5573 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2606,Z6913,Z2606,Z2606⟩,Z3355⟩⟩,⟨⟨⟨Z161,Z3663,Z161,Z161⟩,⟨(R u85 Z1129 85),Z4947,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1998 101),Z6064,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2778 u38 38),Z7161,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,⟨(R u91 Z1387 91),Z5133,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),(R (R Z6541 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),(R (R (R Z7549 u44 44) u82 82) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z682 16),Z4268,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1531,Z5333,Z1531,Z1531⟩,⟨(R u16 Z2439 16),Z6758,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3194⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4548,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1761 u102 102),Z5700,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2648,Z6986,Z2648,Z2648⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34526 ok34526)
