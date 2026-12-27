import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s15862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486529186987256873000) (lf 57349) (lf 57349)) (lf 131404458745999) (lf 9371950412022486253726) (lf 3227993)) (node (node (lf 1171471) (lf 8781343814799604269076) (lf 1171471) (lf 1171471)) (lf 68723570810909) (lf 136904835899561) (lf 1134992877333479452)) (node (lf 6862900449933387776138) (lf 1794253) (lf 1666398940121808978) (lf 1116999922052169780)) (node (lf 29140078370853) (lf 122060220711062) (lf 140203773386943) (lf 1117024662070427760))) (node (node (node (lf 1597575) (lf 1117024664016584816) (lf 1597575) (lf 1597575)) (lf 1098979476296204436) (lf 130307766132901) (lf 3391859)) (node (node (lf 14161191059) (lf 8117414153830718210074) (lf 14161191059) (lf 14161191059)) (lf 139100905971885) (lf 68726792478821) (lf 1134993976845107230)) (node (lf 4093878285) (lf 15906611405) (lf 16712114357) (lf 1026927930309902400)) (node (lf 3154452519) (lf 6376087579) (lf 1729451534465302640) (lf 6346391613663047041048))) (node (node (node (lf 10000375941) (lf 81373255860236) (lf 10000375941) (lf 10000375941)) (lf 8120705081) (lf 131407143297191) (lf 878307490654584856)) (node (node (lf 7822230220957885309074) (lf 1622086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819325087) (lf 1957999) (lf 1144021519011135528)) (node (lf 990878240020267148) (lf 16040845519) (lf 8523833403) (lf 1117009268907638868)) (node (lf 101716168319113) (lf 139103322218715) (lf 3178773) (lf 1008911879848329240))) (node (node (node (lf 2751668233) (lf 8117414146134136815628) (lf 2751668233) (lf 2751668233)) (lf 138001394393243) (lf 62129454227497) (lf 878296495806578716)) (node (node (lf 204809) (lf 127558113624156) (lf 204809) (lf 204809)) (lf 1859779) (lf 140203773255855) (lf 878307492130979886)) (node (lf 999903581552459918) (lf 121510330785941) (lf 114852565098911132447113276) (lf 136354475368568)) (node (lf 7315234853) (lf 12913288357382577569822) (lf 3195179) (lf 9371657643955939688476)))) (node (node (node (node (lf 286727) (lf 9150666016837537234984) (lf 286727) (lf 286727)) (lf 130854635823246) (lf 6778806307) (lf 3342685)) (node (node (lf 9961593105864873598982) (lf 120956211920916) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 139101174472891) (lf 1117020816129425576) (lf 774706006654812190)) (node (lf 8043618172539877081226) (lf 1794255) (lf 2056419) (lf 954870335869190202)) (node (lf 55528894275589) (lf 5839167513) (lf 140203706269886) (lf 1144046259834699888))) (node (node (node (lf 1335443) (lf 9372063014101892137072) (lf 1335443) (lf 1335443)) (lf 1564857) (lf 1062977070778040484) (lf 3219847)) (node (node (lf 29139004497941) (lf 127553684439066) (lf 29139004497941) (lf 29139004497941)) (lf 9298023808194401697964) (lf 13429788193594314407980) (lf 878300894658461736)) (node (lf 51131384569869) (lf 7449731143) (lf 16443547861) (lf 1116998270033264704)) (node (lf 15503532199) (lf 14832853147) (lf 3326211) (lf 7084324427007554584600))) (node (node (node (lf 1006706695) (lf 6936669403027247153164) (lf 1006706695) (lf 1006706695)) (lf 16711622837) (lf 1071983720075411622) (lf 1035935126880305176)) (node (node (lf 1237015) (lf 1933420) (lf 1237015) (lf 1237015)) (lf 17114325151) (lf 110620845065368920025317422) (lf 878307491996762156)) (node (lf 1302559) (lf 1843407) (lf 17114816747) (lf 123159664746582)) (node (lf 828755251310133384) (lf 123709890928797) (lf 3195163) (lf 8855392002071987912728))) (node (node (node (lf 1155211) (lf 8781650055176219508748) (lf 1155211) (lf 1155211)) (lf 137451571470490) (lf 8121098345) (lf 864776899690758172)) (node (node (lf 84122707067016) (lf 130856782774366) (lf 84122707067016) (lf 84122707067016)) (lf 127008023044231) (lf 9372026984762365821102) (lf 1080971124630487086)) (node (lf 4362330141) (lf 134154714497172) (lf 139104664527069) (lf 139653010251902)) (node (lf 59926403915789) (lf 140202833862871) (lf 3440943) (lf 7822284264148849655836)))) (node (node (node (node (lf 1106053) (lf 9298239982621621616704) (lf 1106053) (lf 1106053)) (lf 11363716799950966136852) (lf 1876069) (lf 3391845)) (node (node (lf 1171597) (lf 129752305074196) (lf 1171597) (lf 1171597)) (lf 139100906021037) (lf 893035) (lf 864777999202385950)) (node (lf 4093878299) (lf 1925315) (lf 8389599349) (lf 1135009370007896122)) (node (lf 125905692598437) (lf 991317) (lf 8523849793) (lf 1144050657881211000))) (node (node (node (lf 872488965) (lf 8781316786604770230280) (lf 872488965) (lf 872488965)) (lf 1564823) (lf 1892455) (lf 3408255)) (node (node (lf 83418980732527781374738436) (lf 1343524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362592303) (lf 139104396091565) (lf 963877533915988008)) (node (lf 103914386186381) (lf 7449731087) (lf 2039929) (lf 1144019867797536832)) (node (lf 10920940896786378440740) (lf 14698569883) (lf 3244301) (lf 8486276976612030644248))) (node (node (node (lf 11208302727) (lf 8559982881516640485388) (lf 11208302727) (lf 11208302727)) (lf 12416524441) (lf 7047274597) (lf 1116999920173121560)) (node (node (lf 10671546515) (lf 120958896275516) (lf 10671546515) (lf 10671546515)) (lf 106115624304824) (lf 140203907735783) (lf 1035935128222482476)) (node (lf 52228882915343) (lf 1974497) (lf 16846119099) (lf 1080981571400237142)) (node (lf 3959808045) (lf 9298167940976811344076) (lf 3178785) (lf 1080987066072694808))) (node (node (node (lf 147336437276676) (lf 122055320911886) (lf 147336437276676) (lf 147336437276676)) (lf 35738222026797) (lf 132506789404901) (lf 963877533110681628)) (node (lf 1269787) (lf 860231) (lf 7584211053) (lf 1144021519413788718)) (node (lf 158333969612828) (lf 6376054855) (lf 1139548161054703836) (lf 1117018065000661092)) (node (lf 130303739076749) (lf 140202833862815) (lf 3359031) (lf 1117015863360159772)))) (node (node (node (node (lf 1597573) (lf 9372081002112122585152) (lf 1597573) (lf 1597573)) (lf 103915996881045) (lf 13134604255219359170596) (lf 3309933)) (node (node (lf 1204243) (lf 120956614574106) (lf 1204243) (lf 1204243)) (lf 106115557073053) (lf 16846266603) (lf 123155906650142)) (node (lf 51131384569883) (lf 8634058124478226382986) (lf 7852564533) (lf 963875882702389312)) (node (lf 8412526037914533249156) (lf 1549304248285167640) (lf 8389599345) (lf 7822122132363240767512))) (node (node (node (lf 2483200005) (lf 130851011411976) (lf 2483200005) (lf 2483200005)) (lf 4362543157) (lf 128108608643271) (lf 878294296514854936)) (node (node (lf 117108525703317) (lf 120957285662756) (lf 117108525703317) (lf 117108525703317)) (lf 12953575599) (lf 8855504637150434525356) (lf 1035935127954047016)) (node (lf 121506572181645) (lf 1695887) (lf 136905574121656) (lf 1026937276360065108)) (node (lf 10920940896786378424328) (lf 1567303803656110108) (lf 3162383) (lf 1008901984243531800))) (node (node (node (lf 13355835527) (lf 1146892) (lf 13355835527) (lf 13355835527)) (lf 1531963) (lf 66527500754985) (lf 1144021517937393688)) (node (node (lf 14429642887) (lf 120959567364166) (lf 14429642887) (lf 14429642887)) (lf 1597507) (lf 140203773485287) (lf 1135014320024813612)) (node (lf 122608365592719) (lf 14698602707) (lf 8389501021) (lf 125359359549540)) (node (lf 1342130966965370914) (lf 9298154428528259072156) (lf 3375401) (lf 7822131141761518780444))) (node (node (node (lf 11610988677) (lf 84672327663636) (lf 11610988677) (lf 11610988677)) (lf 68723570860061) (lf 132506789404841) (lf 1080949681804935196)) (node (lf 10404224882845128286226) (lf 876635) (lf 16175194349) (lf 123158390014004)) (node (lf 11208532131) (lf 122609976533143) (lf 1139544861982818492) (lf 1117019164512288870)) (node (lf 1062952877763625100) (lf 140202699579551) (lf 3309885) (lf 9150449838557864919070))))) (node (node (node (node (node (lf 155653) (lf 8855464068462118993960) (lf 155653) (lf 155653)) (lf 104465350049934) (lf 15101321437) (lf 3195229)) (node (node (lf 1216014782356905990) (lf 90169885884436) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 95509714830349899919622172) (lf 136905372803241) (lf 1135014318951071772)) (node (lf 8043492070650799079562) (lf 1925325) (lf 2056437) (lf 1135014320561684532)) (node (lf 55528357437477) (lf 999917328870719638) (lf 140204511707358) (lf 1135039056821846128))) (node (node (node (lf 1204363) (lf 9150621013826612281444) (lf 1204363) (lf 1204363)) (lf 1098981675319459988) (lf 134705812644005) (lf 3252619)) (node (node (lf 10403111059) (lf 8560136011600552755226) (lf 10403111059) (lf 10403111059)) (lf 139100905971869) (lf 68727060930661) (lf 1144001176099864606)) (node (lf 6241361933) (lf 14832738445) (lf 16980549861) (lf 1035935129564659776)) (node (lf 6912548903) (lf 14967087323) (lf 3162371) (lf 6420178589958019465240))) (node (node (node (lf 11074117765) (lf 8191020978444014092300) (lf 11074117765) (lf 11074117765)) (lf 12953526453) (lf 1071984270166999238) (lf 123155503996952)) (node (node (lf 7822230218758660702340) (lf 1802332) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114325179) (lf 69826572574823) (lf 878297596391964716)) (node (lf 990895282651873428) (lf 14966972559) (lf 17114833147) (lf 1135023663659057236)) (node (lf 128105521160357) (lf 123709890977949) (lf 3195157) (lf 8855301930079440338968))) (node (node (node (lf 9740061028098481635332) (lf 8560136003903971360780) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 104466222637210) (lf 8121032805) (lf 878297595318222876)) (node (node (lf 84122774184073) (lf 129757136912476) (lf 84122774184073) (lf 84122774184073)) (lf 6912860231) (lf 9372026984762366017742) (lf 123156980391982)) (node (lf 999903581552427150) (lf 134705007206549) (lf 139105067180253) (lf 136354475827320)) (node (lf 4094009357) (lf 123710025195735) (lf 3260715) (lf 8412471988117571960860)))) (node (node (node (node (lf 286739) (lf 7822284277342989189172) (lf 286739) (lf 286739)) (lf 1071961176664227982) (lf 15504023779) (lf 3162463)) (node (node (lf 11745353871) (lf 103364025614356) (lf 11745353871) (lf 11745353871)) (lf 103916399665325) (lf 1117024664621449384) (lf 783713205909569566)) (node (lf 1286173) (lf 1925327) (lf 2056403) (lf 123157785698362)) (node (lf 88255274378863047984037892) (lf 991319) (lf 1148555359906676926) (lf 1135043454868357240))) (node (node (node (lf 1597587) (lf 9372081028500401651824) (lf 1597587) (lf 1597587)) (lf 1515687) (lf 1099005867797004452) (lf 3416479)) (node (node (lf 46731190542357) (lf 130852219371546) (lf 46731190542357) (lf 46731190542357)) (lf 9298023808194401697948) (lf 13429788191944845590572) (lf 878304193193394216)) (node (lf 86322065875085) (lf 5302181903) (lf 16443547829) (lf 1116999922857476160)) (node (lf 15503515811) (lf 14967070931) (lf 3211529) (lf 7822194189957278826520))) (node (node (node (lf 4764803079) (lf 84671790792716) (lf 4764803079) (lf 4764803079)) (lf 12953526441) (lf 1908841) (lf 1080947482781679640)) (node (node (lf 5838725143) (lf 1949806) (lf 5838725143) (lf 5838725143)) (lf 1581121) (lf 132507192090855) (lf 123156846174252)) (node (lf 2080595983) (lf 1974479) (lf 17114816731) (lf 1026938375871692886)) (node (lf 1044936279962468516) (lf 139103322218701) (lf 3277083) (lf 9298113859841822457880))) (node (node (node (lf 1171595) (lf 5682263785514463297550) (lf 1171595) (lf 1171595)) (lf 137451705688218) (lf 66528037642281) (lf 878307490923020316)) (node (lf 101165338640532) (lf 1035945575865442498) (lf 9372026984762097385646) (lf 1116999921649516590)) (node (lf 4362330137) (lf 1098999269653364884) (lf 139104664527037) (lf 139653010710654)) (node (lf 59927477723149) (lf 123710025162911) (lf 3375413) (lf 7896071240443822080028)))) (node (node (node (node (lf 1138821) (lf 9372026958916594040896) (lf 1138821) (lf 1138821)) (lf 103916265447589) (lf 59930430971941) (lf 3457381)) (node (node (lf 1171593) (lf 130851816718356) (lf 1171593) (lf 1171593)) (lf 139100906021021) (lf 909419) (lf 878307491057238046)) (node (lf 6241361947) (lf 1925339) (lf 8121131061) (lf 1144021520219095098)) (node (lf 6641602578041397330052) (lf 696345) (lf 8523817073) (lf 1144052853146370172))) (node (node (node (lf 1409359877) (lf 1114120) (lf 1409359877) (lf 1409359877)) (lf 1368215) (lf 61029942616135) (lf 3211649)) (node (node (lf 86321931657363) (lf 129753378816036) (lf 86321931657363) (lf 86321931657363)) (lf 8523341883) (lf 139104127590573) (lf 123156577738792)) (node (lf 121506572230797) (lf 1695943) (lf 991349) (lf 1144021520621748288)) (node (lf 10920940888539839889416) (lf 16846119067) (lf 3260685) (lf 8855211858086892765208))) (node (node (node (lf 13355786375) (lf 8781343810401557757964) (lf 13355786375) (lf 13355786375)) (lf 16711622825) (lf 66528037642343) (lf 1134990678310223896)) (node (node (lf 14429642899) (lf 127555966140476) (lf 14429642899) (lf 14429642899)) (lf 12953567420) (lf 132507192058031) (lf 1080971124496269356)) (node (lf 87421577519247) (lf 131956429406412) (lf 9372081034554964132026) (lf 1117010364661170262)) (node (lf 1342130966160048162) (lf 8265136760400524181660) (lf 3211553) (lf 1117015863091724312))) (node (node (node (lf 147337511018500) (lf 103363622961166) (lf 147337511018500) (lf 147337511018500)) (lf 35738222026781) (lf 136904835916005) (lf 123155772432412)) (node (lf 32437673631771) (lf 581641) (lf 7584211049) (lf 878304193998700596)) (node (lf 158333969596440) (lf 52232641470535) (lf 1139548161054703804) (lf 1135032463510175844)) (node (lf 130304812884109) (lf 140202699612375) (lf 3424567) (lf 1135030261869674524)))) (node (node (node (node (lf 1138823) (lf 1008923978502946900) (lf 1138823) (lf 1138823)) (lf 134702859460773) (lf 130307766132963) (lf 3285391)) (node (node (lf 1812111379) (lf 122056126218266) (lf 1812111379) (lf 1812111379)) (lf 139101174472877) (lf 16040943843) (lf 1026927928028200990)) (node (lf 1946329101) (lf 1810637) (lf 16980582645) (lf 963877535526600768)) (node (lf 8412526040113556504708) (lf 1794139) (lf 8389599297) (lf 1008892088638734360))) (node (node (node (lf 9463472261) (lf 8781641045777941495816) (lf 9463472261) (lf 9463472261)) (lf 8120639541) (lf 131407277777095) (lf 783709902542848024)) (node (node (lf 117110136316053) (lf 127554355527716) (lf 117110136316053) (lf 117110136316053)) (lf 12953575583) (lf 9298240007368015970476) (lf 1080971124227833896)) (node (lf 121508719730837) (lf 14966972615) (lf 16712106168) (lf 1035944475614822484)) (node (lf 92919941079177) (lf 1567320846287716380) (lf 3211535) (lf 7084360455804573614104))) (node (node (node (lf 13355901063) (lf 120955675049996) (lf 13355901063) (lf 13355901063)) (lf 4094124059) (lf 7047274537) (lf 711654512359882780)) (node (node (lf 1253401) (lf 127556637229126) (lf 1253401) (lf 1253401)) (lf 581699) (lf 131407411994799) (lf 1144021519279570988)) (node (lf 855771350710796430) (lf 14430134419) (lf 8389500989) (lf 126458870718566)) (node (lf 1417261) (lf 9298167940976408625308) (lf 3408169) (lf 1008893188418813980))) (node (node (node (lf 11611119757) (lf 8117261028144852451348) (lf 11611119757) (lf 11611119757)) (lf 35738221977645) (lf 136904835915945) (lf 1080971123422527516)) (node (lf 10404368998033204142098) (lf 1486246157188972610) (lf 16175194345) (lf 1026927929504596020)) (node (lf 124255955353763) (lf 122060220809414) (lf 2089087) (lf 1135033563021803622)) (node (lf 1433647) (lf 9371954918371161194702) (lf 3350935) (lf 7822284270745919422504))))) (node (node (node (node (node (lf 286725) (lf 9150611973642008690728) (lf 286725) (lf 286725)) (lf 130854635823270) (lf 15101313244) (lf 3277149)) (node (node (lf 1216014783430647814) (lf 1212436) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106115557187757) (lf 1117024664621465828) (lf 1144000076588236828)) (node (lf 8043618172539944263818) (lf 1679499) (lf 2007267) (lf 1144021519816441908)) (node (lf 55528894308389) (lf 712789) (lf 140204511707326) (lf 1135039060579942512))) (node (node (node (lf 1335435) (lf 9150666049822886068324) (lf 1335435) (lf 1335435)) (lf 466983) (lf 134706081079461) (lf 3449251)) (node (node (lf 14161240211) (lf 108861986488346) (lf 14161240211) (lf 14161240211)) (lf 139100905906333) (lf 62129722662957) (lf 878296496611885096)) (node (lf 6241624093) (lf 15906480269) (lf 16980549845) (lf 1080969473014235200)) (node (lf 6912598055) (lf 14832853203) (lf 3195139) (lf 7822131139562495524888))) (node (node (node (lf 11074183301) (lf 8781316788803793485836) (lf 11074183301) (lf 11074183301)) (lf 12416622761) (lf 1071984270166999206) (lf 123158389784600)) (node (node (lf 7822230220957683957892) (lf 1818718) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226783) (lf 62129856897071) (lf 878300894926897196)) (node (lf 990895282651873420) (lf 16040714383) (lf 16980599019) (lf 1135023667417153620)) (node (lf 128104447385737) (lf 139103053766813) (lf 3227925) (lf 9298023787849274884120))) (node (node (node (lf 11342651529) (lf 120955675049996) (lf 11342651529) (lf 11342651529)) (lf 137451705696443) (lf 66527500738601) (lf 878300893853155356)) (node (node (lf 101715094446217) (lf 130856648556636) (lf 101715094446217) (lf 101715094446217)) (lf 6912925767) (lf 9372026984762366017710) (lf 123158389964846)) (node (lf 8191210140077751713934) (lf 134155184283858) (lf 139105067180221) (lf 138553498624124)) (node (lf 7315365933) (lf 140202833862875) (lf 3309867) (lf 8855193845887406506012)))) (node (node (node (node (lf 548883) (lf 8855301948771138011194) (lf 548883) (lf 548883)) (lf 1482805) (lf 15772475619) (lf 3318163)) (node (node (lf 13892837519) (lf 108861583835156) (lf 13892837519) (lf 13892837519)) (lf 139100906021045) (lf 1925227) (lf 878300893987373086)) (node (lf 1946378261) (lf 1695883) (lf 1859795) (lf 123158390063162)) (node (lf 99517413499043) (lf 712729) (lf 8523849849) (lf 1135043458626453624))) (node (node (node (lf 1597603) (lf 9372081032898448162936) (lf 1597603) (lf 1597603)) (lf 1515671) (lf 1099008066820260004) (lf 3473789)) (node (node (lf 46732801155093) (lf 8781641055673546145818) (lf 46732801155093) (lf 46732801155093)) (lf 9298010295745849426076) (lf 139104396091627) (lf 878307491728326696)) (node (lf 103914386186389) (lf 7449862223) (lf 16443416757) (lf 1135012668542779456)) (node (lf 15503581351) (lf 16846151899) (lf 3178765) (lf 7895981166252251250712))) (node (node (node (lf 4764852231) (lf 8117261023746805940236) (lf 4764852231) (lf 4764852231)) (lf 12953526425) (lf 62129454243941) (lf 1080971123154092056)) (node (node (lf 10671562903) (lf 130856648556636) (lf 10671562903) (lf 10671562903)) (lf 532541) (lf 140203907735787) (lf 123158389948460)) (node (lf 6375596059) (lf 1843405) (lf 17114816699) (lf 1035945575126450262)) (node (lf 1044928033423917192) (lf 139103322218653) (lf 3293467) (lf 9371900836136794882072))) (node (node (node (lf 1269899) (lf 84671925010446) (lf 1269899) (lf 1269899)) (lf 1548349) (lf 7584161833) (lf 954848892238331932)) (node (lf 101165338640520) (lf 963883583311200390) (lf 9372022478413690945710) (lf 1135002772938129454)) (node (lf 4362313753) (lf 134155184283796) (lf 139104664395965) (lf 1035953271707844708)) (node (lf 103915460010125) (lf 140202833862863) (lf 3391797) (lf 8855301932278463594524)))) (node (node (node (node (lf 1204357) (lf 9298276011418640646208) (lf 1204357) (lf 1204357)) (lf 103916265447573) (lf 13134604257418583777378) (lf 3408231)) (node (node (lf 1155209) (lf 90170288537626) (lf 1155209) (lf 1155209)) (lf 106115557138605) (lf 16040960235) (lf 954870333990141982)) (node (lf 51129237069845) (lf 1794187) (lf 8389566565) (lf 954868683447631936)) (node (lf 8412526040113757855906) (lf 8120868889) (lf 8523817025) (lf 1144052856904466556))) (node (node (node (lf 1409392645) (lf 122054918258696) (lf 1409392645) (lf 1409392645)) (lf 104465954029718) (lf 13208364209916567371814) (lf 702645114081869848)) (node (node (lf 86321931657349) (lf 103365099356196) (lf 86321931657349) (lf 86321931657349)) (lf 8523341855) (lf 9298240007368016167116) (lf 123158389915688)) (node (lf 121508719730843) (lf 1827023) (lf 991337) (lf 123159530528852)) (node (lf 89464347826474012186542088) (lf 1810525) (lf 3293453) (lf 9297933715856727310360))) (node (node (node (lf 10134610055) (lf 90169349013516) (lf 10134610055) (lf 10134610055)) (lf 16711622809) (lf 62129454243881) (lf 1135014318682636312)) (node (node (lf 10671546503) (lf 129754989428796) (lf 10671546503) (lf 10671546503)) (lf 12953567416) (lf 140203907735759) (lf 1116999921515298860)) (node (lf 122606218076303) (lf 14430150867) (lf 2072701) (lf 1135024763170685014)) (node (lf 1342130966965370924) (lf 9298167940976811344028) (lf 3277089) (lf 9150666008041444212760))) (node (node (node (lf 147337511141389) (lf 130851414065166) (lf 147337511141389) (lf 147337511141389)) (lf 33539064504365) (lf 128108608659625) (lf 123158389817372)) (node (lf 32437673615379) (lf 860169) (lf 7584194665) (lf 878307492533633076)) (node (lf 1335331) (lf 122609976631495) (lf 1139548161054572732) (lf 1144039662764933220)) (node (lf 103365704188044) (lf 122610245099679) (lf 3359035) (lf 1144037461124431900)))) (node (node (node (node (lf 1204359) (lf 1117015867118256212) (lf 1204359) (lf 1204359)) (lf 1098981675520925860) (lf 130307497681061) (lf 3342703)) (node (node (lf 10134659219) (lf 130852219371546) (lf 10134659219) (lf 10134659219)) (lf 139101174472861) (lf 16846282987) (lf 1080950781316562974)) (node (lf 4093878293) (lf 1941709) (lf 16712114405) (lf 123158188351552)) (node (lf 8412526040113757855876) (lf 6376104027) (lf 8389533761) (lf 8855139800492854706200))) (node (node (node (lf 10000343173) (lf 5682236762817187397644) (lf 10000343173) (lf 10000343173)) (lf 4362543145) (lf 128108608413863) (lf 878300893584719896)) (node (node (lf 6641530511650192507012) (lf 129753378816036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 17114341567) (lf 9298226494919463764140) (lf 1116999921246863400)) (node (lf 121508719730829) (lf 16040714439) (lf 16712007864) (lf 1080980471888609364)) (node (lf 128104447402149) (lf 1567320846287667228) (lf 3260687) (lf 7822257240352062128152))) (node (node (node (lf 13356032135) (lf 129751768203276) (lf 13356032135) (lf 13356032135)) (lf 11585104751533025091610) (lf 66528037642341) (lf 878288799225069596)) (node (node (lf 1677893641) (lf 129755660517446) (lf 1677893641) (lf 1677893641)) (lf 1630403) (lf 140203773485231) (lf 837765197531136046)) (node (lf 999886538786652302) (lf 1744981) (lf 8389369917) (lf 126458871177318)) (node (lf 4094009381) (lf 1826911) (lf 3457321) (lf 8855148809891132719132))) (node (node (node (lf 13758734477) (lf 8191048004439824875540) (lf 13758734477) (lf 13758734477)) (lf 35738221977629) (lf 136905372803301) (lf 1116978478823964700)) (node (lf 10404369013426501156891) (lf 1695949) (lf 16175177961) (lf 1035935128759353396)) (node (lf 1351717) (lf 122060220809366) (lf 14093884496544365527102) (lf 1144040762276560998)) (node (lf 7449468943) (lf 8265145767599913156766) (lf 3162443) (lf 7896071247040891846696))))) (node (node (node (node (node (lf 155655) (lf 9150620980841263448104) (lf 155655) (lf 155655)) (lf 130853629116558) (lf 6913040483) (lf 3293533)) (node (node (lf 1216014783430770703) (lf 108861583835156) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 106115557187741) (lf 1080992019110461608) (lf 1144021518205829148)) (node (lf 8043618171440365453450) (lf 1695939) (lf 2007251) (lf 878307492936286266)) (node (lf 55528894341157) (lf 8120885333) (lf 140204511576254) (lf 1144046256076603504))) (node (node (node (lf 1597579) (lf 9298276037806919712880) (lf 1597579) (lf 1597579)) (lf 1396149973103722518) (lf 1099008067021611234) (lf 3187075)) (node (node (lf 1220629) (lf 120956614574106) (lf 1220629) (lf 1220629)) (lf 7084401006900703232156) (lf 68726792429613) (lf 878297596123529256)) (node (lf 51129237020685) (lf 6375989319) (lf 16980549813) (lf 1080971125838446656)) (node (lf 11745435815) (lf 16846135515) (lf 3318163) (lf 6420241640352802766872))) (node (node (node (lf 1105927) (lf 84671790792716) (lf 1105927) (lf 1105927)) (lf 12416622745) (lf 1044962122311188646) (lf 1026927927625547800)) (node (node (lf 7822230220957885309060) (lf 1900648) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 17114325167) (lf 69826438291503) (lf 878304193461829676)) (node (lf 990895282651824268) (lf 16175079631) (lf 16980598971) (lf 1144030866671910996)) (node (lf 128105521160329) (lf 139103322218709) (lf 3162395) (lf 1008922874964770840))) (node (node (node (lf 756688309476966532) (lf 130851279847436) (lf 756688309476966532) (lf 756688309476966532)) (lf 1126004373065261210) (lf 7047258153) (lf 878304192388087836)) (node (node (lf 828746454143238280) (lf 127558247841886) (lf 828746454143238280) (lf 828746454143238280)) (lf 6912794631) (lf 8855513644349823500462) (lf 1035935128356700206)) (node (lf 2080612377) (lf 120960574963860) (lf 139105067049149) (lf 138553499082876)) (node (lf 7315234829) (lf 123710025195679) (lf 3326251) (lf 7084360458003596869660)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150666030031676768320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11363716799950966136868) (lf 15504007331) (lf 3342687)) (node (node (lf 7600842271574514024582) (lf 120956211920916) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 103916399599773) (lf 7449976939) (lf 837756401438113822)) (node (lf 1946378253) (lf 1794243) (lf 137455329886418) (lf 1116999922454822970)) (node (lf 99517413531813) (lf 8120885273) (lf 8523849841) (lf 1144050654123114616))) (node (node (node (lf 7158066364012550996100) (lf 81372987424776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1564839) (lf 1099008067021611172) (lf 3383707)) (node (node (lf 46732801187861) (lf 8781650062872800903194) (lf 46732801187861) (lf 46732801187861)) (lf 4362592315) (lf 139104396091621) (lf 954870334661230632)) (node (lf 121506572230805) (lf 6375989263) (lf 9298276040562678857908) (lf 1135014321366990912)) (node (lf 1384489) (lf 14967070875) (lf 3195149) (lf 1008900884731887640))) (node (node (node (lf 10134560903) (lf 8191048000041778364428) (lf 10134560903) (lf 10134560903)) (lf 16711688377) (lf 66527500755045) (lf 1116976279800709144)) (node (node (lf 14429659287) (lf 108864268189756) (lf 14429659287) (lf 14429659287)) (lf 532537) (lf 132507192090799) (lf 1026927928967725100)) (node (lf 6375596047) (lf 1974477) (lf 16846250171) (lf 1080981567642140758)) (node (lf 1044936279962452104) (lf 139103053717661) (lf 3326235) (lf 1008923974476415000))) (node (node (node (lf 1155085) (lf 1163278) (lf 1155085) (lf 1155085)) (lf 35738222026805) (lf 8121032745) (lf 954870333855924252)) (node (lf 101165338624136) (lf 1035941177349128326) (lf 1974385) (lf 1135014320159031342)) (node (lf 158331687895064) (lf 1761367) (lf 139104127525053) (lf 1080989267981631588)) (node (lf 130304812884133) (lf 123710025097375) (lf 3473717) (lf 9150449837458353291292)))) (node (node (node (node (lf 1335429) (lf 9372062987713613070400) (lf 1335429) (lf 1335429)) (lf 101716973625493) (lf 107598678076773038304280612) (lf 3260781)) (node (node (lf 9530605704) (lf 1261594) (lf 9530605704) (lf 9530605704)) (lf 106115557138589) (lf 15906726115) (lf 963857191004717086)) (node (lf 51129237069837) (lf 1925259) (lf 8389566517) (lf 954870336271843392)) (node (lf 8412490009117514285188) (lf 991257) (lf 8523751489) (lf 7084252369413516525592))) (node (node (node (lf 2483134469) (lf 108860778528776) (lf 2483134469) (lf 2483134469)) (lf 1515577) (lf 131407277777123) (lf 878287699444989976)) (node (node (lf 99516339658901) (lf 108862657576996) (lf 99516339658901) (lf 99516339658901)) (lf 12953575611) (lf 9298240007368016167084) (lf 1026927928699289640)) (node (lf 103914386137229) (lf 1958095) (lf 16712106216) (lf 123159530987604)) (node (lf 10920940896786378440712) (lf 68725718556701) (lf 3326221) (lf 7084333434206809341976))) (node (node (node (lf 11208351879) (lf 90169349013516) (lf 11208351879) (lf 11208351879)) (lf 9150449853405299277976) (lf 8121032807) (lf 1143997877564981272)) (node (node (lf 14429708439) (lf 130854501072956) (lf 14429708439) (lf 14429708439)) (lf 12953551032) (lf 140203907735727) (lf 1135001673426501676)) (node (lf 122608365592731) (lf 14698586323) (lf 8389615725) (lf 1135024766928781398)) (node (lf 1342130966965354530) (lf 9298167940976811278492) (lf 3227941) (lf 7084261378811794538524))) (node (node (node (lf 1206988891270258692) (lf 84672327663636) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 33539064504349) (lf 136905372803303) (lf 1026927927893983260)) (node (lf 50031738740763) (lf 745551) (lf 132507192107241) (lf 123157383045172)) (node (lf 303139) (lf 118211661586583) (lf 1139548160517701820) (lf 1080990367493259366)) (node (lf 129753983254668) (lf 140202699612319) (lf 3391803) (lf 8855464061865049227292)))) (node (node (node (node (lf 1335431) (lf 1117015867252473942) (lf 1335431) (lf 1335431)) (lf 1098981675520925844) (lf 134706081112293) (lf 3482023)) (node (node (lf 10403094675) (lf 103364428267546) (lf 10403094675) (lf 10403094675)) (lf 103915996946589) (lf 1941613) (lf 1116979578335592478)) (node (lf 6241361941) (lf 1679501) (lf 16712114389) (lf 123158390112320)) (node (lf 1368103) (lf 6241869851) (lf 8121098305) (lf 9371648634557661675544))) (node (node (node (lf 11074084997) (lf 81373255860236) (lf 11074084997) (lf 11074084997)) (lf 4362543129) (lf 131407143526599) (lf 864774700667502616)) (node (node (lf 7822122132367603810436) (lf 1540156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819325103) (lf 9298240007367613317292) (lf 1135014319756378152)) (node (lf 846763051944411276) (lf 13893165199) (lf 8389615675) (lf 1117009265149542484)) (node (lf 128104447402121) (lf 123709890978005) (lf 3326223) (lf 7822284261949826400280))) (node (node (node (lf 1122313) (lf 103363488743436) (lf 1122313) (lf 1122313)) (lf 105016045559963) (lf 7584161893) (lf 878294296783290396)) (node (node (lf 204821) (lf 130855172161606) (lf 204821) (lf 204821)) (lf 1728707) (lf 140203773452463) (lf 878304193596047406)) (node (lf 999903581552459926) (lf 6241820693) (lf 68726792364093) (lf 131956429316208)) (node (lf 3020201997) (lf 12913148743045081579550) (lf 3162411) (lf 9297870667660967264284))) (node (node (node (lf 7527046286980775231620) (lf 8559982885914686996500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 68723839311925) (lf 132506789388457) (lf 1116999920441557020)) (node (lf 10404369013426366930962) (lf 1679555) (lf 132507124990184) (lf 1080971125033140276)) (node (lf 55528894275619) (lf 118211594469526) (lf 140204578824415) (lf 1117024658312331376)) (node (lf 11142328850567594819598) (lf 9371954918371161129118) (lf 3342667) (lf 9150449844055423057960))))))
set_option maxRecDepth 524288 in
private def p15862 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd440b588ff033e1e1c2ca877e833f165c108416b91ea1e0a0b2c0b912d201b4035815d014e0094396873102ca18fc066840302d603aa0b2c0b900da01ac0ae83eb02c905a6036806b12a902e6053802500da01a405c81690e5a1a44398889b080602dc334814102d701a4035809706a21c942c9872902c206da0b4c02502d205ac0cf87930cae0d440b087870423167c3c7419f8b2a165c1a8864b0f0605843bf41698d46165c4b540b9814e0c541868972814f029c182830d017224e41a940b981721b74012819f02d224f4329416981721b740cf889900d201ac04b80a702d22504480869e82d301b4034816b02d2226c32586350806167c0a0864f036f258c4a1419f81721b7431f869111360fa40b2c38d0e31032644d86a08173032449c80a7004a02e4350893f11361e2c1f482550a761d5428f83850e8502e60648939014e058405c89410d3d02e60b280c9014e05a444d83e9080602e43a9859f0e9d02e60368069071619f40a080b9070a1cfa0b2c0c91272009403680690e5a1a4444d83e902c21c642018729070e02dc38a866901720502064c953014f029c1a886dd02ca25da053c351126609ac0128069004e006c186806b0eca1c742a182af059e0b3404b806500be1acc0cf81610ec211bc0db85d90c5e17c411380c90a66029c1c5839101d61d2439a82290a4a0d54287820906fe10fc17740a7814e11bc0db85db0c5617b410883910dee02ec39a416184aa23fa012c315060a1554012864312a619cc38e81610b360f443b0896d122119ce321824d05aa0af44ba464392c200944bc81650dba09ac321870b0d32059c33982d312760a643654979804a25de3a4838d0c8525864ba8025062a01b4186806b0dba05744b483fb01ae0c14013801b061a082c4b0853d0a0e0dfc177847706a51b7638e86dd0c852596241896492eb009418a830d12ba25ce1ff897191361a62012c02512e2052c036889692e301ac437496f8496093444cc0690026006c035869d80ce025a012c96f004a1a441a8869d0b1e1664351869f108f0af412782d4816f01b403480b7108e048c44c496f92d201b4035815d127200942aa895d0e6223d42c687250e52100c29e896d89fa21524b4c06d00d608b4114815a92bb01b4035895c804b16742c8802512720d443c340258b3a00944b540b7821e044c42d402582d205ac4b482cb0aaa0c5c182806d00d20094009806b0b3a16442cd809706a219e4325877f0f0e05140a0806504aa09ac05b853b0552147425a819903ed25a6201896912da226e036806b12de21c644d814b10e125be036806b10db05340a7886c92db16744b5c3510d3925a6036806b080605720b0c2cb02c201a40358761012e259e28f853b04aa258a4b2c2530a71258e009801b0a3e14ec12980668dc70e840a880fa8d971b8c0e886ca92c314ec105495f813603ea49dc2b91275257615d82d5045a056a4adc0fb12b323e42d6495786aa0dfa4aac2c5040608cc0ad4953860a0c341a945f58c5e17d236ec16b0d310abe15782b10db925460d382030452072a495c47f125511e623c894f8352111a342c67d0b261a124a6c841021e21e2440c10f1101252e20d850e9293094c48d494787d2161c1188382928b120429c49358a4612bc2b8487d85760b52435c2530a36120c29c4769858e139a3adc2bd05a1082e3b48760833f01ac0cf81a303421d6c10586e28ed324d43b4426b858609aa421c06d00d221ac421810f10f921ae036806b029e05344354919879a01b40348918928701b40348023002602fc06182a302892506348859f0d3924fe49f859b0b321c9249fc7830b3e1cb249ec16b12721a82105c4d1058e082a2eec61f0bb924ee03582d50456080a49cc06d00d60fc40ae426b80da1534135493380d624ca49bc5230ae924d62ca871c9267135c10349318a8615ca0b0c7650b361c720aec15d04620582497c16f125b16bc31485d29257148c2578427125314242b8416585920592493c5270ae9249615e82d482cb01b403580d702c9248e28e891f045614e2490c521049214e248fc40b088d24762a685869237146c29c4919853a051247ac8f50b3a163c39848f58e5a165c3c9416587f20592459c54d0a1d21564648559118520a60ef81e110b9209e2a688f48fff22cc3fec1e710a908262a18584840f081c11782088ff70d541b445798752040a2bbc5790a0615da217c54704d110a60d5840f08890b5e3ff87fd070e1fea077c4290a0a10ba074c0ef045a03a2169c2d704520b4a407c80f104e164441446258a52109a2f9c2bd0b0d17a6127853c83ff07fc11385e90c4a17ca48bc2dd05dd0db6129853c86cf0d9c283836c922b140c2858364839f033c07641cd839a08ac0e7490f921e1f4a489c0bb06d1244612a853c921f1f3c1c387c6921b147429b46058b66179630d86048b4f169c2f2490b8756143a484c4f9092a12e22f0c6290bc1241e04285d78bae1782482c3af0631062e01b818b00e5240e27e84b89203094c47fc51b0a7523f612682d48bbf177c31385ac816b0b242a180b491f716b42dcc6270b7123e631385c691ef17242ebc6290b75062e0c585b10c46175a05ac3f10b0d02ce05980b5005d23d6161826a84cf0b0c2a6826691e70d1404748f189be23be0d6844883f301ec0fc48ed819e0df2475c4070869) (q (ReplayFast.packedGroup 6 0x9842ec497986a60fa43514977873e044c07d4961824a0e740ce490f824201da47bc54912c1202e06b837c8f7f256403843b9877201d2073c06504a2039a3ddc265020d168e2d187bb015602a440547bb8f761e5a339c2dd0ce51eee3dd80af0f7d209602c833f05d91a8e19e86a28fcf033c1bf40ed846208a407645d98bb2041a2d1c7970fce02b43f4404b8096168a40fc3c70a4a15c240ec3f105921622385c323027a01fa309c8f90b720cbc30946e38836195a0a8c1510dc616ec001870a8f9f20743e78397103d20761c5838d0fa5206e02d89169013011405e46e382a223dc3714803921e200c40f83891039200e1ca838f103511a6234880308da117c402480388d22024233882488d311a42378463100525d60278066877318141dc4973873e0eea1edc05305d90f561ea830107b5085607282150179170624881d6824f00d4093807085ef0374086809b016217042dc88f905ed12fe0c9819708fa248225bc4b7060612fa4b8c3af020925be02981b692db150c2b8425d8a8209724b5c2c709ae08224b1c5030a0e0fa41be82310b0d25860b5858492bf125425d495d8a86161a4adc4fd12ab0c741a9494b87460d0418c4945806e07a403941d584b207524a1c495096925062ee85ee909b2134342493f813215e249ec041027201fa49dc3af127304ac34249338062248e0918070923b0ea4083400f82ee003a2d4c09b073e16a248cc14b0105244e1a183fc920b0ebc0b148fb892a13a2144c15505110236184808d0d0923d6132854f063123ce026832b010506ae07081aa91a312440e948a1820e1c94081489b8ab20ef2430c233040915161eb83d30a4a1514287454d81361d52161c54d05861612426c2c1020d2126483864a8f271b5c39885bf0c110bde02482f6881f052c31541ab80921cfa0bdc1ab081e05ea10fc247043d1e3e1b084968f170e240b7478786b60dfa3c1c12f0eff027c08347658632041c2a782648ec30e8c1e84755829a0e8407d47538926074a3a7c05500ae08d23a4c61f0801171e1cf814b01f6171c0b74227873e052c11380fa8be30d7c2f847438bae021a38cc2dd0e311cfe0a787310e6b05bc17785bc8e630cbc39842f782960bdc0414731829e020a396c04d0656052c087808311f601c22b4c3210ad20d8c1ec46a1892a01b435047258582172a38ec32503e2010c03f4719892a19ca063c521018d05461978151010d14b605e852d017d125e24c84970a1d1a6605e80bf0a5a0872111c52b0445192e24981770d31031e124853a80a3014410f40c1818e005406046018762143a20bc6150c02105a2b1c5690ac6195c325850e8e230afc2e5464f8c9e01c2385c5af00ed18362da85ad0b4e16e430646f78b7616bc03a46ed883e252a2efc5df03a51b761aa837c8daf0e741dc46cb8a4a15d2068c0d101aa00ba113c2270b7a020a044c0890bae074a359c17703a51a8e21d82ea8d430d0448245a9892205dc053c5a9014d1a660fe81d28d1f0be41dd468b91f20e7c07d800d05f51a261af83bc8d0b027c081462b8092020a314c33d05d9189e19f8059011d188e1ff861f8a9a0b0c132461382a21b8c00380828c2301640db460d810a00240e945d5868217522fdc52d122506de19e81b68b5317ec2d445e78bf6179a2e7c5fb0b9d16fe2fd85be801f18a4007460b8c3e184a280c62b0a01180631586108bef18ac2fb45f98c1a17e22fec6230c010bee31382fa8b47189c2d145a58c4e182a17dc5fd05f5003e2d2800e8b5316a400745a38b46003a0b2c35b02c91a06129894488e711cc491457980da15e2082c06d020904060368100820f01b4083410980da0422175c2dd05d519e603588f2811f01ac047410380da040a03fc06900fd0bb616e82ec8ce70cf418c4657874e195a028c045032d013e0278051046906762af83ba832b067400b81948caf0e9428745cd8b4e17322e4c6290b91194e329884902262182329c10f02462282327c5ab0b5f18a42d7464b85be0c62321c55911a10a2603682888c7f0e8c1e946358a96161a317c5cb07ad18860908111024a2132280c6210a01186e1c787ea8c330534301c0e102dd17fe01083188b8718a42e141738b660bbc0b945f181be02c22f6c4fb06a5171631185c48bb7069c10245c78b8e189c2e845d980560c622eac58107fd172e2a382648b6f0b84287453381c205ca17bc2f712bd0c362fd85b685df186c2ea42cf8c52180a157c12507750a2e036809f0af10a2604f83af020509ae087819f0136256a113c61b0b9508460298916841706b410241d18c1a186425441b78876245a0cfc035023601c20c6c60d0c3105ae26a84cd06310596069837c81930b0c48e40b98516087c10e8263008a063404f802e816f24fc394878b0b3a1dfa053c5ff05f500960538025017224641a880c91136100c4b780b705aa23fc33c82bd0d09032601280a705a60a2414d893b12ba1a2c34481d10d1d02e6053806d00d602e40ae8970817301a40358097062a004c00d830d12ba05941ff4025817200940538317061a0d4449d896f124a13a2012c0c900d6029c01282070dda02e420182d3016e1a0414c82870dae07443884165924a0934125806681930094036806b02ba032205cc0250ec9029e01281650eca029c05c896902ca23fc1054165817225a4053802502ca) (ReplayFast.packedGroup 6 0xc9e2088461064d114622b845108ce118c40344578b7e115c22d88048b7f20042378822898b2414080446188ca117435d43278d7a1e04230877084a3131419340e784a2039c03285be85f7052c30982fa905b23e42e884c889bb0c4c20084dd105926ce2ac89b08163053c39f80b1099114de29b890d0a3612d20b9c933024605ca0c7c18f043926962a48582933b104c47049398a06142421643818a1a14141b242e985ba0ccc18c40d982ca00bc17480d90701182623381851175091609b8244839308bc11481c881ff03fc30448f5875e24e41ce8157031a23d2311c3af134a1a14311484d8a922342325c1e10c9520a60a784c890270cd41a947bf81361efa2d4c04d0b51091619281f313390876122821c901f0ce41a947ff90521ffa347c793101e1a3c40947938af61e4a3c3c09f1099034e06987868c5f0e8c317476580da1d922a2c3130a891a2e04f884d009d045e08b833102961a2c2d689230002000c11341f183e212e24bbc769040524a627187690c6915e60f389c080b7016c05182ed01ae15e2175c2eb10361b72118c231040513d646484f5118d24564bb819691a3135c416c2c70b0920ae291892908592056347880f0f771a3c3dd4793902a203c3478792902b164c2cb858f10291eee2ce882c8d1f167c2ca868e8f27164c2c688108d1f166c4154679823e1cfa26dc4db035a277a186c6d702461e4c3048001061a248a130c3b304c1175e27c8954895726cc4b841d98bae07620ddc15507fd06d60188076831b04c40214179829623ca072c0750b6a16cc0c685e50d1e12aa05dc20f128206d2027c367013e03940368915007e013c33c80bb01c608d40dd8179033200bc29485b68cf30d9c04f89150a5a26d41b283570f7517fe02282190335179e46885ba87db0fb41f283188b9f147c29d40ff8b9e179c07f434580d60d142ff867893c31254190894a901307cc4cb400d821e00323aac121021e227a17dc5d102dd003647c82fb001a1d52130c09f04c220224efc40d0889277608f88648dc7107c37149db86120f62039c1e700e527660aa808e92270ebc0aa891293af096408449ad935a023a4eac3af02aa040a4e9c155134926fe1cf8113137d1ff60f087fc93a31b140c286ce92f3078c0ef88b48b9b1734420803910ad173601b8035110503e62e680f890c70b8417f8311097625e425c46998222218a2b6c0cd0d31159e2b3856c85f3093407540fd81f203f400582f903ad24164828106939f0a7c0614233846608ac07549cd8a3615d207fc0ff0016075a4e5c31307b118fe201863e939315bc19084bc938f0af427442c18582058a342c12d0d09271647f853b0a3e0f62392c28b0f061c944db4999866a2662014c1350af1005e01480170189270e0638198938307f4306c60d00e526fe2ac83ba936b08644da49b7825e26da3b0c31b08061d824dec10f02dd26be1d789ae8f7f043c3df810f0ea9095e291842c8427084c12b42fb865a0bea3bfc0a106c910d61b7814907bd105e15c82d084d30af42c442478a9e09a20e7c165018a02fc12381ce873b04ac3bf4327880e105c21a4217873a0c9a072c0e5042d25de14f819890c308c443048d18bc223420e0c00312ed027601e80e3013a02fa0ddc1c1037608d24ddc25903b126e61b1850e901304b40834217842e202215fc49103c21aca102c2bf040925fe191897e936f0ea41ec49b5813e04b440449a5875e2692082c1350209265609589948f070ea43c14171859a05c243dc11b021e048c43d49b3828e26940a249b1873e045c1dd49af82aa19e44d6c01d021126ae1aa83648ea705dc3a946d782461b5a17dc3a105f526a604f812d008a08640624601876618024d3c019005a064a4d2c09f02110cfe02c833f122d26462818509085525e6291842a86ef034c1bb490f866625e2113c113044d171e08985c68e8707f43a140fb822e03ea17bc031121d0ace01982f6842b00f410a423b8476264212ec2b304b905661a18159058e023a49ec3231279260619189808d03147434049878642261a028c05103291816066816287bf0e741ef4377819e0ddc30247698ed2138a145c12f0515170e1d4813507b102c600385d30b8602c2317c31b080618ba193c371064e0f7a4d1c2550a7526861e083188e63012439845b785be16da2f6c3370bd91536086854c933f147c29b4083829e0cbc1ce8082933b010403f499b823606aa4ccc40306a513ae1aa837a89cb13ac18584e4932f0c9403f4995813e0402270c4dd09c20c62329c06d00d21886310865283630adc16a41a1834206c24c9c48306d92646289820e843b149c10e498f8a3614da4c6c2c70b11262e15f84e892b3031c1b681988b5300e42d4474386621d0c32540fb873e03ec4ac807493130924290821c930f15bc25d475b849e1d6a1edc33307b5020e04183de930b0a641694983824601d24c0c13d008525fe099807e8adb15b4287497b87460cd44bd497d84be08120e1c2130386064a4bdc40307fd18760bb81d68087010c30e464f862213b230ec1ed00fd16fe11981c88993037c0b741d3892605dc0ef84c90b7e074a307c311005d18162968365017d16fe2f3861c84230ccc10842b18c9e018a041c60f0b7e020a0ffc2b103fd0a26096828881f7045c07d44258c0a01d220ec425083a143a2ecc06d0766))) (q (q (ReplayFast.packedGroup 6 0x1c82226c1a705ba112c1708191083a113423784f90885113620e81a70322112c226877913421dec35c858d049624943be444d85c20b7422182e105ba253c26886bd0d7e1634360441d88960b8416e841d088e08ac29e44338d7e1644360441d889624840d38191005a006437e841d096212bc4a4851b0aca065c36886b90c6a06044f48722883b112c0c8877b083a1df42c885e90e4510760c8844b05be0b743ae8911133e192439d83890e9a0c9e1f4837a834f112c18882ff0a6e069c225819105c20b74219894d0b2615944e7844d129e0c9c20e8720889b1de422e876c8867112c0d384f31196072c0c882e105ba0b54115824b088e11ac3bc41cb86220b8418382dd08ad069e225819105c20b743bb894f088e08ac1178539064e107416a8726832327944f88455089a112c4f289f108aa11642188311060e1bac22984330e561dc43b484e704960b440d387cf0322072a375c9e513e2115429a878088b31bac22c878088ab112c29c89ef049e1c9c22a86ac93e32794225831105fe14dc4f2841d089b113c2268780883b0b2c29a841c93df094c29c441d88960b7c3c0894d0ee2164c259841c93db150c2db49eb8e56113c3904249847209224f4c27b1169279e056888293cb13e4219497992f221624f1c3570dc110ce16e88cb086623024eec9c10d7d11be237877893b71e043bb845988b21aea29cc31105fe246c29c851d0969273e18882ff05c2009c18385630a8624da4d0c9a10ef52706356859b0d7926863bc859b0e452676493898912d3150c2c9494d90021e143c0859b0e4d2506341867b1213166433f48f78a8622ee2c987890b2a1e022c9c5930b2e167c3c848999132165c2ce879491331e242c8878490c7018432645938e66164c395480b80c21952400c8010e5e166439548018b3e16743c6441d90c6150c20e47cf86220bfc2b2880a8eff092c3fb469b861e1a6a3a7c6ed09691bae22984550d7911ae23586b8885f10840fa41f189fa07c2140c07b0e0e19ac34e8277031e1bd213ac30f005619ac140842f0e5d09c613886c904ea1bd2138c27104de1b120f8c31105fe10840f8469d8cd61c1c13c872e802f04ec00b469b8056040c14781088cef03043bf80bc8ce7110c31ec3370a43238c48f84e2899b0eb420e4457845e111c3b44451818627044c443f98a86146c2b943f78a3a109a1abc6ef0b361baa0ddc3af068606ea1a5c35706c90d1628b8181041e25040d042518a320694128426980f607da0f6c3a307ad057e3a7808e80fb057c15e82d3053226741a281f303da01f403482bd05aa093c11688fd06a20d2c13483f70b0a142c2a5854913410fde15e88fd05aa08b4125824f00d20d4413483f707e61f3a1fbc4fb09a20d440b580ef08a222ec1c183f70d1a059c31e43f78d6a061434d81670c8d0e0e32f8665030a19da134c5210be609a428585490ce60e0c3e74345857a0b54125815f11fa0d3c44c83f70a4217cc134854909ae05ac1a2802100321a721fbc2bd11fa057c16a822d0496093c1a7889907ee0fcc1a887ce87ef0fdc18888f687ef0d441a583fd06c20b7c174837e82bf0b4c14c8285057a0b54116896907f213340af8457121200ac1fb836082bf0fe426b82bd05aa25a411688fd05a60a6c14c8285133a057c2c383f707e226bc1a7880089ab253408d84d4900305ac1eb802b003202f433a857f8fe6223c08688a689ab0434425415f89aa13342bf89db02bd0fe615e82d5049e23f4169829b053226741348585103a273c1fb83f90a0600ac00c80bd1002200a4edc34f0bb1273e2a4854b057a0b544b4836104d126861fe831905ba0dfa27fc48909fd108e2db842313412676121829505a1238e27181ad09d122a6471899d11710b6e44b82db110913162b784c48bff06dc3518011039d13164c385690989005e10c80170bfd229645282f111512186430837c92ab13f4199895492070c7448149cb845a08a40b149c1939e02fa4dac13700852686121824b0331266618882ff03e6159425d442f914210ba2ffc1ef0bfd245e29283648acb15942b585b6901713e425d41df83be1d0a1fac3f51015242615d8162920b125418e84f90a6d23e61d7810286c30cd41a7831881430284022813b04320d8406248d5866a0eac18c4347868e0f5a43dc31d09fa107c43d84ba8ad30c4c2b4878e91470c74484405d80ba110448b42eb88760baa43dc5650a1d0f2e1e589a08c6b093c29c4521857a18d2124c51704fe083a028c2490a4201444c448658a3e268a110c5210492088242ec0bf018608640a2435386660d4a428c3c706c9210604d85c6903307f401b81df0c1920563c988151031208e18d8998900f068c05d45a98962163439742db85b60cac2d440d787f20b2406b85870a160e0a402c1e710b1200616f82ff07ae0daa276c7f7124a13fc19b84ec898b13144c347f785720b52307c60f13ba210208ac87b1096219408a88408feb156442e47f38226047c43c460f8246046c4474317862e183a3f8c305062a0f623f2c2ff062212f2327c3070c9d1f8e3f1846d0fed117e22f84670fc91a6619284b485fb0bf44ed4643863e01fa1ffc2fd06020ffa2dfc7f10fe616343fa45798662123c2bc44c58606272a230c4610d322142230c10f0242228a22dc45b0c86235222dc55d0ab6238a22bc4c502b5) (ReplayFast.packedGroup 6 0x10c0e582d3005a006413d81c30daa0b2c36c858d0db6234449c848885970b8400c82df00560e3210dc02700860b4c01083070436023c15d82d5070e0b2a1c6c29d0ace198405e860e870f0c44187802d00320a1414d807d0aa6108c0fb421b804e010c0e582d304360ca614d807d052f0d440f8421b84f61b0c27d81bc8397093c3fb804308ee0084183892505aa193c15d808f06a206f437240c987e203220d8c2e105ba110a021c2d3004e0c441708021060e0b740218299053a0a5c27a81b1129e092c16a87f709da072a0d8c0270362269c464821b05021a9425386b6850309c4458421b8d7e1dcc304870283630b84016801901de109c10d81928087010c463802700420c1c27a81b106520e1c16a87f703970aec0e582810dd10e1e17082dd0456092c22389da8653010c17f801900fe009c165c8c906a2201436641b19242093c48d81b10559010e01384f500860b1e33d83510ce9010e01384f500560c3c142810705360a5446382ff00320b1c1a887850dfe0b2c05e864d09aa02a40218883112203bc209876e8597244447e8781057a16343c442c780560c3c142810705360a5417f801907ae15fc05e80c510ca23f415e81f084f720144644251817a0da2112c35107ad07c63b1876b0b1a1d9a0dcc3510e3d06ce17082dd09a623ba0c8c641043a019c0308836831f03cc44f402783220c4417f88c703e2009c1944051837208940d9402783e2063c02881af06220bfc170802d0032009c18385630aca1054390827b09621c9c16388b10332249c2a180c704a10b1e0be8185133a1bd213dc721035e00b400c819708aa1b22138c9d10302060c37d41f18322231c0c78421116207c42b284b3117e077416986c883e3064446382df0dda0b74460818f03e213f410ec72f05be0b744a6872708e6163c391871f0e660b94193871a83e30c4418782ff00560b4c10e84bb133226141428859020e154c44b82bd021e0b5433d824f03e108760c884fd118d07c618882ff060e0b4c4c281f30bb2216444b810f12121a0a0c7c191118e063c18882ff0652064446384fd0322231c20f818f00a206bc00c802103e2019c419880b0b3a218a0f8c18f0596268c4a641a7889a1d9a0c7c56508b901460c780510a3607c418882ff05c2006416f8027060e00ac47f80c702c2094c31c85650ac61aa413883650d561abc061826f011302b44454051831e01440d382e105ba09ec044896b11e21212044c1a703e209ec044859309fa0c4417f84b9043a1e0213dc1f1031e022425788bb031e069c16f85430dd907c604481a70d5a07c4229872b05be0b741cb86410fce0e320f8c0890d5a063c258872703e224042c941f18112063c3568051058e25740f889010e5507c616f871f07d21c6c1c387170a4a21420c7c0510112069c0c7845703e2253427b827b0e5609444c6871f07d20e361c5871a84f702240d3818f03e2200422b827b043a0b463c885910f1909ee028818f034e02240f8894d09ee10720c7c0510112069c35686bf13ba10cc2ce86bb0d6a13dc468898d0a060fa44d186b1071a18e2028c089034e0084183818f0d5a1a9c02886bf0866167435d86b509ee20741404051834e02240c786ad05a2146c02886bb0b2e27b43604051834e02240c786ad05a200b425884af0aca1a9402888bf04f61aa2168c6a70d5a008418389dd0d7a16542cf86b50d821aec05a84f70503023c0de427186220bfc1708027060e151c2b189cc84a31cac2c987330b521c9a10ec59b0b2a1e542588788831f02240d3818f043a15940f889e2843b063c2b2821c84130b24104421d8112069c010830708b207c40de808f03ea08743c685950ece20743ca421d889a166c2c8881d0f2107d6397872b0b1a1ccc40e871e831f02240d3818f03e213f44a641f186220bfc2418481096906f646581fd10dd063e0d38089031e06f40f885cb012a07220f8c18f043a069c04481bd03e222fc13882cd0e0d07c645f82cd050106f60fa897908a6115c36486d5043a165436d861f0d8e09c445f418f834e02240c881f105a2071427e80970622108417f84b9031e06f40be849f00420c1c047838f04a2117616688be84a31c9c37a86e10e420944391438f85c20c1c16e844911f602d44ad42d188420c4417f83288113069c188830f05fe0b7c1c7824b082a022416882bd056e154c376832989fa12d2044c1a7071e105422b81ef116200ac0d3838f082a115c142830f0532041c0ed824b00420c1c16e88c1112e05dc3bf845911960224437887d011d02261948493009a07f404486df01e6198a22cc31105fe0c1c27b84e708ea12d222bc31105fe12ec23f87e488a70c4417f8483090212e220bc18711610e3e1c784158aca0b4a1c7c1a70d7e114c27b84150d7a163436086b5057a16241f486b1124a09341c78638882b069c22984f70d7e064424f831105fe11dc23e824f0d7212f435b84070a2a1054305862d08ae105c3ad86a70d82131c4654457849e09b414c82850cbe1aac29f8561076e173c35744538d7e1aec2cc858f0d7a211c360444d8b361d8a20ec2c70bb5069e4638191889606440d3841d089a12c4257845708c6114a22bc2e1005a006416e87790ee21b544a786bd032e11560c188b0888713442214453895e0b8416e876d0886111c2688565045608bc3ba82d10b2a)) (q (ReplayFast.packedGroup 6 0x9c464855b119e008403e81d1003200ac1e4871701ea248448886f50c82030c04440f5805a006407a89c28313010c01087210e5e009c16e8727129a163c251871f0e6623740c0871b0312031c1074189805a00644ac40a780fa07440218182804301f40e88043014e00840c1c3cd0e3d0086021801900420b740c1894d0d0214744d181910d59060e021872f004e0b7c16e88c90ab6233c0c1847d08e21cac391858d05ca1ccc125871e83071cbc464855b05c2234c213851d0a6a1caa053c07d03a2010c01382e1014e0a940c48183084e189428e81938e2e0e44395418980860b7410e88c0814f074403e8043004e029c3644183848205fe395871f079203de1c88716814f04f413d407d83a2010c013802d003201f4053872f0aee0a8c15280f70326066c291892b0d0215c44b4872681ef010c053872f004e15dc15286c905461bd441584170e41029e02180270372029c07787211152156446440a7804e06e40f081a108b6010c053820d0e4203d435681850306093207ac48308f61c9c391858f05ca1c7c39981810e35029e01381b903c2068422d855500860b8416c82dd0e5625342c688c90e66156410d847908fe1c8c39082e505c60b9c25384a10e361b2406b829f051e1a6c34986f50e0e229c0c4817f01ea03dc053421b80861cac38f858d0e66009c2aa894d11922704127872108e2086c391424f894e0614126c6c9053e1bd210dc043004e0b7c16e843105ca122438d8939128d06e62aa8043043606e44a6424b8e360fa447683970c81086e013845b05c2086c12083f7004e086c22d802d0032264c48a4241805a006423e84831229086e01381a10aaa010c393858f0e3e1ccc0c0871b018e010c393802709ea083e0168019043a0b940cc847b0e4501f6013885500f9078645e85591171068616e88dd0ab223620c0c2df05ba0c9a03ec1d10086009c016801900fa07842bb82a3054a06840c0819b0a4624ac47b85708303009c2bb82a503021b542cf86cd06a21b4a0c0c181119106860f081d1004e15dc152802d054609b403e8019032620ac0d08281005a00640c986a9082e1ada0d0c6d50d8a1a9436782410b2a167c289827108ca1b6c369820f12d617bc36185dd0341078603e8043129a0d443b3418183c222c209bc02704d101f60e8807d026e065c0c0829f131106060cb8181043502b605682e51119090e28f874505be0b74121421b8e06009c106877305be0b7435f8185043621943a282438fce08b61c2875684370b7c10d851f06c9086e32a801900561d1422889e6841b0b841064197803200840cb86810a3a1afc4d1880b00ce20ca0cbc02d0032031c0cc818184a6173c3a28181072619520c0c2df05ba244423d87e70ef61d5c17288c0826f01f4013802d00321b6409b81810ee6066c0cb892109061e1425288c8830300b400c8681018e064a09bc07d0db2074401382e1026e0604106c51d085904de4c48221026e1ffa0c0c07d0ee61b6420b870280fb0744013802d00320b7c2bb851b0ae2151c15182a50436066c03e8597041a1dbc37d86cf10d605843ff86b70c8e04dc0c0836b110602b439c420d8b2e0a8c10686f906a21bfa106c59705460a9401680190a36086c0cd826d0472146446484170da61b1c43586a504e222e410784910bd612a42fa861704ba17944b9407d83a2009c2bb82a3054a00b400c851b0436066c2b885430db61c141068775094a01f210dc2e1084e10b424089a6841b146c01385710a8607442bb82a30e0a0a9436d802d0a6200642d087890c66232443582cf097e1b043fe8181026222544b988b883a308b433f81d1018e19920e8c22d0cfe086c021866b004e0c4417f801905be0c1c015820d048618dc05e824b0d0615dc28d836b0ae225b433785d90a8e1a1c05682a70b2e2244447887903b60e7c1dd860709220742125c20d045a19fc10d80430cd6009c17082df0aaa164422d86870556232445985590a3e223c056866e848708b433f821b008619ac013802d003224440b089a30d0614742ce867b1192120c2ac8199070622e2116c0430cd6167c163421b808619ac18782e105be0084183802b043608b433f85950b3e19d4343867b12d602d42a1808f020619742b385b704ce149c333866504de227c0a58872845b19d4021866b0436058431b83c70cde0c3c17f82df05ba2714116837f071219c210dc30f05fe006416f802b0d060f642cd867f10ca031c28f825083e314941b441b38572271a03ec1871179010e03e830f003200ac1698043130a0a54142829b020e06cc16a824f049a250405e81cb912e043444241b38622008418382b9057a0aec274808f037a1ba4378858f0ddd010e03e831105c2008418382dd00860b5411782b9057a0aec274808f037a112437486f10dce130c465404385a601f4021802705fe00b400c82dd049e093412181c3039606cc03f870b026204dc04888c31182232443782db1161072e17f8019053a01fc3ff82ca83671ffc36c86d50b321b4a03ec04305fe00b400c81cb00fa0b4c0d9807f053a086c11582290496070c1a8802705c20b740f884fb0892161449c84fe8437249414b41b385a6072c194407d83960c3c00c802b05a6086c3fb824d048606cc4c282850536041c05e84d50d0619fc2c6807d0d0d06ce10d87f70486093412581b3004e) (ReplayFast.packedGroup 6 0x15dc05583c70e0203143a080af111500b6010810b0086009c00c802b02ce164c028807d01ea151c077881f018a02d43a087010f0202bc13e802d0136222a03ec04302ce01442c980210216009c00c802b0e561c9c399858d0e5e151c077881f0dea031438b8513030602bc2bb893504da0a44053872100fa1b22028c0510e3d059e02182e105be22cc0b38181034e1c7a0c0c0210216009c18782ff003200ac0778525018a0f4c0c0857680ff01fc08a41678042042c0648826815b00840858043015a063c395872f0b1a1ccc38f80c9104e00840858043015a063c397872b0b1a1ccc013894d1192156c2ac871f019203cc34984fb03e903ce383810b061e0bfc16f80f3113e229c15583d902ce17ec320418f808604de056813681930c3c01581070192040a07ac2d10b3616543ca40ad8042042c013830f005602b407b852701de041c4f68187031e16540288191022a03d41e38659072a1d1a0c8c10b05fe006403f82a108b9063e29380210216010c01382ff00321c7c0c7807f054215dc10f83c70c820e5438b418f80560084085830f004e03bc08384d4830f009c01080430a4e27b42c981870e3e06261a88726830f042c2ca845d0a4e27b417f80190542086403f87ff0db503de010810b0086006401580f7018a14940c283c70e3e27b402841858042042c00c802b018a149416f836481ef010c05a86f503060d9c07b418380860084085871f078e1c5c057809b111609dc13a8706816b0b7c2ca81f10042042c013830f05fe006401580b50aee183c03f8291020e15fa0c0c29100fe183a0bfc7f3111d02d6010810b061e0bfc1e9809b016a0b3444540b582160c3c01580bb016a040c133817f03021bcc0578708830309cc0c7417f8d1a02bc34a40bb8e8e02bc38240ad8042042c02182e100320b7c015872b0ec602b41e3874101561c04062827d015e05f2055c02100861cac3b183c70e82009c17082df01de1c3c13980bb01ea1944055817d8ace222a07ac52705c20b7c2b3821e81df149c2a3828d0ae502ee085845d01130bfc00c8088815b0b7c48b80ac81130a8410c807f011102b601385770042010c3b1810b061e0bfc00c802b015a1e042c9896d016a149c08180c500c20454148807e815b009c2bb802102160bfc00c88c9005a151c03082a100fe201436a40618e82042c00c802b0e0203140578060805b1d0401385770042042c0168019005615c449a85270ee21c0406280af00c20a440cd86d500fb061c4414061911e042c187802b020e1fca025c0af111d008602181d100fa00840258137079a1d8c02181d100fa00840258137079a0f3c1c887368097012c013802d003203bc03089c305c2147423e842680c302b4010807d03a2009c03083cd07f21d7c2cb876a80c303bc025817d0042009c170802d00320b740638199032e1474239859d084e268c3bb86ff0c9a1aec22581a3047209fc28b8061017503be4c98021035e060444c804b00fa07440cb859d01dd02b601080ad02fe03d44c9889882ff00840e880ad0096031c0cb859d04da05f401382e1005a006416e89150a3a11cc21389a30896090432686ff0d761ddc030823f0a2e201a07ac04b03a205fc01081d1015a012c0cb859d01de01f2025c07d03a2012c07a89890276088207ac04b004201f40e88043004e03d409bc94d06a2069a07ac3cd0546149c498805081131ffc36a404b83a2009c044804b0306232409b878d094e03d209bc04b011210440c181d100fa00840d383c90a5e010c17082df0b3616543ca88b308ba04dc1544183804201f417082df0ace1172028c76b0b2a1d8a025c04b00a206060e8807d079a240435a40ad80fa026e17082df0acd014602581d100fa0f3404480210a360b8416f85670b6e151c37c8185116a09bc386404b8112012c38180510d7e06144584051804201f40e8876707921d144c98899030208b2025c0ad004e23242ad8089094e008403e81d108ce012c13486c48097145416c82dd030a22dc45a8249027604d409e85ef110622542e688570c16177404d8077083201442d68409009502b6010859d00fa0744056889901df1d7c0c083c90ea20e1439e40ad804201f40e889930d6a10cc1e481810d5e0e143584089804201f40e88043004e0b8400c802b05ba060c04480ef041a1dcc37d86b70b3a16443b787590eea11e424183c903021db448887390e96191c06180ac81df25344ee80ef0ee6166c3b840ef88fe03ba0c1c2e1079a095c3ac4089804201f40e880890ee616443ac87750792060439c83850e950226010823d03a2010c013893901de0834225894d119202243c682d10e02156c4688357068a03d613486d48113009c01082e1085a14a42cd83910e890086021802705c20084044842d041a14a40c9408980fa074402187210112060c3974089804e232402184a70d92008403e81d1004e022401081d1004e07e2044c13d03ed00860e8802d0032008404480f503120a8c152819a81eb074401680210032022448a826d00861c8401388c901ea1bd428c80a70e5605fe120836c81eb0a8c14f872f094e1b22044c04300fa0744044817e814f1c840be82e1005a006416e86f5033208ec23c85ef0e46182c2278407083102260538189004201f418782ff005a006404483d10a3e031c4b2819881130b7402180a70e5e)))) (q (q (ReplayFast.packedGroup 6 0x7b4148862e801f03a445881d90092038444284c1040e04cc19881bd002a021431d8149001e16ea0ecc0e91162130441780df03fa081c00a814f049220d200ac1330e8607640ed825912fe005448e424988061ee2123c095048e24f40ed88b1112e052c3a14247866220cc44b81cb01c207920ecc331092607f40bb81d9010d08ae08e81aa800f0cc445f88c9112e123c00341a983fa241c32540b380a608441ed84c106ea0094059402f885200bc06c835b0167208c20183a30852059c4ef840d045608bc0d4804b12ea02cc11940078222001a0bcc2c302f1082603081ed0a4a1fec1fe820907f5082e102810881ff03fc45f41b9825a06e2026c8df009a21d20ebc14b137904be4c1860d000a177a07ec3af019903e621d833d0d46206c1be408d82661c7404640d782b2082a004c3a9025e035a003c25b029603f42dd89190012001c07c81d684870cec12140ff892203fa121c7fb05d9003e49f800e8483179c04241e582961cd420740ff82260e7c0f280fe847b05941be83b1020507062d785c90382248a10cc007010907ae249881882e309942a7823c819307ac06440ff81fe05c20b6c3af02d903fe12d80fe809f08640f789a9025a06e402783810c02097c2b582ac837308640dc41e9875e12aa05fc52d069602fa005c1e9001603ea052c28b075201b4022812f0f0e0292083c35906b6041a0c5c825086a189a094c01d0189032609484250191002e005818a847f26942c1854b019908f60d8826300da03320f0c24703c108ee1848928832b24340ca41818686060211cc41b10f508b6022885c844f102c33942218276131209bc06d026d087e18584dc843b17cc0e8421b8a0a14242ba420f90221fb413c880c830f08ac0c341d183660742106c86d10e107e61d584cc832b24841b6819483ef19f41c8866c83eb117c3f141f18f2e186c3f741e18c3e262c13141d191c6080c27441bf85920b1427440438f26205434780430b32205a0dcc09f008a1a2c06241b18aa209920d3c56b0a1d068e020812b132d00ae2ae802b059a05244eb828283430084084419b8b66179417785ad0b4a048c0a7832f03361b5a0cec11d0991022606f8840807700ec044419b8f160f7a0c2c991030a161c290419989d60dec1d283d8832f0bbc264419383e6261a0c8c1bf030d05ae0bf816a831f048c1dc41898a4a1b2c122836a830f25dc2734185845e247c3b4416386c61e3a050c0a1135209844dc40d189320612052c0d102c500e60528108801f00e4007417f868205fa0c2c3ad0199005e0f78017139204ec2b44183868627620c0c28913a60ebc0aa874882ff0eb424e80cc82fb05d44dd40fd8b92178407e417981a604220b8c55f055d05b609580d7813e1e1c06b416b8682242c066401980320f2a0b3c01906c1034600c80d0826f006447a40d98032036208cc0190d4103de00c83ec81eb00644f040f380321382077c0191295035e00c876481ab00640b540cd80320c62059c019016500be00c802e819304a40ce40bd835211d448f40bb873e09aa05cc139127a01a41d480b58032027c020839d02061e1c0b189cb019a035429680b9017902be461835f1109000e026832b044e000c396408d803204bc1d4809f11421e1c145832300821d941eb808d07de272c2b68162815b0c84392856f136d02ae08786f702f102a61b8804d0105029e43b88bf0232222204dc29b05a50226098880880ff0b7c46a40438b2e010a03ec3370bad018618d863e80bb0d641fa4051867a0172025c3030a89010e27787ba805b047c2f8402b824a05c2013c4fb121d0086147861e8033009c010810b005a012c02880190056022446480430f2a156444783670175010e015804300421644030802d0056090c4d140438042042c016802b003202240288043004e1cbc37a88c90ab2223c05480af0c82219438b402b80fe01f417082df0ace01f41e3802d02c2146c00c80510042042c0218027061e00ac2b98547020e026c445811110f1026e085845d0b4501fe03e801900a200b4010810b00860c3c17f82e105be0f4c38f86f910ca09f432280a902f901f6016851b00320084085802706220bfc18385770ae217642bf401980a200b4010810b003200ac03e404b80a200b4010810b003200ac025807d818a219405e404b808601fc03e86f50e5e00b4010810b004e0b8416f808908b60aac459851f0e2e0edc025407f805a146c4f6407d805a0084085830f05fe01f443283d900fe0084085801900a200ac016807d10ca031417f830f07b21c0c3a280af0ece03240bf407d80fa0084085802d00a2006401580bd00fe022618782ff05be0f6428f836880ff009c42a407d804201860b6865480a3031c016c043026e0144015802102160c3c0168107015a010c01382e105ba1cac030894d0e5e1a7446481b10a22155c2ac89a10e3e03cc34981f50592035c1f884c109ae1c6c2c389e30a060694213872113d6101c47588db11ce18541b9850080c3010c395805113da149c07b4051808601442c98189004200b405680f500c21654389827300fa026c29a88d280fb01f40c280b480fb00ac010810b061e00b40838191030e0452030c0f500860144015802102160c3c0168107004e0bfc00c870f04e601f404d80610542022403f406185be245c030407d8042042c01380190056) (q (ReplayFast.packedGroup 6 0x8c41254007875201b400380cc809b001404e88e91072266c449403b912600b6002808101be23a4026873e80030004017400b800a23a40028893065e053c04080a50339001e0b180ac800300040058003023202040038095005900060018119092a0c740368337019a0e6c00580b5118a049442c814f061a066c01d89230ba200043c5808280770cbc27c85b90b4a021c1f081fb0af6092a005c003010200ec00381b10006046446280b5007602a445f8003092a0c740368337019a0ea400588c08077000c01d8085117e03a424a831d00da0cdc06683a907620ecc08c84f903e609240578049080a06243e34085816a000c24a831d00da0cdc06683a90232021205ac003092a0c740368337019a0ea4461403b8006125418e806d066e03341d48119016a00ec45f40b59186021605788c5010a0c3441f408d800a023442240ab81be02aa059c005115502c608f810d115902ae1b3879901430d7c472404f8746013a04ec00510cd0236002805b01be214c17d886880eb052c0a788ae80b7046c0868852809f100c104402780da194c0a28668802f16041818301060a0cdc0b3834d037e0ffa005c05107b6027c09682150016005c11a815711f1005e01e821107b611041bb837d046a0ec43c3400b807a038c04e852d1355002634b838b0d3d000e00288cb0012000c191800b009e100c2f6400b802e002400180270272013c005824e809f005c05c4027802e009c41988c5039606aa013c0170006002404081330172009c127402d906623141158884804f0cdc07c86a300b6041c160823c802f0254001400b8bfe0cdc17540099186000c04a8003063e0204464883301c20024020800b118a0cbc0d587310226042c09285bb112e190c45f85e1013e076c05a818d017e22c407681770c0a170412c89948017001446583371066232418f80171162002c00a4017826e26d407f88968017001446584fb063e0bcc46080270bda10ec35184e507d607ec49d82bf112e002c2f14009800620cc07088c901d222140578367023e21043cc8897026215dc2ac8008801717944df400985a611743e2400390b22324037802f032e013c00188050636009408780ab00ea23042d682110c26231441184cb01dd000e004802f032e013c0a5810f00de230c001839f002e02ec46080db110a014c4b7803d00ce231c0d7800b116209ec016400b8826002a027c009112d00b607d83b901320d74116400980de01b4004802f005a230c1d4888504f6037c08d817d118a100c18d881301aa25ec0a4803e805b002401688848093037c070882e807f24bc03a402b81c2037c418400980da065c0178337007e002404f8049117e079c0648983073616d42d985f905de00aa024c3b500de26a40dc827b06ba0e6c0c7403f805e0cdc0cb806d03ce22c44a285b50b4e00fc461831b0f060ea40668259091a187201fc8b103ce048c01f88c708261564072403f928a16cc17785ad0b4a16e42da85f9013e25bc460804911e623140a483af0d0a00ac45f402f800a232a004c8c306360ea400480a109360332016c123033e0d7c2d985e51135005e0a581c10ba6075a003c1a3011a09141928095000e0cd40274007813e04ac02080b5017e03b43028102800b00bc040802d10b2001418e80070662130441988c3002e231419a8403037a256c46382f1118208441a980b3086213bc01f81d31161005e0408859002e221408d83310982053c41480a58ba216e40de8086805b005c19884c1010221644428127006a16b42d885b90b8a00b40de8218810b0d7c08f80df0cf2000406f80b0809f09140b64049829e085a00bc017005f001c04a8832802f0094003833109820204002804910b220cc461803d009e06f4249802f010213f42108823002e231445f814f0242078c04381510b76225c2f080a4809f001c002804910b220cc01e88c3004a1304027802f918e0bc4460821100a600bc1ed404f916213f441188c5029e077a024c859076a00140038331098202040248833037a124c097811703c6225c02788be809307ac458400f866a03f2002c00510b1001e12b831f01c2012419884c10102001c007871d037a042c04281e50b7a225c177818d03531174299400f81c20904024805f066222c400788c30226225c0d480e906ce2214057811f0f3201ec09887ab03ba22fa0d4c331098202040d181db037a2122003c2f311820ccc12b831f01c2017c46481a904a2230c4c0845d05a613c400380e90f820d443e14007930224f40ed8009000d094646481a9063e038402f8331076a044c44b818d117e04942af81ab04a223140a4893b01d20d9c05785770f9506a602481a9116106c60408096820704ac04f810303622652007c081001d095e040805f012d090602f8197810201bc04b4005800a23220bec11b033e053c0cb85b2814b02940be878283fb03840b94005866207f42bc81e7000a000412042538fa60d443ea42518e6a18aa089c11303c9093e419824d85e6230205ac12b016907ae19881ea84770c4c11d408d848a0232125c33711f5092618e895e848f0c7438c4119863a046211cc84300da046c034810d109e01ac0a7883c8057049401540b580da02d20f6c239120506a619881a883b31bb448140b99066005617a88c6801f21641918095048e04cc1d4800f127a02e41ce87870806) (ReplayFast.packedGroup 6 0x26001807d0006000400580130012008c0a2862105a6117401587d702962292011c31d09f20f6c1a983e305a6117401382468013000c03e8003092a13e419b80010026008c016801b0a42241418e83f1001100b6001807d0002002c00180050026008c01e8905063a13e424a802d114612d40f7856b05422294012867701b60c7427c8495010201fc07b8365049603144a880990b8e11a4470402d8006004c00080230056241419b831d09f21254290800987d203dc452814b001100ae19b831d09f212541f383f1019a05a4125402389f20c741ed835307c60094123401b863a13e424a88a3054a12d2009c003016a002e001831d09f21254005840312a603ba005c00500060c7427c8495001604ec00985ed079a02b2009c003000a0204000815d001604ec0098337063a1254452814b01520b4c22e86910199004e18e84f912de0d4c16983c30792241422e82470e2a0e44394400b80060014040800102ba002c169845d0036052c00987d6803700044258755010200040ae820d0fad004e088810f10bd002e24a833709f208840f7831d0ade12d40408051030a106c20f8657019a0f640118967016e08540d982d4800b0004009802d001600140598893000a028404482b31075002e0028013003600b4005813d01d200ac040820705a611740de87b6805b025400dc1b1000600040058141027e15bc00980050102006c3b0802d1126001404e803511561cb446f402d866a100c4ad83db0422014c12183790a061414222822f0b0a056c4bd401b802600144498013000600040058141027e001403a808102ba15bc08580df005a0f6c1088207007608cc47680cf0a16143417c80eb088a08a412a84fd0b16010a005c01300020014005809501d2006c02480b11125012605588928037001400980030016000404a802b01d2020400d815d00ea081c01dc1bd0f45002e00180130002002c00d80051126037c46688411139006e19a831d009d002e000801300060014040815d00ea006c00584fd007615bc4c782d308ba1f5c3fc853508c100ee005831d00760c241a3403b801613f402d899f00760c74002804d011a0c541df8049047e16fa02dc00b06a20f5201dc00b063a0c4c25682248017001403a800b007601e402d83c700ce027203cc00500ea0f04046806780921f6a02dc31d07a60d24026c00500ea0c74066808d0092196a01dc00b009a0c7400284b500b614a43fd83db013a012401d405b800a01d418e87f105fa08fc02d808c8017001403a89a50016023446b856f00b701243ee87e10b1e1f7a024c05b1101006e08a83670fb2028444940138006125418e8337002601a4066800100ce0e8c03f83670092050c0f9809501d207b427c82491146125418e833700d20334482801b09c607e404240498006125418e8337002601a4066806707460d9c03f817f0002020404a80e9009201e4043851b0aea07cc0ec4087812a1c7424a8069063a01fc0bf8337019a13e4040801b0496238c37682030392122a03cc49500d20c7403f817f09f21bb434c4049812a03a438e8495063a0cdc03480cd07460d9c0bf84f9120a01e400d84e3010a228c0f981d108ba249c02440858a46102c215401b87ca006a03cc0950e3a03a424a831d066e01a406683a309f2092434c81f304460b4c22e80498092168c05340678026000c03380b5092a0cdc034808700d213e424a80a50d31019e00180b50006125418e8337002601a406684f900ce0f1403d824880cf000c009809501d2125418e833700d203341d384f903260004040821d08ba0124043849509f2064c22e8081066e0c7403480cd074e087404a871d039a08ec0bd890503c2092434c840b0856088c29485a300f2036416b88bf0222083c236887e809303a4024879680370fcc40140138102000c0428001028204541b380bb017a025c18e84f9092a25bc04d80bf096a058447f851b038e121c21b816b0036004c03340bf866e13e424a841f08e6061c29d409b866e0c742f6849509f207dc066817f00fe03dc1f184e3086e02fc37688a30916026c0e280e703e2069c22e40bf863a125427c874e817b06c4001807d000602140008141022a02ec0408905017a228c05f8367066e0c7427c849503ee033407b83e30496238c27183db088e086c0f7895103ea231a05fc0030102000405d8905010a04540a0831d09f2125425a8097017b0d9c18e84f9092a01f419b81f7019a03dc1f184e307b6089a05dc085000602d6202807c810b02140d840a5892a0cdc18e86e30199021e00c807c810b000c27c808501ea100c4a940858006125419b84f9063a0004040815d010a04fc05282d308ba021c06680a90bda0064056c249085e12d2054c3a7066e0c7427c8495010612d41e0807c8107020c29040a5827e02040ae8495066e13e418e896f07b608441a9843f120a0b4c22e8087019a006432b89630085021e33482390d2102160408003066e0c7427c84950ade261c25a8051010a17b420f808707860a64066801b0026029403380bd032102964d180b6810f000c18e808100a2021419b849509f215bc25a800102ba066437180cd07b2259c1068008810b125427c898703de0c742b784b5066e0612041c587047608bc48f4051892a13e44c381ef063a15bc25a896f07b608440288353087e10ac283896306fa))) (q (q (ReplayFast.packedGroup 6 0x179401185a5076a003c0028001118a258419686d7001a22fc026889702ca02bc096801680030ed4000802710b2048c0098833126616cc17785330016179422e89b3008e225a008c8cb004a004401c88c08023004c028400b802620cc17988c1003a002c46581b70029002e01388590246004c41989330b660bbc00c814905e6230446485e5076a130400888c50c321b5c44b80af013e0054021800f035a002c189820a8023009c42c8013106600640a482f31182048c49985b305de14cc464831d076a0004015802509fa2554007800507c6117421c83750d0a004428786ed0ad612da012c0130171008e01388590b5a24cc02e40119186225c013885903b607bc45880131066009400880131066009c42c8023002601aa011c123006e01dc2d985e5136215542da85a7063a007c0b9803f0b3616740a4814d04a600d446281fb00561acc3a9848d119613e401785368023004c4198123006e01dc2d985e5136215542da85a7063a007c06d8173007e166c2ce8149029a00d446281fb00561acc3a9848d1196010427c8023005e012c0084025803a0932005c00b004a0122020c041001500be012802e8097012c005402b804a00ac0054009804a0022026c18b0015011e144800a8087189c005403d82b2002a01dc02501e500e6308800a806b023c005402d82aa002a010c1530015007e19c800a803b016400540178016022c0d6804e8023208448887d0800f0c84003400f867e002a002c825001500060138859001601bc1a188c3024600040a08013106603a407081fd000a1e6c02c835105da1e741f485970f3d0016091805f01c207f449982f301d216cc3cd85e506a21e74443835f0b3a0ef2000c00b1186048c0008093000a0044419836f01c207f449982f30b6216cc2fe85e5001e221c1af83990b360ef2007c06f001600140008061101e005c0058155067e003c313843d0409005e0058001000a00441f4835110b20dbc1d78041012603a44198155007225c40f4810904da034c00780170016055407883dd06ce038405787a50f921f343de82b50a8209742fb86310afa13c446440178016009408583670686034424b86ed0ad612dc0ed829f036a14bc2d885310bfa038405783988023002c1d7804102aa0d0c2008035058626b2007c00b00b2003c19f4005801600041a681bb02aa001402c862701ae0cfa002c00b00020ebc0aa834d037605e448940018232004418f827b001600440aa834300020d3431140018022005c1a6800b000200141d781550376244c06981a113a9005e0058093002201ac074834d0f5d00460058119012600040028155075e08041a18041006a034c08481710d0a2754098806b01d20a3c01d8065099e09ec033400580160cfc0058059036e003c26f834d0375000600581550686023c00e89d50122015402b801f002226bc3138005012604640008303069a0d3c00b84e909ce244c026862302be00841bf80e90a1a111c0e187ff00d1000600581550686023c00e89d50122015400889af0c4e00140498119007600040a38171009a187c2bb818101da0d444ab80c3018e010a000c00b068626bc0aa808f003a275401d810b0122011c00f8011000a024c4198119075e1a1412f828f01d2057c11b803d00021ffc0e18195042606bc036883f01c200cc03185ab059e00b2036c83300620ac4035c0e11065000600583af008205541a1840109b2024c4d7808f003a275401d84c101d220cc07087ad0f421ec43d387a901960694000406990660d9c07080af0f5500f6005815506860ebc4d7825f02be024c34280e9011e00744ea8293051e010424d803b0122015c00f80110c4e20cc08c803d03760d44272844703861ffc07080678f661ed42ce87a8807b009400583af07d20354407402d90b61fd43444005804a002c1d7815506860c6c201897b000a244c2ea80f3093626bc016803c80cb0a4c3884061804a002c02c83af03060d440b3884d03750176009883280b7043c038892d0c31014e0f182f68033048c00c405185e620ca027c97d020100e60aa8038809b05540dd861f03d1012e03580f707c6209431e40498c22209418e82e900ba0d644308626808301ac19c80cc801f01ac00784db030500f60308355009500ee15b828702e100d619c806b0626087c00484008037053400d402f863a01fc3a7402d826a05c2015c34301a1009e048800a804713e44a14001800207fa00dc82d0a99006649985b305de180a009c093001700044374009875a15240664005863603ba001c06d07520332000c02f000601f400580030806000419b831d09f21254002808100260024034824502fe01fc07b824b11c6006424a84f90dda18f2009c00b0006100c0008337063a13e424a800501020024034824502fe03dc169824b11c6138c21d80130033228c34c82030d96249c076807b0181004e48284f9126e010a005c00300fa000c00480050002101419b831d092a01a4066804109f204e400c83a5074e0efc38e81cf04761a64376840b010610ac314852b025100260d88001812a004c00580050006125419b84f9063a000400485ed003618840a282d308ba009c0bf807f019a1bb41f184b50fd61b2c1c287e8803700ac011801a80570c7401e84f9092a008c45184b50ad60a8433b89a300ca122a011c31d092a106c20f802502d5) (ReplayFast.packedGroup 3 0x16cc17781a8800b003c00088c3000a15bc442831b003e0ea4001848d004e004c42c88330062046c03880dd0b6a16cc2d382ef02de0524021810503f609ec0ea4005910a002400088c30636002c00685c300420012006c885001a002a007c897110a002446281cb0035003600488c5112e0e840a48885004e09ac42c400b8012231400088c3002620cc013803310b2002c3df889680170c6c01485c30146001636e80048013007400088c30636007c1d1800b008625ec01d803d00121612005c013106603840a4802d112e009c42c8031021e24bc0384001802620cc126800b0022123c260802710b2004c41989330b66)) (q (ReplayFast.packedGroup 2 0x93400088c3003e002446280050026009c41988590062000c003800a8007009c42c8013106600c400488c50006002e02d88968007232400088c3000a009c42c8013106600c400e831b003e1e0c001809f04b209ec03985b50b4e17040ba8177062e01144584005800a009c42c8885002620cc45f811d00a6) (ReplayFast.packedGroup 0 0x131066)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15862 : (runProg 6 (evenMask 217) (s15862,get4 s15862 0) p15862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h8 h24 h34 h36 h38 h44 h72 h80 h85 h88 h98 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6453 u24 24) u34 34) u88 88) u98 98)
  have u89 := (R (R (R (R Z6454 u24 24) u34 34) u88 88) u98 98)
  have u59 := (R (R (R (R Z6455 u24 24) u34 34) u88 88) u98 98)
  have u123 := (R (R (R (R Z6456 u24 24) u34 34) u88 88) u98 98)
  have u16 := (R (R (R (R (R Z7424 u24 24) u34 34) u80 80) u88 88) u98 98)
  have u21 := (R (R (R (R (R Z7568 u24 24) u34 34) u85 85) u88 88) u98 98)
  have u64 := (R (R (R (R (R Z7651 u24 24) u34 34) u88 88) u98 98) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u48 := (R u64 (R u44 (R u16 Z2454 16) 44) 64)
  have good : Claims4 f s15862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5403,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1194,Z2434,Z3727⟩,⟨⟨Z300,Z7186,Z300,Z300⟩,Z1519,Z2688,Z4182⟩,⟨Z665,(R u101 Z1891 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4460⟩,⟨Z894,(R (R Z2221 u108 108) u123 123),Z3257,Z4712⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5847 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1357 u89 89),Z2580,Z3835⟩,⟨⟨(R u65 Z441 65),Z7347,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1544,Z2758,Z4246⟩,⟨(R u16 Z685 16),(R u101 Z1939 101),(R u121 Z2976 121),Z4532⟩,⟨(R u27 Z941 27),(R u37 Z2291 37),(R u64 (R Z3285 u48 48) 64),Z4922⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6907 u34 34) u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1401 27),Z2639,Z4080⟩,⟨⟨Z508,(R (R (R (R Z7643 u24 24) u34 34) u88 88) u98 98),Z508,Z508⟩,(R u91 Z1591 91),Z2806,Z4312⟩,⟨(R Z719 u80 80),(R u101 Z1998 101),(R u57 Z3118 57),Z4612⟩,⟨Z1029,Z2358,Z3412,(R Z5005 u48 48)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6986,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1483,Z2660,Z4132⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z7755 u34 34) u98 98),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,(R u101 (R u65 Z1704 65) 101),Z2852,Z4380⟩,⟨(R Z774 u80 80),Z2150,Z3183,(R Z4662 u48 48)⟩,⟨(R u21 Z1102 21),(R Z2406 u48 48),Z3519,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5412,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1198 u85 85) u88 88),(R u57 Z2497 57),Z3749⟩,⟨⟨(R Z326 u5 5),(R (R Z7232 u24 24) u88 88),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1530,(R Z2697 u100 100),Z4194⟩,⟨Z670,(R u101 Z1895 101),(R u121 Z2939 121),Z4480⟩,⟨Z903,(R u44 Z2227 44),(R (R Z3262 u123 123) u128 128),Z4720⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5870,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1379 91),(R Z2590 u98 98),Z3868⟩,⟨⟨Z471,(R (R Z7358 u34 34) u98 98),Z471,Z471⟩,Z1548,(R Z2777 u38 38),Z4264⟩,⟨Z691,(R u37 Z1970 37),(R u121 Z2980 121),Z4542⟩,⟨(R u91 Z971 91),(R u101 Z2311 101),Z3327,Z4955⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6921,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1424 91),(R Z2646 u123 123),Z4104⟩,⟨⟨Z512,(R (R (R (R Z7649 u24 24) u34 34) u88 88) u98 98),Z512,Z512⟩,(R u91 Z1598 91),Z2829,Z4328⟩,⟨Z724,(R u104 (R u72 Z2046 72) 104),(R u121 Z3142 121),(R Z4622 u48 48)⟩,⟨(R Z1036 u88 88),Z2368,Z3443,Z5025⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z7029,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R (R Z1498 u85 85) u89 89),(R u36 Z2664 36),Z4146⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z7761 u34 34) u98 98),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1811,Z2856,Z4408⟩,⟨(R u16 Z780 16),(R (R Z2167 u98 98) u108 108),Z3201,(R Z4670 u48 48)⟩,⟨Z1114,Z2414,Z3539,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5748,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1330 u25 25),Z2541,Z3776⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z7254 u34 34) u98 98),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,Z1535,(R u37 (R u21 Z2710 21) 37),Z4210⟩,⟨(R u16 Z674 16),(R u101 Z1899 101),(R u57 Z2947 57),Z4506⟩,⟨Z922,(R u44 (R u36 Z2237 36) 44),(R u64 Z3268 64),Z4728⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6762,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1388 91),Z2594,Z3882⟩,⟨⟨Z481,(R (R (R (R Z7502 u24 24) u34 34) u88 88) u98 98),Z481,Z481⟩,(R u27 Z1558 27),Z2794,Z4284⟩,⟨Z705,(R u37 Z1974 37),Z3052,Z4550⟩,⟨(R Z1011 u24 24),(R u101 Z2320 101),Z3375,Z4961⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6928,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1428 91),(R u36 Z2650 36),Z4112⟩,⟨⟨(R u91 Z550 91),(R (R Z7691 u34 34) u98 98),(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R Z1654 u88 88) u128 128),Z2837,Z4352⟩,⟨Z739,(R u104 (R u72 Z2057 72) 104),(R u121 Z3150 121),Z4636⟩,⟨(R u21 Z1044 21),Z2376,Z3469,(R Z5038 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z7113 u24 24) u88 88),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1502,Z2674,Z4160⟩,⟨Z618,(R u44 (R u36 Z1826 36) 44),(R u64 Z2861 64),Z4420⟩,⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R u44 Z2175 44),(R Z3205 u128 128),Z4684⟩,⟨Z1140,Z2418,Z3572,(R Z5175 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5752,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1350,(R Z2565 u34 34),Z3816⟩,⟨⟨Z406,(R (R Z7337 u24 24) u88 88),Z406,Z406⟩,Z1540,(R u101 Z2734 101),(R Z4226 u48 48)⟩,⟨Z681,(R u101 Z1904 101),(R u57 Z2955 57),Z4522⟩,⟨Z933,(R (R u44 Z2246 44) u48 48),(R u64 Z3275 64),Z4912⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6846 u34 34) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1395 27),Z2623,Z4060⟩,⟨⟨Z498,(R (R Z7525 u34 34) u98 98),Z498,Z498⟩,(R u91 Z1584 91),Z2802,Z4296⟩,⟨Z715,(R u104 (R u101 Z1988 101) 104),(R (R Z3100 u123 123) u128 128),Z4600⟩,⟨(R Z1015 u24 24),(R (R Z2351 u38 38) u48 48),Z3382,(R Z4972 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z6972 u24 24) u34 34) u88 88) u98 98),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1447,Z2656,Z4120⟩,⟨⟨(R u91 Z558 91),(R (R Z7735 u34 34) u98 98),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1659,Z2843,Z4364⟩,⟨Z770,(R u121 Z2102 121),(R u64 Z3172 64),(R Z4652 u48 48)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z2380,Z3508,Z5064⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z7178 u34 34) u98 98),(R u72 Z285 72),(R u72 Z285 72)⟩,Z1510,Z2680,Z4174⟩,⟨(R Z639 u5 5),(R u37 Z1885 37),(R u104 Z2888 104),(R Z4444 u48 48)⟩,⟨(R u65 Z859 65),Z2214,(R Z3210 u128 128),Z4700⟩,⟨(R Z1147 u88 88),Z2427,Z3603,Z5265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5404,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1195 u85 85) u88 88),(R u104 Z2463 104),Z3743⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z7205 u34 34) u98 98),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1524,Z2691,Z4184⟩,⟨Z666,(R u101 Z1892 101),(R u121 Z2931 121),Z4464⟩,⟨Z896,(R Z2222 u123 123),(R (R Z3258 u123 123) u128 128),Z4714⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5854,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1358 u89 89),Z2582,Z3854⟩,⟨⟨(R u65 Z443 65),Z7349,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1545,Z2764,Z4250⟩,⟨(R u16 Z686 16),(R u101 Z1940 101),(R u121 Z2977 121),Z4536⟩,⟨(R u27 Z945 27),(R u101 Z2304 101),Z3317,Z4923⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6912,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1421 91),(R Z2641 u123 123),(R Z4094 u48 48)⟩,⟨⟨Z509,(R (R (R (R Z7646 u24 24) u34 34) u88 88) u98 98),Z509,Z509⟩,(R u91 Z1592 91),Z2811,Z4316⟩,⟨(R Z720 u80 80),(R u101 Z1999 101),(R u121 Z3132 121),Z4614⟩,⟨Z1030,Z2359,Z3413,Z5008⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6988,(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R Z1494 u85 85) u89 89),(R u36 Z2661 36),Z4136⟩,⟨⟨Z593,(R (R Z7756 u34 34) u98 98),Z593,Z593⟩,(R u36 Z1771 36),Z2853,(R Z4394 u48 48)⟩,⟨(R Z775 u80 80),Z2162,Z3192,(R Z4664 u48 48)⟩,⟨(R u21 Z1103 21),Z2409,Z3522,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5599,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1200 u85 85),(R u121 Z2516 121),Z3750⟩,⟨⟨(R u72 Z334 72),(R (R Z7238 u34 34) u98 98),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1531,(R Z2699 u100 100),Z4198⟩,⟨Z671,(R u101 Z1896 101),(R u121 Z2940 121),(R Z4486 u48 48)⟩,⟨Z906,(R u44 (R u36 Z2231 36) 44),(R Z3263 u123 123),Z4722⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5871,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1380 91),(R Z2591 u98 98),Z3875⟩,⟨⟨Z472,(R (R Z7360 u34 34) u98 98),Z472,Z472⟩,Z1549,(R Z2778 u38 38),Z4268⟩,⟨Z702,(R u37 Z1971 37),(R u121 Z2981 121),Z4544⟩,⟨(R u91 Z977 91),(R u101 Z2313 101),Z3352,Z4957⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6922 u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1425 91),Z2647,Z4106⟩,⟨⟨(R u27 Z531 27),(R (R (R (R Z7650 u24 24) u34 34) u88 88) u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1606,Z2833,(R Z4342 u48 48)⟩,⟨(R u16 Z726 16),(R u104 (R u72 Z2047 72) 104),(R u121 Z3143 121),Z4628⟩,⟨(R Z1037 u88 88),Z2369,Z3446,Z5027⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z7037,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R (R Z1499 u85 85) u89 89),Z2665,Z4148⟩,⟨(R (R Z614 u80 80) u108 108),(R Z1812 u100 100),Z2857,Z4412⟩,⟨(R u16 Z783 16),(R Z2168 u98 98),Z3202,(R Z4672 u48 48)⟩,⟨Z1115,Z2415,Z3563,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5749,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1344,Z2554,Z3780⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z7255 u34 34) u98 98),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,Z1536,(R u37 (R u21 Z2716 21) 37),Z4212⟩,⟨(R u16 Z675 16),(R u101 Z1901 101),(R u57 Z2950 57),Z4512⟩,⟨Z930,(R u44 (R u36 Z2238 36) 44),(R u64 Z3269 64),Z4730⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z6819 u24 24) u34 34) u88 88) u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1390 91),Z2600,Z3888⟩,⟨⟨Z486,(R (R Z7509 u24 24) u88 88),Z486,Z486⟩,(R u27 Z1566 27),Z2797,(R Z4286 u48 48)⟩,⟨Z706,(R u104 (R u101 Z1985 101) 104),(R u64 (R u44 Z3064 44) 64),Z4552⟩,⟨(R Z1012 u24 24),(R u101 Z2322 101),Z3376,Z4962⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6930,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1429 91),Z2652,Z4114⟩,⟨⟨(R u91 Z554 91),(R (R Z7693 u34 34) u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),Z2839,Z4356⟩,⟨Z761,(R u104 (R Z2058 u100 100) 104),Z3155,Z4638⟩,⟨(R u21 (R Z1065 u5 5) 21),Z2377,Z3470,(R Z5039 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z7118 u34 34) u98 98),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1503,Z2675,(R Z4162 u48 48)⟩,⟨Z621,(R u44 (R u36 Z1827 36) 44),(R u64 Z2864 64),Z4424⟩,⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z2181,(R Z3206 u128 128),Z4688⟩,⟨Z1141,Z2420,Z3575,(R Z5176 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5789 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1351,Z2568,Z3823⟩,⟨⟨(R u1 Z411 1),(R (R Z7338 u24 24) u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1541,(R u101 Z2738 101),Z4232⟩,⟨(R u16 Z682 16),(R u104 (R u101 Z1933 101) 104),(R u121 Z2973 121),Z4524⟩,⟨Z934,Z2276,(R u64 Z3277 64),(R Z4914 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6872,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1398 27),Z2626,Z4067⟩,⟨⟨Z501,(R (R Z7527 u34 34) u98 98),Z501,Z501⟩,(R u91 Z1585 91),Z2803,Z4300⟩,⟨Z716,(R u101 Z1995 101),(R (R (R Z3101 u108 108) u123 123) u128 128),Z4604⟩,⟨Z1018,(R (R Z2353 u38 38) u48 48),Z3384,Z4980⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6976 u24 24) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1455 21),(R u36 Z2657 36),Z4122⟩,⟨⟨Z565,(R (R Z7737 u34 34) u98 98),Z565,Z565⟩,(R u37 (R u1 Z1672 1) 37),Z2845,Z4368⟩,⟨(R Z771 u80 80),(R u121 Z2106 121),(R u64 Z3173 64),(R Z4654 u48 48)⟩,⟨Z1095,Z2381,Z3509,(R Z5066 u48 48)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z7182,(R u72 Z287 72),(R u72 Z287 72)⟩,Z1511,Z2682,Z4176⟩,⟨(R Z640 u5 5),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u104 Z2891 104),Z4448⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z2217 u108 108) u123 123),Z3211,Z4704⟩,⟨Z1148,Z2429,Z3613,Z5364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5405,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1196 u85 85) u88 88),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3746⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R (R Z7228 u24 24) u34 34) u88 88) u98 98),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1528,(R Z2694 u100 100),Z4186⟩,⟨Z668,(R u101 Z1893 101),(R u121 Z2932 121),Z4468⟩,⟨Z898,(R u44 (R u36 Z2225 36) 44),(R (R Z3259 u123 123) u128 128),Z4716⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5857,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u27 Z1364 27),Z2585,Z3861⟩,⟨⟨(R u65 Z450 65),(R (R Z7353 u34 34) u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1546,Z2766,Z4256⟩,⟨(R u16 Z687 16),(R u101 Z1941 101),(R u121 Z2978 121),Z4538⟩,⟨(R u27 Z954 27),(R u101 Z2307 101),Z3319,Z4928⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6915,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1422 91),(R Z2642 u123 123),(R Z4096 u48 48)⟩,⟨⟨Z510,(R (R (R (R Z7647 u24 24) u34 34) u88 88) u98 98),Z510,Z510⟩,(R u91 Z1596 91),Z2813,Z4320⟩,⟨(R Z721 u80 80),(R u101 Z2000 101),(R u121 Z3136 121),Z4616⟩,⟨Z1031,Z2365,Z3415,Z5010⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z6995 u34 34) u98 98),(R u72 Z184 72),(R u72 Z184 72)⟩,(R (R Z1495 u85 85) u89 89),Z2662,Z4140⟩,⟨⟨Z605,(R (R Z7757 u34 34) u98 98),Z605,Z605⟩,(R u36 Z1773 36),Z2854,(R Z4396 u48 48)⟩,⟨Z776,(R (R Z2164 u98 98) u108 108),Z3193,(R Z4666 u48 48)⟩,⟨(R u21 Z1104 21),Z2411,Z3524,Z5084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5659,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1307,(R u121 Z2525 121),Z3756⟩,⟨⟨(R u72 Z335 72),(R (R Z7248 u34 34) u98 98),(R u72 Z335 72),(R u72 Z335 72)⟩,Z1533,Z2700,Z4204⟩,⟨(R u16 Z672 16),(R u101 Z1897 101),(R u121 Z2942 121),(R Z4488 u48 48)⟩,⟨Z914,(R u44 (R u36 Z2232 36) 44),(R u64 Z3265 64),Z4724⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5872,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1381 91),(R Z2592 u98 98),Z3877⟩,⟨⟨Z475,Z7386,Z475,Z475⟩,Z1551,Z2781,Z4272⟩,⟨Z703,(R u37 Z1972 37),(R u121 Z2982 121),Z4546⟩,⟨(R u91 Z980 91),(R u101 Z2316 101),Z3372,Z4958⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6926,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1426 91),Z2648,Z4108⟩,⟨⟨(R u91 Z544 91),(R (R Z7676 u24 24) u88 88),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u64 (R u16 Z1622 16) 64),Z2834,(R Z4344 u48 48)⟩,⟨(R u16 Z728 16),(R u104 (R u72 Z2052 72) 104),(R u121 Z3144 121),Z4632⟩,⟨(R Z1038 u88 88),Z2371,Z3447,Z5028⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z7056 u24 24) u88 88),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1500,(R u36 Z2666 36),Z4154⟩,⟨(R (R Z616 u80 80) u108 108),(R Z1813 u100 100),Z2858,Z4414⟩,⟨(R u16 Z789 16),(R (R Z2169 u98 98) u108 108),Z3203,Z4676⟩,⟨Z1138,Z2416,Z3564,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5750,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1345,(R Z2562 u34 34),Z3786⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z7310 u34 34) u98 98),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,Z1537,(R u101 Z2729 101),Z4220⟩,⟨Z678,(R u101 Z1902 101),(R u57 Z2951 57),Z4518⟩,⟨Z931,(R u44 Z2239 44),(R u64 Z3271 64),Z4732⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6824 u24 24) u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2616 u59 59),Z4050⟩,⟨⟨Z496,(R (R Z7512 u34 34) u98 98),Z496,Z496⟩,(R u27 Z1572 27),Z2800,(R Z4288 u48 48)⟩,⟨Z707,(R u104 (R u101 Z1986 101) 104),(R u64 (R u44 Z3069 44) 64),(R Z4594 u48 48)⟩,⟨Z1013,Z2329,Z3378,Z4964⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6947 u24 24) u88 88),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1430 91),Z2654,Z4116⟩,⟨⟨(R u91 Z555 91),(R (R Z7694 u34 34) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),Z2840,Z4360⟩,⟨Z765,(R u121 Z2093 121),Z3158,Z4642⟩,⟨(R u21 (R Z1066 u5 5) 21),Z2378,Z3472,Z5051⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z7135 u34 34) u98 98),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,Z1505,Z2677,(R Z4164 u48 48)⟩,⟨Z630,(R u44 (R u36 Z1838 36) 44),(R u64 Z2870 64),Z4428⟩,⟨Z830,Z2207,(R Z3207 u128 128),Z4692⟩,⟨(R (R Z1142 u85 85) u88 88),Z2421,Z3589,(R Z5177 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5799 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1355 u89 89),Z2574,Z3825⟩,⟨⟨(R u65 Z434 65),(R (R Z7341 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1542,(R u101 Z2740 101),Z4238⟩,⟨(R u16 Z683 16),(R u104 (R u101 Z1934 101) 104),(R u121 Z2974 121),(R Z4526 u48 48)⟩,⟨Z935,(R u37 Z2278 37),(R u64 Z3279 64),Z4917⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6885,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z1399 27),Z2630,Z4072⟩,⟨⟨Z506,(R (R Z7528 u34 34) u98 98),Z506,Z506⟩,(R u91 Z1586 91),Z2804,Z4304⟩,⟨Z717,(R u101 Z1996 101),(R (R (R Z3103 u108 108) u123 123) u128 128),Z4608⟩,⟨Z1019,(R (R Z2355 u38 38) u48 48),Z3386,Z4993⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6979 u24 24) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1470 u25 25),Z2658,Z4124⟩,⟨⟨(R u16 Z576 16),(R (R Z7738 u34 34) u98 98),(R u16 Z576 16),(R u16 Z576 16)⟩,(R u101 (R u65 Z1698 65) 101),Z2847,Z4374⟩,⟨(R Z772 u80 80),Z2117,(R u64 Z3174 64),(R Z4656 u48 48)⟩,⟨(R u21 Z1100 21),Z2382,Z3512,Z5069⟩⟩,⟨⟨⟨(R u72 Z289 72),Z7183,(R u72 Z289 72),(R u72 Z289 72)⟩,Z1512,Z2684,Z4178⟩,⟨(R Z642 u5 5),(R u101 Z1889 101),(R u104 Z2897 104),Z4452⟩,⟨Z883,(R (R Z2219 u108 108) u123 123),(R Z3237 u59 59),Z4708⟩,⟨(R u21 Z1164 21),Z2430,Z3661,Z5365⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5409,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1197 u85 85) u88 88),(R u57 Z2490 57),Z3747⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z7229 u24 24) u88 88),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1529,(R Z2696 u100 100),Z4188⟩,⟨Z669,(R u101 Z1894 101),(R u121 Z2933 121),Z4472⟩,⟨Z901,(R u44 Z2226 44),(R (R Z3260 u123 123) u128 128),Z4718⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5869,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2588 u98 98),Z3866⟩,⟨⟨Z459,(R (R Z7356 u34 34) u98 98),Z459,Z459⟩,Z1547,Z2771,Z4260⟩,⟨Z689,(R u37 Z1969 37),(R u121 Z2979 121),Z4540⟩,⟨(R u91 Z967 91),(R u101 Z2310 101),Z3326,Z4952⟩⟩,⟨⟨⟨Z88,(R (R Z6920 u24 24) u88 88),Z88,Z88⟩,(R u91 Z1423 91),(R Z2644 u123 123),Z4100⟩,⟨⟨Z511,(R (R (R (R Z7648 u24 24) u34 34) u88 88) u98 98),Z511,Z511⟩,(R u91 Z1597 91),Z2824,Z4324⟩,⟨(R Z723 u80 80),(R u104 Z2045 104),(R u121 Z3138 121),Z4620⟩,⟨Z1035,Z2367,Z3441,(R Z5022 u48 48)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z6999 u34 34) u98 98),(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1496 u89 89),(R u36 Z2663 36),Z4144⟩,⟨⟨(R Z612 u80 80),(R (R Z7759 u34 34) u98 98),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u36 Z1775 36),Z2855,Z4404⟩,⟨(R u16 Z778 16),(R (R Z2165 u98 98) u108 108),Z3194,(R Z4668 u48 48)⟩,⟨(R u21 Z1105 21),Z2412,Z3525,Z5116⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5747,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1329 u25 25),(R u121 Z2529 121),Z3757⟩,⟨⟨Z352,(R (R Z7251 u34 34) u98 98),Z352,Z352⟩,Z1534,(R u37 Z2703 37),Z4206⟩,⟨(R u16 Z673 16),(R u101 Z1898 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4504⟩,⟨Z920,(R u44 Z2233 44),(R u64 Z3266 64),Z4726⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6752 u24 24) u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1387 91),(R Z2593 u98 98),Z3881⟩,⟨⟨Z478,Z7390,Z478,Z478⟩,(R u27 Z1554 27),Z2790,Z4280⟩,⟨Z704,(R u37 Z1973 37),Z2998,Z4548⟩,⟨Z989,(R u101 Z2317 101),Z3373,(R Z4959 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6927,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1427 91),Z2649,Z4110⟩,⟨⟨(R u91 Z548 91),(R (R Z7688 u34 34) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u64 (R u16 Z1625 16) 64),Z2836,Z4348⟩,⟨(R u16 Z733 16),(R u104 (R u72 Z2053 72) 104),(R u121 Z3149 121),Z4634⟩,⟨(R Z1041 u88 88),Z2374,Z3449,(R Z5029 u48 48)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7108 u24 24) u34 34) u88 88) u98 98),Z247,Z247⟩,Z1501,(R u36 Z2667 36),Z4156⟩,⟨(R (R Z617 u80 80) u108 108),(R Z1814 u100 100),Z2859,Z4416⟩,⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z2170,Z3204,Z4680⟩,⟨Z1139,Z2417,Z3568,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5751,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1347,Z2563,Z3814⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R (R Z7333 u24 24) u34 34) u88 88) u98 98),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,Z1538,(R u101 Z2732 101),Z4222⟩,⟨Z680,(R u101 Z1903 101),(R u57 Z2953 57),Z4520⟩,⟨Z932,(R u44 (R u36 Z2243 36) 44),(R u64 Z3273 64),Z4910⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6839 u34 34) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1394,Z2621,Z4052⟩,⟨⟨Z497,(R (R Z7522 u34 34) u98 98),Z497,Z497⟩,(R u91 Z1580 91),Z2801,Z4292⟩,⟨Z714,(R u104 (R u101 Z1987 101) 104),(R (R (R Z3099 u108 108) u123 123) u128 128),(R Z4596 u48 48)⟩,⟨(R Z1014 u24 24),Z2348,Z3380,Z4968⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6949 u34 34) u98 98),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1446,(R u36 Z2655 36),Z4118⟩,⟨⟨(R u91 Z557 91),(R (R Z7695 u34 34) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),Z2841,Z4362⟩,⟨Z766,(R u121 Z2096 121),(R u64 Z3160 64),Z4644⟩,⟨(R u21 (R Z1067 u5 5) 21),Z2379,Z3491,Z5062⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z7176 u24 24) u88 88),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1506,Z2678,Z4168⟩,⟨Z634,(R u37 Z1879 37),Z2886,(R Z4442 u48 48)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2211,(R Z3208 u128 128),Z4696⟩,⟨(R (R Z1144 u85 85) u88 88),Z2424,Z3591,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5820 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1356 u89 89),Z2578,Z3830⟩,⟨⟨(R u65 Z437 65),(R (R Z7343 u34 34) u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1543,Z2753,Z4242⟩,⟨(R u16 Z684 16),(R u104 (R u101 Z1935 101) 104),(R u121 Z2975 121),(R Z4528 u48 48)⟩,⟨Z936,(R u37 Z2285 37),(R u64 Z3282 64),Z4920⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6905 u24 24) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z1400 27),Z2632,Z4078⟩,⟨⟨Z507,(R (R (R (R Z7633 u24 24) u34 34) u88 88) u98 98),Z507,Z507⟩,(R u91 Z1590 91),Z2805,Z4308⟩,⟨(R Z718 u80 80),(R u101 Z1997 101),(R u57 Z3112 57),Z4610⟩,⟨Z1025,Z2356,Z3390,Z5003⟩⟩,⟨⟨⟨Z141,(R (R Z6982 u34 34) u98 98),Z141,Z141⟩,Z1476,(R u36 Z2659 36),Z4128⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z7739 u34 34) u98 98),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,(R u101 (R u65 Z1703 65) 101),Z2850,Z4376⟩,⟨(R Z773 u80 80),(R u44 Z2130 44),Z3178,(R Z4660 u48 48)⟩,⟨(R u21 Z1101 21),(R Z2404 u48 48),Z3517,Z5071⟩⟩,⟨⟨⟨Z298,Z7184,Z298,Z298⟩,Z1513,Z2686,Z4180⟩,⟨(R Z643 u5 5),(R u101 Z1890 101),(R (R Z2907 u88 88) u128 128),Z4456⟩,⟨Z892,(R (R Z2220 u108 108) u123 123),Z3251,Z4710⟩,⟨(R Z1173 u24 24),Z2432,Z3670,Z5370⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15862 ok15862)
