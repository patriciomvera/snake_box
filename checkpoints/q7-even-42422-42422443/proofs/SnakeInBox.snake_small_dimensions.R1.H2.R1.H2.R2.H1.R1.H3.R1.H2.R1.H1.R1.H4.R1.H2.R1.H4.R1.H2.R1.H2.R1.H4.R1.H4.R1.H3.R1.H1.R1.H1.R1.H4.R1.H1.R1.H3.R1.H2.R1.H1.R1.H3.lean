import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s36431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 999906875724660804) (lf 57349)) (node (lf 123705863954585) (lf 1035945575126450262) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 1062924286098538504) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261243017) (lf 3375461) (lf 110512261243017) (lf 110512261243017)) (node (lf 15503515783) (lf 1116991673299042356) (lf 15503515783) (lf 15503515783)) (node (lf 1053962173398220994) (lf 1153057303689166860) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 811091) (lf 76971183226892) (lf 811091) (lf 811091))) (node (node (lf 810733705035399300) (lf 123154966773827) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 35737416622121) (lf 1008892084880769052) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950549) (lf 1153057305299779620) (lf 16711950549) (lf 16711950549)) (node (lf 17114816747) (lf 6051252716781923729434) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946378253) (lf 1144021519011135528) (lf 1946378253) (lf 1946378253)) (node (lf 4362543145) (lf 131953072652332) (lf 4362543145) (lf 4362543145)) (node (lf 6510338081) (lf 17180917811) (lf 6510338081) (lf 6510338081)) (node (lf 141304224686273) (lf 10738073632) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1204359) (lf 3440955) (lf 140746078945350) (lf 1204359)) (node (lf 8265006124671624773776) (lf 1135032463510175844) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953526449) (lf 1135039062794535012) (lf 12953526449) (lf 12953526449)) (node (lf 1639378441399517228) (lf 639588118269378572) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 918820095555379332) (lf 3342701) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716705222821) (lf 139651399680126) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040845519) (lf 84667093377050) (lf 16040845519) (lf 16040845519)) (node (lf 8389599349) (lf 8781713105571002810380) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 878307490654584856) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912512144) (lf 8412670146501176623132) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 778331) (lf 13154803780) (lf 778331) (lf 778331)) (node (lf 16980549869) (lf 96767358402586) (lf 16980549869) (lf 16980549869))) (node (node (lf 52229017165851) (lf 1008913530592428078) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 1026937269984591916) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 639585918575034376) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 8781442902787499622436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 15972810832) (lf 11074084997)) (node (lf 55528894308389) (lf 85771571003420) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 98415418064904) (lf 1728707) (lf 1728707)) (node (lf 69826438324271) (lf 6051252709085342334988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 927837190414786694) (lf 3473785) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 59926672416805) (lf 138554572406908) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 98417028677664) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 7231916388498450808846) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253527) (lf 963877533110681628) (lf 1253527) (lf 1253527)) (node (lf 11363716797751741530148) (lf 1134993975837818910) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510256157) (lf 130853897093190) (lf 6510256157) (lf 6510256157)) (node (lf 9445881521099734106334) (lf 1071941381092147226) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014166282383) (lf 1008913531397734458) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980074653) (lf 1135039059573309492) (lf 16980074653) (lf 16980074653)) (node (lf 13134604253569890156580) (lf 720650712538939400) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244303) (lf 1071946878650286116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 1026913085091496068) (lf 92368640770088) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490495625) (lf 882803942651101196) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762097385646) (lf 8781388846397831544844) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 792721505079378056) (lf 13086588939) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16040468655) (lf 8412426952121298173980) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 792723702357032996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623416) (lf 1062927584633339918) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 85231410240267290920763402) (lf 1116999920575774750) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023609) (lf 9150449844055423057960) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 135805524607056) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14167680482238421467232) (lf 792721500716531744) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 35736342749213) (lf 125357748936804) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 1144046259633373248) (lf 4228341807) (lf 4228341807)) (node (lf 61029808136231) (lf 8191147077034557440008) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440927) (lf 11811733552) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548869) (lf 3375413) (lf 1153029265336959044) (lf 548869)) (node (lf 106113677893785) (lf 1144031966183538774) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 1144046260975550548) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040943843) (lf 8707863076682223829000) (lf 16040943843) (lf 16040943843))) (node (node (lf 7379454317793297612932) (lf 3359079) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 1116994971833925690) (lf 22542605918217) (lf 22542605918217)) (node (lf 129756131000460) (lf 1112485874513608718) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007267) (lf 1071933684510670860) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519223940) (lf 16107307019) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1369129474381430824) (lf 1134992876326191132) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711852185) (lf 135801497845808) (lf 16711852185) (lf 16711852185)) (node (lf 9372081034554964132026) (lf 6493992588950267789338) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10805813403) (lf 13423370284) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 131954280759340) (lf 8120639529) (lf 8120639529)) (node (lf 8657838161) (lf 5682227753418909384712) (lf 8657838161) (lf 8657838161)) (node (lf 9482770506747171700960) (lf 122056528871456) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1153043558988234822) (lf 1597587)) (node (lf 10699552943005363372067) (lf 1135033563021803622) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17248559281) (lf 806221308240166920) (lf 17248559281) (lf 17248559281)) (node (lf 132507057823949) (lf 8781289767206029213708) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 6789194545579406164104) (lf 1135023663994601556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184724396580942) (lf 98416626106394) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566565) (lf 693632412638461966) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 1026927927625547800) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564830864) (lf 8412724189696705167388) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8255168603) (lf 5369282611) (lf 8255168603) (lf 8255168603)) (node (lf 69827243663455) (lf 107762474844186) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 17044242358287) (lf 878307492533633076) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325083) (lf 131956428505132) (lf 12819325083) (lf 12819325083)) (node (lf 15772475619) (lf 5903651732698609958920) (lf 15772475619) (lf 15772475619)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 1153052355081388112) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 954848892573876252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459212463387459588) (lf 12013600776) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13503584176538449985582) (lf 8191075021639542636556) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 88520417992845) (lf 3219847) (lf 88520417992845) (lf 88520417992845)) (node (lf 26941189316623) (lf 1144052853481914492) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852433477) (lf 135800424103968) (lf 7852433477) (lf 7852433477)) (node (lf 991351) (lf 96766553096206) (lf 991351) (lf 991351))) (node (node (lf 12416458905) (lf 1116999920441557020) (lf 12416458905) (lf 12416458905)) (node (lf 1515701) (lf 1080981568916996126) (lf 1515701) (lf 1515701)) (node (lf 1567305452923551772) (lf 140754065293382) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 9408965512754617893054) (lf 8781650062872800903194) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980025501) (lf 1080987068354265146) (lf 16980025501) (lf 16980025501)) (node (lf 134706081079493) (lf 8781370829800298774536) (lf 134706081079493) (lf 134706081079493)) (node (lf 3522835) (lf 8781650068370359042084) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 98965710602284) (lf 1368103) (lf 1368103)) (node (lf 876635) (lf 76973800472588) (lf 876635) (lf 876635)) (node (lf 141303419363505) (lf 792710505600253964) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10109185075051814371347) (lf 107212988088350) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 131403519221903) (lf 9371657643955939688476) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967038103) (lf 135800692457508) (lf 14967038103) (lf 14967038103)) (node (lf 1153058410315284664) (lf 9530114062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957989897410068490) (lf 878300894658461736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564839) (lf 1080980470076440616) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 140746079264848) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304359002353) (lf 8781442900588476366880) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 35736342732825) (lf 138551888470140) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 1026937276695609428) (lf 8523341871) (lf 8523341871)) (node (lf 135255904018658) (lf 882780299124572168) (lf 135255904018658) (lf 135255904018658)) (node (lf 3277089) (lf 11811815472) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 129755526299716) (lf 548871)) (node (lf 123708011454621) (lf 131956428505155) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806492703664705503264) (lf 1080989269927690336) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 2056427) (lf 130851011411976) (lf 2056427) (lf 2056427))) (node (node (lf 122891) (lf 3506535) (lf 122891) (lf 122891)) (node (lf 31338833158153) (lf 1116998270368809024) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449747535) (lf 9529876494) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 1062926485121794060) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 138551552508028) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849705) (lf 1080966175619760156) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711753881) (lf 11812134960) (lf 16711753881) (lf 16711753881)) (node (lf 8389566573) (lf 8191093043734633545754) (lf 8389566573) (lf 8389566573))) (node (node (lf 10805813389) (lf 125357412614188) (lf 10805813389) (lf 10805813389)) (node (lf 12416622745) (lf 123158724870188) (lf 12416622745) (lf 12416622745)) (node (lf 12987084341976450596896) (lf 630578719320277000) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9482770504547611443392) (lf 129753110380576) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 872488965) (lf 3522881) (lf 1071986461069115462) (lf 872488965)) (node (lf 1368227) (lf 139654084452478) (lf 1368227) (lf 1368227)) (node (lf 141300197630113) (lf 806232303356608520) (lf 141300197630113) (lf 141300197630113)) (node (lf 1135039063399416036) (lf 7231817308207136849932) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9961593105864873598986) (lf 3473779) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 828759099802173576) (lf 131956428898400) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 22549364817) (lf 1112511164086730778) (lf 22549364817) (lf 22549364817)) (node (lf 7852564533) (lf 7231844330904412749838) (lf 7852564533) (lf 7852564533))) (node (node (lf 31338296188937) (lf 1135014318682636312) (lf 31338296188937) (lf 31338296188937)) (node (lf 417811) (lf 1117024659453181980) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 122057803939910) (lf 14967070875) (lf 14967070875)) (node (lf 115457101795695841518534718) (lf 999883785980395546) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572614550798358) (lf 1026927929504596020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16845889723) (lf 136355548954668) (lf 16845889723) (lf 16845889723)) (node (lf 59930162520133) (lf 693629114103578632) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178765) (lf 999889283538534436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3178833) (lf 140753327095916) (lf 1105927)) (node (lf 99517145063587) (lf 1116978479159509020) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412634141899923931268) (lf 1062924286836965384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192058031) (lf 9445453618654073847820) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97317584773263) (lf 3539325) (lf 97317584773263) (lf 97317584773263)) (node (lf 61026049777679) (lf 1080956279746527256) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916741) (lf 10738393120) (lf 14295916741) (lf 14295916741)) (node (lf 2040055) (lf 8191237152325639897102) (lf 2040055) (lf 2040055))) (node (node (lf 1515673) (lf 878307491057238046) (lf 1515673) (lf 1515673)) (node (lf 516153) (lf 1135039058096914462) (lf 516153) (lf 516153)) (node (lf 69825498701911) (lf 135804584968272) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841345) (lf 6493992592248802672672) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 7010483411371519295630) (lf 1035935129564659776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138551351525532) (lf 1144024269400817728) (lf 138551351525532) (lf 138551351525532)) (node (lf 1099008066820260036) (lf 738665110377365512) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473689) (lf 882802288686039088) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1188972293469052934) (lf 3342685) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11342766243) (lf 116557896908844) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 9395658764) (lf 1794253) (lf 1794253)) (node (lf 1153054011731837104) (lf 8781442889593360089100) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403111059) (lf 107214464483380) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 8264898035527627112476) (lf 16040583343) (lf 16040583343)) (node (lf 16711868629) (lf 11006271524) (lf 16711868629) (lf 16711868629)) (node (lf 8389615707) (lf 122055320911886) (lf 8389615707) (lf 8389615707))) (node (node (lf 837756402579759250) (lf 963877533915988008) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023591) (lf 9298167911833444024360) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 1071978765091717214) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358969569) (lf 8707745996286051516448) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10625756950164884652056) (lf 1026937276360065108) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575583) (lf 1135032463845720164) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846502) (lf 74772159971336) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227941) (lf 8781650074967428808752) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 122052099571782) (lf 1106053)) (node (lf 123708011454609) (lf 1144037463741677664) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575585) (lf 1144046261780856928) (lf 12953575585) (lf 12953575585)) (node (lf 68726792478765) (lf 6051171644292049518604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1206988890263601156) (lf 3195245) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 10920724719606218145800) (lf 125357748519012) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5302181903) (lf 738675004706947098) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 8781650055176219508748) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 878294296514854936) (lf 10268893331) (lf 10268893331)) (node (lf 106114751733905) (lf 1080969474154692636) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117010369560772760) (lf 107764152664132) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980599021) (lf 7231916395095520575514) (lf 16980599021) (lf 16980599021))) (node (node (lf 1302559) (lf 138551552344108) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 138551887888428) (lf 16711688377) (lf 16711688377)) (node (lf 17248821409) (lf 8707493781512778776584) (lf 17248821409) (lf 17248821409)) (node (lf 3227907) (lf 7231916400593078714404) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1062971565098647632) (lf 4630618117)) (node (lf 55528088969251) (lf 1008889889079164952) (lf 55528088969251) (lf 55528088969251)) (node (lf 581699) (lf 1112485874110955528) (lf 581699) (lf 581699)) (node (lf 1135039063399366860) (lf 84671790792716) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 96217938927759) (lf 3375481) (lf 96217938927759) (lf 96217938927759)) (node (lf 15704998062) (lf 131956697333860) (lf 15704998062) (lf 15704998062)) (node (lf 14698586323) (lf 738678307805233184) (lf 14698586323) (lf 14698586323)) (node (lf 16712114389) (lf 738668408912248846) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428900450345598984) (lf 878300893853155356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466515) (lf 9372080982320913285148) (lf 1466515) (lf 1466515)) (node (lf 8389402715) (lf 974918) (lf 8389402715) (lf 8389402715)) (node (lf 141304358887615) (lf 1153006175592693786) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282395) (lf 1144021519816441908) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953542813) (lf 1144050653250650156) (lf 12953542813) (lf 12953542813)) (node (lf 64328745918501) (lf 8781343808202534502408) (lf 64328745918501) (lf 64328745918501)) (node (lf 3293453) (lf 1153011673150832676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 2617368583) (lf 2617368583)) (node (lf 125905424130181) (lf 131951999713310) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504854511682) (lf 1112477078286237708) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9372026984762366017742) (lf 738667310071709708) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97317584773257) (lf 3441023) (lf 97317584773257) (lf 97317584773257)) (node (lf 11142328850567594819598) (lf 1080987066072563736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416773) (lf 1062937480976498720) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 9445615749340171108366) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 1008913529518686238) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 1134999473395957800) (lf 1515699) (lf 1515699)) (node (lf 69825364451359) (lf 2023504) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590881) (lf 8707601881097975398432) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191210140627843072142) (lf 1144021520621748288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 9298167925027583557696) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 9445471630853560107016) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195163) (lf 8707746005082144538672) (lf 3195163) (lf 3195163)))) (node (node (node (lf 84122371432581) (lf 3342687) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419427) (lf 109962840899630) (lf 11745419427) (lf 11745419427)) (node (lf 1925327) (lf 1062926485121556492) (lf 1925327) (lf 1925327)) (node (lf 958547) (lf 107761535320076) (lf 958547) (lf 958547))) (node (node (lf 14295474329) (lf 13423370384) (lf 14295474329) (lf 14295474329)) (node (lf 8781505959783715618958) (lf 9371702679952213475356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101255833) (lf 1062939679261089828) (lf 15101255833) (lf 15101255833)) (node (lf 17114833147) (lf 130851414065166) (lf 17114833147) (lf 17114833147))) (node (node (lf 981886983952621714) (lf 131952669949963) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543157) (lf 9298275998224501112872) (lf 4362543157) (lf 4362543157)) (node (lf 9371950412022486253726) (lf 15838666860) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751857) (lf 10737991712) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 88521357631633) (lf 1135023667417153620) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325179) (lf 1144050658216755320) (lf 17114325179) (lf 17114325179)) (node (lf 8255283307) (lf 1071931485487415304) (lf 8255283307) (lf 8255283307)) (node (lf 3457321) (lf 107757508804676) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 13153992772) (lf 90117)) (node (lf 106113677910161) (lf 131955758227542) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356162593) (lf 9298185950421209350228) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726115) (lf 1071931485487497224) (lf 15906726115) (lf 15906726115))) (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 1144013271063314484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480325) (lf 1112477078420455438) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395718072385586) (lf 999876089399001100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954848893111255172) (lf 123158389719136) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 35737416605737) (lf 1026906483658686492) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239449) (lf 882803945067020336) (lf 15101239449) (lf 15101239449)) (node (lf 17114816731) (lf 6493974574551758274586) (lf 17114816731) (lf 17114816731))) (node (node (lf 2214830093) (lf 107214463729708) (lf 2214830093) (lf 2214830093)) (node (lf 4362543129) (lf 954865381221548076) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329681) (lf 17181892736) (lf 70925010329681) (lf 70925010329681)) (node (lf 141303956250849) (lf 1062937480238071840) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1335431) (lf 3473723) (lf 14898937926) (lf 1335431)) (node (lf 8265006124671624741008) (lf 1144039662764933220) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953526433) (lf 1135043461646352504) (lf 12953526433) (lf 12953526433)) (node (lf 13429788191944845590572) (lf 8190993956846249820172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112159850864772) (lf 3162479) (lf 112159850864772) (lf 112159850864772)) (node (lf 97318121808009) (lf 1008922874427998292) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972559) (lf 98416626024474) (lf 14966972559) (lf 14966972559)) (node (lf 8121131109) (lf 6051225688587089690638) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 109964250251288) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564880040) (lf 1080980469271134236) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 745555) (lf 16577495108) (lf 745555) (lf 745555)) (node (lf 1153060609606975724) (lf 882790194058133530) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18144022421519) (lf 1026927929101942830) (lf 18144022421519) (lf 18144022421519)) (node (lf 1414197357364863026) (lf 1117009263874179116) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15504023779) (lf 78074452492296) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 882795691616272420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 17180917840) (lf 13221568645)) (node (lf 55528894341157) (lf 810733704497758236) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 74772159815688) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 6493974566855176880140) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837191354318991) (lf 3506553) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 59926672416781) (lf 139654084034686) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043744303020015894674) (lf 87966299349024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547861) (lf 792711604440793102) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954929289) (lf 1008892084880637963) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387172460663054386) (lf 8412580075608140677150) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8389402653) (lf 130849870561350) (lf 8389402653) (lf 8389402653)) (node (lf 9445881521099734106302) (lf 1153006175592775706) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606352326799) (lf 1116999922454822970) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953493661) (lf 131954818629690) (lf 12953493661) (lf 12953493661)) (node (lf 130307497681093) (lf 8191075019440519381000) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260687) (lf 1153011673150914596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 109962438246440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490487432) (lf 1112496869495832588) (lf 13490487432) (lf 13490487432)) (node (lf 9372022478413690945710) (lf 9445471633052583362572) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 792721505079361672) (lf 13423370251) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318524477583) (lf 1080950782456741916) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 882803944261713956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018101) (lf 1071934784022298638) (lf 17249018101) (lf 17249018101))) (node (node (lf 85232590831888008332066826) (lf 1135014319085289502) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 9371810772940340330536) (lf 1564851) (lf 1564851)) (node (lf 140202833862875) (lf 130853897093200) (lf 140202833862875) (lf 140202833862875)) (node (lf 14167680482238421270592) (lf 8191147090228696973344) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 35736342749209) (lf 126457260564582) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341791) (lf 9298276011418640646208) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219110) (lf 96766150443016) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490079) (lf 1062946276331012144) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 90119) (lf 3391797) (lf 122058944790596) (lf 90119)) (node (lf 123705863938201) (lf 1026943873429831776) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806208975238511067168) (lf 9298276022413756923988) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16846282987) (lf 8781650052977196253192) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793767399558) (lf 3408231) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26940786663433) (lf 1135009370343440442) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 78073312100366) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1152998479011299340) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519273092) (lf 16107307075) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1369129474381414440) (lf 1144000075715149852) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950537) (lf 999895880608145456) (lf 16711950537) (lf 16711950537)) (node (lf 2072701) (lf 7231862351899992031258) (lf 2072701) (lf 2072701))) (node (node (lf 10537361549) (lf 116561319460908) (lf 10537361549) (lf 10537361549)) (node (lf 8120639513) (lf 1116998268757737516) (lf 8120639513) (lf 8120639513)) (node (lf 6510223393) (lf 6051162634893771505672) (lf 6510223393) (lf 6510223393)) (node (lf 9482770506747171700928) (lf 8707863089876363362336) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1597603) (lf 3375425) (lf 15838576710) (lf 1597603)) (node (lf 11208532131) (lf 1144040762276560998) (lf 11208532131) (lf 11208532131)) (node (lf 17248559265) (lf 1112466082901360648) (lf 17248559265) (lf 17248559265)) (node (lf 139104396091597) (lf 9445372553860781031436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 828759099802173604) (lf 1008923973939626070) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 184724396580942) (lf 84670381948954) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566549) (lf 693632413309550606) (lf 8389566549) (lf 8389566549))) (node (node (lf 7895918115861830975622) (lf 1035935126880305176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 1080987066340999196) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 12013142086) (lf 6376087579) (lf 6376087579)) (node (lf 115457138711704186634747998) (lf 8707745992987516633114) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52228882915343) (lf 109964250480692) (lf 52228882915343) (lf 52228882915343)) (node (lf 1532059) (lf 1135030259721961516) (lf 1532059) (lf 1532059)) (node (lf 15504007331) (lf 6051225685288554807304) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 8707745998485074772004) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3195211) (lf 129757271130206) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 1008892088102420508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1459221259480481796) (lf 16577003528) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13503584176538181550126) (lf 87970325725196) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 97316511015053) (lf 3375485) (lf 97316511015053) (lf 97316511015053)) (node (lf 34637904994319) (lf 702645107706527768) (lf 34637904994319) (lf 34637904994319)) (node (lf 1531287650685304900) (lf 1112511164489383968) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1040503) (lf 8781442890692871716878) (lf 1040503) (lf 1040503))) (node (node (lf 1319065) (lf 1135014318951071772) (lf 1319065) (lf 1319065)) (node (lf 12416622757) (lf 8412724190796216795166) (lf 12416622757) (lf 12416622757)) (node (lf 1567320846489042972) (lf 122052099571763) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 2105473) (lf 129752707727386) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076303) (lf 963877535526600768) (lf 122606218076303) (lf 122606218076303)) (node (lf 105565599989916) (lf 1135039059975962682) (lf 105565599989916) (lf 105565599989916)) (node (lf 134706081079461) (lf 9445453616455050592264) (lf 134706081079461) (lf 134706081079461)) (node (lf 3375385) (lf 129753378816036) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098481635332) (lf 3178845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154452519) (lf 102264245534764) (lf 3154452519) (lf 3154452519)) (node (lf 12175328519692063621130) (lf 135799081844748) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419347121) (lf 8191147079233580695564) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237139) (lf 107213659177000) (lf 1237139) (lf 1237139)) (node (lf 11745419407) (lf 756690502258327580) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951382) (lf 98417297195044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 1062927584633421838) (lf 2056315) (lf 2056315))) (node (node (lf 102815008792731) (lf 878307491728326696) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 9298113868637915480104) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 140754065293392) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304359002337) (lf 882793493264105504) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 53328528777241) (lf 139651400097918) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 131956429357152) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846502) (lf 8191237149027105013768) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326241) (lf 1062946276331094064) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 130855037943876) (lf 286739)) (node (lf 106113677861009) (lf 131956429316192) (lf 106113677861009) (lf 106113677861009)) (node (lf 96718788228421268019740704) (lf 9298185957018279116896) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 140746616209416) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 3539303) (lf 221195) (lf 221195)) (node (lf 31339370061833) (lf 1135012668878323776) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465167) (lf 12013649934) (lf 5436465167) (lf 5436465167)) (node (lf 2056419) (lf 1071933684510752780) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 139651064135806) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783057) (lf 9150422815860589019164) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117015867253227720) (lf 16577331248) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 14020102025499227619436) (lf 90170288537626) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1319069) (lf 126456924258348) (lf 1319069) (lf 1319069)) (node (lf 16711622837) (lf 126457259802668) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 630578719991365640) (lf 17248821471) (lf 17248821471)) (node (lf 9482761497348356702400) (lf 130852622024736) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1153051255569743942) (lf 2483101701)) (node (lf 1859747) (lf 1135043458626453624) (lf 1859747) (lf 1859747)) (node (lf 9445602264933327044768) (lf 806234502379896840) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1080994218402152652) (lf 693631313126834188) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 81605370723245044522893318) (lf 3506547) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 828759099802157192) (lf 1117015862554853472) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5839167571) (lf 10335182874) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 87970459942926) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261025489527685128) (lf 1144021517937393688) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1482931) (lf 1135039057962696732) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 135804584968262) (lf 14698569883) (lf 14698569883)) (node (lf 141304358985967) (lf 10335338522) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 86441664369572614550765582) (lf 131954483036212) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138001528610971) (lf 138554572242988) (lf 138001528610971) (lf 138001528610971)) (node (lf 59930162520101) (lf 693629114774667272) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195149) (lf 11006427172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130211) (lf 1134992877669023772) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670170696942895236) (lf 1112518859460280328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203907735759) (lf 6493992581253686394892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 61027123585039) (lf 9150395792063801491480) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443416773) (lf 16577200160) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 107761669537806) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349897) (lf 109964250300446) (lf 101715631349897) (lf 101715631349897)) (node (lf 466967) (lf 1144046257351671838) (lf 466967) (lf 466967)) (node (lf 53332690001951) (lf 655411) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808609) (lf 7231862355198526914592) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191075032088930599054) (lf 131954483134528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138550948823196) (lf 8412724209487914467392) (lf 138550948823196) (lf 138550948823196)) (node (lf 1099008066820260004) (lf 738665111048454152) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490073) (lf 882802289357127728) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188972293469052932) (lf 3162463) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11745435815) (lf 16107307052) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 12013633548) (lf 1925325) (lf 1925325)) (node (lf 140753663541424) (lf 882782497476739084) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14161207443) (lf 107214867136570) (lf 14161207443) (lf 14161207443)) (node (lf 16040452239) (lf 1080956280014962716) (lf 16040452239) (lf 16040452239)) (node (lf 14430150809) (lf 12013830180) (lf 14430150809) (lf 14430150809)) (node (lf 8389615675) (lf 8781650056275731136526) (lf 8389615675) (lf 8389615675))) (node (node (lf 981871590655615122) (lf 1008913530189774888) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023575) (lf 1117024660258488360) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194654) (lf 1153057309192093790) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358904033) (lf 8781532972581023940640) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10625756967207516225564) (lf 1035944475614822484) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 136355549610104) (lf 17114341567) (lf 17114341567)) (node (lf 1925227) (lf 999873890375745544) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 129754184122416) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 655430) (lf 1204357)) (node (lf 7084274890716363292816) (lf 1035953271707844708) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17248559295) (lf 9298276029010826690656) (lf 17248559295) (lf 17248559295)) (node (lf 68726792429613) (lf 6493893502061884063756) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1206988891270258698) (lf 3244397) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318121824421) (lf 16107765904) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 792718200235491354) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 129751768203276) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 107212584615960) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607913) (lf 1026930676673052700) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253129368) (lf 135802840023108) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224719085) (lf 792718201510559770) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18144022454295) (lf 139651063988268) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416524441) (lf 139651399532588) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668512) (lf 8781280757807751200776) (lf 140752589668512) (lf 140752589668512)) (node (lf 3252619) (lf 792723699068698660) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 1071978764487606352) (lf 4630814725)) (node (lf 55528357404707) (lf 131951597060120) (lf 55528357404707) (lf 55528357404707)) (node (lf 680003) (lf 882803942382665736) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 8707556834106585333772) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 3408249) (lf 113811198713999) (lf 113811198713999)) (node (lf 15704998050) (lf 1135032460087623780) (lf 15704998050) (lf 15704998050)) (node (lf 14295916691) (lf 1112479278651703328) (lf 14295916691) (lf 14295916691)) (node (lf 16712114357) (lf 738668409583337486) (lf 16712114357) (lf 16712114357))) (node (node (lf 1261038684137005064) (lf 878307490923020316) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1482805) (lf 1080956280149180446) (lf 1482805) (lf 1482805)) (node (lf 8389353557) (lf 2023494) (lf 8389353557) (lf 8389353557)) (node (lf 141304358756543) (lf 999883785980477466) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606352326811) (lf 878307492936286266) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980123835) (lf 1144052852273938476) (lf 16980123835) (lf 16980123835)) (node (lf 59930162274341) (lf 6051252706886319079432) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326221) (lf 999889283538616356) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3342673) (lf 4764852231) (lf 4764852231)) (node (lf 125906229436549) (lf 1116979578671136798) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 1112479277309526028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9372026984762366017710) (lf 8191093036038052151308) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 720655664502898824) (lf 3506559) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11879702695) (lf 1135039057694261272) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 1112518861070893088) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623476) (lf 78070694854670) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1269787) (lf 1026927928028200990) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 1080966176425066536) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 129749620490291) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590849) (lf 8781388857392947822624) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8191210140077751713934) (lf 116561655914580) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 9371954901322555981888) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820014244) (lf 7231916385199915925512) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277083) (lf 8781532981377116962864) (lf 3277083) (lf 3277083)))) (node (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503515811) (lf 131953073455150) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 1062947927746248716) (lf 1794243) (lf 1794243)) (node (lf 974947) (lf 8707745985290935238668) (lf 974947) (lf 974947))) (node (node (lf 12147957893) (lf 116561319952468) (lf 12147957893) (lf 12147957893)) (node (lf 1450033) (lf 837755296490553372) (lf 1450033) (lf 1450033)) (node (lf 16711868617) (lf 1062939679999754276) (lf 16711868617) (lf 16711868617)) (node (lf 16980599019) (lf 140747018862606) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 131954482937896) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 9372080988917983051816) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 16577822828) (lf 1843297) (lf 1843297)) (node (lf 141304224751841) (lf 1062937480237989920) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 123705863954589) (lf 1144030866671910996) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819226783) (lf 1144052857240010876) (lf 12819226783) (lf 12819226783)) (node (lf 7449960547) (lf 1152996279988043784) (lf 7449960547) (lf 7449960547)) (node (lf 3359023) (lf 13153910852) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 1062957271447371844) (lf 155653)) (node (lf 123705863954577) (lf 1117010368419266646) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862583857) (lf 1117024663211278420) (lf 70922862583857) (lf 70922862583857)) (node (lf 16846266603) (lf 1152996279988125704) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379382255801213173892) (lf 3457381) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 1008908580776837178) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 806234502782550030) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 9395814412) (lf 2023669) (lf 2023669))) (node (node (lf 954862087519273106) (lf 125357412974692) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1369121227842879528) (lf 131951864676380) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711852233) (lf 1112496871911751728) (lf 16711852233) (lf 16711852233)) (node (lf 17114816699) (lf 87971265249306) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805813403) (lf 105557613084716) (lf 10805813403) (lf 10805813403)) (node (lf 8120705081) (lf 1135009369000722476) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 1153052358504087662) (lf 53332689952801) (lf 53332689952801)) (node (lf 141303956250817) (lf 1071944679627030560) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1062971565098647622) (lf 1597575)) (node (lf 8265006124671490523280) (lf 131956831969382) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17248559289) (lf 1144050660901109880) (lf 17248559289) (lf 17248559289)) (node (lf 1639378441399468076) (lf 78074720927756) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 112160656195725) (lf 3211631) (lf 112160656195725) (lf 112160656195725)) (node (lf 101716168319113) (lf 1026937272937513044) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714383) (lf 135800021368858) (lf 16040714383) (lf 16040714383)) (node (lf 8121131093) (lf 6493947546356924235790) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 10671546503) (lf 10671546503)) (node (lf 1080961229026295952) (lf 9298113862040845713436) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1007707) (lf 1062957276212330564) (lf 1007707) (lf 1007707)) (node (lf 2089087) (lf 882790194729222170) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121423) (lf 1116999921649516590) (lf 34636831121423) (lf 34636831121423)) (node (lf 11585104751532957909018) (lf 1135023662652096556) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772459235) (lf 8707502788712033533960) (lf 15772459235) (lf 15772459235)) (node (lf 3383707) (lf 882795692287361060) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3227975) (lf 1071986461069115472) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 837755302262030364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 74774777298952) (lf 1613893) (lf 1613893)) (node (lf 13503584176538450182222) (lf 7231844329804901122060) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 927837191354310790) (lf 3539321) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 59926403915789) (lf 1135043455203901560) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 98417028759584) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 792711605111881742) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 1008913529384468508) (lf 10268893321) (lf 10268893321)) (node (lf 11363716797751741530148) (lf 131954818400286) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8389304349) (lf 135805658841158) (lf 8389304349) (lf 8389304349)) (node (lf 9445881521099733975230) (lf 122056126218266) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365609119) (lf 1135014320964337722) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980123829) (lf 1144024268998164538) (lf 16980123829) (lf 16980123829)) (node (lf 130307497681061) (lf 87970057289736) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326223) (lf 122056797306916) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682161262724) (lf 1008898685172187176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 745551) (lf 76970511982604) (lf 745551) (lf 745551)) (node (lf 141303419363565) (lf 7231916387398939181068) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 107212585435160) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 9150296715071022415900) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038163) (lf 1112496871106445348) (lf 14967038163) (lf 14967038163)) (node (lf 16712114361) (lf 1152999578522927118) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590957989897477251082) (lf 1144021518340046878) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 1008916278968844328) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 140746078945331) (lf 140202833862871) (lf 140202833862871)) (node (lf 14167680482238152835136) (lf 96767761055776) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 53328528793625) (lf 16107765955) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 9372062987713613070400) (lf 8523341883) (lf 8523341883)) (node (lf 13208400238163494748198) (lf 8781442887394336833544) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178785) (lf 1071953475719970864) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 8707863109667572662340) (lf 155655)) (node (lf 106113677893777) (lf 1035951072684589152) (lf 106113677893777) (lf 106113677893777)) (node (lf 11806492703664705568816) (lf 1080987070233313366) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1958123) (lf 9445732839631948070920) (lf 1958123) (lf 1958123))) (node (node (lf 7379454317793767399556) (lf 3424615) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339370061861) (lf 109964048859200) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465223) (lf 135799216062478) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 999876089399083020) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 16107724944) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 900815593455075356) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 11811577904) (lf 15101141145) (lf 15101141145)) (node (lf 8389615725) (lf 738675005982015514) (lf 8389615725) (lf 8389615725))) (node (node (lf 1286299) (lf 117660831105068) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 1135012667535654956) (lf 12953526453) (lf 12953526453)) (node (lf 8657838113) (lf 6493884492663606050824) (lf 8657838113) (lf 8657838113)) (node (lf 9482770506747171569856) (lf 8781650066171335786528) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 873787397950718084) (lf 3408193) (lf 15972810822) (lf 873787397950718084)) (node (lf 1351843) (lf 136355549569144) (lf 1351843) (lf 1351843)) (node (lf 106115288670369) (lf 1112467182413004808) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127590605) (lf 6051225687487578062860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593097067773902854) (lf 3359091) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 792726454291169416) (lf 1144031962760986710) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 22549241934) (lf 135800021450778) (lf 22549241934) (lf 22549241934)) (node (lf 8389566517) (lf 84671925010446) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 131954482806808) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 9298185919634883772444) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 7986610246) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634747966) (lf 8781532969282489057306) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882882575) (lf 954870335466537012) (lf 52228882882575) (lf 52228882882575)) (node (lf 2056379) (lf 131956696973356) (lf 2056379) (lf 2056379)) (node (lf 8634112179769926238370) (lf 6493947543058389352456) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260681) (lf 8781532974780047196196) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3244363) (lf 130856782774366) (lf 1613957)) (node (lf 88255274414894044026257412) (lf 1026906486611935260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 1062924286098300936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735787) (lf 8707583855704349605900) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520417992841) (lf 3391869) (lf 88520417992841) (lf 88520417992841)) (node (lf 61027123601455) (lf 1080949682676662296) (lf 61027123601455) (lf 61027123601455)) (node (lf 14295916741) (lf 10737836064) (lf 14295916741) (lf 14295916741)) (node (lf 974951) (lf 882783596988366862) (lf 974951) (lf 974951))) (node (node (lf 12416393353) (lf 1144021518205829148) (lf 12416393353) (lf 12416393353)) (node (lf 1482917) (lf 1080987066475216926) (lf 1482917) (lf 1482917)) (node (lf 1567320846488993820) (lf 122057803939920) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70927023841401) (lf 130852219371546) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606218043535) (lf 1008913531800387648) (lf 122606218043535) (lf 122606218043535)) (node (lf 138551351525556) (lf 1008916280579457088) (lf 138551351525556) (lf 138551351525556)) (node (lf 130307497435301) (lf 6493992579054663139336) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408153) (lf 130852890460196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188963496369373188) (lf 3195229) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6912548903) (lf 105562780467244) (lf 6912548903) (lf 6912548903)) (node (lf 1695949) (lf 98415686582284) (lf 1695949) (lf 1695949)) (node (lf 140753663541484) (lf 96766418878476) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1269907) (lf 13087408172) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 6862945485923151052828) (lf 16040452263) (lf 16040452263)) (node (lf 15101255893) (lf 90167940087844) (lf 15101255893) (lf 15101255893)) (node (lf 8523849851) (lf 1071934784022380558) (lf 8523849851) (lf 8523849851))) (node (node (lf 120409073885339) (lf 109964250382376) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023615) (lf 1080981569588084776) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 14898937907) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002305) (lf 8191237162221244547104) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53330676293661) (lf 963886881576763476) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 1117015866312949856) (lf 12953575611) (lf 12953575611)) (node (lf 135255434215590) (lf 107761266884616) (lf 135255434215590) (lf 135255434215590)) (node (lf 3391779) (lf 1071953475720052784) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 140750642741316) (lf 548883)) (node (lf 123705863905425) (lf 1117015865977405536) (lf 123705863905425) (lf 123705863905425)) (node (lf 11806492703664302850080) (lf 1117024664016584800) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 68726792478821) (lf 8781713103371979554824) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 10920724719606218145828) (lf 1144019868133081152) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6375989319) (lf 16577052686) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 1152998479011381260) (lf 2056403) (lf 2056403))) (node (node (lf 2080563219) (lf 878287699444989976) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607919) (lf 9297996768450533867548) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008923978503880856) (lf 107764152582212) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224768237) (lf 8707601877799440515098) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10805813389) (lf 16107724844) (lf 10805813389) (lf 10805813389)) (node (lf 12953526441) (lf 16107765804) (lf 12953526441) (lf 12953526441)) (node (lf 15101321377) (lf 8190984947447971807240) (lf 15101321377) (lf 15101321377)) (node (lf 3162371) (lf 140748226822176) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1153052355081388102) (lf 4630585349)) (node (lf 1351717) (lf 1144050657881211000) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1112479277041090568) (lf 1597507) (lf 1597507)) (node (lf 1135039063399416012) (lf 693631313797922828) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 87420906365063) (lf 3539315) (lf 87420906365063) (lf 87420906365063)) (node (lf 12483674274) (lf 1135030261064368224) (lf 12483674274) (lf 12483674274)) (node (lf 5704933395) (lf 12013748250) (lf 5704933395) (lf 5704933395)) (node (lf 16980582645) (lf 8707583856803861233678) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261038684137005078) (lf 878288799225069596) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1532083) (lf 1144046257217454108) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 573491) (lf 16846119067) (lf 16846119067)) (node (lf 141304358985951) (lf 1062934181703106586) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88521357615255) (lf 1116999922052169780) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 139654083887148) (lf 16845856923) (lf 16845856923)) (node (lf 55531981545509) (lf 84671522357256) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244301) (lf 1062939679261245476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436579) (lf 963857191340261406) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 1071955126732570632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735727) (lf 7231862344203410636812) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316510998665) (lf 3383707) (lf 97316510998665) (lf 97316510998665)) (node (lf 11142112670088899641358) (lf 131954818351128) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1745093) (lf 1062937480237834272) (lf 1745093) (lf 1745093)) (node (lf 2023655) (lf 8707745986390446866446) (lf 2023655) (lf 2023655))) (node (node (lf 10805780617) (lf 954870333990141982) (lf 10805780617) (lf 10805780617)) (node (lf 516119) (lf 954855485616783400) (lf 516119) (lf 516119)) (node (lf 69825498701855) (lf 1466448) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808577) (lf 738678305187987488) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140627843104918) (lf 1116999922857476160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138551351476380) (lf 1080987068756918336) (lf 138551351476380) (lf 138551351476380)) (node (lf 1062975421309026468) (lf 90169080578056) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522841) (lf 8191237171017337569328) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454791) (lf 3277151) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766215) (lf 136349106503724) (lf 11342766215) (lf 11342766215)) (node (lf 1695939) (lf 9396215820) (lf 1695939) (lf 1695939)) (node (lf 140753663525040) (lf 882782498147827724) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 12147957907) (lf 107215269789760) (lf 12147957907) (lf 12147957907)) (node (lf 131403384938639) (lf 9150341751067296202780) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255881) (lf 11006828580) (lf 15101255881) (lf 15101255881)) (node (lf 8523833435) (lf 9445732842930482954254) (lf 8523833435) (lf 8523833435))) (node (node (lf 981886983952629915) (lf 1026927928699289640) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361316282518) (lf 1135039058768003112) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 15838576691) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358904001) (lf 9445615759235775758368) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10625756967207516209176) (lf 131955624009812) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 138554572865660) (lf 12819325103) (lf 12819325103)) (node (lf 7449976939) (lf 9127378952) (lf 7449976939) (lf 7449976939)) (node (lf 3375401) (lf 130853695766576) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 129749620490310) (lf 1335429)) (node (lf 8264866511433774596240) (lf 131956697751652) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691323553) (lf 9372063005305799114848) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639378441399517284) (lf 7231763265011608305676) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9887652997285959254020) (lf 3260781) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92919941079177) (lf 136352864796792) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989263) (lf 882803943590625306) (lf 6375989263) (lf 6375989263)) (node (lf 9224480056518695862450) (lf 130851279847436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893319) (lf 878300893584719896) (lf 10268893319) (lf 10268893319)) (node (lf 132503030800529) (lf 131954818383900) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867118911640) (lf 1112511166905303108) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249050869) (lf 792718202181648410) (lf 17249050869) (lf 17249050869))) (node (node (lf 18144022454287) (lf 878307492130979886) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 963886874261880876) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 5682236760618164142088) (lf 6913040483) (lf 6913040483)) (node (lf 3326211) (lf 792723699739787300) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 1153043558988234832) (lf 9463472261)) (node (lf 29140078370853) (lf 711654512695427100) (lf 29140078370853) (lf 29140078370853)) (node (lf 811075) (lf 1112496869227397128) (lf 811075) (lf 811075)) (node (lf 69826438324327) (lf 8781343810401557757964) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 783713206245908614) (lf 3424633) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128655344124066) (lf 131956831551590) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698602707) (lf 792721498770374688) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 90169483231246) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 109964250284060) (lf 10805780631) (lf 10805780631)) (node (lf 64325255864357) (lf 954849988058644510) (lf 64325255864357) (lf 64325255864357)) (node (lf 6107602973) (lf 129754385449030) (lf 6107602973) (lf 6107602973)) (node (lf 140204578824415) (lf 10335420442) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357582479) (lf 109964250529850) (lf 88521357582479) (lf 88521357582479)) (node (lf 12550840477) (lf 1008916279371497518) (lf 12550840477) (lf 12550840477)) (node (lf 64328208785445) (lf 6493974564656153624584) (lf 64328208785445) (lf 64328208785445)) (node (lf 3162383) (lf 11006509092) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 810740302977712260) (lf 1134993977180651550) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12027736546106338197510) (lf 792710503654096908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855513644349823500462) (lf 90169349013516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 792713258540826760) (lf 3539327) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12819243183) (lf 1144046256949018648) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 1153057305031344160) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872528070710259515448) (lf 999877188910628878) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 17044376608787) (lf 1035935127282958366) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515687) (lf 8265006128515753967656) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664186958) (lf 129754385449040) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889394241) (lf 7231916398394055458848) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1318945) (lf 117661167542358) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 1117024661869101120) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 792708305905909768) (lf 1892455) (lf 1892455)) (node (lf 3326235) (lf 96762392526896) (lf 3326235) (lf 3326235)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745419399) (lf 864790094165835828) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 1112518859728715788) (lf 1925315) (lf 1925315)) (node (lf 1007715) (lf 8781532961585907662860) (lf 1007715) (lf 1007715))) (node (node (lf 14295670937) (lf 117660831580246) (lf 14295670937) (lf 14295670937)) (node (lf 26941189365801) (lf 109961632120860) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711868569) (lf 1071955128611618852) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 8781713106670514438158) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888236557) (lf 1116999921246863400) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 810743593928343596) (lf 3825639449) (lf 3825639449)) (node (lf 6510338129) (lf 15973376110) (lf 6510338129) (lf 6510338129)) (node (lf 141304224751809) (lf 1071944679626948640) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88521357598865) (lf 1008923977362178134) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325167) (lf 8412724220483030745172) (lf 17114325167) (lf 17114325167)) (node (lf 8255299691) (lf 999873890375827464) (lf 8255299691) (lf 8255299691)) (node (lf 3440943) (lf 1071964470836248644) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 1071964470836330564) (lf 286725)) (node (lf 123708011454623) (lf 1135024766928781398) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862583841) (lf 1135039061720793172) (lf 70922862583841) (lf 70922862583841)) (node (lf 1941739) (lf 122054918258696) (lf 1941739) (lf 1941739))) (node (node (lf 7379454313395251101828) (lf 3539301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 131953878761530) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480269) (lf 806241099852414990) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 1062926485121712140) (lf 2056437) (lf 2056437))) (node (node (lf 954862087250788484) (lf 126456924602470) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1369129474381430828) (lf 1116978477548273692) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295834777) (lf 98418102501424) (lf 14295834777) (lf 14295834777)) (node (lf 16846119099) (lf 8707583863400931000346) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223397517) (lf 107215269134380) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 109964048203820) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 1153057310265835630) (lf 70925010329633) (lf 70925010329633)) (node (lf 141303419248833) (lf 1153009474127659040) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1071978764487606342) (lf 1335443)) (node (lf 1335331) (lf 1117019164512288870) (lf 1335331) (lf 1335331)) (node (lf 12953460897) (lf 1144052859924365436) (lf 12953460897) (lf 12953460897)) (node (lf 139104396091621) (lf 8707502790911056789516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112160656171140) (lf 3285391) (lf 112160656171140) (lf 112160656171140)) (node (lf 101716705222793) (lf 131955623592020) (lf 101716705222793) (lf 101716705222793)) (node (lf 130856783569038) (lf 84667764465690) (lf 130856783569038) (lf 130856783569038)) (node (lf 8121131061) (lf 7231817309306648477710) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 1008913529116033048) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880016) (lf 1080981568782778396) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 745499) (lf 1112519962998456388) (lf 745499) (lf 745499)) (node (lf 70927023726687) (lf 8191237158922709663770) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52229017165839) (lf 1135014320159031342) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564859) (lf 1144030862041055276) (lf 1564859) (lf 1564859)) (node (lf 15369789603) (lf 8781289765007005958152) (lf 15369789603) (lf 15369789603)) (node (lf 3178761) (lf 8191237164420267802660) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1153051255569743952) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 109961632940060) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1459221260487139394) (lf 135798813491208) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13503516619794991923246) (lf 720652911562194956) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 1433647) (lf 1144050654458658936) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 87968916832288) (lf 5704933445) (lf 5704933445)) (node (lf 16443416757) (lf 8191147080333092323342) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780617) (lf 131954482839580) (lf 10805780617) (lf 10805780617)) (node (lf 12416622757) (lf 1080980469405351966) (lf 12416622757) (lf 12416622757)) (node (lf 1567320846489043028) (lf 140749501890630) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 9445881518900173848766) (lf 8707863086577828479002) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 87421577519247) (lf 109964250579008) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980123805) (lf 1080980471284400186) (lf 16980123805) (lf 16980123805)) (node (lf 125909316706469) (lf 8707583853505326350344) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391763) (lf 8707863092075386617892) (lf 3391763) (lf 3391763)))) (node (node (node (lf 747680011046158471) (lf 3490135) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1026919682362613892) (lf 131952670801960) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 876623) (lf 98415686500364) (lf 876623) (lf 876623)) (node (lf 132507192107185) (lf 792710504929165324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1812127763) (lf 107212853870620) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 9297870667660967264284) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134423) (lf 98417297113124) (lf 14430134423) (lf 14430134423)) (node (lf 17249018041) (lf 999877188910710798) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590957988797898440714) (lf 107213658357800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 8265096200508301541416) (lf 1466519) (lf 1466519)) (node (lf 140202833862863) (lf 140749501890640) (lf 140202833862863) (lf 140202833862863)) (node (lf 14167680481138641207360) (lf 8707655924293503942688) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 53330676293663) (lf 136352865214584) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 9372081002112122585152) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526567) (lf 882780298453483528) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211553) (lf 999895880608383024) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 8781650085962545086532) (lf 286727)) (node (lf 123705863938193) (lf 131956428505099) (lf 123705863938193) (lf 123705863938193)) (node (lf 11806492703664705568800) (lf 1144046261109768278) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925347) (lf 129751499767816) (lf 1925347) (lf 1925347))) (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 26940786647049) (lf 131954281414720) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 98415820800014) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 9395896332) (lf 2056439) (lf 2056439))) (node (node (lf 1677910035) (lf 136352529252472) (lf 1677910035) (lf 1677910035)) (node (lf 97318524493969) (lf 1080962877084827676) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950489) (lf 12013928496) (lf 16711950489) (lf 16711950489)) (node (lf 8658067565) (lf 738675006653104154) (lf 8658067565) (lf 8658067565))) (node (node (lf 10537361549) (lf 123158389325868) (lf 10537361549) (lf 10537361549)) (node (lf 12416622761) (lf 1144019866924613676) (lf 12416622761) (lf 12416622761)) (node (lf 70925010214945) (lf 7231754255613330292744) (lf 70925010214945) (lf 70925010214945)) (node (lf 9482770506746634698944) (lf 9445732852826087604256) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1089541) (lf 3440961) (lf 17180917830) (lf 1089541)) (node (lf 15235063971) (lf 138554572824700) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695649) (lf 693629112828510216) (lf 141300197695649) (lf 141300197695649)) (node (lf 9298240007368016167116) (lf 6493947545257412608012) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 828755251310133384) (lf 1026943870007279712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 184724396580942) (lf 999883785980239898) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852564565) (lf 6051252710184853962766) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143619768329) (lf 1116999920173121560) (lf 18143619768329) (lf 18143619768329)) (node (lf 417827) (lf 9371972895929856196636) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 16576544838) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 84667764621338) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431759) (lf 1008913530995081268) (lf 52231030431759) (lf 52231030431759)) (node (lf 16845856923) (lf 1135032458745249836) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 7231817306008113594376) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 90165322760228) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 130857722298476) (lf 13221798021)) (node (lf 88255274414894044227608580) (lf 131951865495580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7822338331541218279556) (lf 1062947927477813256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203907735783) (lf 8781370831999322030092) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015049) (lf 3416479) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026184060943) (lf 8412426949922274918424) (lf 61026184060943) (lf 61026184060943)) (node (lf 1745107) (lf 12013797408) (lf 1745107) (lf 1745107)) (node (lf 974935) (lf 882783597659455502) (lf 974935) (lf 974935))) (node (node (lf 1253513) (lf 878297595452440606) (lf 1253513) (lf 1253513)) (node (lf 2007221) (lf 1080989265498505246) (lf 2007221) (lf 2007221)) (node (lf 1826911) (lf 122053777408080) (lf 1826911) (lf 1826911)) (node (lf 70927023841377) (lf 8781713113267584204826) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122608365592719) (lf 1026927930309902400) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135012671697354908) (lf 131954818678848) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134705543946405) (lf 7231862342004387381256) (lf 134705543946405) (lf 134705543946405)) (node (lf 3424537) (lf 140748495257636) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188972292462395396) (lf 3277149) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 6912598055) (lf 13422952492) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 135799081926668) (lf 1679555) (lf 1679555)) (node (lf 132507124990128) (lf 8707655913298387664908) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1728659) (lf 107214061830190) (lf 1728659) (lf 1728659)) (node (lf 12819226767) (lf 7822176177757792567324) (lf 12819226767) (lf 12819226767)) (node (lf 14430150857) (lf 135800692539428) (lf 14430150857) (lf 14430150857)) (node (lf 8389615723) (lf 1152999578523009038) (lf 8389615723) (lf 8389615723))) (node (node (lf 102815008776339) (lf 954870334661230632) (lf 102815008776339) (lf 102815008776339)) (node (lf 1368215) (lf 1080987067146305576) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 16577708126) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358969585) (lf 107762877497376) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 53330676293657) (lf 1008922877850550356) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 1144037464077221984) (lf 12953575599) (lf 12953575599)) (node (lf 135255904018598) (lf 8781532959386884407304) (lf 135255904018598) (lf 135255904018598)) (node (lf 3195173) (lf 122057602613296) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 8781713136357328388164) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 1135030264486920288) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575601) (lf 1135039062526099552) (lf 12953575601) (lf 12953575601)) (node (lf 59930565189677) (lf 9445795890026731372552) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1206980094170578948) (lf 3178861) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 10920724715757726105608) (lf 123158725263456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449731143) (lf 720660606197432346) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 122055186694156) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 878288798956634136) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849681) (lf 9371783744745506291740) (lf 132503030849681) (lf 132503030849681)) (node (lf 1117015867253227672) (lf 135802839941188) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249050875) (lf 8781388854094412939290) (lf 17249050875) (lf 17249050875))) (node (node (lf 1286285) (lf 136352529055788) (lf 1286285) (lf 1286285)) (node (lf 12953526425) (lf 136352864600108) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 76974940848136) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195139) (lf 8781713116566119088160) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 14898937936) (lf 2483134469)) (node (lf 24741763391523) (lf 1144052856904466556) (lf 24741763391523) (lf 24741763391523)) (node (lf 565315) (lf 806241099449761800) (lf 565315) (lf 565315)) (node (lf 1135037413930598604) (lf 8191048000041778364428) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96216999387271) (lf 3252619) (lf 96216999387271) (lf 96216999387271)) (node (lf 15704899746) (lf 1144037460319125600) (lf 15704899746) (lf 15704899746)) (node (lf 14430150867) (lf 738678303241830432) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 7231862345302922264590) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261038683667218440) (lf 107212853051420) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466531) (lf 9298275991627431346204) (lf 1466531) (lf 1466531)) (node (lf 1126021967331868826) (lf 1466438) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358887647) (lf 1071941381092065306) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357615247) (lf 1135014320561684532) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953542837) (lf 1135043453861691436) (lf 12953542837) (lf 12953542837)) (node (lf 64328745918533) (lf 8707556831907562078216) (lf 64328745918533) (lf 64328745918533)) (node (lf 3260685) (lf 1071946878650204196) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543626759) (lf 3260753) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 1008893187614048286) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 806222408020246540) (lf 56630687948871) (lf 56630687948871)) (node (lf 140203773452463) (lf 738667309400621068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97317584773261) (lf 3408255) (lf 97317584773261) (lf 97317584773261)) (node (lf 11142328850567662002214) (lf 8412724187497681911832) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 2007253) (lf 1062947929088426016) (lf 2007253) (lf 2007253)) (node (lf 2023639) (lf 8781532962685419290638) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 963877533244899358) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 1026913080728453160) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364451415) (lf 974928) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023611969) (lf 90170691190816) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140627843104910) (lf 1135014321366990912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 8781388844198808289288) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162395) (lf 107763951239216) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 15503532199) (lf 138548129792044) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 16577036300) (lf 1794255) (lf 1794255)) (node (lf 1007733) (lf 8191237151226128269324) (lf 1007733) (lf 1007733))) (node (node (lf 14295670931) (lf 13422952459) (lf 14295670931) (lf 14295670931)) (node (lf 131404458745999) (lf 9297915703657241051164) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950551) (lf 16577232932) (lf 16711950551) (lf 16711950551)) (node (lf 8523833403) (lf 129751902421006) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983818403986) (lf 1035935127954047016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 1144046258022760488) (lf 1515577) (lf 1515577)) (node (lf 9371954918370892693662) (lf 15839158380) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358772929) (lf 87966299504672) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88521357631641) (lf 1117009268907638868) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 139654084493438) (lf 12819325087) (lf 12819325087)) (node (lf 7315742819) (lf 1062924286098456584) (lf 7315742819) (lf 7315742819)) (node (lf 3424553) (lf 140749300564016) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 130849266335814) (lf 1597573)) (node (lf 8265006124671624773784) (lf 1117018065000661092) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 9372081019704308629600) (lf 141300197744801) (lf 141300197744801)) (node (lf 1639370194860933164) (lf 639588117598289932) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 85771571798148) (lf 3309933) (lf 85771571798148) (lf 85771571798148)) (node (lf 97318121824393) (lf 138551888052348) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731087) (lf 1112496870435356698) (lf 7449731087) (lf 7449731087)) (node (lf 2007157) (lf 140746884644876) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 878304192119652376) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607889) (lf 1144024266984898588) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 13153894451) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 8191147086930162090010) (lf 17249050861) (lf 17249050861))) (node (node (lf 34636831121435) (lf 109964250431534) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622809) (lf 1008922871206674476) (lf 16711622809) (lf 16711622809)) (node (lf 7181475939) (lf 5903597689503081414664) (lf 7181475939) (lf 7181475939)) (node (lf 3416479) (lf 96768029491236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122437) (lf 3342661) (lf 15838576720) (lf 1122437)) (node (lf 55528357437477) (lf 756690508969213980) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 74771488727048) (lf 1614019) (lf 1614019)) (node (lf 61030076833839) (lf 9445426597056309575692) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 927828394321764486) (lf 3449251) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941055082509) (lf 136355549151352) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 882803943993278496) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 8707601871202370748430) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893321) (lf 954870333855924252) (lf 10268893321) (lf 10268893321)) (node (lf 1387139475112869924) (lf 1026907583170314270) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8389402709) (lf 135805524607046) (lf 8389402709) (lf 8389402709)) (node (lf 140203773386943) (lf 1062934181703188506) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606352326807) (lf 963877535123947578) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980074677) (lf 1144024268595511348) (lf 16980074677) (lf 16980074677)) (node (lf 13134604257418382426148) (lf 720650711867850760) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211535) (lf 1062939679261327396) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682362613922) (lf 1144001176435408926) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 98531217821735768159698950) (lf 792710508217499660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762365821102) (lf 8707601870102859120652) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 792721505079378060) (lf 3309953) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879702671) (lf 8264852999531353325596) (lf 11879702671) (lf 11879702671)) (node (lf 52232641372183) (lf 792723697793630244) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583224) (lf 9530032142) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 32437673631771) (lf 131951998779403) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 1080969474959999016) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 129750358917200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926620958785) (lf 792721500045443104) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 18144022470681) (lf 123158725681248) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 1135039060378615872) (lf 8523358271) (lf 8523358271)) (node (lf 61029808365639) (lf 792708306576998408) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408159) (lf 999895880608301104) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261177481) (lf 3539297) (lf 110512261177481) (lf 110512261177481)) (node (lf 15503581351) (lf 109963243552820) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 1071955127001006092) (lf 1925339) (lf 1925339)) (node (lf 1007699) (lf 9445615748240659480588) (lf 1007699) (lf 1007699))) (node (node (lf 14295670941) (lf 123154966773771) (lf 14295670941) (lf 14295670941)) (node (lf 35737416622125) (lf 954848888547016732) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101239497) (lf 1153019921904435236) (lf 15101239497) (lf 15101239497)) (node (lf 16980598971) (lf 9445795893325266255886) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830107) (lf 1135014319756378152) (lf 2214830107) (lf 2214830107)) (node (lf 8120639541) (lf 109962840096812) (lf 8120639541) (lf 8120639541)) (node (lf 8657838175) (lf 16577839214) (lf 8657838175) (lf 8657838175)) (node (lf 141304224686305) (lf 999887084515360800) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 106113677910169) (lf 1026938375871692886) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 1080987070099095636) (lf 17114325151) (lf 17114325151)) (node (lf 13355992209000642732130) (lf 9127460872) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3457327) (lf 1153029265336877124) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p36431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de65bc8b710ea62dea8f6c2ef06e947ae02e803f01051ce639c82f70cbd47a617990568c171a4c30585ed0cc5479e2c6854aa3cb0cec08351e38c221a728f0c19123bf052c10e51dd845a0aea446c8bf1119476e30682b8900f20a440351d985e618348af48af915e1a0a8ebc02304c14756011825ca38b0bcc30691c48fc721f43f151d3a33a214a44cc1cb22f901ce44c88c910a501c6039800100e147463db87e903e9218e45f8862a39f1844307869ca39b008c15a51cb80ba031c06051c985e6466a8cac73723291fae41487eaa38f0bcc33146098c16182434e51c5857a008c06251c3887e010c2308450a383435480f849b20314356248848f204d217686a885ca37f04b408151bd8a6205d28ddc233057945762cb915ca3731cfc2ba51b78e6e197a8dac047014d46ce221869ca36318348578fb4a353061c8d480a0a35f15fc2a551ad8696041a8a6d14d044546ae0a68374a35311c40b951a7803605da8d2c047234708b412e47bb90521eea8d0c02301811fa645387e8a33f01740639140a33b2324436519b8c1a197a8ccc019017d465e3068480a32b164c2ba519381864646062918f80ba038a8c6c2f323171834857518980ba031c05f5187822e217a8c2c05d019a02fa8c1c03122ed46061d0917f8c1a0af28bec0ed0a6205ca8bdc031013145e64028858a2ef119c8aa51758dae1b4c2bc517388e211b48b8c6d70da615ba8b7c47305d608c415b516d839e0ff4062516b854a02228b4c0d122cf0ba40605165806201ba8b1c1030786041a3edc8a70fb54586334865ea2bf08b415e515d8e6e15d28adc04301111c5e38b871d0d3945661d68708a2af08b41305155a28e02628a9c14b22a31354081514f82961354076804d0205453620f842f06e9452e237914986720cdc0165147a0c618828a2c28f04890ec61d88708a2871e4c32a878ca2830bcc060480590ee201289fc2730189445e01c9116a27b121c053513b837a07041ba505384da414a89cc58b0961227e43b889ea26f12140534577809e114a2b9c57708ee15ca329c47908fe15c2326c6530c9a1202866c6d307f243323a2c6d30e8944d6021846108a51ef63de88c70f4d390e0c08e42a2670d7c1ad81da909f213c2355131906e214a897c099225b12ac87ac7bb1052216a3d5c8b70f55234e87a88d2a257232444c51298a3614543b791278d721ba2892c3f30eea10ca1d2c32d02be0e92891c32d0749448646a88d28dd31b441ce86e8a23f14ac0d58162a23b0dac219511ba22a026241bc8c9106d44663eb87b0a22f025c22491158f7620a441f5113908a22dc3e0511190e6231c428510f8d9a414a418c83110662342886c14f0109207646a881c9b5306046d4510b84ee17b2405c82d08151e7e3cf880b0685442608b84b309c5441e0eb8342a1af435c1a151058da21ba2881c1550109431636890c4a203055410f50ff8296040287ec6d1073a4312838c3fd0cb9217e36486a520ba1b7c87a885e901f0a541ab90710fe91e8e3d1880e86870cac1a150fb8da61be43a050f9919e217287bd0ef026d434636a90d090230d5c36f881121eb235445c50ed87121b2487647f991561fe2879c82f117b22fc45e50f1827243be3d088c2a1db0a6436f90eb8ff222ac46041d7a19e22ea0e9c1d306d6075a874c1f10f66439e46487e6a1cb1e8c41850e38b461742870c40b0f9f1f3c09c50df9b6a06046cb50dd90ca223e455888ea1b71b4435b90d106ba1ba286cc6d10d760e4c37450d7a1a604d286ac8cf0f9922b63e581348f4b1e944568682a1a7433c3e650d18b4617b2867c8cf101543363828744a1971e9440883568fef20bc45f87f69113235444450c9826a431e1ab90710f951f3e3e788bf105d431635a86e8a1870e1c14c81390ff222ac3e847d382aa02223d0c7a10fa5430619a86d30e0a1a7285fc14f011142f61f090bb8de60e8a85cc88911aa1f2a85bc23f052942d644488d50fe942ce46a885ea163181c857c22d056d2d8e115828296c31a4c2e9468986ae41c441545db8daa09ec2d585ea8bab175434485da96bb2d8c5ae875316c141be235809d20de2122856cbdd18461d4461250ab837642a60768172a14f1b0c2e850a58eee0fcc3a250a38322011405050a1890e427e02380a29137226c41cc8b7107141560249054a13b012424280a28fff22ac3ff42b384ee17ba156c2ad06ba0aca84dc037057e0264401c3050f662324401509985c219723cdc0990f6a1e6c41c844aa12f1edc84ac8a710dd424e21b85bb0895424621b85bb0076112a847c60109014236119869ca117051c0805089907a1fce43b87f2a10f14b434e43a9875206e40b85085859e41f2841c5310901418601b90610133023c04c5081807641fe147805500dd41f604880aea0f70b7c0605079872e10ca83bc4e10d06218483ac8cf115d21064638840a0e70d5c404907191aa2042837c8c70f6141b602d80aea0b70ffc37c905aa0d71ec4834c8c70f79419e0a183748faf231c3eb50658fb223243df5063913e21dc3dc506184921ed43f8c8b70fe1417e1ec83a3865a0e8a82ec4b309c1416e36985690ed61d1282cc6d504ee0dd282bc4a50189096612982590059415624284508caf1b4c32b85f184fe17c21a0c3790656090c1a050538b3a178a36dc6c90db52b4e1bc838315a5) (ReplayFast.packedGroup 6 0x8c04152c58c0a180c93d52c385e60af2960c43f0906120295fd0d10cb94af629a83b502ed4aee142806ea2a301348a851f1890647c294dc49d25354a8e07784c2a3e317348f85113857e0a3c9519074a11b41a4846906c82171174889906c820b042c00d8104a5730afc14792b7a2f647cc8b252b58c0e0ada959c15704494ac615f917aa55f14cc34e52ad85e642c2955c59d04da178c35792a9911621cc2df52a7836e48ea94ed29d012d4a9615f9081254747cc8bd52a1906e1eac939d27322f54a7e3ea8886a2a701348a9529d8f6a1eac036529b835602b294cc487252f00f406980a2a52b0e7415541f7819a01740fb81c1037a233404152938f7e1ecc04d52918f620272947c04f0b9a11523a4c3f90e0a1d2240bc5bf110a205a946c46d08f218ca945c88f0fd94a2605f806306e94a1e26a8454a50b18043338632a487127c921528382aa020a940c0e502cd49fe2518574a4fb0b7c858527b899a134c34e52798a4e059a93bc5210a91419e0a99066a4eb1eec04b5273807241d411f844aa11b0b1c858416d82da14cc29a908d057549c624185c90c6e1afc22a526f8086135492a526d8fc6236c397526b8e6e15ba934c37524cf0484092802ca4cb41a405647db8fb61f0c056526386d20aaa930c2850609497e3878624a4bb035c8fe801d013d496e0108084a1071284841525989aa113a92bc2c720f94956230844ea4a716bc2628454a4a311fc459524f8e1e1882926c1550115492e023809ea4931e8409c42218b320882923c0d7213949169038082a487014c842524181b210c410d523f88620364111523d9106222a91dc185215148e62ca8570a46f198c2b985dd09b6117a91ac521109d48ce16390aea463149c0b2522f904e2372916c04d08a948ae234854aa45306148845227803a0ada912c5c70b9e1a72911c531116548860d6881aa43f1adc2d185d2a43b1cdc3c741438286233290bc04b242d482e3eb85272416058a906c7d70a4e059c905c015102547fe02082a30105472620e920ca38300c404b51b980a602b28aec2c322f5052609e814906e9447e029907ca22f11e415b510981da040a86ac099000241f282ec2cf20d9414e0d588ab11bf003405648d5804e0402467c5f5059e1922466c29f054e0dd2464c0530f6241a483e480f8062203a305c68f0c15231e04791168f3700e43cd48bf891a47fa45bc48d095922d621b920a8e73129439c48b389424572458c4a1237122be36791089157024c88f48a38d9a414a2f2c6cd0bc9178e36685e2889310dc224444d886e1132223c437088d112e21b844a89c31b3c27048958d9e4172370c6c90dc11b7636486dc8dbf1b2436f44e38d9e138a397c6cb0e5d1cae365872a8e631b2c398472d8d961cb222fc43908bd05a6049816882c3024c0b041678126059a0b2c09302c9116621c845888bb10e422e41638126058a058c09101610cfe195833e868b0cac1a240ab812202aa059c091016502b604880ac88b710e422d4097811e025a04dc08f01350276047809c90fb20a48e04833894a4722414c48d21a903a641980e8904f20cc41347d590661f523e4c8bf0f911e76414879c8fbb20a43ee47c590521f1240ac8c91029005e46480168fdf23243f7486790fa219a442c8ab1109220e46788ae8453233c1144797919e1e5a43bc8cf119921ce4678882903f233c40f47fb91aa1fea426c87711bd1e6645b8798908b22dc4224813918e204a3cac8c70f29212e46388a29093231c4394683916a1a0a40cc8b30d05205e45886828bff22542ff446b909a11aa40ac84b08d5204e424846a86af20641ab47ed902e0d5a3e4c81506ad1f1e409835684531fb411440e98f9203a23cbc7c701d1005e3cb80168f3b1e7400b47998f32005a3cac795002d41b624c809120d9486e0218450a26b10fc89a510b8daa442a2bbc43f0aed429636990a485671b5415947418da61d02569c38515a51d2636987488e871b4c3a144c38882130a227c43f089d1d1e36987468bdb1b542f645f18daa17c22f4c6d50bd10d0635883408bd71b542f545ef8daa17ba2d6c4430b59115621f845488a710fc2294451887e1142275c6d709d547e625291f8a4331de487e5055887e4152453c0d105be06dc0618479215d21d64538874a42f0dd40a4834b0201485641b87a8a41f03440a391eb054e0a7c89d920f043522a643b88a8a4271c9c3245211894a0ba432e5167894a459a907d13b01a21074186837500c602f2901c147240548362169206815f016c04884390f521efc421806d00de02b4057845b02260f9c135880ea41700e416285bb0f35482604887a90f7e01b4056812d03320872903c05f240d47fe04791fea40f01841ba5203a406040a902c5f50c91203e8b2806d070e203a3fec357102a22fc3fe82d6a407008404150b5a16a0a5244dc89b0c3d480601e80a0811b00e404651ff806202323d7c8290f5d023625688530f66025a045c08b003202328fec60d23f70b8415b507580aa4592133c3570d0641d4409425f84ce007412f51f980ca0bd406051f7838e0dd28e0d1c1092a125c81d481b86ae20cc40d47d991921f628fac027020d46ee30791baa1cf0dd403282eb018921b6873886ca3e71ea43d9c8c90f6547c621f804f08a147be4e689d90ea62752437c86f114e20ea5bdc7030e89)) (q (ReplayFast.packedGroup 6 0x50a4429919d0f664ffc2228437286639742438fcb0baa30447ab940f1e26024c293817f102a152c38786151f9e164c594540f98223d5ca14885120d2226475e9435281d3046a14885120d24ffc608819903863af4056943580b63ecaa19c47127f24fec0c190ab9e2642ac7ab5431892646e2a17c05b08b950b606c8224a85750448bd5429a7fe12aaa13c17d0586026aa03c7b320d2501c04b542583023c4aa11c039274d5086042808704e64cba999c03d2665507e3938560a83b0e6c1575147a28e0272a0dc2df2833109c193541780b6116aa0ac6070575504e2cc842b044921be224886f0a9150460188053223e02b48b2806d07ce044417e826b101d503e0569305033245f47e2540d829a502e1a48100a81305eca025407800202b2a02c47308e20eac0bb9403804e0aea91dd3f71e2530462388c111f52120c2428fcb1f7a3974255808f10a621443d9919d24763c4c2938181012e026c2a580090c32204a608c471182248ec7894c119822214c2558fbc9823149c0498445086e11c43d9881527f6397424381911f9617542fa8fcd1166497433a85951752185c60853ff886e11c42be858b0b123f147ab8fcf095a214c42887b30fb220dc8349403247622cc7898fcd0126149c9fd88131cba17d49ff54038332070c0dd8ebd1e2602b42938001001a11242a08162a803015422d53ff890e3f2a9fed13108914fee0c093f98072025a14cc38105314fde07683ab02ed4cce2439332a7eb12948e553f3868a434c09b53f184da0a5a31cd0d904b918c631884730c7117c632885f090ff09cc15547f78faa21fa209c02d229209e41ba429985321fdc20946fd8222079409c46fb8df61bf424053ef83fa02e40ec53ed87d21cb29f5c019004609929f4c2f70382030a3cdc4370f351dae37c876b0e454f9e37b9122a7cb1bb439653e38d560e0c1a153e18d4a04d487786dca7bf1d441ef840ea7bb193c3a353db87ba103a9ecc64d0e854f5e0888134a7ab123c25491110ab94f4e1ee93d18eb60e1436e90f3a1e6103a9e7c447086e185440953cd88ce215425653cb892612b49ca907ca793180431a53178df21d128d7c521235d424e3da87b31072424c98b844aa78f00dc1628098a78b199c252865ca78715f425453c1a70622da9dfc58909514ef62f9870b0c69466605184a3038646629ddc8410f564d52261c4c325991a0644688630bc61a04270531780aa1ea4421806d00de11741c39316a7731eac9ab535580aa14849aa53b78ff220329dac0d10386088a94fd29f0b7d4ece23f8632a76314c49d7c18b21514eb69d493aba1ea4e329d4c031274f060c04b53a5a71612aa935c4a124d54e8e93287a6a74342542a3539f830a42aa3ccc7990f694e7625181c3017d4e6e2188224a733162c0ce939789264e4425553958f8a216a9c9c81310a14e46428906923714e3e0ce80aca71b162c255538b8f5e216a9c4c0170f2e1f1a9c3c7370ae54e16261933ea707211442a5381a1ea025a2a6d1d30a994dfe018861f26fb418c04c537ba1ea02629bcc527102949fe0e1927ea6174c2c2705377a5ba1a725a1c1e9168520068348800a2d705348b55375a112112a9b9d06926b14dc60108088a6df14c40ec536d8c02197a961c60d25854dae007806ea6d3121c0515367a11209229b1c0cb26c54d960108106a6c70b7c05180c108e6008c15b5361906e112a99dc52f26754d7e297852d267d4d7601d85bb08994d6e30a8814a6b3016c24c80aca6af00d4224935700d94d562928523006a116c036811326a94d5e26291bea6ab1124225845b08ba13242ce9076a64311342629320a6a746241fd91caa6a30b3c058534da69a11229a7c03d2665421624f9084a69b21bc93b534b8e1e16342a6534986fe1b729a3c70507f21d0a9a2c4a3039646229a1c8770e254d0629a8533267f170c2e4869ca67b49dc98287c510e14cee3088480a67306748dc5337890a46d299ac049090a4cce06a80a2a66316ec97d41c9833242a20e3c1c7039223341ba814d23d541ee02e907aa64b010c21f84832436113c2e192c5264a49ea997c159028a0dd2996c49b10250bd617a82f706e94cae0d081f2a653053c02e80cf23fd47b617591eca64f07340e78374a4ef160493b53258a6a120283dc0cf20f54c8e3d487b323814c86072801302120cec126531f84aa00b2413c8270d054c760d0852b02c546b60a891aca637018c0328374a5f3120c97c51f7839247da98cd2cd09014c5e13690b511454c56241926ea4b301342419258a627206c43484e1112a148c2a453118a4e06743ed8162a61f0544986c14106e94c2e40d8868a613053c88450bf807e42fa983c041010a022415180dea60b12740d380aca60700fc0a78102a603139426152ff80b612640ce817d25fb02b48358096a5f717d430f52f98b9a4a1297bc027056d4bd6029806ca5e74b4404b50838c1a420a978c2b705764bbe13992ed87ea0be289bc049226d4bae24391b4a5d30afc04c52e7846616b2972d2cf20d94b8e16d82b6a5c312740d580b0a5bf03b4080825100594b7608086c702054b6e0e184a323094b6606684a523f244ec8c252d7819a01748a0c4a5228145a62529168a5ab05548ff52d381324b4688a844aa59f1efc3d98098a59b1814301869ca59708cc2eb52c988ba0b1c2ee865ca58f) (q (ReplayFast.packedGroup 6 0x45e418355258306026a9fac2f327e9548e0ce817d01621efc3d987d9012e00140b0552180820d1c152825caa3f00f406994e2aa3b0c141c08306aa3700dc974551986ea47b41d382b4aa2f0a3c15f830aaa2b0eac0b8416381ce04440b153f7831a4fdaa89c2c72315544692182cf100151d624e947490032004182550f88fa198a940c3a1250153be02a94ef116d5436358879eaa171834331516b808245aa926c0d92499542623982baaa0f0e848ee51d3a3a6152aa82c47d0059540e0a791eaaa03015c0d180aca7474e8c03651d78032475aa7fc497295953f60209156a9f7168c2f454f990f21f1405654f7804e05daa7ac12d00e153ce0cc812d0af6088aa78c49300a612b4a77d38b00dd53b645b938b20e953ae293819d02c953a60bc80270569539e02e82a7053e539689d80bc837306e410d54e3832a027aa70c34d04b9537e298919589424652a6ec18d1131536e0c9842b07a9536614e822b04b9535e075813f020d53560c08162a9a7181ca5754d18b96171434e54cf818a081406054cd8afa123c25754cb8856109c33954c98922123c80753b388e24ecaa63c04308a553161bf8344a9870b7c06184790571530613694bea42f012c1a68263004e0cdc1159216a97f16742f254bd834a46e2a5dc491095d52e6850820f25d552de1d582b8a82f1264a0b53638bea17f440b48d991b21cba964c05b20d22104964907ca44f032c16f92270146006400e91170181489e16f846d08e6489c9b140a5890e0292a5ac52702fe058a92ac03d090a4952a59c035089152c601c8448a47b16742fc923d221d505e420906900b6505c056943789b650daa57c22d07560aeaa56c05508b952ae1618098a9530b0c8bb54a7a0e64f8aa52c18324eb152c93a8870a94704b411254a1a232025aa4fd11902c9527638f863088431084150832886a70df409a413b822e2252099c13b06a604ca395c6ed0e5552460189490a93712142275499a1ea22daa4bc36f0561525682987b0a927014c24987b10f6a41a43d5907d015a01bca31811107ce09ac1c390c8a923014c24993a5a74a01b2a47c14f0a39523624b845aa917009c00e8106a3eb012c8fa8264a91343ac36f5487845a0992408c28b102152162ce8266a90705f49fc5481892212b2a3fc19920ad51f60258107004e098aa3dc04308a951e624c9416a8ef124c2555475835646e2a39c6a50db951c635f8722a8df15a41ff8746a8db3af476985bb1ded51ae364838b02221f22a34d225009e1152a33c053274601baa32c15501b9047676f81ab1e65046608e81190059518e01a806ca8c300e404c4c85892641f2619cc8500a630caa2fc2ed05e20dd2a2ec8510959414e3eb9069093a414aa2dc7b310a612b2a2cc6652791515e36b86d10a2d4bce01c92f2a8ab048c0165453824200b2a28ce5d0b763a6a055c05301550a661ed830104d60a62a27d12110f5513624980b0a89700fc02280dc8167016c24c80b2a893124c2565349a26212b2468c6a726911e8e3d188d0a88f00e488d8448a88b124c761544388fe11dca20c6d50da61962a1fc033287b014c037542d88fe11c40539429803a0aea9adc053279549960258100a47703ac08050aba0d241b25e1cbc3163a057c5a248aba0ca22aa679d2070111304600d80190255250e7de89431eae162c6798853182133ce7de89431eae162c91d919d19e651024a1d23b2156250c7d484831f964714789852724ca064c9ad87b7212a50b42a5870f285150ee2fa8491102550b60c9926521563ef42c494299f9e052ca14526583263ef4a1691c51e2649949ad542d8926123c75e81c31f894d6e91d90ab12863ea42418fcb090a397404b809b00620b0c6ea8f9f028e109ca1652658332149c91d8fbd0f621ecc83487d710a6058c00680ad1d7a070c9e18fc4a477250c7d484851cba06049ad514f80a649943d850ab92863ea42428e5d08e2453ca1d817b24760604855543ba29e250c7d484831f9650ec387943ca2c31cdc8b04cf392863ea42418fcb090a39740478fbd08da1ecc3ec8097013600140048619287e3c4c293816302ce20540cc819d074212446798ebca87715eca1d8853233a51062a585271e2650fe0c69404a87b164c7e7543b8af63ef4608cc11095d47160c49404a29f3f144a18fa9090a39748e2817b247606047ab914f1e2547162bd89431f5214847de84851cba120c7e5848f238a152c896808f012e026c004861927274e4c257494392863ef2a1cc2c30c4150de0cc8570a86b064ca14c42b043d503e46f8162a81306042938162a7ff1ecc9fd51c5a12a215c2574cf3a38a3f324a1c943182312347d9494392863f14608817b2852214c3d993f92869250ea1493ff0a42214c42887b3281e3d5ca1b894319e639749fd935ba8123c4a679c7b3286e250c41b919d086e11cc67b8cf3090e01147e5935b0a8e13140a58103020a009c07580ed1e26024c40a85f506923f349e7c2bb056e0fd41768374a6b715142248003279d250e8ce87b3088a10dc9fc854b1cba121c7e585d50e1e3f3c2cc8b2912864d6aa1bc17b03224fe472e540fa81e508ca1ac1971cb9503e6088fc5280a3c4ca079428a47711c40bd817f247550ce290848f1029503e429885b0fd61f648ce87b30b0205fc9fd81a124ee4c7472e81f1098a039402291be9823) (ReplayFast.packedGroup 6 0x32be2248a6ba26212c244cc89914d644646538c9b831206dc64cc6072b8130be013817094d705845358c9b2bd6446464c82bf2a361ee43d987f310a64514a668c2f25b632ba64dd119193529ae0c981b72b5d22665358cc32232508c0c18ca70f6e063484a88991a961604290854b0e164fdc65bc471192f11fc31b4a6ba23229ac64b94230f66214caed8ca094d70584685832d031a181ca6983ab296e559c05c8a6b148a0afc0c18cb69a1732f40c6942311321ecc68595f790a65332af5c04b069a521a0b0c1612bcd57968968096a78b128c0e180c2a513007c015825c9b03128c0624d6d868e097a541c0ed02f12a0623684790c6d29f61ba879900c603ac23a802c94871a1c34985d68f3344ec944412585d2129430093c522ce197c1928327018604941ff839520b1092e36b812706e9058630382df24fa0adc011824b0cce19ac0b080bd0182128c30382b90e920adc1188799296e290c1958ccd084e0c84157838f073a29f45418a810eaa3602521c3f7065607740ea835f055e0c841dc83b70306290a0b0c60705be0adc01180d1199a57ac198832d007205f404b87b10fae058498e8199018a128c6b6424b8c0e0b7c15b802304965794060424b81a2333406882df0c0e52dc15c927d04960c8c1dd86312beb16bc9bac18325e5092e14293750b5e092a9bac32b0c62060c9ba424b849632dc64c817d25e5092e01c824aabe7446464b424b865e0cac12555f18c0e0aecae992caa6eb0f041df8b0e84974dd412552138936484aaf7c6bd0bad579623695e4992300e4ae488b68f331e64648911920f611e4af555edaae22142af5c2df296e32caaf4c44b22625332af3c7991921579630382df0c6a0ae41dd8326abc716bcaf0c70b0c61577e1a6825eabbb033c060464188ce19020dcc0d90371050e06c8142a6cf00ec9b354e7819a539a9f9c37d27e54c460bf931082db11fc0b652df80964b7a906c0932419482e049920aaacb43ecab2555f8d52557a86ac49321a91f3e0f187cea9ab0604a6a48318eb620c2aedc48d27194f861c593e0a7af0df49eb53d38d424f4aaecc491277d4516019914483af0dfc0eb54eb82fe53aaa95c5972a55575e35186dea81b00fca0653c585d24f129f7c3fb27dd03a619880e884530cbc114479786621e5aa6bc03f29ad536602094d8a35303248d4554187be5502aeac0d729c550be24c942eaa730f94a9c54c58d4e53129f3c3e527cd4fa625293e8a60314b498052238376488a44dc89b089545b6251916caba7181c8ee549b8092526a973c60f25cd574623c8634ab9f112c974d131289141969708ac9a0ca05a2563c03925d12a565638a950eb62b22ae6d5c90959572e06c842706515726898844a839305ec0e455a987de0be2974d2e9057e1ee43f995a8ab8f181c31a55c58a7618722afc5210abd570e29893f6ab830eaca0181708c8314842be8641299a56fe8888560a7574eaca1141b581da0ea4213818527ee0eac23f956705760f2c15c81b5004600741a48412ab7b15fca0f55bb898a56c2adcc18124f156de0a8940aab6b1b142e847999aa634d42498039086e0244198832f00b61e543cc883510a211242a084aaaa2b0664a8a511983024fec88c9278837300fcacc8147030a050c8e481b8a61300fc98455b385c252daad8c03f028e48a293cc331065a49e23ccc331065e00e43cc93f8a0e341c432c55af81da5452ad6c2c7296d538602594e0ab57052493255a9865e0cac01b824cab4f10dc46355a5892610dc0488331065e014c01a84ad0f3a216a8a2c32f06564512a31c05528c5568e24694aca6630b0499843a983120ea20a1d5a3010a050c04355a380c2017c83388cd011556861dd83c10435567e1d382dd05695676303959b874e0ae2accc03f2205565e167909aab2b0b0cac9d38d21ea5492ac8c05d019a440aac7c8bd1041563601e80d5013d562e0b9958988ee02faac3c6610ac156168f98070a413014c904556d891e55b2ac1c05326095606290854aa36711048d9557f831655f60769356aaf7062c44c5579806655de14794eeaaeb4674895854908d2187aab9d51320d909260078248aae310e42908495102555be2b48744a50f0134943539f8a624e7a947c483251d4e46249939127194d9e9b3844aaadb161425554f9834e12742c0852129f155ae249938caad3127405652f78c0e4bda996c5212659552602e80cf22cd48be15f809c8cc30f9437b83a3245e1cb232dc66108f2196a0ebd54903ae2342ab3c0ed02e115c62748570aacb1d1c86683f307a1558e170918aaac3154c09d555f8c361c4aaaec6a32ab70e2436e5559871651caaabc3890dc11f3e08883830f9e4f6aaaac1130269554e40e90baaaa31a8436e554f84d60a52aa6c6ad0689552e356834290630e1435086f3081e20c438955498d4e0d12aa3d12127c955163799122aa870ff43a355418ea254fe376872eaa7b124c8a7d14f238154ee9ca92e0a7a31a849e854d58a4e535488c809aaa731bdc39753238062014c991806eaa6f199c9e455358b5e4bcaa99c05700b21f2246bc8d70e614b2624c92c8aa6319ac38f8634aa5f44843fa446b907211aaa96c903005946a60db818723520284010846d017d50861fd9420a21b00fc886552b8e7607142ba55298d6e1ba2a7cd4f90abd549ea0b8850a2f3)))) (q (q (ReplayFast.packedGroup 6 0xb3601a8853106e112ca5986af10aa1eac428884119f233ec7da82cd1bad59fe01a967b90a620dc22585af2cfe52cab37c473056d585e11785acab8b3134b379138a8ff13949354dd7891a0154a56806f1b730a2c9544c4d989a37126d5c0932cf5313621b8c4d1c1e4f3489c88531b72375c2489637234e36aa6dcc7d905e618348d382b7057236ac0bf83a1004651fc9184c4d989a46346dc9261a90238426dcd6172d0e000c6dc46218bea18826dcc85310b220148ce92612b8a11a42fa86190b16469c2a5817f1b71571641b912b086e2054af585af2b8a111a930d68d17ea0b1c9308b48ad1b44ac9a9861ead1316bc6284df7850a31460239156989b10dc8c68e150922520442996890002000c0028c511bee17f4a4088511082214c41b87d90922116c22e85df2bd63134b45c5af088d5a26a40968790a620dcb42c44b089216bcb3fc4c5008e065c1a6967d8212009c1324c51902a50cc28f85271c1236dc0e593ae989b12cc2628c51189a59f465e81171b6e13240d09076acfb52d4b3e52a98b3a4aa42f1567d997a36da8e5ce6d23963a6c9e68e5cace3557444788c0a39746348e58e9d290259be01a950b90a620dc22593538b5e57aa8e5c1211b2d4626441888b11451ca61a6947c859b00d4a408853106e112c22486af10aa1eac428884110b222a42489463295a50042ef85e10b7e04c409784b31102221c40d936321661e9416686490e521382090d6670241427e0cb924a824331dc0904309894a1b4c36a82f32a1504861848fe9061259f4b3f93f52cda00f4063805d045a028c8b7846d08de4d4c8c491cb005a048484f566da08259b47de509f807a427cb38966f01055966b289658ad071c943315181804e03948c056818fae52d2b3fc3091d1d59f6184903eacf7149ca1d4309acce0c22b36c5f52cd959e641e9677913e1892b3ac5bb26cd59ce2dd8f56ace309cc01e82a5213d59be1c891a2ac9716ecb25509fa13e0dd2078c0f1005959b601d85bb0582226a875d0eb052d59ae2dd8f9e957319bc55c5669800a52d2b33c03d018e597284fd14b213d59960bf81f0acc712442469030acc320e442a9138acbf18f42b0565d832e027ab2dc7d929695966041932f2caf0ccc19b868d0d361744131413f807e04fc0758102acab01748f4565381d64992184c3091d355946152829d06e9593e0c68176ac8b219c44a545382360dd25a4c22d29c10c26736830916912e5603e8516969339747428b45a12212349a44ad5805a03ac8f6495f827e03ac09543098612392a2abc0c108ea11e4251802d057a02f40b7c12102dd0c26742848d095a214c42c8b9528a6162c16388a9100a31cc020805d086e08b417982eb05de19bc74e932f0bea19242ab895f29c20a1403f830903c628ea4afc08915aa0a140f183088aaf1c944af8a59168a2d3440a80bb09ea147c2bc8b490aae3a5aa29cb95017231cc020805d045a0bcc17595210cde54644869452972b3a1424684ad10a2017421b8b952c8a464c82b84a31d3a3a5c2fa95ff2c9b501471c56459d0a1234256885118e6017421b964d054a0a7403f91f7018238e425184a501263a5cb228e9cac9b0104222822d215e0974130860f2b692e567428b9517eb17cc8574b95891a12b44298837225610dc5ca844b088e1874001853b10292e5602085af045a2e5430d918d056a099433783bf17e92e568c6866f172944c68989090a79b424401d85bb058220e49e6889aac9717d444d564988060c1ab23c56d0f195916295943aac8714842c08546ac571754156962a96af0b045ab5181a30205a2b20c5272c850f4e1a6819707a505460c580ed008e0d348da809f020211c40a893af016a5902b21c17f0a915906076804708de11c401693af045647da17bc2f7039e415ab1fc4090b0e07cab1ec03f029e58ee0769639831a040aa02c22d280958de0498527271a50b6a1d8850a80b0eac15a51a78756063ca02942d234e029ab1ac81f0f8d58ce076818d24c957fe04995fe950714c4541563187560f42b17d12b266158b6063803d014558ae6ff8fbd058216ec1478b56ac531744362825cac4f0eac0ea416f87ee05bc0ea562580ba01048a4531f84b64c7a95dc0512576475aaeec05d2bb9425e01c81812c46425c04e56238a4e06042a55621869a064cb0e561f88c623e2b0ec42707a9586e238847f0c69586606882e5038202f2b0bc491091a37e2706c57d0b1238328f5c14723d55856246848f1be5049606882e9278a4fa430084a50cce197c09283270d2e10c43a25613807258469bd84ac9b9716246e5560f8c0e18cab06c491091a3df2b05c5690ada145ab04c063039a13a4075814102553e3e2be85891f1d581e0c19276aba311b4ae85605892e5002b01c66b09460ba430091b6ac035724ab655ff8a56204aafec5270a423cea0b2c52b03420592afdc60705be0ae2afcc54b08ca12aaaf9c60705be52daaf3c339066a05da780c1811e014856025825f04ca0a140139265021204b42628071242a52caae0c599043d56be0cc87250ac105860b095e6a55f0a940414cbd81da063465e511981da32f6025834d0211226629a92ae82c3058464d8898958f19cc31a4899a23232ca0b0c89902c257d4af94161913216bc0b08cbd158e534c6784cbda6ea32f28a2c265077e18da685c7b32bed) (ReplayFast.packedGroup 6 0x2ae481f45298bfa14a4409537b82fa4c72608c4e918214a863d988532ad912de25b84ea9007200ca5551bf892246fa61cc49127192ae60388ab91fe630e445a95069077023c2468055192222dc41d86172bd946a62489612a1274dec45b4c4d90a621549508c4c987330e40388ab91fe622d401c84ad10a620dc22585af2bd63e7a7acc48d21252ae60388ab9007246a255cc071157259647ac41698fb205a2b31c2bf1f693d667ac8e0eacb7184415b565980e24634b3180392a1612b2b21c1b7255d4a7e24893ac9eb33f2c952902a957b0e341ba4ab9a53e2af47ac80cd2c86596422285d52cd62ae2b2cd2d71eb1590e55e8f591a1e344c53ec15500ba03340a9804101060a7489d80bd045a0bbc53e529f9fe62af67ac8155019a01740388039157a0b0c45a94ab0f721ecc4028853116e12b424580c1058e0c14142808300823eca55ecabd00e23d6496b9663095a214c3d9951b1f952af60388f5925ae598c0aa80cd03ba01740348039046a0104041866f056628ec2568abd10a620dca58844b0d5e167494f8132ab174e04ab64f5980e23d647f0848d011e3d940c1808caa0f46347cf54e38b5e1e6a7acc07100723d648d4c2c32956511c3d98853095a12c429f94a89eb301c401c91a91eb240c4a4088530f6620dca8d844b26a63ed27acd1a900e23d64a83966300e2023c3378c91116e023454d85af10a61ecca8d8fcb02f6279402e8041045a098403d94e2aa0f01c48d496631eb2023c3378c91116e02342d788530f66546c7e5817b00ba0104116826100fe020448694e3a5be3d2a7accc9126a63d628d4d1a905e61834a5b8f4aa35301c4815918d1eb3123404788b7011a214c0be87b32a363d6289fc04729c5061e1a481048243061c8d4407182420114038913f02414d8e0c88100a69b128c0e180c4a55f52bc1d5818908fe05d2090c1211d1d46fe2fa8646a2df52046d58850830f006400d80c9036e061cac5483b806a22dc429885110aa20dc42087ab296620ec225514d8b324532090c0710242011489fc0c929c542e636b86d30ae53e862c484b0824304842468e849ec7052c6aec193069a0412090cd5d02413d5645190b90269357601a84ad10a620dc22585af2bd6514261bc055107700d4037940108ba518c08996868f5b17ec9b141218242365a0a9c04102a64aba212c19308460d2411283d389fe0412090c12128a211142ea8071019a4b5c55c412180ba01c406681550082020c14e9591088a064c1a69265020a03ac27f821d03820482166c6d10a3504860208c7718e65962038c121059a30dc7f480711f010546075802c80e337fc7aa8d5d00e24c047dd8cef19d600d42c081510f521eb441b87e9089213148d3916f1e1e04b40d0966482a316049808cef19d600d48d38f0f034205fc8df934d025a13148b740719bfe3d546ae8045006a065cb429695236a20d441d883f00a2003402a84730fae42543d7914b2cb6541c0388d2f02a101c67d084c5032e46d4022914b08da0d3465696430e161c3c1e983d51e860fb42128071025a4994b3f80eb02de44fc1ba40719ec601c2a83c1a10a56541c0b4565b832e46d4022914b1aa2054479d817f2d2d46fe0bf806d03e20034b2d87e69abb40e4b408fbf2d32065c2c08045006a06840bf934d098a35743d487ad0fb21fa4a5a91bf03e135761478d611aba01c4096916ea37f03948df5699a34e3cfab40cd611aba00d40a896852d2a3cfc41a800d03425a027aad699207e37fcb5093011ea95a86b4c8dff1eee0154b4ac0352d295a5e2939696ad3f5a2422556999bfe40fc98096992d3e55ec787569fad3237fcabd80351e5e0154b4ad695107e1ebc036806f2d3b04b4142967ead3710dc420935510255a666ff903f2d324c047de56999bfe5a5441a883f0f5e1f5c293817f006a5a5e0cb8b49236a0a14239806f23ba00341d08166ad2b00d4b42567f832e59ee1a694e128fb009c932536b8bea125c40953678bea125c40a5301806a42442dd82c1051e20fc9b387af26d54aae433813aa0ef13242639076a397219c2704fa1869a065c0238105021204b40138071050a53827b1c28516913c0e1f987469bcb01b4037812d050a51f26f0c4cf26011d9e2c68766986f3a3c166c12123960b34b3f8c37187312447fa4c37859a4aacb3f8c37086e30e46f096951ec63da47a885f5212220d4aff91a71e0537866f08f51269242426f0c437095a214c41b90911f4258dcabd8f0898730b34955967f186e00d4b3d84ac986f10dc6de8de5092217d4b4b8de12ada2144aff8dad2ada214c41b90911b9a30dc61c8150ad2f124421b858b095221446d5957b1b595a5601a966b2c023fba89cc853227142d6451826d026242d2b3fd67f25560b348c68f65006a59acb30d66108955a4e42a88b6acff0b346f155c5834214ac2b052ab859a3fca626c055091a00d4429885110aa20dc42087ab2966112ca5692ab00dd0b3662695c5279a0b347ab4c4d859a3134a40918d1f253136b3f8c4cad2303b40ea530181de4c02ae2c2cd1f2137de2d78df6859b3134ae282cd279a5a3e4a180452d1b065c053476788121c3c3b35687912a437445142cd859a44e28b7c045032e029c082810322de0d2401395af81d65462166c8550f560b34840902a9067129417988332b5e03126ebd1ed056d)) (q (ReplayFast.packedGroup 6 0xccc55e4b9b85c245fa407c0392bbe0d34a7085af004e112c932883f025a1ebc97a4325864a203c6ff4b93850a577a407c325037a3e0445a8fbd1aaa0bec30980392dbe41044078ee905be42bc3078b92901f354c6ab8183101d0c961928d85173600e4b3695631c21361619288b51ba92e6e0de8039086e5abc0478dc52ac638442fa8491095a214c3d98815012e147c0be8b97a7ee36d25c3c59324d50c961928b8726a61e6a5c3c03901320bec8d48f59116a3eca41dc73705c2466a192c3252ac62e1c94f883b20592e4e1168445009657ac1a68b490b5e429c2e8829b05424bcc342951902f659aa5c3c1bd2ac600e47c9950b29010c965c98325170e36146c38b9b172e52dc1d592f308fe05ec0ba4d85970e3614a5b83ab08fe183415a8b97004e4bcc0bd81769b0f47f401190569b0b0c945c388b503322e6c252860d23fa0ae401583a126ea5ba4789919702fa147ca4f91c0973722d401c8b9708964bcc41c817d10aa520478b4b97a53e5b9a192cb8700725a8c1929448972722d4163935b05be3af25c3c8b5037a3d5a44dd3f708fe52da30bd1210e5d0c96249885310a221543d990690f5647048dc81df25e906f630b80d11136017496a8b87064a185c068889b00ba5c0c05e81bd2bba11e4b0c9707172e0a145c982b7044e59d25cbc43101a20c825c3c3250c2e034444d97032a925c0401c8b872dfe3614a7391ea864b185c068889b00ba5c0c05e81bd2bba11e4b0c95490c260b14b838b93064a0c84218866c972733dc4664b879a02592c6c34b7f8312086a44dc6172de6226c820861701a25c0c9e2887d1f9e584a44dc61701a25c0c01c8fcf0bea5c040ee82fb088a5c1423184312df20c9c5c38b7f05660f6c2088b93113620bc32185b7117a2e6c3b78b97070a1b72b83c335066e0af2b82d1a920855bfe2fa96eb11353f3e7e7861701a25c0c2228613045a42bcb77959f056a11e4307829b05420cd43cc86850ba257aa7e7c61701a25c0cb8082c500723ef46ea8fb31f9e10acb7f94ee971343645c48bb50eaa2ec2b81c2df0c2d5c0630b96f3084e1d2c30b80d10c2619b416f8326a8370344a0d56ff850a0c82b7ec5af2bbd4ed606893c505ca16540e190b9273a019425181490f3210b49da56fb90d646ba192c0d105be0c92b7cc42706415bde06882df27895bbe06896eeadeb160c25456f3a2d25bc601191fcaddf109cb76c2df06415bae2dd8fce9017433c405537da6fa1892b74c5bb12855b9e2dd8fccadcb127440956e38e1e1882b3bd6770f715b86011801d01095b7eab18fbcadbb1af439156db877e0aeab6cc2a329f9203e4078096adaf312c6248374adab0a6c16d8320aca7036496a561daac63be230bc6172ac600e430b965326a6112c41c8855107a227c0c9834d2c3a1c2ca2490412da717d430e56538c2e324c64a822d1692064c1a6959f05420a6c0a4965306e95a1e02992f522ca04b4142821b2d0e0c829d1c0532745185e30b96a2ad671b4c32d46178c2e5acab68c5210a8d185e30b82c51f795b3e9fb847b0369185e01c808f086e124cb54944910a621443d98837012e112c22486170a7a204ab66c34906e950b6a169480ad97009c00e8108ad931ea43df9410ad8f0ccc19a83caad8b124ca24939501615b0e2348546acf316ecb3c9090ab570fd4ad556c1a2f647cc97a56bf898a48a2969c5af25a55af606c84310b325aee0aa96b983260892b5bc6d10da61e42b5ac6910ba15aceb558a7cad6317d49bf56af858a3752407c49f00a61ec43da90690f5602b483e880f00d94df601c937cad5b060479e56ab80725aa604c96a78f66214ca2456a58a7252eab51c8b51d795a86a408ef8ad3322640bc569783764abab4ad3fd0959419e8339244ad230604991568783320b1c055480f82220f9c168880e9eb300e47ac56858306479ab40c17d034258fa8f3c70f23cd191636586cd0c8958ce1a69632a3c70af48dd91e2a69312449a4566d8922584290bc193242d561614795852a3556062c09580acd703ac0845665858e426a55cc05d019a054c96c4071957201c47f455078b321e3a8c9c42b0312087a133c3d904cd0736075969080e301c455c95070586073453ed1930f350736a838ab9039a29f28d6c04b235954be24a95fe94fb01c401c94ab0f6a1eac161879b288e406c6ff85af098a01541a68de4839b073455c952f1ab2355453e552f9572541cb3692d7039905be0b782bca94305f4a50937aa6630eac8bf41cd957207347c041f5881207d28ecc443045e00b2394c333020d0736a8381cd029e01c401c94ab0f622ae404787292082406c2fa95708e5301c402e8ab923b21ca48f451d980e200e4a5587b510722ae422591938b763ef2394c03929561ed441c844b007252ac3d887d71ab23554394829d054a47dc79e817d02ca0e848ec47298b5e00e4a5587b5107252c42628728839b01c4a838069157202540e6901b206e128c8c982c726620bcc8205331807252ac3dc88a9100a227c16185f5092e4cc432494392a3a0c1c32383052a821784a978296acb3164c9c341cd829e541c0cc8071007252ac3d887d705862ae4b2c82851ab240dc6aa81cd0396073c79e96511f7a16ec830801328115966038803929561ed441c8ab9086e40dc0e58f3d02fa424446392f31f7a13142d78728aa0f) (q (ReplayFast.packedGroup 6 0x577616f82b914fa3e44ae7d5610c6d540e429817d0fb205921fbc2b907ee020c08d9502ab57175c36286c3291555861df83c10201445e83d82df222d540ea5b81d4a9eb0174067910ca9c7064c1a683caa5a70d349694da9830636a2969c04b25a552769b78176a6c30a8414d837491bf067446f94b4a5a7112c22485af098a59f22fdd1c50bf618ca955c48d0955466e24684ab189b123401c808f10a6214442a87b3106e1eac9398c4d089611247acd69b10331abc26387ac836b430432d409d807206d48cd936125564b4c04e45fb8c0e3d620dcc18120a502760b08039013a06e404c94470f621ed43db8839212a112cb558f810306355c42090692db2583c7de846d08e218c42da870b2b0240dc80d849928f2505ca80857b20ee14942a541b981b229cc04ec161007210dc04786672d5241046ab849f013a3e0404c94470f621ed4834884110725b64a80844b1f7a16d480d805b20da50bca3c93050c7e41dc2928812813b00e4b548d591aaa410406c8147203617ec224883f0f7602740bd8181084e3cf411295b109fe06e22fdc49f1aae00e421b808f098a131c26495b11e7a149c0c0809d0f6241a44208813285e51e42fd85fd0c7e20640598867035604ea955d361036a4aacb558dfea55706d48cd936102c25aac01c80990f6a1eaca2387b120d22104b60901b007250f41c38053093251e4a56935920da1b3c089826d07ce44e41ab9305255544e61c38053223e02b41359138a6c3466c0da80391dd202643da87b70f6620e484a8853089616bca8193611d66060c2c595e12bf14d868cd8ee9036a00e404c87b310a6540c3da8839089616bc3d887d7288e052ca668ef1273e1654756818103ba13140c9949d020a43649b053e183264dde2138224a6c3149c5808acb160e16240b193e0a5ef1f5409a521588620ca28cdc1b514fa466cb55903ea4070c4415b519b94fa3bda89cc11122330f9c864480f807e03640a3880e9eb30eac31a87212be13c1e0768d79830a0402437c1811e0d12a6119811b26ed06d60da84a910de00e478b8d79031a3cf497f901a9af33c5c01f84370306508c46387b1098a1f5c0a7810301ca03b479e8b93833a52d2437c4a9036a00fc53e886f207e35546ac8f81032603640a38427044a2e4c7ac832705ba35e27acc0d90326051c2138225007e0c44ace8d79919a050c27f813e9727051c01f920309fe022a437c86f17263d646bc510985ba56727acc03902f63d626bcc0391eb24ba401f8039089213140c0814f22123c125c9c493007e00e40c980d9028e109c10d8225033215eca3b885310a220dc83484490162131416392f7020521be01f8a7d007235ec6bb8f91032603640a3842710de08942bd947710a620dc22484c5027e040c46680272b3d21be06c8147084e086c1908199233512a66bc81b51d663ba406c8193028e109c112857b0436066464a8c9314fa3bdc01f80392d9e3ab40c08b9310a6149c25495cb064e0b74466813f098a21ba254c6670952124477c4b9380721f6441b8449098a040c072940894d729ac225480f8106472419441b5836a446478b8dff101e060c97993230b5e2e4a407cfbd0306203a88cc1b51af33ba46bac0390306025c3d99138901f538c97941b5807206d411a834d101e3acc7c08dc519a2333424996c90f6620dc04b844b02f616bc90a480f9af20d3453e80390326588421383cb2d8e35d438f880f0dfe368c64a92150c4e5344194832701de0a6cad54d79869a29f401c809501b6064cb10842707961bfcb638d750e3e35e4407d3611bfe203ca7a82850f524c8c41b818108923cf42629118a6c3064c1a6803926c216bc225883f10721ebc42a94772c2653d601c880f050a50f29b0c04b04ca009c0a592649af3025406d804b1b46325490a94d10b5e03bc9799265021206040fe84b921523ab26bac2350072383c6ba8d79207e3bdc90a84930b5e4d84b6441b5807255840da94f508964bcc41c88552b9e51247c055cf907e1ebc41a906902f600e421392e92d0e37faa7ad5cf1f0237147ab823f2bb906d62228da31dd23af464a8eb30326587c0da94f4aac300e404a80db2ac2573c22592f325d23564b6796acab9f573c6ac8fbd1bfe5b3c11f96911e79573e01c95cf1eb1584e2c48e12ab9f573c11f95dd18965b3cafac1811b69577601c94f0ab9f33dcb679424aac3025406d81931b463ba475e8c952d9e53d675694f52a17060497954f59d5a29f477b85af047e06049fd94f50f6618c442995038cce5a82a7bc1811e7d53d601c8437012e231c3da84c50f5653d49e254e3847e4c8aa4fd069223d4f163038105077e0aec01393c4a83f127c29581ab283d4f1600e8102a6b7069c9ac4fcfa85e51e49ac906d04de443c86e95608e530ce43944a7d864a46a47e78a7d064a4d6caa48fcf007222d4b368fcca6b74d6c1928fcf29c65b629bac18d21514d6e7e78039116a3af4b548fbc9f9f0c948d48fcea5ab033ca81526b86660cdc12e4fcf864a3f3c16281bd20f60b7c2458479296e023c7de8f571e2605f404650998c1a42627e7cfcf24d60c94afa96d8a4d73f3c19281bd00723acc7c096d90b5e573a8d4c2a31691466e16396c49f9f0b140de8ebd1eae3c5c7de4f59ad4e025a78bd56b1b0f43d4a114d85875652dc15a847f29ed354eab18f92957b) (ReplayFast.packedGroup 6 0x4a7619b83330b9a0992939c1991505445e19b833528293506163917e98ff0a8c88b415182a2333a633c7b3106e1ebc93941519a1e5784b2e8d4102a2593cb25415198ce10fc026914900a2328c19b81512c1e31fa651c04d06660ce401884d5020e0424096817b2539319e21f804d2292014419a8c671a6200c4a818ca302fa47043da87ab00da04b4b3ec4d50e5159d63d59692acd712349d6565f8c621c2c2a555dd94fa31ca6a0d65d1a1e31cc69080cf06ca0d8c1ac83672dae0cdc19a8d87275a1244aee8d40acbb489c68755e1abc2343ab27c3372c1f0cd4aee52a182fa4a848e055e1819e489cb279227019e0cdc19a81512bc205442478337066a4eb4b07564f891e31049d68c66ac97033c62a81511881584e17484a50c02199c32e560fabba31faafdc18d0211578662a95dd85d245faad5c36506c60d641b396d6a53f01748a55115807e053c394503d80a200b27accc7b1eb240f47428491019e4a7c0c1938d10a62144a6e87b31b62445404b503d9eb231ec81e8e84ab17135465e503d8bea033c047929f1be655b442987b3030640f4a19554980160044a1d54e78fca07c29c2c0ed075e593a986d32d0f6144560048daaa07b002404b4f5998f6406a6f2c581207931ee9138151019e31ec6e24d5f8b9a4a1a63dc15118f637946af8f912be63c1472fc181117d357e018948129ce22fc42a8d5f1ead37960a88f8098f705447254b97806259b20a8d22702a1176e3dd809a82a3176c0a88497019e31ecac58b971c1e060c9c6848310a64a1c3d985cd012e00dc6ea4b97811e125c21c948110a64d9c28f9637172d31ee0a895488bb7054406785db2b16361c6f645db819e05446c995dd2b5637a2159c2b329f6176c1304151a44e125c63d93ad02a1357e3d5817b11a905460a88c7b00aa125c6af8483250e173472e8033271a21543d5806d025a1354afd94f5004e522c1de915082db17240b683b52709357e63d84392902214474d8dab1c72356e16f889a82a331ec0a88497275a39e263dc15100aa31ec6ad804d1d1e00c4afd94f5004e4ea43da87ab09aa01b40968107077a040a6add27d2bc131ee74782df1136060c81f8031011e10e404b87b126d6149c79e4c7983de01aa5bec5cd09064a1a46ac031069a012c02a907500da0a14096832591aa53820a8d22702a20c9402a8497271a214c42a88370f5652cca3184c5025a57eca7a8027003a522c1de9356864b361c192803500aa125c21c938d10a6214442a883710821eaca59844b2b4601bc26286cd05be226c6ad8e5f18f231ec63e8e3b047e0904049969b0be618fc15c88c7077a2df26add3491b5638b2463c2b70572009c00e8231074e0424081834926190c9601a8497222a4e320a8c445092e10e40678de502a2023c1928d5b02c2357c9d4818319da1ec43da88c725e61eac41c8f589bcb01546f28e8eabf30684b2f4d5b9ab63efa8f9c0452cb9445642994ef106e0a14b7e844a82a3054472c4de5a75244541a680350896112496985af098a05ec6f291f327f157de29d8620abe350ccafb55ef8d9a52b2af0cd5b1f4957760678d5b1ba556fe3858788ab5729f493e8e00ab33072c06253bb90a6214442a8813106e4eea8e6c4a303964732ac8c607258146861d594b7056a11e48d0558b819e365a8e6c2df075647340624d5ba44e054680181512a923a3c6ad8f811abf058404780550076125c21c93a903061ec43da92f3118e210442487ab107216f42da84c7295a5814036806f0d9a562a6adc08f00aa00ec24b84391f06356c6af93a903064bcc46387b10f6a16f42da84c7108221243d58839295a5814036806f2b175a6c9aa863d025e08e42fe90770f2a1a0c2c080e903421582aa4c0cf1bfd540e0e58a82a65303b4b274151a006489c0a841c78a4e05fc8f3415194fa3a3a067d329038e033caa48d7e819f054467b80cea41f1c9cadf4cf780861184ac840cfa44e071c63b80cf038e540c6b740cf838e33dc2a780cf00ba071c1b6837305be02f40ea920f038e57cc01b8d7b29cf0b14b36520f9ab2071a83dc89725f505460e381511a45071e0e3805d007e452423a907aa29710fc021914883ef452c05141c7a44e07dc0e3510d875a4cfa0fbc03f00ba033cb0c81472b3247ac90788cd29ce07dc186895f09ea088a0e3c05d019e071c2abc4612219071e0a88e7900ba033c16f80bd007e155c11881c720f6128c0a895ab20163dbc7d48f29006e05f4ac541c7819e071a0a1c04308c2050aae7c58f095d558602184612ac156ae0a89002aac34cbc0424983930609044c84151a65205421fbc07325f50546913815107ee39720a8d2272a920fdc74e83f71d1e0fdc0a88e9b26934d248485503894641eaa7ac2df25694b56221846f08fa18d4af78632a22f01049354151a0f6111402e92d5053e445c1728150a22f11140a79329007e4ad4afd8027046656acab08a8082a300fc23a914905460a9c18881509e03060c78043f7a9ea033c1fb8147007e064c9f084ff0206009c88b4b7f836e2dfa91fc1550b3248fa66bccd719b60dd20a8c475251a574435e85d70d22169c0a883749b0f361caed43f7a9ea29f4222805d019e41ec16f846d08f2128c05e90af2e0e445c15c8027003a08c411983a107ee0a9c04095ab2bba573c81f8d7b209647dcab695031e95))))) (q (q (q (ReplayFast.packedGroup 6 0x15f429093a703061edc84a8549098a58e2678c00b1baa250c937968f1f8a167c72e8fa91a164fea2cfc00b1baa00f4b46400bad1e3f1440b96e910a241a4420884900163f2c2cf8f570b0a33c478980930a56068499c85611d7a1c947d98439295a54bc9b585dd0be63f3425291c699e3167c7ab96e910a61ecc9d4971e8b3f002c7e596e910a241a442987b3102e167c7898cf11d7a014c83e82c72e3e47040bd8d8499e304840db8e5d006252ac7cf83ab01a2530a2cfc00b2dd22144834968f1f8a167c72e94751d7a032467890a31f5133c691380708b3f5ba4b84885280175ba442987b3001639748e094250b3e3d5cb7488530f66002c72e91c102f600c404c808f10aa1eac4289069106e5a3c7e28817128633c467a814b01da45447d484372962112ca199411098a16bc2f98ebd020a18dc0db83bf2acd167eb7488530f665c94005d6e910aa1eac428906910a620dc8ce968f1f8a205c6788cf52e4e3ea421b80350896112426286af098e0114b948f572e2256042cf95ff28663c4c005957eae530114b478fc51a2a052c9148ebd28ea3c4ab93c197226d5c969d48e5cae4706649d8570b8086486c22786c32e155c8625086630cba1cdc33a571fa34e3972b8ec07101b95c160688c7aad1f3ef4b82968eae3741a4ad6906cadd3205c256568f92865a3cb8d8e5d007200c4b74571bad1e00bcb46c9432d195c06022913cad1f5a3c72e93a72e02025ab8cc0452e2f064489e57158fb241a446f5713a0d24212b88c94302f60114053570f807210dc047852710261ec49e0570d8c0e5c2e30785d2ae035c047ab40a3803e028ab84c0310f664f02b82c81728b55c0e0e585749077128441d570183024e7c789521d8b2e4872b7fc71f28b15bf616195250f721edc44f9095249e11a4b424817902e3ecab74cfa924de375240bc48d1f79167e2cf86150dde205a8ccc0c923315b9e0c091c0adbf063c8da4d8180ba36022d5c27b0b5617b2915c19d26b1188e04d87b90f6e227c84a922b0c452b561168ad4ad93033c04e56c78f0a4412b60c75b03ad5abe0f193daad5b0d149db8296ad4f0df41a251898d9a16748c456a3966a2cc43a98b2aad43012c1a6826495271d345495257a0d2495ab4dc5f505865a1e3879154acfb42149ca84b0ac9f03041fd80be8acf1bdc1d145638ace158c24055698b9a013c130553d832203829e0c181012d07d62c681f4a6c7014cab4503d806e5aa2671d3c12b4530ce649815103ee06f49b18337066a40f46718c3327960b1c15a4c3380a2452c619503da8922144834849302a207dc0de903d284e31fc163911f187540f681e950b858e509e19b8335056940f6027843f289221448348493066e0ce481e907ca6c700dc0fb82c52d52324a627c151009a313a6bcc03f1af1422e02281912115428e24290a29af30ccc19c81471af148060ca92eaa1170ccc19c90fe9aef124c88f4d47807e422a61cc531066a0ce461c4d31894246da692c333067201149b14d15890e032485140a5832a0292673d481272a490a660c28f213532fe0a38728994716bca854c9d819e01c2620c3350666310263cc0d3090a06549004c55898a4952627c1472cf9310621383ca987306ec0bc4c31866a0ce40db818902e107de88b8d7682a3054417d91172a7a01c40fb8d25087e30c402691489863445c0fb953d02a20bec0388d25253e313cb278051194507de0a882fb222e54f40388c31253e3454a4c953d186207dc0a882fb222e01c494f8ce32c4a11ec65f964f0586026ca13817b2bce3272618c1512c9e0b0c17d91172a7a01c419983391862214c3d9809b22f602640bd8c3b005e13540844c31916e34da0fbc1512c9e546c3d98853116e30c4a9e81f702a20bec61c80e306b208d41b282a92c9e546c3d988530f6a1eac3dc8805006e0b0c6608ce7188255b41858d310812128c6a38593018229940288c789873054417d91172a7a01c461c4c3182a20bec88b953d00e230c461cd29f1a4130c60a8964f058e426c147951b0f66214c11a953d18620bcc61c8c54ac9f07dc63952c3866e0cd496150d590a621443d9906921a954f60a8918f85f633f282bc4a520ae463c061529d809e4a720fbd53d02a20bec67e803d00ba031c0fb4cb5807a1a6c3468337066632d2a9ec15105f633f488b815105f6593ca9e807119c630ec147803329de3452b27c04702a20bec1b28359066e0ccc158825cac1f028c23991dcaa7b054417d94152a7a017467ec36506c60cdc19a82b50576183417c4c5598aa0a3c67e4ce798820a3c673553da82a0cdc19a909d056a02dc0704ccf81c2427265ac5d104c905466878151199e445c65a5415887e01248a44cb5996a324a69ec4d5293532d6249960f196a05f4a0a96871a7a54f404b80012c9d34f663f8d3cad2741ac9fc4d3d9a7a0b1467356878926583c65a805b2cbb4bfcb27c0052621501e429940710a1505665a960f02fa124c04d94150f6154f665a819d2c1e05f43d8906926b254f46204cb5996a06349b7560f98e6583cb27936f1969593e0c78cb4ac1f583c639564b815a41a4428956aac1f067424980450b1605fc29394150fca21ac0f88549025a131439455e1a0d221449c6550390a252ea5cdc337066a2e6aa0ad0690fae237a9b7c36306ce0cd419c817126de579a9b9d3730f61) (ReplayFast.packedGroup 6 0x2a2e5b58b710a822bda44cc89926512a26118950505752a165558af094b715045d24a5788f600b252ad739086508ae14e822a8aeb2a2471c81831e0905d60a7817486e301048eb808682eb0dc4ba983c5196e0f0c1db8a85042e084c0ff8419085605d42ba8abd0da21b5c52a8cb11ae6295c52d4a85878a18c41e180fd1516297418f8a8495170dc4ba983c50c620edc1c88ab515162ca255ac6310f0e32dc54083f115475a3c2cd4371878a0dc431883b715170c54123437186e2084c0a78a84951305fc0c08e4a950b5cec0714371878a0f0c1c880fd150901960328370950b18c41b48b2914bb2a8c55a4a5794ae29740af8a4b0eb2294a52eca8b0eb22a1252bca570eb2297252dca511512057c52d437186d20dc4bbd577d88de11f431b577b8826030264bc48308a915d65408a5f192e15d2594c2170f0e10ca590cb2d164214fc594577988de09c21d2c3e307495dde2aa83eb2a7d24f649e802caeeb01f4bba550f88ea543abbac21301c55dce45e9556949329243528a50aee3017405e522d890648b2b07c6a50d562cda609d1212a71300e46986da97fb2ff42a0854318052ff65fe854518252d9ebb180a6955b08bc34e4aa9808e583a551c17b15462aa2555cb670a8a2dc252fc46d08e215d252acaab155a297c2a88a54955b154c2aa8aacaedf07fc1f881d4aedb0fbc13e8abcaeb307fcbac576b96661d3459a4ed99db202747155769aeca5d9cb648f6f2006402cb8a8ffaaecf392c7478e972e2a3a12bb2c0cf1c4a5b24769576388e60ae2115c22b04c1522635294889b7f31ec6df57618ab604eaa28d4511cf15d7e582823f15e52aae55b8aab0ab6295abaec6d10da61e228e8c58d23a15d6e21f85d0898718d4b0d84c2aeb30fc4a4e5757887e5d5631385d0aea71b4c1f98abca93b07440b8d49d02e15d462a2854313dd2a8e2a2854315452bfe03282e301792ad65548a4b0a7e2922554ca531552150455a427596022c2429f8afe84e309d4138481f903e42ea72ac27301723952851c0c9214544a6894856eae9f0604b98574d88da197283dcdab20f5539e0ce905329cd5d2e3069720a35f1c3c8d757498f8a560a967c039259e4c12968c03525a245ea8e8d3a903064742ba3c493033a592aba2c1a71f955d0e2498835107241a4420885526b251e42a984aaae8316ac15b548f85c2476a9a1c08107360c44158427184e200b2926c6a30db9423e26a948e982309cc17c454d809e08b4857965b08e6183c91294690d3a1b1c13242a7894a423a14fc58b0a9a4e32125c155249a0a9c14f8c11038a06fc12582cd11993046926815501b242e411191c9083a021460888cc849f4d0c45d42478c0e0ae2035c03300d5001e1278007048d2d863438b60ace759cc7c8573f834e06747a2573d8482002ab9dc1972e015ce61b4835b05514c6621f935f26315cde9af93b2ae6b124cb99d52f2ad55cc6246972f811e0232b96d359272a4aaab95c1bf038a5942b94c60109424b029dcc83727715c960db9184ae3f05f4b8f5503a876540ab8fd0530f62520ab8ac05b2e115c4640e856687ef0fdca5d535180aa4d42b75d3c103025252b60c2412d8142de13582fd216d33d682896eb202910561398cf488230ccc1c7837486a310541a88410a3c71dbc75e43b5876a478a856c47708f21c226eac6a7220e23425efcbdf215a37545f05709a60a4e54ab6507f806641fab74c28f00155b1e2dd800a885f16642174bdf8e4a2f7a5ecc75517b15abe1c196aea5ab10fc96a4f8f8b163e3a418c3d91061233e24f88cead4f0e64b634c41832a3102ad9c6b32d4d159e1f28566997f00fc65f495f80be257a8f5c0cd23d54fbe30695b2a47b046c9f74cc582a23312057c499015d20463648810a46f128491b45b78b6e48f2b56c70109015a963df969f8f66546aaf0c48d2bc24172b47c4f90af1562629881cb23294a9e02e80cd036e5624953568d809a052c26a92289f9f41a44208fcea7d3035c0c88045013d042e02d87370942197c32c82c70bba042a959c49d012241a44098011260947e68fc93e90f3110be21792b2a6d710e49b5516189424582b43c7b310a612c26c0c2f303963602a83c4312a0d598e01c9092ac7311848f85607818e4272affcc9d2aff031c850552f90a65c544284adf833a2b7aa61c033051e01baa1fc7e1036150e60658070a86f0a3ca1f5425850a20dcb4f53fd895a4e2c97a53a5a4664f2a9c2c8532d494d4624693a48d331a642e9533d887200d4224844b21024d5426384c90f5a213a92dc5f52871471e2e3927a9f9b0b142fa96869f97127c9a84fc5808611840424fbd8586598a7d9c01b24b53ea60a3819304353e7e160925e816711c423680b3286e51e27abd1c904453c4e1dc82ba9d7b19541fe87429cbb0474811437b86f65ab24a1c94320212f7e8568dd517bd39561fd82f89bab1d546ea4bdf8e9a2f7a6eac75b184d33d61fd824a99e31d3c5eb4bd98e9a1d4c5ec4943858a0b0c7cc487fa02239941608e549003200483e4871862221fa005c00b1f79205e037913925e9167eb038183267a21c400087bb274d14d629a9384801733c4789800b1baa5a3c7e28817128615f49378fa90b3e397401c8cf51eae56c426293fd095533d64a1800b1baa49bc7d4859f1cba00e46788f1301da053c01f968f1f8a)) (q (ReplayFast.packedGroup 6 0x1e412b82d52c3657441db841b08660c3412342d58636498c21940798722085c3bb807915ce0b541db824685ab03ec1c882170a061ddc03c8ae7069a019436283b70a1a46ec437407980ca085c1e283b707861b1403c834d08261a4454582d50ba5104e07a833307220f1403286c50a060d3427c80fb148e104c40f4a3f887e11bc31a85d890df0ae42ec8473089d208e9038b62903f01e410b806507860edc1e286c5069a2a8c16a91bb0ba50b56b0d93290ae901e603c82d50786130c1c882170eee2c8c52842d587860e4410b877700f22b9c57983c50786085c1c8877700f22b9c59983c50786130c10b850307221ddc1f7843315ce0edc16a82db2ea50b5616a976b2ab62c4445d8b3507ca207a03cc3c300f21434586407994821ddc28184c307860edc1e2839100f10b56b0786a1164901e603c8a3f14a629245288adf148901e610b8a7708660f5c1f98aa500f20bf457a8aed15f221bc330863b0ce501e65528ff710de2cdc5898af5217a09ac41187ff05aa0b5c054863b01c2037c3388079227921be4378af70e9a2be2437caeb162a2c9459c960f10de2c6a575c6a10e9a2c5c56fcb1b2b1e42f2552cb3115e65dac17e8ff694ef0c7c5988b3315e62b7c58d88b9103a42f45884a418eee130c1e183b7078a0e4453b8a41154a0c7c5824aa5842e2bac57d8b09160e10cc1f98b0b0e9a5c445524b2387de0c4c2194ae787de0c542194a778eee140c26183b7078a0e445738bb316b22edc5d28b8514ee1a9410b831f086644941f88bbb16821bdc5914ae78a8a2b9a591c3a5104222f458dc3890dbd2b9e3bb82170a06130c1db839116aa2e8c5c183890de62b9c5d3874d16360e949f38b3d02b605fc0c083f103a23944913843296375dcc4104ae78a060edc5c1832d09862e8c36487772ea613e45738269173a2cf41f183a5022e58d2573c3f30ad21d1429a976e9577551c45c4ab58d8a1a4462c834d15151dde55d87770f0e1d2c28184c3076e0f1458d8ae7117220748908b230a8a309c55a8bca964730245e386f727ce54e41d2815b0a9e5dbc5a34b1b984615146024ae78a060f143c38adf0e961b6a56fc6a50d42301a55dc3c30e961e1c1e283b709861ddc5888b31166a2cccb8888b90d421b6a55ac3c50dee0e949f3953902b6153cbb78b50954b22e4aab4aa3ae7644dc2ea4a8bae7644dc2ec44c39516019407e80f5069a13f407d8511076e5d8c1e286c52d4e1b441db83330986113c8dd85d895170ccc1e280650d8a1b44b5380fd01ea0d3427e8a4701f60e44209c3ef2eda104a523c43f088611bc26185d888ef2c8c595853f166508ae381908680cb03f40324175808208aa04cc17f15bd019654583b7078603ec04c80a708e24ca40328213156a114c1a680f502ea0f14096847708520354065975928da291c67a800b0b761c3c7b78aa31e520674573447795160f0c07d8099014e01941a680f5078a0e445528abb08ee002a55dc07b2ef20aa2552c3b7078603ec04c80a708e24ca4236806504262ad422981750722106c5788433029e03842c994392ede2f0c7944aa39ede05fc7944a8b87862ad41e28b1a88370fc41f9841b154529c6238846d07e20fcc2bc4a4781963e4400590111dee40fc7a58e0f00760674594409980ca2ad41a6809902ea0f0c1e28a4714e23a6c1098a8b0626226c74f85750e1e2cb2545ce9f1cda002c38782c1175d29c62148e6d1d36002c1608b99174229362a28b02948f03ec1a68ab508a602640ba945088ef09d411f8a8480cb2ad407d8453069a03d404c817507860edc1e283910666027c5458a4d08ee01945388a9f148e186c0bf8e3a949b0f0c1e28a4d154a151455d4a8b951603ec1e1809f156a114c1a6809902ea0f145b38b1b96362fa42a28bf096cf393472285bb1c8111de63e8c5b0b76318a032d56726525d648fb847708f60192594c49327452a2e10b8a8a95fb00f404f4af18f0e19d252ecc1b0a82302a437d711117102665788b29156a05d41e183b701ea0d3452e809904262bf45b3818310dd297603d831986320ab204cc34d15e22ca410980950786026418f83130016226c2ba975f1605026655a80fb08a60d345788b29042629740ba83c3076e0f141c88b9f0306084c7b7803901321ed441c800b2ce64d742a28bae9757038c64e80de973f2c1c5818afb15d61a8c1c48b050dbe449445c971116152bc60ba80fb01ea0d345788b71858a002a578caf11fe62dae15f800a95e30edc20b8d7b15e12d9eab393292eb211fc05c82b896532ad40ba83c3076e0f141c88a8b042e29c407d80f5069a114c52381831652559c1f88b6705860b147a88a7d1ea52d9e13e8cd69653060c78082c510dd29c653b8a410a8a29c252ec3c50786143c52e86d1076e03ec07a8b29082e2bc2594c14f042602540714ab587860f142868a5d156a14341a6831907860f1413a8a5b150a2c8611f800a95e309f455e4aef9976340461a91d118b52ad6286817507860edc1e28391156a084c03e80fb069a09d452d8aef05522a1411f8af108660fbc5b3977495e3084c03e834d0786106c55e9775226e0384a1c8ce495df03d413e4ab58a1a2a2a555c49327f92a2e1e18a89878a297252dcbfd164109f6544823104fa0ad213ac2751516296c5d54a8b8a8a150c5cf4a8595162a142a1853f15dd) (q (ReplayFast.packedGroup 6 0x1c8494785cd09a22ab4b504c49892644ba620d4a917b530ee5ac94d0983f305460b875b17a93076896951a97b744b4a554bbb885648725dcd0690bea204c0089084976f52ac8359084971b307460f875b17b52e2e5db8b8d0e9a2e2a5dbc7550ea22eda5c7cbbb171e1d6c5dc4c35a6be5ca2614c1972369309e23e802b1e25308e23e846f180218d2605c3bd05753026600977c980f0dfc6ea4c058e2a1c6c8d94c018e321c848d94bfda112001a5f8c23105d64ad25f4c4870c0e18dc97583c12ba52f2e0c79136978f0da41ad82b0978742bc1878b4880eb01d45ae8258904b0f8c89181b10fc71f8c4124bb387b64f425d7c18919312e9e249964a974b467440a93bd0a952e8e2be852127252e8606b913e973f1184125c5950495215e42b94cc912f0b0c97d8897114241a43dd9085000252aa5cec2c1051e54425ccd4f300d52e5e076818b008a4ee25c2c18b2e012e0e303848709012de637983a4959306aca3a852b15912ce61398b3905612d9e15b82b904660eb493d4b638252257a5a8c2c316a23e425aecb4901d659425acc611075a47725a8c2bf16a22d642e6800a96b33dbc00586070b5e52bc9798b55812a15d25a8c2bf2bd6002a5a3c3ab057608cc44c427984f20be25a0d055238e526a59ec57d16dd192e24e82cf0e4e192a59cc35b05f12cde29c925a965b121cb16489d80a650f43de90849097148492f870f0afe4e8444e4807859e225c450889f0ab2212c4038859119e0c1c3ab94ba8ffb53c49e584ad15560a24148885120d202b41f381110ff92ca6214878a964b13a40e84b1b858a45ea58bd421017d2c562508665236d2c4e04896e4961b011c0504ad580962b52585c32b07ba41ccaa641e1870a07849ed4b09870a1a940f193d7160f434c1a14af98ebe2be257dc39922092be61c281ed21e651ca57bc6a50966220a57ac3fb24d12bbe1fd945295db12cc2654aebab66434c1a94adf808609c48ad472f83de0f7c3ab81350e5e44843e54139822604e255ac55b07d65d84a9f886711b52a96083804d0096175a551c16b0172074a094c12928a92a2e08c80649513044c09b4a77869a041a52ec493092238a252aca451a4221ce43981f6949317d424f884e90e735546878a471a1e05440de868d10e6315c61480532a164f2a439c1511882343a346cd0f066e0cd43468d0f10e657740fb4873948a3482033cc4f1492019c067808f006e21cc65481810a4e2e6c0fb8d631a560b1452a4873991e0cd46bc8cc51a564e9c3d8906910e64d649398d4c94af131489a4873a0d221cc9824a459a1e291c5224a55a6d64a42529d06b26c529165228d5494a341a4a3a4a459a1e30cc033ca4518da489ca0a848506ca0d9c9a78066948b29140a84a4785be509a46cc36506b20ac4b2b43918b5e41ea15ad117056a172433742b5856a35546208150856b0ad4005839103ee0b14639468daa124d3a15ad1170d361a3419b8335066623642e882b504bd236619b8335148d0e461c881f688ef00c48aa439188ee2364067839114a2355491395dd18c22e5c61d4a5188ee236452880cf07220d941b1835906ce3554b6b8b9718e52946065909c948f013c5234a4998fe33aa464c8c922f5291e93582b586220ad246cc8d91aa929169238c7291b311dc46c8c3318e52366845815087230e446be480196ba2de43a8875b0eba307237ac2cf093e20022acc4910bea225c42586451142201c83482cf119e421405883072a3a0f7caa485592a661bd446c487380a2452a437c4910bea191483482cf119e421405883072a3a1bb41ef95490ab254cc46c482d8b3a222c43985c08eef016cb89433986660ce46a343cf866a0ccc21583ce8987220c416835088ef0e440fb86130cdd0e465cd84c30eee0d941ac8337066a0ac46878c491aaa054443780c91926014c2498a4508ee0e42522c333234921be19a8aa9189211dc005803329de34da261c86f222e130c69b8a451736321a522c335066e12646a0906d20d221442568b9b1a0d21be43780a9231d29064898755121d21be9618c928eef4b0c6498d5518e6512419b83351a8243522e4d2c319f9130e06784c28adb327494f8d188987327494f8d0288ef5ba4ad543919a82200213ec2c720d2321213ac56d07fe049c3a2869509d503ee01a8053092612b49e58aab29e22144135838720d242dc05687f501eb0f9c08890ca80f3172498c40658786019436284c300f20e4407d80fd01ea0d3413a827d0dae1a442898a8b2ee909d61c8821301fa01e41e183c508520c7c43782750eee33740c1847684eb21bc1c88313063e10a40a78213069a03d407e80fb00f2130c03283c3076e0f14200812d04fa1b4cb51809504ea2bbc0c182c5048e336a437c391063e10a4109834d01fa01e426180650d8a0f0c1e287770d221b4c55a8a8b1902163423b881f14ba1514600481f982e1d3460c477781f603d41a6827d00c90e461e180fd00f22a2213ec6c5076e09f455e83ef0721174e3ac86e0883701840434417887e110c2eb44138072446c22642d584b609543628333263e541452b82d487235c3415c42d58e1246ca03cc14f05aa019403c80f501f6143412b850307225de422785d487230e4403c806504ae085c3bb8a55082e0c3407d83b70a1a0b5428186c5157a1a4443742d5878a085c1c880650eee) (ReplayFast.packedGroup 6 0x1314385863714ee16bc731803b08953bfe21f90151b0e410a702c01f0052053c0c6853525ba46ca6b4c02b003e0094014952c962f007c012847501722c5a0f2c1e512b207bc4a84d658d82098a680c3c105751f063df93b90f8107960f281e31399208e23e882298fb0b1c9e54845ace2228a3fac19708de007c053400fa1a61fd400780c91df5003e0078e9e8feb003c74f902f00b631f486980d3208611f43fa93a51bb11fd681790cb208621143fa8ff7006a53c461bc28b052600d497484490896016c24988b72b4a338c9e5885110aa1b3445182cb20d221043d58c37112648848dc4c7da1a6034c11a87f51fee10fc70984632dd20ab44b6484581221fd47fb90cb093e31f492187bf0f8241a43e288370f56211442894811ad240846b2933c98fb127c3fa8ff7001e434c878905d20d221442568e0501a63a523fac00f21a6035c74f429581ea1fd414a400fa196003c054809d208631f401490cb001e40bc67f817b003e340426281029db315f4b964d01893200e4b4a4cff89325cba63ec095001e02a4a3290d2801f432c01c90d3003e00a463e8ed91fee33fc7dc8ee52a360afc06687b90f6a37ec3f987ab288e0a3cac294c3098a04b400791e5048933fe76c8c7d219600e477d80711dfe3f0c6808cff091a3004bbe85af2b993bfe86590d31df6033476c8ff7254a0afcb318e049db30254869843f1db131f6821809521a610fc63e8ed981a23b6263ed0cb1dfe51843d988531df631f4a40966320693bfe7fb90cb058643dc0388efea1ef3fdc23e802b057643dc16181f716b211046c194d0a1ef11f4237802b003e4512051c46f014543c62378e8b252e37ea869c01f004a434c86b9103003e0094941806903ba020428584f509fe239448788fd11f655641c5811321e1435e21f961ea1a710fc869961f08de4a5c74f50d3887e405400f8029004a00aca968039011e410c817848d011a1504b4a50cb887e405203cc48300f142f601f80d51eaf062c04f4c7382260e2c87b86dc98270d7c88e4ba588e65c2a3fbc7f70265208e01582ba8eef06240dd91bc864b012c1a681930649054e2e68e790b5e054c6cb80350eee392cb308e8e8eef052c3bb480faa5218e23bbc04b18ee31cc1a68193020203bc61d43b3806a57a20a9cc7718e6172c0a781531bc24b34a688e850a5e0ecc2ca92db1d1e389424688230b123a7c4078e6d0eee042c55cce9d154b41749ca94808eef123433284ad1d3a1ddc428480f854619ac4074823a5b6389402d8c7718e6208c2508e9d2e5a59f40cc8e6d2ca603647ab4823a5b63894a939476876731cc63b81531bc253442e68e791d1e3a142d78aa51c4a1264725814f009631dc639956b0b16214c428952f2e5a20dc83488411c720664223906d28f250bc0768a83098a0b1c26d85dd020e46b41d9895f04ae208c1ba4aa59c9614bc3758e850a9e053c63a8c7109463a3c24695db10a621443ec88371082112c2238001000a116c22e84db154a066408b857920ee1cf42ef8e9c954b52d460941538b9a39e42d78e97217a054c2628447107221545528e4b2ada3a3a552ce9718ee31cc55c8e8f10fa4f0a0a9d0bd019e017474b85210b9a39e40a7843718ee31cc2e285cb154a0334ad891eb15723a3c0a98e3904ae0a7443e857d0126535c0828375227605ecb27914d299a11b43398ba510a52a960a78e4b1d1e3a142d79601000a576c42987d9069a2a9408280ed02f64c7471c50bd9c4a3a5cbb38e8f0b9a053c0258e790b5e15f4742972d2e8606ac22396bf1c71422e9b290bea113123cb7a507b84fe434432c50799da64ed47eb4f518a5e53425d8cec9013a3b4a5d4cbb1176a1d4c5d44f0181ba2a6a726cc35090611422f7ce3f02fe39422d4c5ed0bde16a439f84a10cbd391614085ec85cf0b9c8b04803894a0bcc68346f585861bd4167800110053906895919d0b121c3cb61924e95df0e6c5774dd5872a0c6c892467d847e186c354955d118222ec44288770b7e19f4aaf45598ab218826bcc22d2a41358e35b85d0934b269c3ad89a486ab1a849e886dd06aa43c2078c05f01e12fee1c590f717dd2fe629884a32e052fbe35286de97a304441ee90ca978b0e1caeb485d89662a2442e84ca868b1ab411e8345276e358a5dfc37d0d5a435a353c77d15f519e65fc8679177e1a9c46290e5117220745e88bef0ebe0e146bc8bfb0a862c7c1de8bc51afb0f6485d4d7987922c7c0f6840f07b20efc5e246a797a22fbc3af83850dc119e65fc8bef17a21d7c4688bf917a21a9c1c2910683af08f40eb41e1822e154c3af81e1070a20bc45e88630cf135cea9486309ac70bf4aa74d4788c2456a6a0d45b013519e627086790db9324e6498d0299b7336c3e586fc9a331ae457d482582be2092683d31b0189340e1be954a9977057c65d4cf5804e45fa66dc6cd04de03d266bc21320f132ee0888824996f43c436f4cb180765a52649d553101109fe32c827f0cbd321e24185cd0c6531fe241844e988316ac2f684430059304eb198e38971f1c3c2c48c4090f7304c43d4b8b97162e3a28dc515224e146a166c6d7059931f6ab192ad00e13186a9d94cc90af15f4290848f05d2129442b856103320314028845d2706533242bc87510ad316638f834d29b52bbe1398aee98af070c10f4c4f869a5b2cb504aad8e32)))) (q (q (ReplayFast.packedGroup 6 0x284c3af8a2c96132c2450c875514292c263af87571469203e518875714251dae1fe8655182117063b585c108fa028c584880d13ad1706584847d0b821dac406c02b1a0117062e0800f14661d5451b80a311be11f401582b70d6311f40158ebd0e0a0aea2e0c02b003e170440790d904c917063b58361088610fc35885c10d6e1762358c47d0056302a2e0d1071442266423e802b136e1ac41a08243101a221451782b70be228a42ce85c0a20f0d8423e802b0d6a1c8c37f82baa0b710fc8084fab88865d6a3b5c0a306c2003c49d876b12923eac3ae87571296253435a86f90e453eae3b58949128a143c014801f0a02040a584c361001e10fc38790108ed7028c49d8361001e0e143ad875f0eaa252c4a2894d0ed6416c35f86c1126a24fc49c8b09122a3eac2cd854f0aca461c4a04fab928a08544734d65945a28c43a68a2e926f1d4c51648ed801e007c01481010212085c284808c8feb00ac00f86bd1ac90eee23e802b0fe90c560888aea81470d847d580a3084e19d2051c47d00563c4c7d5847d0056441c1b0843f1f560c5449b80a3001e11f4476887f23ba0edc1dd801f0052243c488874d122604041cb9124a38f15a48664fab926e24324a1c01f005204042818108862b2bec35b8399218a436449b80a306c211f421f802b003e09948e38fab056e0c5443fc94310fd3eae0518a2f143a00ac00f826508fa10fc30d8e7b1f56260c15f82431fb225a418682b6a38f24dc4765107862a0ada728c443220d308e50e861b145d2c8e221843f0056007cb1485d4958f003c23e802b056e0aec591865507760e648de493786c211ec237843f003e00a48088ac7084e08341018fd702e63ca40538e790586060449b4ac7887e0d848088c2708fa11bc21f801f014e39e4563893705860b147eb800b062642ba563c43f03063dba1b0c00f087e308c728914507de0d8466b9003158e10cc1c68c27003e00a40804ac7887e11ec00f8029041a080c10c913d02e639e47948589030225121b0c00f087e39448a283ef158e34846918361050a308c6008911121a1954489874d121e0e64219843f003e0094941961e958f10fc6908d23184611f42378c01158d46f68de91c714321d3450b51c78ea61d6451b51bd946628d43a78a14a24f0edc15d4cbb92b225144e08cbb124d436e17c82b69ca346f486d8361050a308c007843f130e0bf44ce89d3056a348c600977d13ae39444ea874d224e27622f8c4430be146f661191b7887e3f5a4c1c983047a08fc4d851ad84da43b286dcc23087e436c7eb515ba2b628dc3ab8a16a2b71d743a88a18a1b7003c1b08301223a100461190db22b6269489388dea297452c519875f142d456e86d800f06c20c0c180911d231e26643ae915aa31f11f42378634a2b7456c287839f134244143438ebca2b743648a685050a02277a8a6c01f0052041a893c6550ce5436e00783610606447400f802921b630ec86c89990eba1d4450c85010a1e041a86dc755133530ee51a87511465260600789d713aa1d343ac89d928de27323fac3bb05750d8686d8361223a260420087f49303003c46f8c3b12f51fd64bd839513a50d8621f8d211a4630044c0977d06c20e6ea948e5086c3003c611843f1fae436c3fa977d06ee0d746908443088238141c7839b224e45344ea86a10e9a1d644ec89cd079a433486087050aca1b0c1b089cb139201a442e514d887e10243ad914b1ede0f54107890e8feb10fc4bf89d7073a0e3c2048a331ede24443af87f507a9452e3ad875d1429449e497875b1241260686d8395073225f4007911d12fe1d344c0838d087e00ac00f977d04ba290c881cebd2289436e21f8d211a46300423e846f0c6a449c86d86552289436e881912721b6543c438843f1a42348c23e847b08825df48ac94d098131c24a688c08a20710fc6908d23001e25fc8818e05220a1adc6045103a206003c89391450caa26043a78973043223aa8a2c47d00560ada893cc230ce5440e611843f1fae003c7b7840912d610cc573959ca1b7110c885897b223a10fc6908d23001e440c86d8c08a23b10fc6908d231801446e4f1910b12d9441e32785e8a207110c2f484432216193c4be897f0e9a260261dc39d187543de36986f9236543c61bc954ca1a711f423a90cb9baa0e5457386629f7314fc4a24f75876e574a77fc655216139fe21f807f08c5398e4f389e90e9a27aa1b0c2ad05620d84a6849a5934a2672702ce0512fd3946221843f0056007c31c8e3f8d6e175a715c5110105203e015801f101d30ee23e846f218a441435b862e984710fc691847d0056308c61d92031c55337666e8a289c5711f42378c23056a300431b843f0886175c3628e2b08c60ad423e802b003e009415b959f05b60c5c99780829c5726244b689ab047a002a61dc47d08de308c15a8c010c6e110461d4e0592d61d6c4be4cdd944e1d6c4e84c81938e279c3ad89e898470bec52a8c2291bf28bc516875b13a502360468a128feb083c50b408d945e1d64516400f8fea3a7c817808d001e410c7ca966b1c2517be0d392fc811b40bc82187f5001e17bc728808f087e3dd466e848d02a238147828181011917be821848d001e1fd40a8847d08de10fc00f80291dfe39fc640858b2bb6214c428814f1c0a46743ec883720d238fc2f788df0a4e38ac2a4854b193a) (q (ReplayFast.packedGroup 6 0x7fc0078759139a15e4105c23d05f21bdc4ec4201801e07fc3ac82f9139a08f44ec820903ba11f40158201041606cc8fd93468413003c0ff8759047a0be410489d9139a1bcc37bc59521991bce00781ff0eb20be410489cd0de6081447a46f385f2082400781ff0eb227342bcc1dd03660e6e10788f483670be44a889bb0de6003c3ac89cd12760e9441085451392461c1f1832d047a0be44ec800f11be04440d9946a8413003c0ff875903ba08f4015801f004a00a4104817b041a46f4046952d07e6080c66b8959124e0e8c4e0832d0de60f8c5bc8cbb1042153ca358f0327ba1954506826f134108360078759041207741038219042e2434474891311ca08341d188f2841b04441f9890d065a1bcc1f183a5104a20842a7946b1e064f7432a890704de23ba104c2090422086447342098056007c0128029128a0834a9641ff85f211f401589d5224e0be44ea89b50dee07fc1048d03125d0c5636186368413285417c89d50412150c4a441ff801e0be44ea823d146a1bdc046847d0056202440e8315125e07fc104896112922de44e187051d7a0ada18ac23d146a0c54088811312c209d45024315936a07745df423d85f2003c392839b237a359411e874d13aa0c542bc86f78432243a2bcc00f0e9a15e441183ed003e00a421983b9072e040218ac39b05f2003c11e874d13aa1c946b291bd08fa00ac1c6831515ce0edc15e4579863e243a18ac00f0e9a0774103821704222584497894902220c541db89c2862b1bb4412855b140a151427689f6847b003c1cd8725237a0be44eb8a33047a1d74286893107160c540ee82070422258c4a58111026a0edc3e589c5103a1bdc1d2431585f2275c11e83c3062a003c1cd87251aca0be44eb823d071a2b9c8de875d08f6009423a80290b3613d42bc83f108660edc18f80c129390c56007839b0e4a359417c89d7062a304a3aec00f07361c9473145c1876e0b5218dc01f0052040a18ac31f122108f611e89f90736003c39291bd09fe398a11ec9b705f2275c007839b0e4a35948de823d0b820c5211ec9b712fe0c6c11e899886374a24005431585f2275c007839b0e4a359415a91bd08fa11ec220839506360aac11a83150cea10cc1b683ed18110c560ee8207042e258c18a89308b8324441b4835d063e0864219439b801e0e6c8818a2f0e9e284a1cdc00f07361704288850b0a0a24c427d8a1721b227e450389b70aa2044c1be889510d2163497b45c193d20e6e1cd82b50b821c94007874f0eba282c4d1850f0a0245323aec01f0052256c28885050eb9256e007874f0b82256c4d38d1913dd269e15a85c10e4a268c28089ad134e090c4c549a7803e0e6c01582650015256e007874f12b6277a4d1c6d108fa11ec35d91b3076e1c224adc4c5003e00a4287875da1b2041a2e0c72505f2003c2e086b98a16271a17cc00f08020be439287510b821ae461d435391be18ec32a864f134a3374137910e85f3003c200835305f232021b0c8df04da09ac66e85f113490be617c83531466003c8a5840111be28dc21f8e5108c6143427a84ff19ba01a44988a0713f2044c1b08e051cfe24421b0c6a5070a09b45f790ed11861024924435387360be400783530d720d821a9c2f906a6285c35cc50b13d10d4e17c8a371ca228a436690d9136e0cac1bc89e90d721ba427d85110d0e281c49891e3022607bc4d3835307b609bc86346b9936e2884015801f12fe098cb9e42f9801e1d7417c86b912b6456c1b08ebd0d0e1ba44d1495b8d720be4280839b2206142c2f889eb09ee3af434386eb0e0a143c374896d13b6278449189dd137a278c1c0826d0d56044c36784b3065a0f64a4247e3a1b226ca35cc2f90fc61ae4280895b1362142c4f549b189ee471ca37880f0dd6142c1cd863b13ca25b44ed89e113ba26f432786ab09660cb48c489e292b7142c4f5880f0d0e1ba235cc00f0eba110c8ad89a104ea0f6c4fe86cf13464364374910b135e1ae4506832b06f227bc13789df0a22249c08994a68fc70be4007875d0fc626844ac895b1347268c1cd8a0a934716bc4b9802b003e4364131973d135d256e1ed800f0eba110c86c86e9221626bc35c8a0d06560de44f786cd04de277c28891d1124d1f8e17c84430a161f8c1cd850122364364885850f12b6267c4a989e31356248c366826f06f2090c0888b0a92b727c44d1895b143626c449483db0d9a09bc195837923a34f8c0889072a2371f8c17c850b21b225b44cf89ab07020d12881c50b13c91f8e17c850b131117ae221911a85f3003c3ad840111be30ec17c89c307471c1488142f98742208a0d9c1b30c9e195466e826f134906ce134800f11be110c2f58cdd04de09b44d28e0507fa550c188854f05f202a40d987e30745203e1ff956e8b83456c4ec89d70e9e27321fcc80f13a5028e1fc80a30b8205ec00f80290212142408043f9a1b2028a1b0ca2f0eba284a051c8230b8205ec1b0800f003e00a41fc80a323a230ea051c00f01460fe42e0817b06c2007c01489d513b21d344eb91d18dfe4742584cb0923dd0fe638285c102f60d8400f802907f247461df947102110fe623e802b0e0a0fe43a191fb01460d84007867511bd461e281892082e711ec0148177238e05ca61dcc3b0eb61d5451b51078da61be415a91b29ac7110c21f95b49a03110c21f8d629817) (ReplayFast.packedGroup 6 0x2bac49740818102007c01290d70106021c28388fb122214fc04090d7003e009404180870a1a240a1bdc973141626bc136824106f51dae2a785550aa2258c0938a068ebb153c2a8812711f91bde23e846f0c6a2c8a379c97b048226ca36cc55511d11ae623e801f004a11d4014827f18821962358ca2d140616de639892c874701c4802438b84ae1b1420b4081921a0204488437786be525a093c441024e13aa188ca350aa2285205fc38b0db902161c5838313a9020647c8085017e1c94046802b003e009401480810f1a54b4282853f11f5020647c808111ca10fc2318069011a1d2c3c184f5121e23f40e8c6a118e5056e1fa95d2810b02fc3768725011a1d2c221910b056a11ec015801f004a11d401483950f0a1e1c0ad90d7010a241c487952d0d421b6c45c912107c2046c47488ef082a2bbc47e856f0aa235ba0adc08d0f0e1e141ca80bf0dda1d2c221910b056a10fc015801f004a00a4231808100d2241c487952d11ca0e2c2e988b9118644843d083e1023623a4477841511fa154409c953903d623cc1dc88e68237190c9f640c184e656a205fc08d0d6202fc04680c112261dbc3b98311062a23d40ee808d0e9600ac00f80250052243ca9688ef070a1a840f381ed07b61b7447488e711720ffc08d881d03a2056c0b5954511e5020621f8080862b00ac00f802500521bda040c08108c5030605f8913062202343b7890f11ea2ecc47740bf862a244c23a8025017e030415a86d3162e435a18ac5b70d7211d401280c104e602fc046843f0056007c01483a308c601a4489876f0ee6195432b85170cde184c18a95d305560ddc36c86f30def23d4a9681ef11c91bce37989cb140a20c44df46f38272248448f8831125d1b66046874b0f961f5440e88c52aa227546be89c2862b11f4237844308820c5486046b9811a1ac63ba89128d4f28cc9268a208caf0be4220812709d6164cb2342f985f202344eb464f88fa11bc221843f0d6e18d42e845c9984626522dbc5b7121a11f401592028b6f16dc48790d7003e009432745b79222172404688eb05f61b6435086570f1616dc86b806921d9195e47582fb088619a42f490d7120e01a48d6464f9c56021a2e4c429011916de221826b04da23bc32b89068af3110c21f869f0d521a842ec8a1e8aa7154c5044569888610fc71f456583f22a8a1a1c37d0685151618f977484571b4c1154529890e18da281c461211d10961c5955483f716540fd43e38072112a1f0c74f2eed0e961c58bee874709cc9a1430f861e39521cdc6b50d4d0e665cd85c8811b1c2c046431186221daa1cbc46526a905b619a816c815f00c40574361ae0e231a1a9c03529250d1614988108217126408542758bea16da121c461264908f624895ce842f07747ac4209893614a2100c43926cd06ce0a5842482e7110c885408d801e0824100808d237a06cc0b9847d0056085c56393470575085e0078209040200ac00f80250052243c3ac952c8403080428681b3003e00a441183b707720402108c07101c108064f281b302e608f41008dd513d5080610481b302e6084410b897d04021a848928377072e0e3448c89690dbe22ec8678d02842f279c1c488f9063e44943588989071a267c1a289aa84230824731800e841b260c4ba89690486259a104c20913ca144428282090fc60cec8a6420983660e640d9817315ce4512100c31f11d506ce17c81b304020822105c505041508060d982f90d7106ce00782f902e627543ac89cd0366166a0ffc1ab1e0906ce17c800f13aa1d644e681b313521ab411e89d90a9e15942b489cb12a2045c6408201112a07fa100c2f913aa0dfc3cf886083ff13fc4e441b3847a0be44ec86d3001e110c220833321b227543ac89cd03fe24ec10091b321821bac4dd820d139608442a7856912a206cc1d2811703be208449088630a0622544e4421185f205cc86c89d5001e1d642cd89cc841b1104221823d05f2276410090c121b227540078759139a07fc49d827509f225440d981df1241080617c90d913aa003c3ac89cd03fe24ec3638545139107fe17c89d5001e08f44ec80ff1392320427a89cb03fe1a1c362880f139e254408b850d12420e2c5f7885f1172153c44483530e8107fe6408441088643044dd832d0da60ccc8d986eb09ea272c46f89d50d9210fc728846319ba14340348921071607fc4e7859d17de2bdc45d41ff871610fc521823504ae38141b09489052d05ce17c817303fe0804104c9cd0412082e29f89c8841314144e3420185f207fc1cd81ff05f205cc28089c90a8a24ea0ffc17303fe086410482010d2e16548524209847a244a100c419042200a428082170432081c1cc86d1004a13dc095837504d2082447990d90401082623e802b279e4d1a100c201127215144d64201865a08242a2892512aa08044f64209865a24d448a894104030f8c1be81111a061b3c83941ff83fe08f423e802b05760ee41d1894d0a8628620ffc47d00560aec1dc847d0056449c47641fb88f611d40df857082e7003c104817303f607fc3ac823d041a35a20fdc31f043202320b9c209001e07fc3ac86c9047a0be4221843f004a237c4ec89cd040224841c5820b13760cb42bc898103f60ffc2b4880f040a18ec32a864f0cce459c0b981db0d0e269466e85d1021a0f8413789cf0fda223c887457985f2))) (q (ReplayFast.packedGroup 6 0x1b640428b0706fd1b66499892f0db2248235ec9f70d7a23421bfc6df13aa24844e5837f15111b7e56986df151224cc36c892e8dbf282450286d98eaa234235fc43f08c51af64fd89f70eaa272230bc6d10d6a46ca08dc6d30df2089405c80811cfe185c8d987f5023613ca30bc43f003e21cc6aa81f70c264f34b2b800a87bb0f741ed894e865724844d4899d13a227344a8832b06fa336a2f5c47b08ea1cd42b742d58da211f4237802b003e0094014863504ba1dbc1de82d48ba71ab487887a30e2517463689117180117063688c00863b020421f831d0cd617546b1928883af27544b589a903ae261a2adc025005217049444555888610fc35e871f0ba1154e221844106ce0dcc38b450f8d7a218227cc2cf09ef00e497244f3841a002a206c80914610f6636c8791001d0d061a08a190aa625921a0c34112b215444ab43418aaa156c4fe430f92fa301c4b442258886110440641fd8d420e1412786dc83db0bfc405834083c31bac389411b8d7a43da07cc2b503c102e64f282b50172089408d80f903c31dbc3f682f881f308944ef80b9138e279408d89e70ebe003c3b489e903c207b4015801f004a00a407c8543127907b64f489df0a7e276a0f0c51d13be279c4e3875f001e1da44f486a1124602fc46290e503de0e14040844308824f4c5d9840f12a6267c1ec9143137a0c3c86086c30a1d046e15a89c713be110c21f89eb0eae0f7c007811b13ce1e341c281e1124614740f786bf081e20bc16688bd180a02fc35185d113c107864ef89eb0eae003c040847b088600ac00f8441004a11d4014840d13b603e4279893d0ade27740f6855103c2254c38b81fd199510361c283df0eae00ac00f8025005251cc57c88b9127a0f04b8889bc82371d5c007877913d2046c46e90e50a7e276c27b93df03de103227bc383081b1424491411baa820f842a7855112a6049c4ee40b9844a020405c811b081a0fcc3b68cd713ca0ad487b86bf0d6a1472206c0b9044a277c4f589e50f02003c3a9839b13cd0c56040846f003e0f1c38f842b0627029c5d5411b82360202135c313056d046e1899144817327a404680b90eea279205cc9e9011a1d2c112808108f6007c012847513d61bb418a896d081a15bc4ee84f913c613dc4f387890d420c7c36d88b92242046c135899f12a6080c91e80b90112038227cc40d13d2023427c89eb13be27742a889e90dda02343a589e70f120e242f885d3133e22e41f4861689f31e143ea440d93d2023420684f78f0a2792206c9e913d602343a589df0056007c012802913ce1a8436d88b922420f844a981270a9e54e42a189bd077224f218ac9e913d61bb4046874b044a277c142839513ca0ad43c285eb13ce1a8418a840d1172448408d83e1133e10544a9440d91a202fc4d58923023e019218ac9e70d4202343a589dd0aa2300c376808d0e96020408d826b0e56267c4a9863b061d089611289e484d70fac2ad953e844b13e44b6826b13ce0e24112874b0f0e1dfc3b989c713d227ac1ef86a10dba22e446088bb118a44843fc887721ca4f9427b89e1062a103227bc63b0dda279c350874b12da0e2427b85d98cde184c389422589f209ac4f3808d13d20894287c96d13c200ac00f82611642262227bc081062e267c85b898884d725b404082b50886007c22080250da21e0c28784f7011a248c04489dd13d20e1c08986cf0d6a43dc34e89eb0dd61bfc4de832d07ca17644e386df062e267c135963520bd1b7e04689e90da20ad460086748bb30204237801f063e086407183c7014d13e627c89e70f06486404689e889f3110c8858081063a0ad427c808d13d208944f085d9138e08641ca90d3086619c41b68c008bb31a8c04689e9001e0ad41c287550dbe27ac45d90f7219e1b044d58341131113e614285eb01021d2c3c3877f0ee6271c4f489eb070a1a8437683df0dba22e4462912121ca5504396811b0c76267c18789530ab6277427c96af12450c5611289e9011a1e1c4e383031311089604082b508de1dfc35e86270bb2003c87b89eb0eaa271c18f8219078e46d45d54081844a1d7418a88fb121a0ad404086bf21ee217c4128a41001d0c5647c885f044a142c286831507060e14497431581020c5443486bd120921a642f890d104a003c0408443087e21a43aa9755143d21a648682b5010243dc4348a22862b243415a8081118e243c46f831521ed237e412800f10be1d5448948c7921e1abc36f950d117521a6486808110c3110cbab4825844a02043bf890c901b0ccc360869c8f3f234436e86a513591766221843f0c4e176236ccc0b13a508961128081077711f440643158d8223c2112c0810f3e1c743cf83bb104a0c541128cc5010211ec23a90f71206244c41886d922e2332a418c44308821c5a3cfc903001e0eec4128225062a020442f875f10621e7c3ab8cc5010243dc4a6854113f520c600780810d7e20c242fc3bb11e9209641282b5121920960158029003e0094a9688251062003c1dd88f511ce07b4040847b0886110423a871721ee45c448986d90296332a418c3bb11ea02043ab890d220e244a412c3bb11ea020438e86b5001e1d7c487481180e239d2407c01f005243fa404c93714251fb635a90f68fc742cc44a47d588861ae42f4479f8d6a243a3aec50b11f11b663ae86d887770eec0404087936a) (q (ReplayFast.packedGroup 6 0x511c22b8cb11f0209ac747431b801e023417c874b06a90c6605c8087011a003c4eb89f9142e25fc5198931144213bc0f783810d46281c0898cb685ab023400782f90f1a02e4040843f08c601f40348087098a049c16a89d7142e25fc51989311442258c0f38bc50632230a16ac0b9010210fc231807d011a003c17c878d098a049c034874b05aa079418c88c32ab214fc50a43198f4204ca16ac0b9010210fc231807d0a7e249a106c0b9010210fc231807d001e023417c874b0ee613fc2cc82d5124a24bc490893112661aac0a083df0dda22e445d820d224221dc9f2863b0bb10b5605c843f001e023417c84f509fe118c034874b05aa27e45198a070d4a31ca16ac0b9001e023417c84ff06fe021c3a582d513e227dc4b7867d13150b560468085017210fc2318069001e0be43b984f5010e1d2c16a8a1f146a281454486ed0f9a21dcaaf899685ab02e41bf800f011a0be427a80870e960b544b889ff0cfa263216ac0b9087e118c355800f011a0be4034874b18e5074601a8aaa82370e1436e88d32a81021e04380b9088610fc2eb86c50d86020400f802908c601f40834087801e023417c8081087e110408d80b903a20b5415a831d010e118c2c9807d28ae1e3439b873529a219ba16ac0b9001e020473f86f6810f0b540cb8086862b016ca7c40878b5e0b540bd92f302a60b5405c8081087e118c03e8069001e023417c831d03a2046c11a874b088219bc6b18bab03ba083c0fc878d0a2e450c72884eb06560f740868ad3062a1e7c04389f6862b003c04682f90e9643ca189c9f70a7e28ca16ac0b9010210fc231807d02360c6a0e8c0b9001e046c2858213001e023417c86e301723eac0408e7f05a9046e22186c3001e023417c80810056007c22080b91cfe13fc282878d2182097407f811a8283003c04682f90e961a8405f86dd070a248208dc00f07a2023621f8315011a0c643c280b908c601a40a084ef0626141c3ba874b03a2046c35083bb0b020d9a1ddc315011a07442158f81062a023418c877506261e1405c8141087e13bc08d86a108c601a4283874b0afa0d9e4fe8c73124d07461898315011a0c643ba8141017213bc23d842b08ea15bc7c4831308f60c5404683190eea11d405c814109de15bc81b843f062a023418c87850172118c034814109de141c3a583130b1628544fe81d1124d0c66007847d08de02e41b383c3077618bc00f802b04ca02040bb807f06310eee0a0800f08fa11bc221843f0c6a429a1b3c1410172141c007801f00520d9c361810108fa110c1a68a3e86cf003c2378315011a11f400f862f06ce10ac7c883bf03060eea1dfc46f08fa003c31783670282131400f95a70777029c74d4367801e172218ac141001e0c5451983418a0a02e218ac00f028202e41bf850712fe24c41c4831514422f1446187a10a0e24c421f846309de01a45448a06862b0dfc221843f00561b0ca7085d68627050427f80b8824f145cb05812682ef10fc94485d509e5050623e802b003e00a40bb814100ca3c4c084431184e61972109c2132ea23ee449f421393f2084c4a5426b810210fc1fc42138a82285a106c43f0102118c06a855483d701f42314177803e00a48b1400f8776003a09bcdb71b8e5cd46d2411b86222812007c1370236020423e802b02ee07ac1ec826b026e046c0bb81eb07b20c5400741eb801e05dc2a28213026e02e4040847b00521df4106833506ce0d8c43995e7198a054465482fb042201c403e8c8f293a07544a3819d03d6245a106c00f03b31b44418400f82ee04dc08d80b9003e00a4007840d0a0a144408141778a8a046c0408475056a05dc35a87790c2e4414336867506ba0c5c30541778a8a084c09b811b010211bc00f8177001e2c2418f831282ef0ad4221844102ee1c5a0eac945124e07a44e641778a8a084c09b811b01721a1443081d908f604dc23a917106da0dcc36b8213023600a41df817703aa0d020ecc47b08ea45c41b683730dae0204106943903b20d061a08d6e841b00ac00f837f04c602045d586bf019e083404e8c5a8a8b1c7c2db80b90aa6007c23780a7026e046c0408029001e2c242a283c5020116de2a982b50b81154e2e881370236103438f800e842710fc05c808104260fe60698462842704dc08d80b90102154c00783f90426144458443f9817210fc23181370172046c2a985b707f2087c00780810056007c03f839b081a218413083c509e50fe6007808108f610fc23a802904060fe458482b5220a185c27d846306be0d6c37f856f019a05dc0ed45b78aa6020409b811b001e1ad42068b09063e1c8433a45538b6e1e0409b80b901021c7c35f807d043e327415a847b0886110423a80290aa61c5c1b6917103b605dc1df880e8b6f02e4359871f0b6d1ace040843f01b2118a2dbc0b901025c7403e80690e96110c21f831b0a0a13bc8538a2d1406287435185b68aab10fc23185932ed104de01481370172143400f84ff02050d0e040802b003e0d0a1bfce7f01010d0e73f8260826f0f2409b424193aa0c0c4be4137887e02e423180b9010201fc03489430a1a046c28584ff09ea0f1c09b89a9137226b44da87550d4a003c3bf86b0826f0dfc45d88c3219e1e841208085026e0d0c08989ec848324cc497892112321d54a628241001e155449443438d660d0a1bfc6bd0d66) (ReplayFast.packedGroup 6 0x28c05f8775144902fe0128081087e07ac046800f0146110c05f85e90cca1f5205fc08d0c2600a400780a30e96289c5148a2b12561a84376824f017d0236046816b0be245120b5c08d0052264c012837f12ee003c21f9011056a028c221802b003e11040b58261143608fc30d8ce50e2e28a2046c00f0146110c21f811b164608340468d2302ee17242f487d50e66089208dc37f004902365128029801e10fc0469011023600a40eb8025001e028c3a58443087e265c4cc81e107161a84362896708c6175c13683892ab601a411a90ea80530234007843f20220094040843f003e00a40f0837f08c64a2403e84170d86041a046c08d0c2605aa046c08d0237046c0eb89948237003c0518443087e110415a8d230e2d0236012800f01461d2c0fe837f0482023413581e5004a0dfc11a861303ae0e1408d88b91112259c451899084d7075c4cb41e5939e21144b5408d804a07f42e4824103ae003c051808d0ee607942838999131e14fc4c541e5801e028c3b9802506fe08d4309874b12ce265c4c38999131e246c1c4811b03de23141aa90e5051e0d4208dc00f01461d2c35385790db9023612081d7001e028c3c6899b0af609040eb808d0c7609ac429912b0c421bb400780a30e96265c4c388e103ca046a120c5dd0b92075c120426b801e10fca4084ad091a3ff2120c00f01461dd4040831f0802184c23e843f08ea3fec33790031fae198c24682c722f212b20fec00b068600920ebc025001e020423e846f087e00ac00f81d703c207f41068c2306fe098415b82bb062e21fc05383bd02ed0836007905a83fb003c0518443087e11046918d210e2d078600780a308fa11bc21f86130c6e07dc0fe41d7801e028c23e846f088610fc0f0828502d6075c1068635063a46dc1208787142a09ac2eb86c3062509ae23e846f0c6a003c0518775087e348c2ad420d82d60784142800f014610fc00f84410419075e0b581e104da0a1400780a3087e007c22081d7041b1c54106926b1a465342106c50f25a9075e1c48285004a003c051874b08fa11bc221843f003e18d418e84631fae01a418186e111821fe414b8235057e175c73c86c5014e309c0eb41e182d6003c051847d08de10fc0f086351a4207f66918c0483f7003c88e41e1804a003c051874b088610fc15a837f0a1e25fc4be8d230d421b6c45d887703c2175c362830e83c3184c00780a30e9611040f094d082d700940408e7f16450096046802502d616144f2800f01461d2c47189df0efe1e0c3b9878713d2279c4f589c70d421bb41ef83850dba22e4890872d03cb003c051874b086a07f4290950282d700940b5858b13bd05ae4f2800f01461dfc3c187730f0e05aa0eac5f5100e187a0b5c00f01461d2c4f589e913ce271c08dc6a10235049e20a82b6804b279415a800f0146020423d843f003e009423a812702d6165ca95917103aa036406981fb02aa022473c8fd703ca0b1c040812703aa033406c816b13ca003c051847d088610fc00f80251da6055416780892026442c332972083cb0a14b28909b00150756007843f13ca079480881d5024e05ac046800f0146165c15a847b087e11d47fd8ded1cf222dc01888512126505c161907883cb0754046847b02d611d400780a3024e165c8b889e5056a10fc6028ffb1bda39e44f489df0a8622fa0eac12702d6023423d8475001e028c2cb8081087e03247fd8ed3091a505ca2e416b811a049c007843f03aa05ac80541d5801e1664051416b8afa277a0a0d1a71e09049e007843f1edd03e60c185ee81731724808408d801e10fc8014087801e028c39986b8810b1234955938308b9003e237847d010e003c042862f011a0be421f80b901f2164c2cc8463193a172407fd02b1f223bdc8259715207d03e6221808d001e021417c878f08821e4c37190c1104502160428341001e023417c80850f06084c093800f08fa11ec046808501f20ad436882f9017210fc37191b30e121e0c23a84fb0ade118c23780ff010e07740f2816b03a6033c31b8070824f0504007847d08f6023404280f9056a1b4417c80b9087e1b8c8d987090f0611d427d856f08c601a4093874b010228644e689ef142e27f44b98ab5053225642b289a0828302340078141139214fc4eb4141856a0214368800f011a0be405c86e323661bac27d80ff01f20e0c0a0853f146e281c3b581130e5d050607f8383056a0214368800f011a0be405c86e323661bac07c84fb13f627b408985510e5d049e1bf80b881ff003c04682f9010a1e0c05c85110a0a24c4493853f1249021615a8087001e023417c874b010210fc05c837f08c601a403e820d0f1a1b4c72882d506320214492892f124224a448c892b070a0504b6088c1123a1fe436393f1236616ec37581fc810b020405c837f087e118c034807d041a023400782f90f1a394416a8319010e021407f89d5139e25ac4e8814111821fe49f8823f130d03fe04080b906fe10fc231806900fa0834046800f05f21e3472882d50632021c13581e503de049c50a81d5141a1a8407f837a84d7023404282d5087e02e42318069010e003c135865709de25544f889f702221a8c65b426b811a021405c843f08c601a4040807d05aa0c6418d808d010a10fc05c846300d2021c4be8a1f140a289c089813904da1f2c3e890c311121fe418194c127e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec048852706563e4a1ecc52702810f0e2308e4c877f21448349572877701247594397ae423e22085c6010cca042a1c5c1ab1db10e1600790b1045a5484176945f15ea2d8a195d05d0f7e08047c8431b8fb648c213cc2bb07f609e2024d22706364274024861300e23dba024c31b065601249b48f90865709ac5968c9d1ee10c6e063826b849e3712133c00f008e42c4ae9822d17d202ec05b8b83005a1c1c26094d0849f3de4246824f00660cac1338e4b058a5842133c24f070a3334668826705f60c6c1358eb2871353347c443859ef2093c6668cd104ce31eca40831d1d650dfe0198055087221440fe837b90a20c7c42086cd2b450d9e36a96b286ab210c633884686573e4412782671ef20cac300866706aa3acc31d848d19a2333418f84ab299a16247c4810b1f290d56195826706a3584c1a0c5ab23f90cae1278f7906560d021a1ccd3186a3e221a0ceb31f2633446668333863a5202198c6072a610c760488033091a10e4429885120d2210483693592b465004a7782d10c7e0b4c08b8291102a4cb418e432f8122123421c885310a2215441b906910821eac83695a3072e18fc409432b84ce09061208f92863f02440198055091a10e4429885110aa41a442087ab20da4d64ad1940100de09bc1f3811705221f2440d87e11126178c2d088152866149c0d8431d8f92149ca1f424f8016099cab1824f04ce3de445b88550f5621448348ce30d9a12347258ccd1f2600c48498c7b28223aca127c00b04ce558c7bc800b049e013c24280a7063a3e4445b885108723e4c0c58dab1e090c76005824f090a357a18dd22704cd0a56671826f29de2aac1c3829485ab0b540d8424f9ede093c133800b1c9602741208d5286334c9c683424f849e3de217cc47f2329093e0058f6f006a093a16ac7e110c61382141c03505050a5eae696950d5e4aa2133cf7904ce0a5c7b28f91116e214c3d9915d1c950a5e7bc82971ef2099c17c82d500d2002c8c68cce85f310e445b88511f220be47c942d5891a0b5401995791eba3d9c2dd95cc85ab0b547b2424f891a093ca77430f891a10e4a4085f527750b5602a82d5061e00d418c8f52861f18ec02a848d29de22dc671829310a2215442087ab280201b4089830f06260c668c6918b18fa3ac2189cf552b990c3e7a98071186e3aba16ac439116e214416a8003006a3dc47b9936b1b56147c9fb8f0485ab10e4a7788b7050a214c428883720d20b5462885af08963dc47b982f99b56050216acf531eb601c482e8eae84cf3d947bc973b04ce00c47254267891a099c725429996a2424a14bc0332aee3d92141c48d116e53bcae6969519c6214442a86af0b3a21043d585bf2802518c4438113070e4bda140c48d116e5734b4a8ce310a22154357859d04da21043d585bf25525814a31888102261f8a13dc70f0b12460c257426b80a6124c01987fc84cf2d44b084263ad4207eca70424f850a5a24ae6424198f63de211ec0cf1b7e3722112c1532d41084e130825f045e1b1c34e420d830a559a105c607057907f619783310f2907ee13b90d083df016cba341eb835612740c092fc83cb2d44a3041e1806a11320ecc7510eaa2b120ebc05b093259720bbd3952e8905ce9c0823c82d7464406f4139801e09ec140802c8237003c5bd96ad0e8902fe1c18bd1115902e635b84d3298d028e0478b37287502360be92932455021e7218f0481030184141402b8f624f1a014c3ab031230bc15e4025add23fba00fc2b7215e4b2a007c01f005611ec23e800f0146009401486d101021a7c04382b506fe142c3bc876f23661c2428280bf0ad202e412e408781021a7c04386131f56023450e40bf810202fc51086af13f102fe04086ab0d5227c2046c08100520094357850513e9021e043918f0419021e21f800f03ee00a436880a3180a4042040c029001e028c04080870efa1de44e94087810200a4007847d08de10fc0468029004a003c051850b0f0a273410589d6810302041c083830052009408d851112310206007843f1a42020400780a303b200a2040c0290da2009400780a308fa11ec04083330d7646cc043850b0ede1c2428280b9877a084a043c081066600a436886bb23661bac2008025001e028c221843f0882141428584fb0f1e17ac04390c10bd202e43678ffb1a3e404c80584dd09be02fc50689c10bc2177c13340bf801e10fc2be90028173281c4f6853f13f9020605f8080811b18d468080b8810304e4014864f004a020473f8029004a023427d89fe817f009421f80bf00d2118a05fc0bf027300a400780a308fa11ec3b782b50da21b8c8ac91b2817f00a401285050a22003c496885d13e90236015801f04c61bcc0054029804a04e40b580bf001e028c0bb878b09ea10fc014846f08fa023431781730daa53ec39991b30d3e143423180690e961ac20bbc029011a003c05184430cca17a209cc02902d602fc00780a30f2639443c6402982d602fc0148025001e028c3a58081087e289c51489d10d420e140bb8a0d08c61b74034807d118624ac3d081ef0dfa04e44ae8657140105de0148a27017e27441c2800f01461d2c0b58a290d42009427a8a010dba22ec87c8aed09fe27ca0b9d117011905ae0fd808c817f003c05180bf0e3e023205fc0bf08de11f4046800f01461dd4317816b02e61bda0b5c029001e) (ReplayFast.packedGroup 6 0x1114b9697692e6a066471c85798a624dd22bbc01b26e105b601e858b01465cec0058d9700660154aed935110a204b442095a30bba15dc73c8483250e05b474e86010cce584c71297092592128474b416d89aa1234aed88511082500426d805518ee31ec712939127325c240cc8e391d2e2a0c076816d22a115de01980552bb621543d5806f0512214442095a30bba41a42c59351025e04c46388c75091a15bc2bb8e9d221e584c4498e25297a206a2bbcc7118ea31ec1978e2485eb05ec26282f48adf576c01d95c88ad33b4c9cc8b851e51061eb9a8b851b69053609f8375029a061a2b2c72514bd028e01e80a300165cec7368e7902c6120c9378d96875f0bcc15b42f989425104843843e85eb1c2c14f41f5a34e3ab20b1d5db271641fa09dd1a71b5d028e2468439007a0be431d8601075e002c01d973b1cda162caed885310b2214442d814f106e213442487eb089611242de85b50276131c712805d03ea058c0518e9682c746742c58c7702a258240b18e9f0b26562439b8d310aea38e417a85270dce56fc2a541638b16123421c816283eb131401f86651d3e10240b18e972c7615d49958e3882c701a431d854f1b0210243ec919d18e231d42ba8e3903ea07cc29382db02c6067c2a586ef17f6220c46b8764875f1114b9d80e31cda002c6cb82ad08c60a3c531434381c24da217cc2f90076002a17cc2f9029e00fc01e800b2bb6214c41b844b08920d0cb9d84c7098a16d42de85af0b16123421c963b18e231d48ce85751c72149c16d854b0bfa1e94465870b0c261c4c3a586730c610d0eb9d8e9c8277576c428884120d2016cb848ba720da50bc09d947885f30be401a803b2e76362a17cc00b05f25cec6cb42f9807a576c4298837089621543d594ef210239b401e823f0b5e162c22284870c0e18cc31b86730efe118c5c842db81264de2135c7ad102906d6250846e807b00f47bc40a38a4220ca040c3af215900f6051803d2ac60202043c2f922c10206043826b007a118466980a30546010c0a8822d1af2567c1598cf3265e0b6c040403d814609ac01e80871c9606d42b2800b1f224f1c3d988530686118493784d508da44d484c85a31c8a07ec85f43438cd20d0a0dac26b010e118401e80a30aca010c241866718fe486c36184cd0b860b8495a82470b5606d22b2ce4b00164c547c983ad1f210d0e24684af0b123e5216ac5892bc9093e2fa805b0122123421c948122de4f2c5d1885310a20b4c10090691082148c9ac845b022e0b52051cf65068600f406f8087049e028c6e2855b809e118426a814f226a022c7d98257020d154e230814f1f66454220acaad0c6d028e20a83430146021c1278dc50ab6154a2b1c2c70bba5d2a2adc61308c22e942ad80370015156e2468bdb29562e3c2bd857d0f623e547c4906910823acc39b935900b641b42aac199058e48da2a9c46124b23e422a8c737246d0e5e938811a86873d94051918d049e0d0c6e2805d082a021c2308613174a028c24684d5217e44d414281fb001600dc84d8bdb058e15f41cb4343810e093c1a18dbd262a3d9a1a1c24f1b8a0d0c7c84391829e58ca1a1c08708c2028c20a848323e2486c0a8800b2a361ecc42994cd0685028e7b280a31eca10541c88087049e3e4c6e284611d663e4482e91f10f7e03c6b4f800a801f003c0784545801e499a288c00f15bd143e0078af48a0f003c5454129801e04a2282c00f170509c600782708233003c08c42a7801e0a9a27dc00f0ac513ce0078ad489bf003c98f44d3801e5892260c00f232d1206007908288fb003c8a4447b801e1bea23ac00f27b111be007933a88af003c96f4443801e193212cc00f04b110fe0078480805b003c016439187223d921d6c5f5011e00dc16293c722aa1ec43d9938526d50e461d680a3882a2d4412780871b8a10e423080a300163e4c0a784d52c6615dc1c88f048147123421c80372a362f6c3dc87b1113e028c7c943ad882a021c1278dc5075a11848f88f90875b3d94021815108c2002ca8d87b310a63e4466994cd090631fc7c4921b099a128c03c4299874e0bbc15c4073adc601ccaec4213801e18dc37d8212847b0b1c5b3411b801e5bfc30084a5054e0bccace91db256a0eb411985ab0d3a198c296811a810f08f420a808714fa3dba032c06529b108f61278415010e08f421f8f70847b3dbc20a80872d92093c11e809d0cce180401c961305d212942ee865f0e4a215c6e1960329ba372c78292ab21ea4f02043c24f007a10546e28f6f0072123414c96952e6213140bd9309010d110607994d0887f371c64e809c847b093c11e809c886b003c02e822d2162548456a4417a592162442892aa882b00f4725440d804e03ac6eb43f995fa0a8c55483bd23490f7e334909887bb22ac94d43d98b56198a1ddc669107500f6135803d032e2bf201ec03d01aa09aa11dc48d087222dcae688530476005a195c2cf279505068468850807b00f47b240498076573201ec04901c25cec0a097271ef20cac01e8151032e029c236860d00b6124c25693cb10a20b1c834884123b60adc9ac942f28f20e9c01382310332177426d940d12be198c3698374827704ec16490dd221d0cae024815119063ac475a93cd1d5e01d6007918b169257ac178807482835cecb0683bb012205047be8f7b28ba0f645dc41418282)) (q (ReplayFast.packedGroup 6 0x2d601e80b5090a03fc77b97352dbe3d2a07fc48d25d61734947817b098a0a7c38586070a5102d605a973b01fd02d601e80b52e76413c09b8ef72bc25cd47f990bd1e95061e01e81871b45058e77c973503163d3209bc58b1b4a5cb40cc93b1026d02d62a78235007a01540f485690ba23b52007c0a3091a10e401e815108de02d40b1818f009e068c74e963718ee365c0078e388347184c246843900d23a7463d85f501c63a5c30b8ba2831f184c246843902a23a7463d81a318c639dc0c796371b1e38c4020800f845a35e40079404831f17d42c5843900d2576c42988511b56038c718943311fe23dc27f8cbc82c7058c051846f016a18d20b1c0a308de02d40a8818f0c5e028c23780b5007a08d4246843900d2576c4298851106e2104a0086cf1d3a31ec07181630a4213746388e7908c6193ca5988f70d5e09aa0c7c3f71cf5058e0f48e76816b00f40b18267016904ee45d80c7a1f2132a05ac6130b16123421c80b5031e17d463d96372976068c42985a3286604ec06386178cde24220c7c617244e184c0388fdb1bde17bc0638f2d031e492a30bd00f2bfe382a05ac6130b16123421c95db10a602d42fa96370346168ca19800326a25a74a7745a3a34e3c9a05ad5db10aa1eac428884110a620dc309858b046a168c80792271fb602d42f78f2c8b47168c038416382c6099e2428c2882c700f40a8816304ce187caff861684cf00f42c58235091a0544aed885310a22104ad1863f214219345f485af0c9e348c133464f806a5802326c1e9201518fe42484390346403429080b51e5657e416d40b5845a011c0c580ed016a492a0b1c63f02c642840638e1082c7058c80b463fabb6214442095a3046a404c30dc035091a53bc1368296816b46d40168471016a42a2237c0a3091a10e401e846f0c363a74b1b94dd1c71003e175800f2a31186e30d80a308de18d65be8e9a8c37028c237861b1cf2028c237815102c618be63b84351b2d186e2a7823503d239e2237c03d08de184c61484850c5e489c038861a8c5f30a4242846f0c2608d401e858b2bb6214c4288855106e21043d5862f00e2068c2d1462f891a10e480996372af63ca230dc48d0872404c6f69637268a3ca2237c61b02a2182c237461fa02255fc6f6460b890e1214808446f8c162df42518d7b09aa378423794688c174044691860a8c3757fc2a7823502a207a430bc1631896182e13390a08bb3129426045a385f616721fbc1a31d410a060388ef6847f011489e8e0e83d300d414094ee834b123465888b700923f3c42841a398f601c20b1cc9d0b4601c2024c48d0091028e01e80a3034a058c0d1858b00b6123411f84af2e1221440f48e96847f00f4ba38e3883d30eac834853103d107be387823f2da5068e0b1803d03de016cba3858b0146069400581a307ee38e474e8d97297611844288ba52e3515be2d78a5687ef15bc02d97470b16176473e9709297639dc428853120d24d64836819907bf0b1c1abc3ab29d109360a780ed031a45420f4d35920da0664163817999ea05e20efd1db05760bc4176860a82c7028c0d2848d087200f40f7858b001638940ef8e7902c6365c067805d1cda12bc429885110b621243f581e9094a183417991e9033209346c083ab1d2e45fc29085ab2d061582126c7ef0fb2467416085751c7207c40f9852705b652d491884030a9618540098005192609320f4c58b019e39b41608e9d07ee16bc26a913482c738946388c750b16123402a95db02c600cc429885910a221547369351233a213442087ab18f604c409795a3280201bc74e85dd04da1294174860d07be198c74f87250e1e1d8c20381e906ae46bcb22934a8bb338c42b78e2c83df028c74d81a5834a07bc2ec91a7007a5cd42428617269e3c8230bc05b0b16123417d95e1095e3d34b8488510c1a3d14834906d058e5d04b9045d983de00f40d291a7090a162c24684af10a64674b168ead18aa59020f7c5d9034a00f400581df03de469c79441ef891a10e4b1b901327ea07bc769460ba65e5b822f8c4e912bd15be2dd856e8bdf10e4246858b095e214c290885b0fd6214442487d902fe36ac0d081652c7e561a2ecc1a5007a17bc2ec84850be24d3c7f945f1ae6a121402d95e1209e3d2c2409709209517662f7803d0bb208f480845d1ae6a2e9c0cc85d0847b12349c6885120d25404836884100b65c24048858b087215bc01d8085195e51e42da81fd0d9a09bc44a907710ca1494447823d2725176602d858b2e5a5c24b9a81990bb117be0d285ef2c0e3bda2f7c1a51dee327480845eb9dfa327480b45e9894211bc17c41a5807a002c0d2805b0346383c0ef97471bda2f2c6da41a5807a002c0d28e0f03be5c9c6f641dfad8e15ba0d2c03d2bb6058c4298837034a4244b938fd7244e3b4a0d2cef7244e3fca0d1d5db10a241a483688412b4609bc366848d280221543d58853233a4e440d181a500b65c24048858b087200cca1e92f503fa0a440ef93128bb33c549d88fc68ba33cac9d8900c88b31b3436784588b9345bc8d38f0a8b831284a2191708b6f36942d1cc7b1c29167602a803526a2568c03790b5089508f62fe85e282db52cc225907f1f9e1e9a051c03d014605b4999859d1cf2010c06793331c4a05442308c7f18ee4b14246938d10a241a411e906c8b3b033c712803d0b16) (q (ReplayFast.packedGroup 6 0xcf42dc828d000d02be0908de3015e04840d280f100b61234a6684af0b12002c7098e071c1e546c332873709421ec492b936c81e303c442941a583ea048609081a502f622fa0d2c121013e02a406e863b0062016c246966b007a06a40f494cd095615ec2c492091fee1ecc9e081a50f4e01b421594a283d359ac018805b0122123421c885310a221541bf87b320d207f43d58ce1285506a6018848d29da22dcb08885105fa42aa090c0af0c76027c24680a303ba06a47378e5318ba317c18f84ab299a16240908e6a835302bc05181dd0c76002c02d8091091a10e4a1b8033051e0dfc3d487a728ce53348348841034a41f4a56940103520b6c16485a1049e178c33f91cb112102be05781e91bc602bc0f481f502f6016c24682c301361ec43d990691082214c83e9359095e0b1c0cc857b091a53342c48e131c0e18342a841e982f622fc0f440af813e02a406e805b091a02bc1fb803d001e116c6e681d7030600dc6d692fd01da545222dc48d2b290fde04f80a901ba365c6f1848d00164f1c01b87b117b641a42bd93590332477a0fac09f1b2d02be24680af03ba4eb400740af891a00f41fb81e900620f740fa8ce119be3c2405796e683d3027c0f48e6c87ef00f431d939f007a12341fb803103ea002a1fbc091013e002cabc82f51cd507d616281f5278d02be3d980ae87bb0b0cb0841f5a25e1ecc0fa43bf8a4215f48e994cc834b41a442081a486af18dc38f8672865f0e84a47430f8b1600f214fc195226d093e834884120da50bc16485a10bc622342ff41e9aaf2002a0d2d35920da50bca3c83e704de045c0d886810fc1068e8eb928281af034c85040a581ae02920b6c46314c504de02d83dc8243042c7fb40a1806a53bc1478282813f027c02280952baa003a03acc29213e0d3423994d9215e477403a92ec813f027c0b68095001e0644050800b266e3b4c064924a814306440229719026e02848518c791d9255e46d140a188723b4c7eb8121019255e479480a11bda45bc236919f202504de80890a31ded027e1ab816d012a003c04f829f01a64a5c305847308da31e4246824f202612b4428906925924d6433a81990b32478204fc095001e0644022809f012a003c0c8835702da12340d1800b034a04dc256885120d2417499b9012834b064499b8fd68347064402281a3226e3f5a0d1c48d034612b4428885520d21eac82e94371c21068e0ee848d0c76068c256863b012221441bf90691082381c8368563285d068e0ee805b01225334428837f20d237b494d84d5029648a46da416d834a05b40d18c9d012a003c77b819101a607a4ac68ec883d34f340f4429f832256320d2c16d03460254007819101a606940f4d24b0015069694b847308da034c0a38191034a07a42bd937683d3051cb968199084e086a0d2c3f7154a4f3482781a503221234255972d10a2066496491e115e2086a0d1c16d090e4a5c04a800e82db025400793e903ba0d5c222807102da3bdc6d18ec903460a7a0b6c19103ba0d5c2228463091a10e404883bf006a05b43378b1d116e53c467195a52b9a5a5429e826d0d9a131c2a0939304ea0cbc187416d83ba05b4005845b1a2234340f4445b8c76077414f416d8c7602441bf92ab02da0fde5a28ff282db00d4974816c877f016c6f18e0f154a4f349e58e112a26002a1abc0952e32003a189c19124b90c3e048837f05050bd61bf94cc853f123425688511082500467188550f5600d4a3194ef02260a4c18941e98c7608d40f44295abda5332135d12b24be494c72042678a5e10fa127c1dd049d07d62bd920883d300d402a848d095a4f2cae69695052a21447e7972c83470254007843903460484064807122de3c64abc913f0b91068ea4088550f56214c41b8055012a003c0c881dd008a10e48b7814b049e068c752957d1d81068e21c916f290221543d58853106e01540229579034600d49ab94ef01da0a14b3f8ea283473adc0cdd6331d4d027e06b809e830f00d467194ef051e186a05ac4a32b31003e051803d001e02d42c5848d095e214c3ec860d23ba52bc8c683a11c7253ac71240ff858e415a05ac03d01fe02d20a0c485090102d6ab180b480bf008c02f976d04b902d613380b5007a05440d1819b2bfe061c0a0860d295e3ab20d1c613031e066e8c68ed2831f084484f4187808e57fc644822d23165484176945f0a1e04a44af41638c1a52ba0a0c48d271a21444208853106e1f648ce858b087205fc93c852705b659042f7854b0bee17e430a844b0002001422e845b296a1b340cd9076826f016ca8993ca816b00f405a80ff891a0efc9c640b5891a00f48c680b51dee180497585cd251e0bd429440b5a31a00f40a880470c7608d477b8c951da602d41c28186816b576c42a87ab10a2210442988370b1601542ce80352966568c225806f099236e2007c0a3007a003c05a80ff1c4a024402d858b2e8e3a74a5d885310a20804834851f20da4d64163819906ae38e207fc03d04ce03fc048805b0b165d1c09b95e12976214c428820120d2147c9ac819902824ebc8d48f208283162ca5d885120d24d640cc85f5091a216445486450122214c100851f00b65d1c9d78db51e5232cc18741378b16016c0b18f4d2e5a5c240cc917d209903fe24684391df258dc0fa40b5801e028c246803d016a3a6c71281412719) (ReplayFast.packedGroup 6 0x38940a1837b0959050e04f82fb14aa4ed47128c7118ea0774199410b8e6a1c54a8340af822a027c74b8c7118ea002c04280a303ba02bca66831d021502be042800b0066045404f80550146009471294cd0afa148442988550f5601bc05796f31d3902be142912b01a2027c63b82fb14aa10e416f80af1d3653d45f88321004610b4a7240afa85a02bc47f85991d3d042e04882f4815f07bcb714085801604540518025013e050c2228d972eca02bc74b8b451d36021474e86670c02042c25084171d3d021604f8d9701b216540aa8b451d360774042814d1d3e1624558414d81b231dc17d8a55247e06fc0e288cd242902162468445013e365cbb2805b18e231d433588b719623a7c42c88510b12213483488412e5a021451c906d28f217840898bfb017e190c3b240af888a009404f9765007604540519743089213140574143822a027c0a18e7908c2365a0a1c025022a028c04f8c771cf2365c0a180d902aa061a08ac14d1b0e00f411b814d004a045404e4237804a053404e80a914fa5b24a4c93fb047505360a6800a841316bc89a415d8f6254920a6c025006e05740a6848d085d053601e8037004a123423782c5041208dca4c93c1047a0534256423d98965b3c6da4237806e00f416282fb148a08dca4c93c1047a092c9da8c952d9e3ab2125cef12be63d1211ecef7276a412a11bc037007a0b14104808f091a10e42be8d0b278208ec02a9351299a214442a88410f5650048b2811309ba0a4411b81350f2a1e5c3e6423b9b46383caf98db484130bec5228461049608ec6b78209209508ee06c8d0b012e05ec2a94209a212050a0c3d6e12b3d050e17d8a450285057601b848d02ba060c9d3966b0f6237b483480cf1da6016c97f92fd26b641b47948199201614c41ef415d806e00f40ae8f2929324f020aecd232d9d053602d8037011e123421c885106fe21040fe95ef0639045606884272dda0a14a764049a0d244e2012c09f0092009473640e98f9a04d2012c00b01d20e2c01240e981d200940a68161116a0124222848d1a22118c6f183552802136c626919b029653342bd85151fde13149cf95a703023c82074c025030e03a411e803c81d300940a6818702c2077467f96ab00b600e4047848d0872324445b8cb1047616d42de8851096a41a4420906d26b250bc137811507ce057436680e90f2e224c34187df221e08240d84187804a061c1c5cd870079061e0248025088a2ec496d8fef299a214c3d9883727f652c4add8f20829b009445a8ff30093012400540af871656c471c4049829a00949e680af013e061c6cb8025091a00ecb4a84c5029a4f340fb80af0146027c0248e9d18ee18040aa803f032604fc08281030692009c9e74049804a22dc428884120d2123401d9695098a01242da814d279a02bc051809f075a41b49ac942f28f20b242f181172b62224471d8867071622520a6c025279a07dc01d80af013e2a94abc83ad1b2e1234b4a84c50146027c63b8e250c0e2fc414c819302990eb60388e26852f123445b885120d22104836942f05920a5a057c48d004a00e45b59610804b027c0578e6d015e00947fa80af075a132c6f1966b007a013426a814b2452397c79043ad8016132c23080af075a49647f944cb815e3f5a18fc0371a0a343c04b93c102f63c6401f80ed0c0e0c7a057c4cb015d11be246846e885f162c1fbc1832bc90f0e161848d20ba0b3c3df90d50f6644ac257809b0a861882073c09f1d3902be04f8e790016028c04f83c3004a027c55c8e24804b0fdc0128fd70016546c3d988530f6e42543d887d7015e3b4c15f9113091a4efc80a84ff1bda12946918d2125b25c940aa92db230a03342cc86e7085e3ca4805819902f6149ca04857d0a92039c51c8bfb156500961fb80af001600dc2658ec9004a3fcc241926f0906344c687848d1bc64eb401e804d09aa4a1c0a59229186a3c847f78d0b278100960058037091a4f1c16287b10f66210442980251bc633dc27fd593007900962468055275a09ec95b912f2802533401e8ff7004a15ec26d81c3270d132e246800b057e11be01b961087ef02bc04f80a31c4a002c7368e79078733dcabc8d96867b070c30691e900460eba0d4c19322a1031e2c78c48815f031c05781a91fae002c19e8fef0086344c6878461078639347f943c388c2016c2468613278e2e943d887b320d22104429907d26b20b1c0cc97210bba117c26d9659277e3fda19ec03700b607ac1268f20863f4b745a341a9818e02bc24681a90016546c14a87b1067a40548058593063d0cf6246800b2a361ec414a83c303ee010c834805b20fa0b1c23083f7067a116c6c18e4c88b7180458a433d88c241445d2859306790fde230925920950f0e246800b006e0f7219ec73702410c7e39b860d02410a5615f8037049f162462441e9a4a234c20d4c0c70afa002c0d2c03701e30afc62440c7813e39b4057809f01e207dc74d8e79018e3a5c0218c770785031e31d857d0a42016c048848d09560a544298851233a41a4420907d285e51e4164824f0b42137433b86ef0bc6151c063888a8243016c834884120fa15549ac40f18c26016c048863b013e123425693cb10a6214416382c905961fbc834884126b250bca3c85dd0d9a045c0058c710c1a5c8474b829509ba17dc2fc85e31116224c16088831036)))) (q (q (ReplayFast.packedGroup 6 0x135c1cc409f801e3ba4252809f0c020bcc32e85ab075d03fe1a691f4813f199415a861302120bec0078ee92086084c04f800b0236546c3dc87b50f6e20143d587e901fe33dc83f8dfe813f3564b1c809e8427003c80182131bfe4a94956800a8427003c3329043255a002c15f951b0f721edc40287e925ae03fe04a82fb1f02060c2c6840901fe07ca08dc601057e33bc08d409f890612942e686010c6e11ec94784cd009e49ec04f8212883b43648d1441797160c0c5f18cf117c90eb638186d329a2172c29684b9097a1d142cd835b220a2e5428943998d160d3c29b80ed2bf50cce86695d2863b03b401642b3810e2dea084c1ef0212003c81f4281ae7608ba132c2651bfd0426084822e84cb5ba47f4422f801e3a3a0f7c00f1dd1046e1d7801d03dd042624382a70c021294179839906120ebc08d94b7004616ac34586870a6e47a42b58662813f0ddc5e3822f0b5a179c2088264810f0da48689070801f0ccc007402583320b1c043400f821202a4007831d18660a0404f802505662144834884120da51e416384db045a42bcb2d847f0c1e312c2a6927b25450ace159809f24c1092e0a5824a872f4abc6da4109916e042418e8281013e009421c82b3072e30b46d3916f06aa36721cbc2b310a60e5c18e802522560424b10870b045a0b7caf582b70b5e17cc30e4397863a027c63d8e1085670acc18e4109863a0a0417d8a45004a013c04f83971b4a314cab182df0b6e153426880ef069a064c084435581da0bec522804f069a0d548ec85c727d50e5e0128281090617349438280863b027c0078025072e0eb401e818106390eb6140809f001e00940be958b1b690e5e1cb809f001e12341c58de2872f0a0404f802516fa383a1c2c4bf09d50dfe213822d05be567cb7796d5056e0a8423c879885030a04199c00f004a0ccc0bd967511a90cce45f800e85030a041cb837e863b36d4177c14b2c650a0604f8dec83370a8c1c2409f875a027a073c18105dd027e07380250336027c18e846124de11cc6878d130501039e073819b1fae066c0078025066633fa073c19b01ce184c20acfd700e23b221e1c34d032649920cdc48d001e039c1619593007a051c012841502f6066c23084d522a20dec89a82570aed066e246800f01ce0b0cac9803d02f60ce40c081472cc600940cd83c32c66327c08c8f2c83370ce40a3800f01ce0b0cb318025033622dc02e91eb019a216414282a5053a115c402830b193e100489d8fa8882b1234007838b01cd0f9e23f812087170b0c6a040e781ce0e2c01282a30082118426a814f0aee29da1c5c00f0716039c067809d20210f7e1a6837a850301748b584f3215d039e140838b01ce07dc0128ff31af652044289069045a41741a695eb1af22d6477b94d90b8e49eca6b951885030e2c0738ff3154a0a021c5c38b075b46a4012438b804a2df4007802507160e5c1d68183030200f418f8f18875b039c0fb802529022144834905d1a4610d4769433383060604199803c872f003c01c8025091a5a5464884c50b5e05ec627438b81ce18ec0fb802506fe348c11690b12ba610d497794e0870b0364b7c437fae62003a073c38501ce0dfc82743858566039a1bfc0252c720acc80996c9001d039e073837e863b156c0a7824b01bd039e01281f701ce0c746bd811886ff039c18e904e86f713540a7810486ab14d493d8cbc863b58e401242f5a51e136426892cd0906173420a429783265a841a6814728f9039e14b9011052e07dc01290131a46039a14bc2f5007a0c740078025052e5d3c199cf21063f051cb194297801e00e40128235052d0bd617a9011063a0bd4012800f03ae534c794431d83ee0c7401e831f0bd6009477c8d7f08690c7e0fb8281004a4b5c64a80e6863b003c140831d1b0e404a140c28120210c7601282f5255a3b4a17acd87001d0bbeb198f1882a7054cb6c40a1808203b4116802c801f02840ee800e82330d34025822d0c1a47746bc90af29b20e9ca2f850f240e2d7408c8129025503fe0cc80ff060d0bae36586cf27a90aceab1802484df15f4b6840a184de016c9e582c70142462c01242838b2a1cf493f426f813e3894050918d0049092e26a8d5c84771b9c3c841f5869a064c9328105004e1314b4596a081cf01041c240a1813e3a74050803d013e039c0fa8e251d36009404f843900b64f2c8b782c72c9907d604f802508723a6c8b788a71c71039e04f8025091a10e4073809100b6092c8428e9b0f7e17d416d94331c725a5c74b40e781ce027c71240e7813e009421c8e9b22de590c71c40a181ce0284309803d004a08d404f81f504760a0c73c423b98ee184c0fb8483009e173494782b304764b1493d86370dfe574a0fac1f504de092c04f8aa51c4909be0aa8025013e036415191ff04cf054c8eb424b813e39b211ec60504cd08ee3019616814308ec04f8c77004a054c0348613045a49f485882ef05d639b40508e79009e55a41328377082108ee0fa861303ee009404f8c77086904e609c8c40846f181ca5b41ef890618041cb41878906470a0a6d13525ce49ea0a1c5ab0a4e460401641158b324e6a057c0d90cce0b848fe948f064e16ac20e84312132196c25087050e89028e06c81551f890216a8d8ddb1fb2055418f4025804a04540518085001602bc04f8c7105f629540ee848d276a) (ReplayFast.packedGroup 6 0x86428d851d096e04a428d468184ae19fa30fc4bf0c3d19fe0c983d48cfb19f412a94e08cfb010412e80230fa519de300846d0c5241ea044c5cb00824364a94910502b24754044464d81ba193486c8afb0ba5105e20b80af0cbf2df423146578b12406a20bc417219a16da2cec3f30da612943188655018a341c1ca91d6882f167420b809f0c9b158c8174635871e0ac220bc0af0c6a14dc20b80af0c6a14dc3008a810c99174e54f8a7f15422a3437687510ba5105e86c841704be1a1c5e387448b3b14dc05786010c6a14a42ce464da1b2105c12f86e50561190ea5c859a8ac7158c54f463fa04237ec7ff83b32051185e6358d171a5e185c6994635813e16bc05785cd0c5f406c6fa902307663fea30fc12909d5186e742809d1ff5185e01c95e88c2b304c5e3839520b2432a305d0d9290d179e2f38f8f0afe16347bf46058c0a3b447b6819d1e4d18160ff8eb103423a9a301cf750b9117fe40f8c148bef14b47a845f1872a35b22f7c3b92ba517ae6f591c11ced179e7c78de51f0d178e86c95292345105e86c86e904bd0dde5c585551002178420b830317b21d645f342b1978e0ddc158905904e6198a2f0c57f0b123f9a2eecabf15861d3456045d19832305c3a88bd48b4719542d145c98082468a188cbc7072a0c422deca8f157e1d5456145b99dfe07622dbd5d3015d16b65608abf0eb62a3a2d1cbcd05fe2ef22ced2ad01b9076654a81d915262a422b4d2ad015d158e54e874d1541135e26b81048aab2e345ec8c1b0ea22f5a2a8c2b104e642c22a6d00b0b064052188c3770562416418841c983923a322a4c32906460ba406d45478e6e165c3c84543841e2faa2a0cc19182a1d545ea453da916535c8d54537aac602ba289c053093a50f43de907c815f5cec05744d180a65c220b2c4dd02c9031e53595cd0afa16242498ef4815f02bc063445b80a607aa024c49300a600c407c857d09565244428804929e102be057800a86a310c4ae04341803a113a057c4d10682027c1a885370a7a02bc2c4809f08b502be04f80af09a20d041a885130a6e14f42228fe120460ab4231828f02da2d942ca80e28a7b00dc300848f0afa53348978853057e1ecc17994b727f63c6a29bc5370a79116e179845a8a7b184c0fb809f1ff634ec8118483186a4a1a29bc4d106820d4404f857d091e00dc7f082bf225d144e04f8df4868302bc04f834105f60374742809f015e37d42898edf2a361ec48348493052a447c163845ba046116c81745139dbe546c3d988530afa123c9df828f0f6241a417d9583007a0ab4817859914c90d06057809f1d0a144c29b8fe1013e37d479990231dbe5b9c3d890690926447c16386010cce0d0229bc09f006e14dc79996e703021ec48298ede8a6f36c4b758da08a27027c9f78fe089c3014c07c44dd835615f49cb4165886e00cc02980910afa53349cb885310aa06b40d788370f5652cc225943d098e0a441448239271102be063800b015e2cb4268809f015e14dc0b284dd2a361edc3f480cf007a060c179809f20ae116c0cc822f205d059629b803d09a2144c270809f0c76060c2c5951b0f6e1fa43d888490fae408c799848f0a5606840b296812b0d138627080ae8a6f4b5c0574513815e180417994b689c3027c26ec0cf1fc10c763f387e50fb241a4a0742e1801a4bf20efc03f063902be05780c7813e406a057d73b05c202bc04f80df1dbe002c01e8fe10c02077c01d8e85057e137406382c7205e0adc33296ff0b565d320efcfe11ff6184c0fb84832dfe077c63582951a91077e25e8461030e180488681de86cf5cd465242e18c2607dc33382e1291e0d9c95a85ab0466426432d84a12ba24a3438290cd0e36175c25e933e89bb00dca8d80c70f6240bc834944d033206740d38f3329be408a216c4932e663c6a057d299015d04760c0949527f502be04f901b013e02bc742800b013e3b7c7f08493052a546c81787b10cca16640aa8849085a10ac38f90230f1e15f429087250ac206648c9811c89b3434432d44d1813e3a12266d5bb1e5d132e24784931db912f60218461099a31fa09ec04b069a064c09e923a89730554a0944b5837e17c2237d20701e600b2216c6650e3e2eea138c27105550ebe3aa8b3484c7126402d8262826f04dc829800525210e660a5834283ff069c0ff43438786009cb504281838a22c2117c4090b1a07ca0e4c57f1d29027e04f800f045e016c1a18a4505020e645be81c908de199c21684b5006e0eba25acdd31e1e3eec23cc03103d511be5be8ddf04ca5a4478e41c9a7de2df42419287148a12640078d091bbe09949a0803126460724a334457a7824e9c782442d89064a1c30084a1288241ec39e83e39bc24cfa1ccd315068708bc054800f06860e6414043af9e7a07ac81b434189420d0432e4399813a400a1a1c09f001e3fa218dd2eb2a7a4282131c19d063508be04f800f1fd20d447744213a1b2146208bc5ab04c5027eb9d81170906027c02d800f045e2df4005951b0f6a1eac93794c31bfd046eb8b8342822f027c300863b001e5cec11790030072046c00582bf2a364a9497287b10f6a37fc1649069108220e49ac803900b6003c1f194b128f250bc88784c5098e045c448886709c24b3c0f58f812b623cf208dc00f21620b1c83687bf0f664feca578f3c82134fdc5a385350a62)) (q (ReplayFast.packedGroup 6 0x7dc03b825b21fa1c2c32182b300fe118c5e3831b262e03242f382b080ff02bc08b80d70bce428412d807f013e184c0fb80770e164bac0bd860100f609541598487250a0a5c32190fd054e168c5c842b3a0420efc8144117815e2df405792ad022d0a9e03f82b0822f184c0fb8077022e1804057825b04a30944b6d41178c26027c0fb8077015e096c08b82a7008201eca4342b197da2f343aa8678854f43f41428463178e037498b8a9d151a2a843aa90211ffe37ec772829b806a53c208bc25b015e199c15184630346049408b425b80f602bc12d80af00f631440f642979fba0efc7ef41ed815e4ab4057807b013e07b4a7e825f88c603741f68a6284b7013c8ab4255890e18ca115c4631e0107b603d80af0cce4be49428323090e0ba40d1407b8c2607dc03b80af0c0217142e586270c5a17a403d41a3813e186a03dc07b0c2607dc03b85e70b36189c31681a30a6e5cec0ba411b81de534203dc613013e07dc03b8627015e01ec08d87190b5e173406b861703b207ec199865b07ea538a0ecc34729a105d606f8ab082372d24057407b8c26027c0fb80770c4e18b40d18537015e012c2e685af00f643f45e39317023618fc06e85bc80f702bc2e6809f0b5e01ec0578613013e07dc03b804b0c4e14dc20e862d02ea068e30084a5054e0acc83d41758b9a189c2d7833308c605d485092eb297219e431f85430eae2f3a0bac0dd0b7a40ba08bc59b0bce2faa03dd01b1bea408c7fd864f1ef101de300807709420764300807b0c6e0a5c03dc1ed00f601dc05782550456045c02e92db05ee17c42194117815e0954115847103da01ec03b811702ea17c421983f114e213d4458417588e21284057859522e60a040ba972b04b505d62ca817504be068c55e82030ae1045e0578077094201ec0f682550c6208ac24386010536037c1b8811721950a6e12a81ed015e01dc318822b090e0fcc1bc425b8ae2594212ac0af03da01ec03b85cb0cee2bec369873f0e7a53441a385370b920d1c0208255071a141c9038433248a137c10c84bb097e145a115c6670c6107b605792ad03da54dc3008637015e01dc2e285cd0b96118c115825b1e0107b603d8077094202bc30081ed05fe0e5414d86670c52185415881c30b390bfe0f6847100f601dc05782ff0cce18a412f91d7071a0bdc21981c30b2a167493f42a5838648e20f6c0af00f601dc25081ed072a0a6c333855085371804188830d05364afc31841ed8906118c057807b03da08ac12f83b70b6d07b62418463090e0eb203dc0770942180403d81d98cca1cdc83d863080f702bc956807b07de076403f80af013e07b417f8041205e182c2dc41d98c0207b431b82ff015e01ec1f7829d054a027c30081ed0a52199c03b83f301be40bc20b81d90da61cfc9979207260d105e057807b03da010430543f388e212840aa859522e60a0489484e92ca10fbe05781ed29fa01ea1bcc04106e2475c3e980de85ff18c40f6c1ed0c520a5e05780770942027c300843f1a7617da12dc601090e17a20f6c0af00ee1284300944120f61cf46f094d082db00f47bb407b815e4ab4057865f0c0205b414b8667045614a406e8a9914de01dc0578a9f151a199c8f884a1046a027c300861304b6174c0f6865503ba29e417f807a84b7436431a8a9d0caa1d6c53c82ff1fed07b65468a7f0ba60de432a8a7907b607b2115c66700ee128405786010c5208ac85092eb087e038410781f9217217da115c629015e172c2e2866700ee08d404f8613045505b605791f1013e180412d85290c62199c06e816d07db2a3453783031fc1096e0578077046a027c30985c50b96096c14b86670c520384850822b8c9a08ac221425b815e01dc2508601052e18a412d836d0bee10fa12dc2970c52199c05785cb0b8a01dc11a809f0c260fbc12d811b07d90fbe3148667015e172c2e28077046a027c30983d5032a0fb6326873d045611d21d6c09f0c363c0214bd3c9090e02bcab18f0081ef0da41f983ef09b1021e2be902280ef02bc03b86650c62516430095d12882021c33b873329a203dc1a3829686ef139c0954065a65e0514032434780820a94129846f2ca10a5e05780f7008201dc33286012ba2510431894590cee1ccca688087234609541a39207005a03cc1ba82ed216103de03b86650c6216bc30080af190e027c3174077815e027c03b92eb205e17bc07b41299fba3b0c2168f5e81ef01dc20b80af2142034c2f386010a52121c9e4864301ee15541d6844281ef01042f14077815e4ab403b8417015e04a419980f6834701040d140f7815e010407b8f75290d03de04f80af008240bc07b81d88253105c29b807701be0a5c05740f78c1602ba03bc0af066601da03ec04106ba0a740a7924480ef027c29b8077015e172c2e685af082e40bc03e80f704a6574c81780f7053a0a940ec804107da10cc1dc86170ac60dd40a58129040e13d44af41298a8a087207bc60303b102261db91a280fb0104a9491050c7205649634077815e0ccc05792ad00ed01ee7ee8e671fa235d47af4077811202bc03d841700fa01fc03b80410a6e037c09482190b92095426f861f01ee145a094c09f0a6e02bc81780df011201ec20b807f06ee083c1ea825529c202ba044c0af21b201ec20b807f0b9101ee2b4853701be02bc20b8089008219f4129807b0d02) (q (ReplayFast.packedGroup 6 0x3eec024903b04ea3f9c77382cf1a9640046a782bf2b2e518414687b90f620d1440290690fae3cec5c08307210a57f40c09543080a0034a998bb502ce20842b340f1ae76047407881af0e4e02143a58049035a388415f82a7176906b608e826f035e03c4042874b035a072415283451c690a960d5941f10f21f147e541ad859e126c3938161057e546cacb84f70f721ec41468287100a22a483483070c9619247e584050d9a16842f281ad251504761378085023a030475d411d818239641a2811d1e1d09be07881af010a39d476780c1059e3e94a8d87b120d24b841a28f24835f09d40428e691d8a3f4c1a2811d1e3903c61808085ae76021205fcc191e062f52042c0c104ea012404280bf01e212440d7826f1d8e388c2c48c1c84df3fbc14a8e96835f124472d80390b1257940c083451e2103c67f88fc91d320a5477940bf8b06123c13a8085017e03c40d78c1d1c4906be01d85831c36123caf28181068a3a92078c0bf010a00ec13a80c101e21c9c2478583035e0b3c00784af10a62164428919d106e22a483488490c96484c7e590850b4211a402c855d0bca2244433800f115e09bcaf1844c835f02fc042803b04ea1d2c06080f10e4e160c02481af091e160c25788511092507c1a28e2e835f123c0ee95e502f6559460c8ac3040a086406e821516a62f840348add035e06b41c190e0817f0304042848f0b0602fc70c80392bca06041a28ea2817f09d43a580c1010a03c4393848f0b06077402482a506320b3c257885910a222a48348fcb210a4b840008059017e0d1471640bf835a160c18c864b0d9a1c9c247874b02c257940bd81472aca077460c8ac315ba086405f8be08633003c7cd42a581ba2ac456187470e923c0caa1946f07ae5ce45438a8f14f6296453382a5065a0e0420582d1035a338434440f1891e160c024831901e23b2c60e8e2881e3012474e803b0b0603c40078fe48633003c7db4085818209d40248589299212bc42987b3010a3f5473b951b1f4d02162c4804904ea1d2c30980c10632532425788530f661c9c192806910a241a442483330326559460c8ac3040a02145a98baf1c3a06ac71843458c0e17ea199cf991d6e3f2ca0f8199175e3c2a192c04901ba0a9c56143199fb639f476b82951f5909d60528274861b294c8bd430180924102153c7492a86091a13ac74b009209d487d842706020bd406085bd01b2081410782a706320c3473a8d1b03025b3c7924319809209d487d842706020bd42de820f0182036410282a719320c6419990de86330bd42bd94c9095e214c3d98319001600cc19243198632373a199c00b013a389474b8c7518e20592192ce7927823ca218ccd8f1b5e00dc9e0430d9932002c77490371d1e3cf46ff803b08b50c06213827521b2431487e839f06520c0413a8427218a0e7c86c81930796087c1d5913286031404107810484eb09d4ae8961b0a090bfe05c8afa85ef0374156826514cd09d613a84832b8d09d6024827505fe16b478185dc84eb030417b804905fe18c4521874117be08645d485ff0bc209d40078b6b03910bfe06082f7009218c435b85d7220a169c2d2835d06b6436a17bc049084e18c4521874117be436433f42f58a820bd43af875718490bd62a08be10ea62f72060c0c100920aceae990b107ea30445a442b1979e2fcc3aa8bf681830304ae994d321620b74303822d009601dc5e1814b2b410a9e59883af16310a965338a8f060229ea150c00f205d056e0ad8c1084571d1c3a0835b0d0e4412060c04904560a8406090b081130224ae9422ba4025884115863100920a8412b829d079a4bb485842a1a4025884115829782aa0c92115c6310b9a08aa141c59328fd0946272825081e703cc0a4837684eb16242bf901884c712948fc425f82fe098a085c66b02150896b9d822484b7134c21a40d78d2a035a128c4a30549006e00d861e83db14bc14141dba53a0bd20ecc0d507f101fe961807e8173118405c40c1861a03020d1c09117710496b838b66822f1b3c83b40f78d460d1206bc68f076902be0249720813f1244b1b40838d9a09d203fc30910050186030851080fb0244524407b8996406424e8eda80ef15140ed40498c2607dc03b871f0091019628a94d7070a041a02fc0ef099e137c08340498c2607dc03b80af00f601241e392ea809302bc5be856900f6184c0fb8077015e012403e804100be019203ec09f0346012481780dd08c63fec80d8e850cae35d454b85950079017e30085c50b96189c31685e88093027c05781a30c2607dc03b807b0092017c0208065878a521a02fc09f015e184c0fb807700f6068c02485af0c4e03dc30b805f0e32076202fc613013e07dc03b862700f603dc98b81a30b5e185c05780490082019403f807d0106434402f865a80ff0c9406f40498736118c06e8a9d0d92406c6fa8d3520463b7c0248e8480f701fc30981f700ee02bc023807b25d60f24a43407f80fe2df4057407f815e01fc0f6861303ee01dc03d860100820944a43407f81ae01fc309809f03ee01dc0578601255a118c06e8a8d205e08ac315825f022e43f454e41178ebe1d5454b84fb1541035e04f80d7019e186a06bc07f094218043339441015e184c0fb81a3024a0ba4b09854904ee16a4150831880ff02bc5be80af00f6045c975817b2142121c9428613013e) (ReplayFast.packedGroup 6 0x4ae29f841282373edc7448c1d1fc9039e25e933f030d031e3a580d7018e1c9417f85fe81af1d2c09540c78e96046c2e840bf890649bc92c81b3055d02deb9d80bf206e0214063874b0b36035c2c78049017e41340ba849102a202dc073800f1d0502de73b8d1d1faa307455880b71f4d059e24f933881e300d4ae640c7ae7602fc81b80bf1d2e02fc042874b0bce166c06380d7009241340738e770306063459540d7810a02fc7c440c78092021405f80c70e96179c81b904d0922035c0738e3702fe149cb9a8e23019e365401a84ab2b9a214c2d7919d2cbd039e01c818302e5035e73b8f2703065cd40b98ed10062033c6f540c78e96179c7248f8d1efe3db47828039092203c205fc0c701ae02143a5859b02ce012405f80e70e4e161c1538c1881cf161c0248fed0a425cec749818301ce508c38587b70fd25a041178f410332586c9ba40bf8b0e1d2c7e9900708121c9c05f4167810a1d2c2cd80d70b0e031c02481670e4e401c0d0973b1d25068629087270b0e00e40c18b2b035a3bb40678e03275249d43db87510fd206340f981a11e8106b6b8f818d1e81059e3a580bf1832100487d9543183e35cc19140e78072529206bc0851f02031eb9d80c681972b0caa18a7a818f031c17d848f0b0602143a580490b3605d401e956d01962ac4429872701c61ecc06b94231d39035e73e8d27183a096c7d640cb8b061d2c06b40c781ce160c042874b0092166c06380cb007a059c0d640cb8b061d2c01e80cb02cf1c9c06bcc19017e1d1c3a48f030e8243ec20383ff17921bac60f81af1699031e2c1874b01ae059c06341af8342078c891800f15b2208427e850910c630344578bfe818f031c0d6d73b1ce1031e2c18a11141e1d2c0638583035a4ccc0e081ae835b123c2c184af10a241a45088a0f1c525cd4af881a7289a38f42f995ac818f393c9998dc9006a57c406385f30b5e095206bc58302a21d2c0d6872718321b4c3a387490e82550c1ff86870d262d343029699004e035a065c5831d3a032c55841c1891e12ac42890692b065cec71441afae76366a0d6d73b1cf9039e2c180850e9601242cd80e702cf1c9c095cc191e0643ec08dc22b183d039e2478583010a0124073812b0b06046a095cf731fb6033c0c18def0062579208dc039091e12acaf488530b5e1ecc9d993f708ad039e042874b0b36160c02480e7012a0124809809d1ed2037c0c1818d1495039e80980950aea4fe43d88ef920a63d32060c46524e902160428c9b01ce02140608f3b1a2a3a340c0941b1fce046c7dd82bf03262c1208dcd151d1a060408d811d8326293a08dcd511a9a02da060c0e7010a030468a8e968183021468a80e70092030408d8039023a12440958589183a57940c08f1082571624248803929765794429817b035904760078049204d046e8078f272bb2060442987b3032617ac0668a4e8183021407380c10922506c7ea85e11e3e00e4078c1812bc9039e0b380f101ce046c0428d1518de1d2c0e48c6d05f61c9c024860705322fc43a38bb5183204740a481af02562f841818ac316ee0334154834907a62fda095cbf10c0e0a640a484230432081c1ba840d0f32018c09595d109da4f120d7c22d0449059e08d80f101ce021464d87270e9601242bf8607222e0a643a38c19176a0afc08e8b3503023c3c65680b7158504761078ac281e303c47f480e78e960124153816701ce046c3938085035e047439385830936345460c800f158636441028c1d007257940c083971ba106be034846317ed059e3a58049054e039c08d80850b061c9c60c849b001e2b0c0648205041e2cd47398c1d03023e8c9578f2281cf039c042874b009203c40d78167001e37720d7c0f101ce046c3938085023a1c9c68a8d8d068a36b40c081931669039e073811b0b061c9c3a58049006606bc8448853106e52cc22585af038243ec31841c183ba30645fb850d0a1613d456e8c25181e0e948778424835f03c40078fd082cf03340b3411d819a2b0a073c0e7023602140248d15023a06bc72980cf1b1506be68a861303ee1c9c3a581af1b1a01740668ac30e8e43ecae8964e823b021468a80e7023a506c729411d80d2021468a861303ee047473280352112214c41b826f08950476042874b009203442139419023a550c36884630561059e3a3954303825dc2073c00b01ce046c30981f70e4e02143a5804902ce06bc0c99565158603346f141af819e312c08e416782c200e42c1849b0e4e1d2c02490892b9a5a54af2885910aa16bc357817b115221343d58631251a4aecab2870b18322fdc3b084f5299e1b2460782c709661eb432440e782361c9c042874b0092039c7cc80d12832550c56140e78236160c30981f709361c9c042874b0092039c0b380cf1fad059e6ed8c3d0239039e01895e502f655945618c1901a20854073411b82ce0c0205bc04b216208b45ac95eb016e046c01641678182123c2c18085009234540b38c1d1d39059e02480850b06123c0b38d15035e398413a8d9b02aa4224429883703e909d61d9826f8b5e0e620d7c00f1f6e12bc4298837007257940bd92d2835b20dc9694167801e3ff208ec0d128320b941718427065210849b0879900c64a34ae882590e321102078d41b01090306042804928363fd2042c08501e20304b9d8e8c81830214078874b0182))))) (q (q (q (ReplayFast.packedGroup 6 0xa04152837528be33cc13b865c854b00fc1c9839d21150a761298275891208ee25084c1036a183425a85950b8205540c9833904de0be411982b728be108c1a4910104760f52137c34f09ad08ee2b5823b0e45076e29385211e61046e0078d4503b6046a136c037245d09a6150904284b70b3cb62425384a60a8412d425384a6006a12dc01b04a6410a12bc2bf09f109560c984b884a7064c2cc804908561c7c3c7874907a108ae9b9809a844b06bc7f441a1832a12e2001c1830b0a123cac995e5077e1864001401b8342006c0d741ef8326051c2cc846109aa454410385148367052cb5c41af801e3f820d0c01b1fd105de40288a920d206ca0aec34d00ba01041168d79005a5364ad740298b0a00a2017c1ef1db500a60bb94ba803700a400d820e805340fc00dc02f0052006c03ac00f1ff5011e01a80f11bee53c2014c075005e078c0ae84370052011c10889092be2492c539817b0c320efa023c07500520574023801b11b201c40ca91b508e6011c11691a723ba0e9c03b819516b208b48da847308da052cb3f834d25e20c44082821f07aa1664a384075805e078c014815d00e206840a8803d001e06bc6468074835f533442890690a4210dc58981a70be648cca2641a181a615f4558800f0b3240ba0aec01b0baa5b1c00582c1175900be00d9003005e01c4774413b886e0684921402f83c600a409d802f0a4237fc24e8437006a014c80d805f2082462c163907d0a2650943df413b805e006cb1540b196ae002a017c01b200600bc80d40a18f7e02c203dcc291692046423992f0805f078c0388029003600bc03d8ee9092a148421b809100b6017c65a80a10b02069c18a930509b61efc3e1881510ea17cc2b0866104be469c6bc90af03a63d04656895f28bd02867c28cc9023101ee77485d52d8e002c7c091a70582069c0e98b3e805f547c014c01b03c600a4017807b00fe123c007813b1bcd00be014801b03c601ec017807f801e39ca017c48f0586003c2be94cd2b2630745ed8853007a3e8c01787b3028e0d34783809b03023c8a03dc02903c601fc0b7402980523a3a02fc1a120b900a60ae8029175606ba014c15d03c60b0ca30843700e2023c3d887bb00f617cc3da883900be028411282c328c201c43d890691dd213dc0dc9359058e06640148f3c844b3ebc76d935d03721332050d0430be6166421591dd1af25adc19a83a7240e028210cc52126d64b5c8034185811e41a40dc957120da4d6479285f3043101ee290957100f6213a0aec01b200501fe247803900fd028616194610f623ba40dc80a11e79017e00d81e300be05720b5c49d02d505768018e8f00e20b0c0ae405f8036078c0a5904320063a3c6ff859900e25c7401a82c329563ba43d881b9061a3cf40cc81850439006e02f801b041f003c815416b8062138202fd72700bd000e00180092be1017e00d816f00360b0c02f81e3091e13fa02fc1e30036017c0b5816f801e3a120b5c00f0586123c67b857d183a12bc5ed885310a200043d99069013605ec1ef8eb925361354ad88f0c80bf006c0f1805f02d63a7c00780e3121200f46c8956d10a241a4ac182251c3e083c744416b83c6006c02f80e305862424485816f02d6123c2be8c1d2b2636ea0b7c2c3091e05ac2be84af10a61ecc04d8da9286617cca57405f8036017c0b7800f1d1507361568a6682df092c02f801b03c6123c0b58dd91c1a30720b5c48f027700c403fc57d17b5017e00d81e304961664007848f095a214c3d9805f0586546c8bd8dd080d7064c8a9405f855a2cf4b748d96803740fc00d824b00360a7c02f801b03c60ab4132897903ba410c6aa8d591bfe002c80d8e8f0856457402a8b5f0f621ed484d82f70f560f6c054806b0706103c417882b117a1fec3708b730a4255c4373936b0be6410416c873904d244ec03f41378d161a6202fc01b18f2135400d81e3049656c4230804302aa33dc102805f0b32145410381930205017e74a90211dde04dc7a1401b9f02017c00d8485088a078c0b584d50b0230a4156826516de2da427a850d0a162db45688b7309661a9409d955882d734f400d405f8036118469e401b83c6006c74782c32036057421c805e82bb3e046ff8ee92b0641aca92405f8586038c821820f00bd04e62fa930c80bf023c8208f810bea4cb40ae401b89aa006c06f805e80cb43440fd841a80bf118454d401b88c2010c227847308e244d40f1856d00ba04e42e785c7217e053c8b5829d04b2095c129805f003603ac03285190b361b443bd87710d3a0ec41ba413980ba1184021844f08e611b40b582f320ae19742d5816f027105ae02e84610086113c236822b0aae42fc0a7837b02060e3c155836904e607340b5422ba26a081402e84610086113c23885af02f642fc142822b1d263e147e09061006e004c9fb94a11e8108ae97d88a10bb63a3a112c5f512164cb210cc2c7033200a210ac0312949083e306914105e61ce4011806320ae589c8bf4137830204da103c0270035081616082c31cb107d67789735234e3d120f1d03703ab003c81141c190b2070442841c9858216ec0ea41c18ab22014454886e83670b0c2fa82cf093e225c37a9085119e41747e5951d0c8e09b4a60805707d64a2a0d7c2c314e506b67e581a18f8a01f20c3c039058659dca554175828e0f0a089c11327e5) (ReplayFast.packedGroup 6 0x19bc96b805f00ee19d4911802b1e4a40147fc8e751d9e060416181be805700ac747903f007252ac3dc88050586462c1638305050a0a5a015c077011240248028ff91a3639d40158ece81133a3c03b859502aa017c03486750baa10ac044407780be025c33a8e8f200616642158077058640fa03bd4610f722014020822d0c1a52bc8c591dd058e0bc41828077050a44041de91a2812f025c8048e95208e22d47e140979d1e17542cc815500d210ac0448ff91f4a3b3c800951b030a1ec2044d03f040a0216b638413098a4df4385808515ae2f4c55787cf14b607e45a54085ad8e04ac9be405f80be06bc7f4805f812e4c5404b804900be021494c811d00824b6c044411d82ea003c02f8097010a4b6c02481871c3e3ae477185890239061e0ba805f012e02149cf816f001e06847d18039030d068615f903c830f124c0078589052a57940c08f0c82eb025c0ba805f010a4b6c04b80490082017c044c74b2162574c116859502b64d1c12e808921b20bd20bac1752532025a0bac09700be021496d80491d1e00be01790032036002c12b9040826700dc16293c722ee44b2089c00f1cad025e02f80970e9611840aa804309aa064c08181050502081c1094097aa3e025c08981ae8243517c8c54113812e044c107411d89223072089c11300ea025a089c11302de025a089c09700be00e45c740979fd2547c04b811307463baa089c09702261224161805f011e05540c9826f023a048403892db1e4a3fe4800870f03020864b7d41218e963b3c75580390e1e060484b9147166615fc2fa87231dce06d4776411da73e4a9cad8831f1d9e3b9c26282031d75044e4088e20812f044c7488d6103ee025c0548155096a37840c9826f239e047415f82d91f7e0e9c8ee411d82263a44802901d012e13e413a90448227025c24481131d0208ec0908e928227025c02f82c303264e7c38781131e4a0604582411385864e7c01c9461030e45dc3dc87b1100a41a4089819904fe4d6479741138b5e064c25a859502aa42e410f840108320c2c14292172d8d025e04b815500be1d2c08e8e91200a40e480e80390afe016c55881eb1e7e064c13795b101da4fdc089850107522dec2ee411d812e055402f874b03ba01a4387811d02f609bc51d8ac102661c8c3e586f90dfe20745618567150d044e29a8722812f017c04b8155032609bc24480a90e96077403481130e161c8c375847b0df21bfc253863b02ea08345ac870b040a068408284c504a6060473a96791cb1094e79d8f251e1e080e2dd884a83431d2c1e28b8882eb2b3459a8b1102660f943e5881d2242448c39890532df5044e0c9815503ba01a40d0823502ea0d341038113041a1c3c56d8bc102660df43e690cf067d044e5668b33161e2c9c3568112834317540d0820d0e1e080c610420da9ee3a42101d6c71e7a060473a41a196661c3c81f409783260554137803f0e9614d40768f070e460ea4adb8745012e44145ef409784060edc106405f812e0a8402f4097812e034e06981a0824f003c816409780be0a8402f800f1fc2094c093861303ee025c2308483008611442e18c7f0b2e0554166927b0e6a1c543c4878f0dce13c420f92070ae6080c7e2409780be05bc129939f00be165c093804925b6025c13bc00f1d9a3b8c754948127fe214a04bd44910a621443d9906904ee0cac7e580010332025c0bd842b220109de0078ffd27f63cda093c127035e017a093c25304ee049c0c98280853b108c20c83748503165428190d906f5049e2cb812684ff0604a6a800505c1049e0a381930856087c19c84610496135428191510a2a2e943738027024e15da13bc27700be003c819848900be09dc129800f273e4b6c7458f391dca3ffc249970f0bea08ec81a427784a6017c00782771d0e051c2cb81930856087c0cc800f273e4b6c79a8ee10302124ca0384ac84ef09dc129819300be003c9cf8e331ce609fc0498527086e50b4744427784a6017c007939f25b63b7c249800f071606047994209801e3cca02fd51f1fd23a3c104805f04a609dc0c0829c84ef05ec2cb871f08565d741e7878f0e6a039c96d939f00920a0415f8c5904ed0a060c082b084ef06047874209a086064c0a382530b2e153c0ee80690501048621c92db1c424e7c1048e3480570b0c91187370b2e12640df81811952183408c812100563c3a0dfc7370b2e1264115809b03321ec41f388b280bf09dc12992db037e3fdc823904920423bbc21c805f0a4e0a769cf8f42837f064c0df42098a4e017a0e2c43900bd06fe13b82530b2a4b6c9cf842b220206640df8feb1fda3f747628f1d0bea10e424b81c526b106fe1298595085644040cc939f04ee4b6c0df8e911c423a047498e3509323f2c21c85f5038b0b6c3df41bf84a616542159101038a06fc0cc96b7273e055496d854f03ba01a416c829d054e0824775901d1e7e0604115420980d20a040c08eab09aa082444b428196560a0456642a79e82060415342d985860afc67e8fbf2ca20a5a14ec2b103020a72158cf411e5e3aac27c8f24853b077414e42a7a03e08ac77642a589320482141c47f0506182213fc60d0b2a170425087371a6210ac32c827f2202151c2f681bf0dce1a6ca2f429d96022b2c140c7f70b2109de12984b5007e16542e084a102aa183414e846124de13542818471197e)) (q (ReplayFast.packedGroup 6 0x5c07d8f8d09ba533411c8f0481f7014cb9a956b2e1208e47a44017800603ec00b8b850215005e0298493012200d421b838910a2215483481fd0f5646e464292f5287a0b1c16982d102220e1c00b90b104a503ee07d805302ca5cd4ab597091e8e08e64298b9710a9059607d849319aa33647c58165008e08e211dcf972e6a4e44b918f4e8183000c05e80a504760302129ccb921910306b9d80c0802f124c6688ccd002d03060608f91276206649c8423b81f63e4c9cc93912e463d3211cc493012200d421b8cf91f8e33ecaf49695103257c2052c239014a083a11cc1ef1742002a0f7d2e9212103ee2498091006a10dc2fa9481285a5a5407895a510a6216429d912b1152188432280fa83b7011cb6340bd817a000c024816f001e29f4815410f890238ca05ec10f0476000c0b7820f024e12449d6803d006a1244047800f086e034405e823910a61ecc41b93f92dce112426281ef02f6076c40a85f3194a0b7c1b04239801e533481140bd81a2070c05e410f800602740b7401780a6024401a8437095a573414d81d110a621441488289047241a400b91b9190a043c88c423b8006295411d825314fa003c7448c6b042e088401e425394fa093e52e8035086e003c7448c6518d2387ca4080912b9a5a54429942d01f644acafb423b800629f40078e892692395a110c0d106fd08667c895832095084e7128e9709a2392a106d1572b6a468a103c7492aca1c7c1e8404f809e51a491284ef08a1000e00181ae840b164c33942038906181cac8973726be0d5a0fcc04f216217341168b3904c1000e00181e883df06dc05e4025a0d200920f5c00f1b2107a60078df483ab1ecc3ec9669274d06a66e297351b6900960d380250299034e0c48427075602fc1e586c10e4618440694187811e1244a8180092bc90096320944c800701d4012800282ef44440c3410bae7e4e42060cf912e6a3d2a05fc1892c6100960129227004a295405f8217007a17d4060810b01a24ed40d48e97087257c40498e388217042c0124173884e03440db8b7f15fe0524b0c8021075102fe913817301823a6cb828c7b084e02fa0b9d22702173a14060c0950182085c01e842701a2184c31d82df064e19b42cc81b28183003c01880c1007a060c0b9902b205e120c19840c1884e034410780bf96fa2fc405f96ec804b05dc2488031085e00940078edf007a0304125800a818300f40078031011e17d424882c5163634d469c807318924dfc8aa87b1084e14e435485b30e1a204c21d84c31309009601280c1001e083c76f800f1d0a00f40078b852e6a3cca060c00f248e3a12012c0252752003c060902a804b00f452a802502150306241800f0f66214c060410b801e01340a584d52452083c9168f332dce1ecc42995d91a7640bc811810b07c50096012803c81835764198902e804b01340a584d52452003ca6688530f665b9c7994003824e0094001922702dd000e01281d5007a02b4001803d061e00c40c180c1001e07a49d487b7212a0ba452a902f1a763ccc811866922c21cdcb1182830e161b8c59440c5894a0ba4b7880c483d340bcac4902283ab5bcc09341bf81a206a616f91a0817b0b7ca7a8023017906860c48220830f123c2be855e804b01d404b8025024d06162be852105d5009601280ad801e0682012d56302ee009400780530926061c00593c70f6241a488f80ad058e06640c293ef1cb9061e0078031001640bc162824e82ef05dc0b741858cd207a2060c5890e1e030416a402582ee00940c281a9030d06d6142967a835306a424993ad001e3a220d4c58b092606a401883f68353012474d4025804a049a099cf332046537c817402582ee06a40298493036a00c40df95630266002c7ca93c7058a4fbc3d88f0520d207ac13f911f004a3e22099c5890e1e04cc00541bf8062124c21741b59c964e649f78e3883533be40bb81b51c4a558c5b88eb32dce1ecc429827b254206a20dacef927de3ab20bbd24702ee025c9cc803c83533bc40d1c3bb1df5061e0c38f9283430124815418780923e420c2cef900923bda0bbcbcb041105d62fa8527092252eca81885310a210f421d919d241a152c85d87110e1a209a0a6c5212565051eab1800a824352bc23f93f6823b0eac076818d2ace50348fb407b845a33f403d40f380764c8202fc02b00be047402f802b00ee051c0aa84610b320b3402182b50c1a42bc6bc8b59045a194417682f10242481c0a6850f01e648920a3c05f005601dc02481ef09421cdc2cb814708c2135428181a9174a15dc89a86e7243e21c4331411da62a19ba015c02b035e0472095c48d288904760158fe881a7500c95e40cda82e20d2015c05f0056034c03b402b8056017c03b80cd04a9021624994cd0a42068c428402b8056021403a4097801e3b7a044d06b1f950216042816f0055021602f80850112316403b4089810a00ac024800f0326017c03b94cb0b3244040cc8089012e0afc75c40978092003c04482bf04b63eda042c02b001e3b7c01c8193028e124c042834d020a1314b4a4085828e017c03480770baa1d2c2158599001e083c7de8084811300e4a3087b310a653340ea939f2d5209da015d51f00be00ac3a580778cea0124339402f8f7205dc3d8402b805e0334015804900be0954339402f9d1e00ac02f8049005e3164339402b80be) (q (ReplayFast.packedGroup 6 0x54bc4298851204a3cd43d990691f9642140cc8001274e4ec47434073801e005c0398edf090a03c4b6f858b29761244a97820881e312148d3858b29761244a978853001e000c021842d1942028c13581c0814710b41608f0c80e71244007801700e63b0caca8e1e80e7077400b8491001e01cc0b795930586048409440738b1652ec42987b30922003c0399593278e3ef47cd4073801e399c6328e57058201cc0e04017824e005c99a8002802f12442c5800f095e214c42887b30fb2028c7708e1f191632349e38183002e3ae41aa8ea8814712442c584af10a241a400780032e6a05bc2178001006e41f416391a911363c32049c0a300bd011e2c58046810f1d2c00d4047ad0e5492001c00303d1005e24885f5012649e40ba819f2415000e00b800f1ff6005c0018047021645743d8906901ea003c76f9431033235dc167902d058600c4624857b1a6e34ec3d988530f6a1eac3dc880501e20bec06e8657299a0c3c8179023010e596439b88b30016139452f852f009d042e078816e81eb011c00b800301e2003c742915d0f66214c3da87ab0f72201401882c31a6e34ec5c794cd205e408c2c980f50e6e042c0f681c324fe596452f852d009e5ba418282c7269a0144037410b808e005c001915d0f66214c18784b081eb005c001800f008e03c4742915d0f66214ca669023094600c45c7902f0b261ee444f8d371a760bec309866f205a03d492d94bb058e1c2c187842b0f1e070c3c9873b0dce341a078d72701e104268d38f3281ef0654b3780a681eb330407a4087851e545c200808681eb0b0cb58915d0f72227c92d86a91152201400791bf060a0a2c41694be810f00cc249805323722e646244047801e37d4107973b008d0216064939c808f03c45be8047002e000c0078e85009221f4005800f010e3072023c049001e40b400b8003001e021416780471d0902160078edf002e000c17d82ad2dd203c402480f501c60c3c042820514c903d6251804903ee005c00182fb0386165485c820281e3005c03a40e9a13a0a7c070408585f65ba40e640479982002a00bc00f1bea005c0b280e901e2021407a8047092612b44289069006a4ba422581db0431011e01a92e90896014c24982fb00e2003c2a795a505360744256828f10b221444269069190a46e41658199022203dc084803d008e4e3c3b381328213124c256885120d2014c64282c7001e46c411d40f5802e0bec0b280e901e204240388213010a005c0b280f1021203a474e84450912003c01e9735021d03a600b80f101d2021424984ad10a241a40298c85058e0a6c149828b051e077401a92e90896042c07a918b2d8d03d60e88493095a214483491b90222014c64295a5296600d422586af026a1f2c3e880f5110a19ec2df410b892612b442890692372014c64281d12b4a044409a87cb01ea06146b84109892600d408a961081d3165400b80f125d252cc01a844b00a6124c048816505f601c4042820f279a0f749e585b10536074425682c705920a4c096885110b641a48dc81990222011c08480e923c104260b2801705f6003cb8e8e570446087430683b922bd011e249803507ba4f340078fb7008e093a074c12d03ba131401a84372896064408180e50f3a08a407440f182ca005c17d8071012d0216084810b001e051c10d80f1010a37ca0a3c1ef234e051c007821b01e210dc103803c828f086c08480f10216003c0a381bb187e07249578dd0828f0424085800f043617d407881ef092210dc2ca8c3f1b62072429382db1ba206b44528199119e06542b291b48217059408482fb00e203c46d1410983de469c078810b021206a4078863b02ca10dc0a38d9e843705940788e0e821304240f74207813e36c2078c165002e12440788ce705f601c42d784452bd651b2044d483033a02220f7c00f1bea12440b2801719ce520417d885300e21ecc41b8e2505f601c401a91c107ba546c0bd92d31d7d059600781651be90426913810883d7181c05e4165ae76003c742801702ca058400782fb009207ac15f811505663ae20f5c00f006a59b48bd8ee31a863c5c1a94165802e003c024816503d60afc7db81212bd6328c79b41eb802e059400780490c2607dc968917b288e16bc3d984c510a6533481381eb1aea00f20f5d609094635140e1814b073216540c98fb7043e0414147841908460a741e28a8504e6341a0d1d5d32162455ca438bf107ea10420b2c00f006a1244a40966d01e25a5442982bf0b5e13143d98607238205ec30981f7189e33a4b7380bd1e19045624994490536214417e949e821704249f48109002e000c52a81eb013a10dc06893b50346042c290857d022a30ac6cc81731b12024c0c995031b3645a40b28262822b15f429093b52c2a034421381bd2de638540c9814b043604540cc8e17241e57620d1c1eb00924ed40688427088a064c0a5820716fe045400780491be636c46fd8df903021c9c2318b1e82cb008400c95b6828f36746d2809f1b4d042e6ca81bd1c11042600b8de281f719bc00d40c1808a3d5a05ec109075650a2052c04b2162521c1a584f2802f003c7f080bd244e029400b80490c76000c22280c101f65874a3640fb806a57a477840c1aac6000c01a8445009251b4225883910aa3e840d140a5802e02b4001801703de051a00bc097017a000c02980a50182) (ReplayFast.packedGroup 6 0x4a60018f3c824f000c7c3411d80063c9208dc0031e7d04560018f0e8227000c654411180063cea087c0031e85042e0018db28213000c79740fd80063c7207ac0031bfd03c60018f8081cf000c6ac40bf8006407a05cc0031be102b60018fae812f000c80d408180063a0203fc0031fb901d60018d2e80e7000c810405980063702028c0031bbd011e0018c448083000c7d2403d80063e7201dc0031f8500b60018dd28057000c7e04029800633aa00fc0031ce9003e0018e8e80133ba4001c01f0092049c01480750072002400182fb00be1244217803c8013000c00480cf035d00260078ec9001e000c014809500125d92014c01f000605bc596800f012d009615d92810059003e007849300ea4eac0b7801f004a4bac0148003008202a402495d3216208b41de815b04b900a6014800f09264eac03a40298006007c99981530049003e01e802900fe007c00480030056036401282a3001e010430981f72506345ca2480512392214413e8320805303c4001801f266600a406c8e4a8053009400f90a100060104151803d04ce4a0a012c0ad008e00a4012800f0926002402c803b27563e8a02cc00f092600249d58fd0808f007cb9d8025001e007c30981f718d607ac05c403b834a546c15f87b90f622014834805880530094014804701ce124c01d842e808f00a401284932756000c00f9333022500a60128493008e00a404040478006007c9998046804b00f40128072815b003c00f804920590096012807f8006002401580a9013900960048493010200dc03f80250a9a579400180090056003c68b81812d9e3c8a040c00f00123e8a03fc00300125af4015407380e6020405680bf1f1201fc7b282cf003e31845c28f04817f01cc0408e4a815b01cc0408003003e4ccc72540818012000c00f802b2666012474e80090006007c0159333008e002c742803b086e0024001801f00564ccc249809100b63a5caf8857d0a4253344298851106e2104424844908ba131431e95b10ac206ac71c407f803e01247c94073807a00960018009005603640aa859527c1007e007902b001e01d40018c9d1dbe009400f82fb0586124c001805f09fd01661678fcb03ce0c1a00fc1af00060164346800305460104012800f09260024b6c91a3041a1b14307801f23ba0b1c1d08073007a548ca578f3280e7000cb6c80410546468c3628009041a183c00f82dd045a4b8c34880d91af2419a02cc025001e002402c8f9b116a3f4202cc025001e002453e8ffa804b01fc0018075193a05bc056802500b2325403d405980b201fc03a816f01020094ab6885120d2069ca2682c717ea053202cc16f000602b405f4025815a00242ea96c70102002c078956d10a644ac41b935d004a10541608625032e2932012c00b015a0204078956d10a620dc9ae96c72256214442490690b0a123c00784370122069cb849501289a016429080252be201cc26385610bf2138c1f4886510ce1ffc46d82d71f3e4fb2078c0bf00050206056800300be32740fa8f8880ff000c073805f00fe01d4038803d001e0204007800300be00f40388e1f072202e203fc0e700ea01c403f40819dbe5cd4084407f8006017c187803d2d8e01fc00793cd14d6044c75c800101025c8c5d3407f8006017c01e812b00fe002a073c16f015b000c051c0d523e50206b9a800f1e1901fe898938c80eb002403a404780fe00260048049001e011c815407382ee5332023c00300e6020402f8047007901ce001800902de4fd40078edf00e602b4004407381ce01cc023c04701e101ce073800f0926000c040805f02a205bc2c584af10a6118492a9055098a16bc8d380a306ce01ca051c0e72e6a162c0078081234e44dc051817b2ae903c600780811fc1039e0018081017f017c01e4081801201241078003019e025c04080092ac6002c01b82c52d5102e6b9a800f1c65027e1d3948e8103000c99a816e802f02e43744009801e000c0408017165a000c0408009002e3514241929f013e122c414823d01cd027e0018081002e033c004805f061e046a040c00f0012000c00b80cf00be00f47f29031008e581c74440478586011a004c00f0922000c00b80cf00be0c3c01e929f010210bc2578005006e214c3ec800916fa2fc4674811d017e3c349bd8fb08013124400180cf00be00f421780370012564c04f8d3f02ba3ed204fc00300be00f40c1830f030e0b0c04f851f27ee3c6a05fc4a30405020600180172c0e3a12039cb591681005e00b93150005015e07382430e320202014c037085d005e093820f002e00f4001805f01b242740078003002e00f402f80670052387c02b857d173e3b7202bc00f000652ec42987b3278e3ae415182968053005c014803d0006017c2bd80d9084e5aea014c017007a000c02f80d92976214c42c8851115241a405f802900060a8c83480910bea12440cd95cb058e19b49028c85289a1d2c00880572a920facaf881b10a4a49b2014d12b0f6617d40078073005102fea5d885120d2214c3d9800f0a4e36acaa480091216240494d93c10cda165c74140738006017c213807301a606241d591c50e1636141e5861d058e16bca26947b033203f49204073884e02fa014ce33278e3c3200bc017001e00a47f28ee32062124cb9a8f37234e56547444029801e005c2c5849100e63f8c77094bb0052)))) (q (q (ReplayFast.packedGroup 6 0x3c49f780b3009203cc05880b327de03dc0768253000e0bec522810903aa1efc00285930e6e19a421485c10f1e1c741419161058e02ac05c4005800a01ca07bc0b101664fbc00380a901ee0424937847108e6001403982e702e1001629381830b1a1c3cb42927510d600143eb8b9281ef02cc9f780ed83ae04a2066c58d0e1e4d2c2b786228167033405981da819b02cc9f7808103a20cbc12f40b181e2078c0608049000e02c406681a7093a01240b581bb021609fc16181ef00a103360c180ed034e13540b585810376063465e9151005a04b416281e88163030404a80cd01ee0a0405840f7809203ce08d81d7035d02c60038069034e11142c0859f01e61ec43f2886b08ae07c40f9958100020e0c38880b081e741a40dc8290819b093400340c1801e02ceb93800681632174a7c408381221274ba48118800f055404b8049000e18ec0588255044a070402d8499007210dc04882c32956511c3cd84f70f621abc2d882c9108207f422c9479285e12cc88780831116455440986f1110502c605884a1000e012404a80b30a62122426040b1800e126405840b3807203c497f8128816300e402d81e301f203c204cc87b039100ee0b696fd00e5001e01d80070132003c0aa8049038202cc02f80490006175415696c701620892059c14b032209bc692805f0b2a4e7c2508049236a04f4b3f8f63078611cc8b984c5004e0394b5085af21c602bc1638273053a477410f83a10332030408e816f0a4e05a405940c1832246d423881b5088e033405c40078076026400781550092001c0e040a380920702003d1a7029603040f18007008a18340c880a3004e039415d83a1159203f498081148147040c08084c50676028c00585bb26ba0b041478bfc814700f407e82a126b9001e12780450c1a064402f8007004e039407b82bb058e0e840514007805a16ec02882c102060404262833b26ba20f43f98003000d030630691a700be052c8c595eb1ec60f0c8ee82c70b5e131407283a1049e028c02981e1106a41a483e849d03c5028e0c2810b0356419204cc03b0626003a01dc15500920264051800f038200ec0608069031d03060e080c1007717548d380f1032e5b1c022822500760424056817f052500eeb638129033a08bc0bf863b0076097c39b8661165d0306054823501820a2a01dc05b093206749159311045e1efc01d87ef106e16ec16080f282e32e1c59291948147026400780a301e2062c04b819702e206740944171808a05c401391fc83174ec40cc80ed0316011404b817180a61f049ac40a3801e028c07a4099809203c400780990c76469c0f181c12b061f0c43a87bf0fb2467424e81290b0253acae281c70cc1046621b92348133012404c40e1829e0634137817081830464af586852d690266054800f054a026402c818501c2069c06081d30216065c0bf8a3c813318ec05491a704ba074c15381ad034a046c0cf849d0a5605fc2c09053063a539c0cb886b03e60a8c04c96412b020e0c20181a900361e0c3b984c915ca2ba455d86dc854f03c40f180a9234e074c12e814f032e09bc2c082a70baa5b1c5a78ae1159e2d2c5788b42854f0464b5a95ea854b02a40518059030a069c2c0827903a6042c0bf81970132166c3348ae28547069cb1f425dae7e0972150ca51106906d60c8803525a620fc3d792f5036a50f214dc05f00a10a5e02f818483df0b140f742958c1a0a943d842338326502a0efc05308f105e61d5817882e303b40c6940d26de0eac0b895670d2208cc8dd83fb03bd046630691dd066a0462117c17f038e21b4117429385822c0a148d359021109e6054827683df558c01641e9a1d2026a0f2c12b03d207bc0d28153005e079211bc607075608dc13c8c988517038484f802c83bf481c0ef42898f7e42120b8c0ed031a0eac9b7889906e60db40b8428182fe060c0e8427da0ba094c7e5427b82560b3c5a888c884ef0eac9fb818d08fe4dbc15d801d01da4fdc44d8535031a0eac23f853305ba05c4ab382bb06e612a2046c097011a04a212dc2db0f7e4e3a0f3c1212be9076612d81e6836b04b40da404f8dae013a03dc1d900f505ce618817282bb134c0ae4221948e0882118c23125c50946296825084eb0cdc29e41f98c7607e4135c05103764d4c44b4263886e127c04885f504c5099e01b8b9d04cd032e39380ca84cf3f347fb40b38f7e210c059426583020472131c46b26b90986b529242813b02740aa425d83fe061a12dc1bb037a05da12bd6e9113909560aa81bd0381094e0ce81088007000c132424f800657f211dc003195508e60018ca6845b000c62142298006411210ec0032081086e0018d568433000c6234213800632b2107c0031ac108360018e928413000c7484207800634b2102c0031a55080e0018f8483ef000c6b341f5800634a20f7c003198507b60018cec83d3000c66341e78006364a0edc0031c8d07460018e34839b000c6b541c9800616420e0c003207d06ee0018e008363000c7df41af800640720d6c003207106a60019046834b000c7c1419f80063faa0cdc0031fa506560018fec830f000c7bf4185800637f20bbc0031bd105d6001900482df000c7fc4165800640020adc00320110556001900282a7000c7b541518006401a0a6c0032075051e0018e02826b000c824413380063f9a095c0031ec1) (q (ReplayFast.packedGroup 6 0x14b9d854f0162011c02887c310ea127c0d5802d01f5014616792431f964b84085805f03fd011e058849f2e76469cb93819f01fa066c2fa843705b600343df812b053600bca3a8132801b149c2fa849f04b601f400687dd172500f601e8011002b0054988402183825cec010403d833a0b6c0504035806a014c24f87a90f7e210c036950120da52f4a3c813105a24c2a017c02f27d20892017c2fb00be0014017803d0172016c0a38091273e064408585270512080411f403d806a10dc10e82fb0152127c92182570f7e4e7c18d8129038217d416d402f82aa0004007924700c203a2010c001001d001e1a1823d29a1000601780b1093e014c01880470042060c97e8199000e000401e85790251011e01e800700024e7c0944021807a3c1413c8020807b02c424f803127821ec43eb95b900a6060497e819d10821ecc07280588043089401880210162127c31d8007000202a417d82cf2486098446487bf0f664f049d48b51273e0acc08a403b8136418c92d4021800e0004058803b004200c40298bb724861efc3d993a927823e449cf8f4a80430084112403b804202c4003804700a10086010802f800e03d2010c1c1004206f400380010b2a052c01784d528ae0bec52a806a805f001c000939f016200c4048811d0a4e4f043d8936b02dd008605880310042115c3d890690252059c0784021800e570c0004007800e00840054007805e00ec00380a9013900be00380a9005e4c5404e402f83820b1405480f101c20232010d1a9000f017c0178021000e039c88b81ea800f001c01e8224800f111400380bf00fe05b40448f32807b00f45aa80aa807b00e401e92ff088a001c7a6403d888a001c0768f92805f017c0528021088a079401e822528c21ec483484f901b207d4103802e807b00e401e82bf0586022408d8121036100f603f819f25fe0b1407e8121007902960108445000e01a40528021016602f42228007058608a205ec021088a001c7fa40b3804211140038f93004202cc01c8445000e40b400592ff02423d32059c021088a001c05985bb209d02ce3cd802182aa02a402f809501be053c01f855b0aae118426a80210165016601880530f521efc40b400180b204a40f181df000101660f1800102d602c424f805904f602c400080950152037401880530c760624177814b282608dc0658bb704ce00f202cc001016218ec04a80a9017a066407780590e4e15fc06d81891932034a06dc0db0b3614d43a08ab681df02a413b818902960d4205ec0010162127c9b187c310ea00b402c82790b3202c4000849f26c61f0c43a802d00b210a40d996cf11360c5cb5b405982d6049c0e696ce805b1484ade4001830a02f402c81a7015200b40288277021605f482987b1274e075400087bf260902f601680512b56086405e817700d713540a5806b032609bc01380ef01d604148e7959f069203ca05ec02d00a256ac10c8185012a111401c81d90c0e02f4b75810a805b02c401687b120d2417405c402d85f602a4a8d802d03f205dc0f393f8808f0bec1168047037609ac01793c7005903ce118837481db2d4427c40e58d9a1b3c22f820681b3001411482cf20da40aa066c2dd2b35032e00286710036067c0d682cf019503063038483256a04941a040b1800a0872055d69320b9029602f8146812708a463d81ae8117076c1048217041901ce06780590062115a033c42701a2033c93e94f517e25bb4013801d283a08cc1574065851e00cc3d587f10492530a031c409180d012e02580a500c6068a002c049000a070201dc05f01b2064c2a94005800e001401d8595009a13546f0814b032601aca2b8729020a09bc01380eb069218249e7406180be019c5cf403b81820014003824b00d6009c030803b03c5018616182c523fa00f201dc03b0356127413f80c08077001c002806b0042024c077802709aa052c0c9826f0496013439480c10076044410981150216127430482c511920b1c15b403b800a5a34003400581e2012403281af00ca018401d80730162001416196fd2a4a1ec483487d704d2183439b84a1017204240ce94eb01560e8416383d922fd0016032800500fd019607b806181e201240e08061016214c401d800500e6128411296fd058654943d8906904d21cdc8ca8199017202ac163860d0cc616ac998406181e201240e08073030602c429880f300e6060c24c80b10a6200ec0028051275203b48a7403b80e6025400280a901be0124058800708c20334032816d00fe06bc084803b058606742c994d501ca053c2ad850300c24a540454065819a001c23080b1008601cc04a80050152037c02480f9034a04ac78282c30302026c3d8860d20d241b416384d5226a019405740f9819a03de0028073009202c40eb811b01fa5bf4161810f2a4a164c39b8294819b025c078805b093201cc05885310092060c0b180cd01ee06c401b826d01da4bf207bc07303060334058853101e70b0ca92822b01db1ec40cc906920da0b1c0bc40cd82c601cc0c1805b093202c429880050092001c0cf803d006e4f1c16292fd0f6e066484a9195019a3fda039c0f1000a01cc003800f01d302a40744073812e001c23080731a7a001a039c05b093201cc00384610086001405480df03a24c4407284d5029e156c059c10701160d241384073801e02c40a08006800b) (ReplayFast.packedGroup 6 0x66c00f82c30e1e17d423b4003867a5bdc96d80f5000e00842518005000614bc38092c1001e00c411281c1043a5a6c1344003867a001c00296f704a2165496d80f500424d1c36980290386128c3a1916d07fa006401182bd08e6194c02780030022114427784548023136c03c8032800b008419e84a3019212140028026800f0084b7b8077000e5bdc1124007867a0874b7b92db000e000c01b40078386165452f9199000e165493f852f038615cc1288a5f0052013cb7b80210022165493f81c314be00a423f90b90bee18ca008c071003e056c0ba870f0021001e2ca927f0a5e070c2b9825114be00a40278bf921725bdc251817b0072052c003807104ca007a01cc0c9161900de01b803906d2052c0bd81c30b2a15cc27490b900520a7462b4039806e00f40e185950ae613a485c8029007100f60bd859502ae108c62b403783861654b7b92db03ba153c1568b3b16de2bcc5bb803716ea00f404c83c116b500f63ab83c716bd00de3a783e1289e0722014c021067a4b6c0e1833506b20d8c1b28697056a295461c874305f6044cad581f70b2a49fc23f8037055200a41478b3b16de2d6c5bb815f0eae1d3c5798b5f078e2dd2019c09700aa002c019800f00de1ea43d387b310824f1ca4682288073128c8734037866a4772013c743039e009a01ac439006617d4007808f20dd006e00d805e804f0ff4061401b819e0002004c0f50002599c00d80f5001213140078183006e009c000911701ce00d201bc0f50012000464e84d502a900d6230805d00ae090c0608bf107fa02ecab0401b801e0a0407a8009098a006c013d5a702a9006e07a84d50011005eae98017051e010200bd5d3048e010416380348013002400b80010092006a012c0b704d1006e64e8154802f00240aa8001019e017c0788017003605ecad384c9098e4bcc00093f90f621f5c3dc87f3100a3274303829917e2009c0a780ff222a063401f803902c210dc047803700ba039c10e821b012e04a400584970a4e009415f85b51026089c13a85fd06760d241de8883048a0dd415c828d050e043416396490f8d009e2d78017003605ec9794017802e003a00dc00902aa005c0078001029e041464e9303004e4c2402e803f08fa04fc00d8349007a149c01c8001193a017401f80cf00be115c3d887d7004b181c012403d8426181c6eb40378002033c112401b8002033c02f963d16a9005e0008017165a327200bc15500130004004846102ba053c36b86d10a31002692a80170086002489a8461089e31fc236847116c2003c01b801b001500de00080cf0cde017c07d874b0bce166cb6e80c68037000494f805d019e006c0e580b522ea0b1c8f681591a8e0a1484d8224803704a400080cf00be00dc22b87b1011e149c009c1c1012e4dac10e4009801e118400080cf00be03c400580370092010c22981370b5e0004b2a819900ba183417984a503064e9c3db87e90012153c2c081f1025a351c00d81fb0cc50026000805d006e4e9c3d887d72caa066430682f30086033c0048133007a050c0574009800259540cc8009057e000402e94d50026418414290be807b00040678133039603f200dc04308c231fc00b801b09d6145200dc001019e017c2cd8773010d005e00b836f06be0004067805d028a0aac6a3401780024a7c02e80cf251e00ec3378461028a351c01e85150a32005c3a58593003500f608f812306e60dac1af804308a60964679403ba31a0002004c1e3039604a2000c001001100be06781dd002a00bc0aa4035a136007a017c0f5002a00d4024804d09aa325c2d7803b005e089201dd73b0076002c02a94c30f521ecc958800e807702040b680ad27520afc03287b4806b2df40aa4015806a005403880f501e25cec01d8205010201d405681832a6a012a01dc00f0092023c0b081832752569c97987b10f6a16bc3d5907528c60a1409795df10821324263843703da00ac3d6849729fe581440995710bbe149408b403581e2005401a80712e76003a01ac235002a01c407a809501c600d414782bf17e22984154838f072a0e745348a6d00c629d201ac225002b0054051802f812e31ec10e4015805e00543db93f9244e003a017d227005e076c6ad8280805f356c5aa4015a12a00bc6ad8014805f11149138613091200bc2ec83bb0a3e09a48f380f0805f184c53e808a802b184c9138437002a022c047801d005e080c09c8072805f489c016c217043900760c38217029900560f1830905be489c00e80150332031200eca7d03b5005630690950fd20bec52a858124ee07c4262812d056e523c04f8231003a522c1de80148043164c0e1814b28690046161803a801b008c10540058a5e1c0421f40018002003c00293e9000a01140cb91f32e4e029c06a847301e200448d382fb14aa02c401085f5001a045408e810b042608e411d8083046203349878015098a098c9ae8523106e00d408440158206041407596cc802301140cb8005014e11cc5e191f2801b0034008849f002a0032002d1a700425c9c00280b1008e0b3c24f85f5005a00f40288165005e054a028c0470162149c0e2849f0bea0b3c01e8005027605b40178296805b5c9c8f9973b008e02c405481110426047401782111e0a01ec13e81152c5e1efa002c0470162127c04880510f8a5cec002811b0bea0464b93811c800b))) (q (ReplayFast.packedGroup 4 0x1a008c001002219a40248005001a033c07a81c1025203c413485270e1e163410a40118c1a47f400085ab24210016002800e801b4fbc002800100220034af9808a801b4fbc0064011837e0002006c001239a00040df8001012a003406780f50b36179c00e866d0032004406b85210e4e080c114870f04290076af98000803300040068127026a085c0d44011800200740d64007805e001a006c00d00324fbc008401980020bec52a80d1036e10c42cc8aff2d6e088c0a482e5064d004600880f1002f00140e0802d00010046000802f04810036000866b0cd20014214800d01a206dc0d0400d801a000410e821704810036000820f02e6001e0498000800b489c00040038002008419e84a3000e4d1c00180c9010a009c01187010575000e007833d00424b6c07a96f7000600140039347001a065405f8151254a574c015400dadee089419e802125b603d4b7b8003000a001c9a3800d057e1ddc00b81612ba600c40568115092e4f04008970e801b000c96d80f522f61ee44548805067a0084b7b8005000e4d1c00b801925b603d4010833d000e4d1c39295d3003e0b1c006934c803f19241828497051e02b200cc1610be60044ae980ad051e599415c401188ce1ed441c87b1108200c402a844b254a11240728818800b01c40ba815b02a2) (q (ReplayFast.packedGroup 3 0x1c0008b7d09aa00349d387b90f62227c10e81c10026496c29d8aa68003000c078800900d200040aa400380060554125800a80071114002800300163164002400380060044012400b8032055400d80f5000e0014b8c800b254a003a00cc019053e003a00cc007003603d400ac0552572002a000c01500010016000800500e1005e00280e28023001403b400d800a19ba003c225000b000400396f3000a00040338006800b00040088007000621f40028095001a033c07a821d038204a40f18097058a14ac0c080348023002c000800701ce0882003c0f100220124003821c8023004400b40078002001431d8095042e) (ReplayFast.packedGroup 1 0x25c0009727001e001c002800301e200540044005800603c40048069012a005c018808f0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36431 : (runProg 6 (evenMask 217) (s36431,get4 s36431 0) p36431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h46 h52 h56 h74 h85 h86 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R Z7743 u104 104),(R u1 Z3 1)⟩,⟨Z810,Z4632,Z810,Z810⟩,⟨Z1606,Z5799,Z1606,Z1606⟩,⟨(R u101 Z2729 101),(R Z6860 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z187,Z3775,Z187,Z187⟩,⟨(R u91 Z982 91),(R Z4835 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6100,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2926 57),(R (R Z7001 u99 99) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4023 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1206,(R Z5095 u86 86),Z1206,Z1206⟩,⟨(R u108 Z2261 108),Z6400,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3142 121),Z7293,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u46 Z680 46),Z4312,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1399 27),(R (R Z5427 u56 56) u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2439 46),(R (R Z6697 u52 52) u116 116),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3305,(R (R (R Z7464 u52 52) u104 104) u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7775 u99 99) u104 104),(R u65 Z25 65)⟩,⟨Z827,Z4688,Z827,Z827⟩,⟨(R u94 Z1643 94),(R Z5858 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6893 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z295 u69 69),Z3817,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1026,(R (R Z4867 u8 8) u36 36),Z1026,Z1026⟩,⟨(R u101 Z1998 101),(R Z6257 u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2947 57),Z7034,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4080,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1248 u86 86),Z5159,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6554 u52 52) u116 116),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u94 Z3202 94),(R (R Z7339 u52 52) u116 116),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z728,Z4396,Z728,Z728⟩,⟨Z1447,(R Z5475 u86 86),Z1447,Z1447⟩,⟨(R u57 Z2499 57),(R Z6739 u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3337,Z7510,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u65 Z64 65)⟩,⟨Z898,(R (R Z4753 u8 8) u86 86),Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5994 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2821,Z6932,Z2821,Z2821⟩⟩,⟨⟨(R Z349 u69 69),Z3862,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1108,(R (R Z4899 u8 8) u56 56),Z1108,Z1108⟩,⟨(R u121 Z2109 121),(R Z6314 u99 99),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2979 121),Z7108,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4160,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1329 u30 30),(R Z5220 u86 86),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u46 Z2342 46),(R Z6594 u99 99),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3258,(R Z7375 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z758,Z4488,Z758,Z758⟩,⟨(R u94 Z1536 94),(R Z5648 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2565 u52 52),(R Z6785 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3385,(R Z7544 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z932 u86 86),(R (R Z4784 u8 8) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u108 Z1859 108),Z6062,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2857,Z6957,Z2857,Z2857⟩⟩,⟨⟨(R Z404 u104 104),(R Z3914 u86 86),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1178 85),Z5067,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2193 u44 44),Z6355,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7142 u99 99),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z639,Z4244,Z639,Z639⟩,⟨(R u91 Z1382 91),Z5370,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,(R Z6620 u104 104),Z2406,Z2406⟩,⟨(R Z3285 u56 56),(R Z7426 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z780,(R Z4568 u36 36),Z780,Z780⟩,⟨(R u27 Z1564 27),(R Z5749 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2613,Z6824,Z2613,Z2613⟩,⟨Z3463,(R (R (R Z7656 u52 52) u99 99) u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R Z7747 u104 104),(R u1 Z7 1)⟩,⟨Z815,Z4648,Z815,Z815⟩,⟨Z1626,(R Z5813 u56 56),Z1626,Z1626⟩,⟨(R u101 Z2738 101),Z6875,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z191,Z3784,Z191,Z191⟩,⟨Z992,(R Z4846 u8 8),Z992,Z992⟩,⟨(R (R Z1957 u104 104) u110 110),Z6124,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u121 Z2932 121),(R Z7007 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4033 u8 8) u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5100 u86 86),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2265 108),(R Z6464 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3155,Z7308,Z3155,Z3155⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4332 u36 36) u86 86),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1403 27),(R (R Z5460 u56 56) u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2449 46),Z6715,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3311,(R (R Z7479 u52 52) u116 116),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7790 u99 99),(R u65 Z32 65)⟩,⟨(R Z852 u21 21),Z4704,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 Z1647 94),Z5954,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2791,Z6899,Z2791,Z2791⟩⟩,⟨⟨Z300,Z3824,Z300,Z300⟩,⟨Z1036,(R Z4874 u8 8),Z1036,Z1036⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6262 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2951 57),(R Z7059 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4100,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1253 u86 86),Z5172,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u37 Z2290 37),(R (R Z6569 u99 99) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3225,(R (R Z7358 u52 52) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z735,Z4428,Z735,Z735⟩,⟨(R u94 Z1476 94),(R (R Z5490 u56 56) u86 86),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2525 121),Z6764,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3352,(R (R Z7527 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z7817 u104 104),(R u65 Z68 65)⟩,⟨Z906,(R Z4759 u8 8),Z906,Z906⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6014 u52 52) u116 116),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2830 u56 56),Z6941,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z381,Z3868,Z381,Z381⟩,⟨Z1154,(R Z4903 u8 8),Z1154,Z1154⟩,⟨(R u46 Z2134 46),(R Z6320 u104 104),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7114 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4180,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z5288 u56 56),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6600 u99 99),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3263,Z7390,Z3263,Z3263⟩⟩,⟨⟨Z764,Z4520,Z764,Z764⟩,⟨(R u94 Z1545 94),(R Z5689 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2584,Z6791,Z2584,Z2584⟩,⟨Z3410,Z7559,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨Z936,(R (R Z4800 u8 8) u86 86),Z936,Z936⟩,⟨(R u37 Z1885 37),(R Z6067 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2894,(R Z6974 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z429 u10 10),(R Z3984 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1184,Z5072,Z1184,Z1184⟩,⟨(R u108 Z2203 108),(R Z6368 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3100 u116 116),(R (R (R Z7148 u52 52) u104 104) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z644,Z4264,Z644,Z644⟩,⟨(R u91 Z1387 91),(R Z5386 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,(R Z6627 u104 104),Z2418,Z2418⟩,⟨Z3292,Z7432,Z3292,Z3292⟩⟩,⟨⟨Z789,(R Z4584 u36 36),Z789,Z789⟩,⟨(R u27 Z1571 27),(R Z5755 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6840 u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3472,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R (R Z7763 u52 52) u116 116),(R u1 Z11 1)⟩,⟨Z819,(R Z4659 u56 56),Z819,Z819⟩,⟨(R Z1630 u30 30),(R Z5839 u56 56),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6879 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3791,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1003,(R Z4856 u8 8),Z1003,Z1003⟩,⟨(R u37 Z1961 37),(R (R Z6153 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2936 121),(R Z7013 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4044 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1234,(R Z5134 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2269 108),(R (R Z6479 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u46 Z3175 46),Z7315,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4348 u86 86),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1423 91),(R (R Z5466 u36 36) u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2460 u44 44),(R Z6722 u99 99),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3315,(R (R Z7483 u52 52) u116 116),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R Z7794 u99 99),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4720 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1652,Z5970,Z1652,Z1652⟩,⟨(R Z2801 u86 86),Z6922,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z324 u8 8),Z3839,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1040 u116 116),(R (R Z4885 u8 8) u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6276,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2955 57),Z7072,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z582,Z4116,Z582,Z582⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5187 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),(R Z6582 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3237,(R Z7365 u99 99),Z3237,Z3237⟩⟩,⟨⟨Z747,Z4448,Z747,Z747⟩,⟨(R u85 Z1488 85),(R (R Z5503 u56 56) u86 86),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2547,(R Z6770 u99 99),Z2547,Z2547⟩,⟨Z3372,(R Z7534 u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R (R Z7850 u52 52) u116 116),Z88⟩,⟨Z911,(R Z4765 u8 8),Z911,Z911⟩,⟨Z1761,Z6019,Z1761,Z1761⟩,⟨Z2839,Z6945,Z2839,Z2839⟩⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,⟨Z1167,(R Z4948 u56 56),Z1167,Z1167⟩,⟨(R u74 Z2152 74),(R (R Z6335 u52 52) u116 116),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7132,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4212,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1363 27),(R Z5308 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2388,(R Z6612 u104 104),Z2388,Z2388⟩,⟨Z3268,Z7399,Z3268,Z3268⟩⟩,⟨⟨Z771,Z4536,Z771,Z771⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5716 u36 36),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2588 u116 116),(R Z6797 u99 99),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3436,(R Z7643 u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3749,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z964 91),(R (R Z4804 u8 8) u86 86),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),(R (R Z6085 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2909 u104 104),Z6980,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4000 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1189 85),Z5081,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2252 108),(R (R Z6385 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3111 57),(R (R Z7163 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4284,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1391 91),Z5401,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,Z6683,Z2430,Z2430⟩,⟨Z3296,Z7450,Z3296,Z3296⟩⟩,⟨⟨(R Z799 u8 8),Z4600,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1585 91),(R Z5777 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2646 u99 99),(R (R Z6848 u99 99) u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3491,Z7680,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R (R Z7771 u99 99) u104 104),(R u65 Z19 65)⟩,⟨Z823,Z4672,Z823,Z823⟩,⟨(R u94 Z1635 94),(R Z5849 u56 56),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2762,Z6887,Z2762,Z2762⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3811,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1014 u52 52),(R (R Z4862 u8 8) u36 36),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1971 37),Z6237,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2942 121),Z7029,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4060,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1244,(R Z5144 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2273 108),(R Z6538 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u94 Z3193 94),Z7333,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z724,(R Z4364 u86 86),Z724,Z724⟩,⟨(R u91 Z1427 91),(R (R Z5471 u36 36) u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2480 108),Z6728,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3321,Z7502,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7809 u104 104),(R u1 Z42 1)⟩,⟨Z887,(R Z4744 u8 8),Z887,Z887⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5984,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2805 u86 86),(R (R Z6928 u52 52) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R Z4890 u8 8) u56 56),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u121 Z2096 121),Z6295,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2975 121),(R Z7086 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4140,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5192,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2332 46),(R (R (R Z6587 u52 52) u99 99) u116 116),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3246,(R Z7369 u99 99),Z3246,Z3246⟩⟩,⟨⟨Z753,Z4468,Z753,Z753⟩,⟨(R u94 Z1529 94),(R Z5507 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2559,Z6777,Z2559,Z2559⟩,⟨Z3378,(R Z7538 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z925,(R (R Z4780 u8 8) u56 56),Z925,Z925⟩,⟨(R Z1786 u36 36),Z6044,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2853,(R Z6951 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z396,Z3883,Z396,Z396⟩,⟨(R Z1174 u21 21),(R Z5038 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u74 Z2163 74),Z6339,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z3052,Z7136,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z611 108),Z4228,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),(R Z5325 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2398,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2398,Z2398⟩,⟨Z3276,Z7408,Z3276,Z3276⟩⟩,⟨⟨Z775,Z4552,Z775,Z775⟩,⟨(R u27 Z1554 27),Z5736,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2592,Z6805,Z2592,Z2592⟩,⟨Z3443,Z7649,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z178,Z3757,Z178,Z178⟩,⟨(R u91 Z973 91),(R (R Z4816 u8 8) u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1896 101),Z6089,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2917 57),(R (R Z6997 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4012 u8 8) u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1199,Z5087,Z1199,Z1199⟩,⟨(R u108 Z2256 108),Z6389,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3132 121),(R (R Z7168 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4297 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1395 27),Z5415,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2434,(R (R Z6691 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3301,(R (R (R Z7457 u52 52) u99 99) u116 116),Z3301,Z3301⟩⟩,⟨⟨Z805,Z4616,Z805,Z805⟩,⟨(R u91 Z1592 91),(R Z5787 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2708 37),(R Z6854 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3512,(R (R Z7733 u99 99) u104 104),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R (R (R Z7744 u52 52) u104 104) u116 116),(R u1 Z4 1)⟩,⟨Z811,(R Z4636 u56 56),Z811,Z811⟩,⟨Z1614,Z5805,Z1614,Z1614⟩,⟨(R u101 Z2732 101),(R Z6861 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z188,Z3776,Z188,Z188⟩,⟨Z985,(R Z4837 u8 8),Z985,Z985⟩,⟨(R u101 Z1937 101),Z6112,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2929 57),(R Z7004 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4024 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1212,(R Z5096 u86 86),Z1212,Z1212⟩,⟨(R u108 Z2262 108),Z6454,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3143 121),Z7295,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u46 Z686 46),(R Z4320 u86 86),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1400 27),(R Z5445 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2443,(R (R Z6700 u52 52) u116 116),Z2443,Z2443⟩,⟨Z3307,(R Z7465 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R (R (R Z7787 u52 52) u99 99) u116 116),(R u65 Z26 65)⟩,⟨Z828,Z4692,Z828,Z828⟩,⟨(R u94 Z1644 94),(R Z5869 u56 56),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2778 u38 38),Z6896,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3818,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1027,(R Z4869 u8 8),Z1027,Z1027⟩,⟨(R u101 Z1999 101),(R Z6258 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2948 57),Z7054,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4084 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1249 u86 86),(R Z5161 u56 56),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6556 u52 52) u116 116),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3205 u110 110),(R Z7353 u99 99),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z729,Z4400,Z729,Z729⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5478 u86 86),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u121 Z2516 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,(R Z7522 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u65 Z65 65)⟩,⟨Z901,(R Z4755 u8 8),Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5997 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2824,Z6934,Z2824,Z2824⟩⟩,⟨⟨(R Z350 u69 69),Z3863,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1111,(R (R Z4900 u8 8) u56 56),Z1111,Z1111⟩,⟨Z2112,(R Z6317 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2980 121),(R Z7109 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z596,Z4161,Z596,Z596⟩,⟨(R (R Z1330 u10 10) u30 30),Z5262,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u46 Z2345 46),(R Z6595 u99 99),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3259,(R Z7376 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z759,Z4504,Z759,Z759⟩,⟨(R u94 Z1538 94),(R (R Z5668 u36 36) u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2573,Z6788,Z2573,Z2573⟩,⟨Z3386,(R Z7545 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,(R (R Z4789 u8 8) u36 36),Z933,Z933⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6064,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2858,Z6958,Z2858,Z2858⟩⟩,⟨⟨(R Z405 u104 104),(R Z3934 u36 36),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1180,(R Z5069 u56 56),Z1180,Z1180⟩,⟨(R Z2194 u44 44),Z6362,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u108 Z3090 108),(R Z7143 u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z640,Z4248,Z640,Z640⟩,⟨(R u91 Z1383 91),Z5372,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2411,(R Z6622 u104 104),Z2411,Z2411⟩,⟨(R Z3288 u56 56),Z7429,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z783,(R Z4572 u36 36),Z783,Z783⟩,⟨(R u27 Z1565 27),Z5750,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2616 u52 52),(R (R Z6825 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3465,(R Z7657 u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R (R Z7759 u52 52) u116 116),(R u1 Z8 1)⟩,⟨Z816,Z4652,Z816,Z816⟩,⟨(R Z1627 u30 30),Z5814,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u101 Z2740 101),Z6876,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z192,Z3786,Z192,Z192⟩,⟨Z995,(R Z4847 u8 8),Z995,Z995⟩,⟨Z1958,(R Z6135 u99 99),Z1958,Z1958⟩,⟨(R u121 Z2933 121),(R Z7008 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4035 u8 8) u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5101 u86 86),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2266 108),Z6473,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3158,Z7310,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z702 74),(R Z4336 u86 86),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1404 27),(R Z5461 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2450 46),Z6717,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3312,Z7480,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R (R (R Z7791 u52 52) u99 99) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z859 65),Z4708,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1648 94),Z5956,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2793,Z6900,Z2793,Z2793⟩⟩,⟨⟨(R Z321 u8 8),Z3830,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1037 u116 116),(R Z4876 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6263 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2952 57),(R Z7060 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z560,Z4104,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5174 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z6570 u99 99) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3232,Z7359,Z3232,Z3232⟩⟩,⟨⟨Z739,(R Z4432 u36 36),Z739,Z739⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5492 u86 86),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u121 Z2529 121),Z6765,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,Z7528,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3663,(R (R Z7843 u52 52) u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨Z907,(R Z4761 u8 8),Z907,Z907⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6016 u52 52) u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2831 u56 56),(R (R Z6942 u52 52) u116 116),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z382,Z3873,Z382,Z382⟩,⟨Z1156,(R Z4906 u86 86),Z1156,Z1156⟩,⟨(R (R Z2141 u10 10) u44 44),Z6332,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7116,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4184,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u74 Z1347 74),Z5292,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6609 u104 104),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3264,(R (R Z7392 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z765,Z4524,Z765,Z765⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5703 u56 56),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2585,Z6792,Z2585,Z2585⟩,⟨Z3432,(R (R Z7561 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3742,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z941 27),(R (R Z4801 u8 8) u86 86),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6068 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2900,Z6977,Z2900,Z2900⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3988 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1186 85),(R Z5073 u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2222 u99 99),(R Z6370 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3105,(R Z7149 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z647,Z4272,Z647,Z647⟩,⟨(R u91 Z1388 91),Z5388,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R Z6628 u104 104),Z2424,Z2424⟩,⟨Z3293,(R Z7445 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z790,(R Z4588 u36 36),Z790,Z790⟩,⟨(R u27 Z1572 27),(R (R Z5770 u36 36) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2642 u116 116),Z6843,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3475,(R Z7664 u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R (R Z7764 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z820,(R Z4660 u56 56),Z820,Z820⟩,⟨Z1631,Z5841,Z1631,Z1631⟩,⟨Z2753,(R (R Z6880 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3792,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1006,(R Z4857 u8 8),Z1006,Z1006⟩,⟨(R u37 Z1962 37),(R (R Z6154 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2939 121),(R Z7014 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4048 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨(R u108 Z2270 108),(R (R Z6480 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3180 u30 30),(R (R Z7316 u52 52) u116 116),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u94 (R u74 Z709 74) 94),(R Z4352 u86 86),(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u91 Z1424 91),(R (R Z5468 u36 36) u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2467 108),(R Z6723 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3316,(R (R Z7484 u52 52) u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7795 u99 99),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4724,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1657,Z5974,Z1657,Z1657⟩,⟨(R Z2802 u86 86),(R Z6923 u99 99),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z326,Z3840,Z326,Z326⟩,⟨(R Z1041 u116 116),(R Z4886 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u57 Z2067 57),(R (R Z6277 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2956 57),(R (R Z7078 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4120,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5188 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6584 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3239,(R (R (R Z7366 u52 52) u99 99) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z749,(R Z4456 u56 56),Z749,Z749⟩,⟨Z1489,(R (R Z5504 u56 56) u86 86),Z1489,Z1489⟩,⟨Z2548,(R Z6771 u104 104),Z2548,Z2548⟩,⟨Z3373,(R (R (R Z7535 u52 52) u99 99) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z913,(R Z4766 u8 8),Z913,Z913⟩,⟨Z1762,Z6020,Z1762,Z1762⟩,⟨Z2840,Z6947,Z2840,Z2840⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨Z1168,Z4988,Z1168,Z1168⟩,⟨(R u108 Z2157 108),(R (R Z6336 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7133 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z608,(R Z4216 u36 36),Z608,Z608⟩,⟨(R u27 Z1365 27),(R Z5309 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2389,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2389,Z2389⟩,⟨Z3270,Z7401,Z3270,Z3270⟩⟩,⟨⟨Z772,(R Z4540 u56 56),Z772,Z772⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5732,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2589 u116 116),(R Z6798 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3437,(R Z7644 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3750,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z967 91),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R (R Z6086 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6992 u99 99),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4004 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1190 85),(R Z5084 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2253 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3112 57),Z7165,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4288,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1392 91),(R Z5412 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,Z6688,Z2431,Z2431⟩,⟨Z3298,Z7451,Z3298,Z3298⟩⟩,⟨⟨(R Z801 u8 8),Z4604,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2700,(R Z6851 u99 99),Z2700,Z2700⟩,⟨Z3495,(R (R Z7682 u52 52) u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u65 Z21 65)⟩,⟨Z824,Z4676,Z824,Z824⟩,⟨(R u94 Z1636 94),Z5850,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2771,Z6889,Z2771,Z2771⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3813,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1016,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1016,Z1016⟩,⟨(R u37 Z1972 37),Z6245,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2943 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4064 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1245,(R Z5151 u36 36),Z1245,Z1245⟩,⟨(R u108 Z2274 108),(R Z6540 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3195,(R Z7334 u99 99),Z3195,Z3195⟩⟩,⟨⟨Z725,(R Z4368 u86 86),Z725,Z725⟩,⟨(R u91 Z1428 91),(R (R Z5472 u36 36) u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2485 u104 104) u110 110),Z6729,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3322,(R Z7503 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R Z7810 u104 104),(R u1 Z45 1)⟩,⟨Z890,(R (R Z4747 u8 8) u56 56),Z890,Z890⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5990,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2806,Z6929,Z2806,Z2806⟩⟩,⟨⟨Z336,Z3859,Z336,Z336⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4892 u8 8),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u121 Z2100 121),Z6296,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2976 121),(R Z7087 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4148,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1307,(R Z5204 u56 56),Z1307,Z1307⟩,⟨(R u46 Z2335 46),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3247,(R Z7372 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z754,Z4472,Z754,Z754⟩,⟨(R u94 Z1530 94),(R Z5508 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2560,Z6779,Z2560,Z2560⟩,⟨Z3380,(R Z7541 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z929,(R Z4781 u8 8),Z929,Z929⟩,⟨(R Z1787 u36 36),Z6048,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2854,Z6954,Z2854,Z2854⟩⟩,⟨⟨(R Z401 u104 104),Z3885,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1175 85),(R Z5052 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2170,Z6340,Z2170,Z2170⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7137 u99 99) u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z618,Z4232,Z618,Z618⟩,⟨(R u91 Z1379 91),(R Z5359 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,(R Z6617 u104 104),Z2401,Z2401⟩,⟨Z3277,Z7409,Z3277,Z3277⟩⟩,⟨⟨Z776,(R Z4556 u36 36),Z776,Z776⟩,⟨(R u27 Z1558 27),Z5737,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2593 u116 116),Z6819,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3446,Z7650,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z184,Z3758,Z184,Z184⟩,⟨(R u91 Z977 91),(R (R Z4822 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),Z6090,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2920 57),Z6998,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4016 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1201,(R Z5090 u86 86),Z1201,Z1201⟩,⟨(R u108 Z2257 108),Z6391,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3136 121),(R (R Z7169 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z671,(R Z4300 u56 56),Z671,Z671⟩,⟨(R u27 Z1396 27),Z5417,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,(R (R Z6692 u52 52) u116 116),Z2435,Z2435⟩,⟨Z3302,(R Z7458 u99 99),Z3302,Z3302⟩⟩,⟨⟨Z807,Z4620,Z807,Z807⟩,⟨(R u91 Z1596 91),(R Z5788 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2712 37),(R Z6855 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3536,(R (R (R Z7737 u52 52) u99 99) u116 116),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R Z7745 u104 104),(R u1 Z5 1)⟩,⟨Z812,Z4640,Z812,Z812⟩,⟨Z1615,(R Z5811 u56 56),Z1615,Z1615⟩,⟨(R u101 Z2734 101),(R Z6862 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z189,Z3780,Z189,Z189⟩,⟨Z989,(R Z4842 u8 8),Z989,Z989⟩,⟨(R u101 Z1938 101),Z6114,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2930 121),(R (R (R Z7005 u52 52) u99 99) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4028 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5098 u56 56) u86 86),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2263 108),Z6456,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3144 121),(R (R Z7303 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4327 u86 86),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1401 27),(R Z5452 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,Z6710,Z2444,Z2444⟩,⟨Z3308,(R Z7466 u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7788 u99 99),(R u65 Z27 65)⟩,⟨Z829,(R Z4696 u56 56),Z829,Z829⟩,⟨(R u94 Z1645 94),(R Z5870 u56 56),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6897 u52 52) u116 116),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3820,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1029,(R Z4870 u8 8),Z1029,Z1029⟩,⟨(R u101 Z2000 101),(R Z6260 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2949 57),Z7056,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4088,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1250 u86 86),Z5163,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6558,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3211,(R Z7354 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z732,Z4412,Z732,Z732⟩,⟨(R Z1470 u30 30),(R Z5479 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2519 121),Z6745,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3341,(R Z7523 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3645,(R Z7815 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨Z904,(R Z4756 u8 8),Z904,Z904⟩,⟨Z1712,(R Z5999 u104 104),Z1712,Z1712⟩,⟨(R Z2827 u56 56),Z6936,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3864,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1114,(R Z4901 u8 8),Z1114,Z1114⟩,⟨Z2117,(R Z6318 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2981 121),(R Z7110 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4164,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1331 u10 10),(R (R Z5273 u36 36) u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u46 Z2348 46),(R Z6596 u99 99),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3260,(R (R Z7388 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z760,Z4508,Z760,Z760⟩,⟨(R u94 Z1539 94),(R Z5671 u36 36),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2574,(R (R Z6789 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3390,(R (R Z7557 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z934 u86 86),(R Z4792 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1879 37),(R Z6065 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2887,Z6972,Z2887,Z2887⟩⟩,⟨⟨Z406,(R Z3976 u8 8),Z406,Z406⟩,⟨Z1182,Z5070,Z1182,Z1182⟩,⟨(R u108 Z2197 108),Z6364,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3094 108),(R Z7144 u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z642,Z4252,Z642,Z642⟩,⟨(R u91 Z1384 91),(R Z5375 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,(R Z6625 u104 104),Z2414,Z2414⟩,⟨(R Z3289 u56 56),(R (R Z7430 u52 52) u116 116),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z784,(R (R Z4576 u36 36) u56 56),Z784,Z784⟩,⟨(R u27 Z1566 27),Z5751,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2618 u52 52),Z6827,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3469,(R Z7658 u99 99),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,Z7760,(R u1 Z9 1)⟩,⟨Z817,Z4656,Z817,Z817⟩,⟨(R Z1628 u30 30),(R Z5819 u56 56),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6877,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z193,Z3787,Z193,Z193⟩,⟨Z1000,(R (R Z4849 u8 8) u36 36),Z1000,Z1000⟩,⟨(R u37 Z1959 37),(R Z6136 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2934 121),(R Z7011 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z512,(R (R Z4036 u8 8) u56 56),Z512,Z512⟩,⟨Z1232,(R Z5105 u36 36),Z1232,Z1232⟩,⟨(R u108 Z2267 108),(R (R Z6477 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u46 Z3166 46),(R Z7311 u99 99),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R Z4340 u86 86),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u91 Z1421 91),(R Z5462 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2451 46),Z6719,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3313,Z7481,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R (R Z7792 u52 52) u99 99) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4712 u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1649,Z5960,Z1649,Z1649⟩,⟨Z2796,Z6918,Z2796,Z2796⟩⟩,⟨⟨(R Z322 u8 8),Z3833,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1038 u116 116),(R Z4882 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6264 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2953 57),(R (R Z7064 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,(R Z4108 u56 56),Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5181,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z6571 u99 99) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3233,Z7360,Z3233,Z3233⟩⟩,⟨⟨Z742,Z4436,Z742,Z742⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z5495 u56 56) u86 86),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2537,Z6767,Z2537,Z2537⟩,⟨Z3355,Z7529,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3665,(R (R Z7844 u52 52) u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨Z908,(R Z4762 u8 8),Z908,Z908⟩,⟨(R Z1737 u38 38),Z6017,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2834,Z6943,Z2834,Z2834⟩⟩,⟨⟨Z384,Z3874,Z384,Z384⟩,⟨Z1157,(R Z4917 u56 56),Z1157,Z1157⟩,⟨(R u108 Z2145 108),(R (R Z6333 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7128 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4188,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z5294 u56 56),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6610 u104 104),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3265,(R (R Z7393 u52 52) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z768,Z4528,Z768,Z768⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5710 u36 36),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2586,Z6794,Z2586,Z2586⟩,⟨Z3433,(R (R Z7562 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3743,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z945 27),(R (R Z4802 u8 8) u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1889 101),(R Z6070 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6978 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3992 u8 8) u86 86),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1187 85),Z5076,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2250 108),(R Z6371 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3106 57),(R Z7150 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z654,(R Z4276 u36 36),Z654,Z654⟩,⟨(R u91 Z1389 91),(R Z5393 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R (R Z6673 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3294,Z7448,Z3294,Z3294⟩⟩,⟨⟨Z793,Z4592,Z793,Z793⟩,⟨(R u91 Z1580 91),(R Z5771 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6844 u52 52) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3479,(R Z7665 u104 104),Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R (R Z7765 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z821,Z4664,Z821,Z821⟩,⟨(R Z1632 u30 30),(R Z5847 u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2758,Z6881,Z2758,Z2758⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨(R Z1011 u52 52),(R Z4858 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1969 37),(R (R Z6156 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2940 121),(R Z7015 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4052,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1236,Z5136,Z1236,Z1236⟩,⟨(R u108 Z2271 108),(R Z6534 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3186,Z7317,Z3186,Z3186⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4356 u56 56) u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1425 91),(R (R (R Z5469 u36 36) u56 56) u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2468 108),Z6726,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3317,(R (R Z7485 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7796 u99 99),(R u1 Z39 1)⟩,⟨Z883,Z4728,Z883,Z883⟩,⟨Z1659,Z5976,Z1659,Z1659⟩,⟨(R Z2803 u86 86),(R Z6924 u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z331,Z3841,Z331,Z331⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z4887 u8 8),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u57 Z2074 57),(R (R Z6278 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2973 121),Z7079,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4124,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5189 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),(R (R (R Z6585 u52 52) u99 99) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3240,(R Z7367 u99 99),Z3240,Z3240⟩⟩,⟨⟨Z751,Z4460,Z751,Z751⟩,⟨(R u85 Z1493 85),(R (R Z5505 u56 56) u86 86),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2551,(R (R Z6775 u52 52) u116 116),Z2551,Z2551⟩,⟨Z3375,(R Z7536 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z918,(R Z4776 u8 8),Z918,Z918⟩,⟨Z1763,Z6022,Z1763,Z1763⟩,⟨Z2841,Z6949,Z2841,Z2841⟩⟩,⟨⟨Z391,Z3881,Z391,Z391⟩,⟨(R Z1169 u21 21),(R (R Z5017 u36 36) u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6337,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7134,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4220,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1372 27),(R Z5318 u86 86),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2392,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2392,Z2392⟩,⟨Z3271,(R Z7403 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z773,Z4544,Z773,Z773⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5734 u56 56),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2590 u116 116),(R (R Z6802 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3439,Z7647,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z173,Z3754,Z173,Z173⟩,⟨(R u91 Z970 91),(R (R Z4810 u8 8) u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1894 101),(R (R Z6087 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6993 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4008 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1193,Z5085,Z1193,Z1193⟩,⟨(R u108 Z2254 108),(R (R Z6387 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3117 57),Z7166,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4292,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1393 91),(R Z5413 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R (R Z6689 u52 52) u116 116),Z2432,Z2432⟩,⟨Z3299,Z7452,Z3299,Z3299⟩⟩,⟨⟨(R Z803 u8 8),(R Z4608 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2703 37),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3508,(R (R Z7683 u52 52) u116 116),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z7773 u99 99) u104 104),(R u65 Z22 65)⟩,⟨Z825,(R Z4680 u56 56),Z825,Z825⟩,⟨Z1640,Z5851,Z1640,Z1640⟩,⟨(R (R Z2774 u38 38) u56 56),Z6891,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3814,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1018,(R (R Z4865 u8 8) u36 36),Z1018,Z1018⟩,⟨(R u37 Z1973 37),Z6254,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2945 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4072,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1246,(R (R Z5153 u36 36) u56 56),Z1246,Z1246⟩,⟨(R u108 Z2275 108),Z6552,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u94 Z3197 94),(R Z7335 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z726,Z4380,Z726,Z726⟩,⟨(R u91 Z1429 91),(R Z5473 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),Z6732,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3327,(R Z7504 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z7811 u104 104),(R u65 Z62 65)⟩,⟨Z894,(R Z4751 u8 8),Z894,Z894⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5992,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2817,Z6930,Z2817,Z2817⟩⟩,⟨⟨(R Z347 u69 69),Z3860,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4894 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z6301,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2977 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4152 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1322,(R Z5213 u86 86),Z1322,Z1322⟩,⟨(R u46 Z2336 46),(R Z6590 u99 99),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3251,(R (R (R Z7373 u52 52) u104 104) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z755,(R Z4476 u36 36),Z755,Z755⟩,⟨(R u94 Z1532 94),(R Z5544 u36 36),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2561,Z6781,Z2561,Z2561⟩,⟨Z3382,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z930 u86 86),(R Z4782 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1788 u36 36),Z6053,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2855,(R (R Z6955 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z402 u104 104),Z3886,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1176 85),(R Z5053 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2181,Z6348,Z2181,Z2181⟩,⟨(R Z3074 u52 52),(R Z7140 u99 99),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z619,Z4236,Z619,Z619⟩,⟨(R u91 Z1380 91),Z5366,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2403,(R Z6618 u104 104),Z2403,Z2403⟩,⟨Z3280,Z7424,Z3280,Z3280⟩⟩,⟨⟨Z777,(R Z4560 u36 36),Z777,Z777⟩,⟨(R u27 Z1559 27),(R Z5747 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R Z6820 u99 99),Z2594,Z2594⟩,⟨Z3449,(R (R Z7652 u99 99) u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R u91 Z979 91),(R Z4827 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),Z6092,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2923 57),Z6999,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4020 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1202,(R (R Z5092 u36 36) u86 86),Z1202,Z1202⟩,⟨(R u108 Z2259 108),Z6394,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3137 121),Z7170,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z673,Z4304,Z673,Z673⟩,⟨(R u27 Z1397 27),(R Z5418 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2437 46),(R (R Z6694 u52 52) u116 116),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3303,(R Z7459 u99 99),Z3303,Z3303⟩⟩,⟨⟨Z808,Z4624,Z808,Z808⟩,⟨(R u91 Z1597 91),Z5796,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2714 37),(R Z6858 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3539,(R Z7739 u99 99),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R Z7746 u104 104),(R u1 Z6 1)⟩,⟨Z813,Z4644,Z813,Z813⟩,⟨Z1616,(R Z5812 u56 56),Z1616,Z1616⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6874 u52 52) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z190,Z3783,Z190,Z190⟩,⟨Z990,(R (R Z4845 u8 8) u56 56),Z990,Z990⟩,⟨(R u101 Z1941 101),Z6122,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2931 121),(R Z7006 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4032 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5099 u86 86),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2264 108),(R Z6462 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3150 121),Z7304,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z699,(R Z4328 u86 86),Z699,Z699⟩,⟨(R u27 Z1402 27),(R (R Z5454 u36 36) u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,Z6712,Z2445,Z2445⟩,⟨Z3310,(R Z7467 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7789 u99 99),(R u65 Z31 65)⟩,⟨Z830,Z4700,Z830,Z830⟩,⟨(R u94 Z1646 94),(R Z5871 u56 56),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2790,Z6898,Z2790,Z2790⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3823,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1032,(R (R Z4872 u8 8) u56 56),Z1032,Z1032⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6261 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u57 Z2950 57),Z7058,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4096,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u86 86),(R Z5168 u56 56),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6564,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3219,Z7357,Z3219,Z3219⟩⟩,⟨⟨Z733,Z4416,Z733,Z733⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5480 u86 86),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u121 Z2523 121),Z6746,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3351,Z7526,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7816 u104 104),(R u65 Z67 65)⟩,⟨Z905,(R (R Z4758 u8 8) u36 36),Z905,Z905⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6000 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2829 u56 56),(R Z6938 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨Z1148,(R Z4902 u8 8),Z1148,Z1148⟩,⟨(R u46 Z2122 46),(R Z6319 u104 104),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2982 121),Z7113,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4176 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u94 Z1344 94),(R Z5281 u56 56),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6598 u99 99),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3262,Z7389,Z3262,Z3262⟩⟩,⟨⟨Z761,(R Z4516 u36 36),Z761,Z761⟩,⟨(R u94 Z1542 94),(R Z5676 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2577,Z6790,Z2577,Z2577⟩,⟨Z3403,Z7558,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3722,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z935 u86 86),(R (R Z4795 u8 8) u56 56),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1880 37),(R Z6066 u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2889,(R Z6973 u99 99),Z2889,Z2889⟩⟩,⟨⟨(R u1 Z417 1),(R Z3980 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1183,Z5071,Z1183,Z1183⟩,⟨(R u108 Z2200 108),(R Z6366 u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u108 Z3097 108),(R Z7147 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z643,(R Z4256 u86 86),Z643,Z643⟩,⟨(R u91 Z1385 91),Z5383,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2416,(R Z6626 u104 104),Z2416,Z2416⟩,⟨(R Z3290 u56 56),Z7431,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z787,(R Z4580 u36 36),Z787,Z787⟩,⟨(R u27 Z1570 27),Z5752,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2633,(R Z6839 u99 99),Z2633,Z2633⟩,⟨Z3470,(R Z7662 u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,Z7761,(R u1 Z10 1)⟩,⟨Z818,(R Z4657 u56 56),Z818,Z818⟩,⟨(R Z1629 u30 30),(R Z5834 u56 56),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6878 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3789,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1001,(R (R Z4855 u8 8) u56 56),Z1001,Z1001⟩,⟨(R u37 Z1960 37),(R Z6138 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2935 121),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4040 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1233,(R Z5123 u56 56),Z1233,Z1233⟩,⟨(R u108 Z2268 108),(R (R Z6478 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u46 Z3172 46),(R Z7312 u104 104),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4344 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1422 91),(R Z5463 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2455,Z6721,Z2455,Z2455⟩,⟨Z3314,Z7482,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R (R (R Z7793 u52 52) u99 99) u116 116),Z35⟩,⟨(R u65 Z866 65),(R Z4716 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1651,Z5965,Z1651,Z1651⟩,⟨Z2800,Z6920,Z2800,Z2800⟩⟩,⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1039 u116 116),(R Z4883 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6273,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2954 57),Z7068,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z570,Z4112,Z570,Z570⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5182,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z6572 u99 99) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3234,(R (R Z7362 u99 99) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z744,Z4444,Z744,Z744⟩,⟨(R u94 Z1483 94),(R Z5497 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2541,Z6769,Z2541,Z2541⟩,⟨Z3359,(R (R Z7531 u99 99) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R (R Z7849 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z909,(R (R Z4764 u8 8) u56 56),Z909,Z909⟩,⟨Z1760,Z6018,Z1760,Z1760⟩,⟨Z2837,Z6944,Z2837,Z2837⟩⟩,⟨⟨Z385,Z3875,Z385,Z385⟩,⟨Z1158,Z4931,Z1158,Z1158⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6334 u52 52) u116 116),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7129 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4200,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z5299 u56 56),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2382,(R Z6611 u104 104),Z2382,Z2382⟩,⟨Z3267,Z7395,Z3267,Z3267⟩⟩,⟨⟨Z770,Z4532,Z770,Z770⟩,⟨(R u94 Z1549 94),(R (R Z5713 u36 36) u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2587,Z6796,Z2587,Z2587⟩,⟨Z3434,(R (R Z7563 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3746,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z954 27),(R (R (R Z4803 u8 8) u36 36) u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),(R Z6072 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6979,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3996 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1188 85),Z5079,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2251 108),(R Z6372 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3110 57),(R Z7151 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z656,Z4280,Z656,Z656⟩,⟨(R u91 Z1390 91),(R Z5399 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R (R Z6676 u52 52) u116 116),Z2429,Z2429⟩,⟨Z3295,(R (R Z7449 u52 52) u116 116),Z3295,Z3295⟩⟩,⟨⟨Z796,Z4596,Z796,Z796⟩,⟨(R u91 Z1584 91),(R Z5773 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6846,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3489,(R (R Z7678 u52 52) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,Z7766,(R u1 Z18 1)⟩,⟨Z822,Z4668,Z822,Z822⟩,⟨(R u94 Z1634 94),(R Z5848 u56 56),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2760,Z6882,Z2760,Z2760⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3810,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1013 u52 52),(R (R Z4861 u8 8) u36 36),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1970 37),Z6233,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2941 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4056,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1237,Z5137,Z1237,Z1237⟩,⟨(R u108 Z2272 108),(R Z6536 u99 99),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u94 Z3188 94),Z7318,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R Z4360 u86 86),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u91 Z1426 91),(R (R Z5470 u36 36) u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2471,(R (R Z6727 u52 52) u116 116),Z2471,Z2471⟩,⟨Z3319,Z7486,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u1 Z41 1)⟩,⟨Z884,Z4732,Z884,Z884⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5982,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2804 u86 86),Z6927,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z332,Z3854,Z332,Z332⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4888 u8 8),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u121 Z2093 121),Z6293,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),Z7085,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4132 u86 86),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5190,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2325 u110 110),(R (R (R Z6586 u52 52) u99 99) u116 116),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3245,(R Z7368 u99 99),Z3245,Z3245⟩⟩,⟨⟨Z752,Z4464,Z752,Z752⟩,⟨(R u94 Z1527 94),(R Z5506 u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2558,Z6776,Z2558,Z2558⟩,⟨Z3376,(R Z7537 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3692,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,(R Z4777 u8 8),Z924,Z924⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨Z2850,(R Z6950 u99 99),Z2850,Z2850⟩⟩,⟨⟨Z393,Z3882,Z393,Z393⟩,⟨(R Z1170 u21 21),Z5036,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6338,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7135,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4224,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),(R Z5321 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2394,(R (R (R Z6615 u52 52) u104 104) u116 116),Z2394,Z2394⟩,⟨Z3274,(R (R Z7407 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨Z774,Z4548,Z774,Z774⟩,⟨Z1553,Z5735,Z1553,Z1553⟩,⟨(R Z2591 u116 116),Z6804,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3441,(R (R Z7648 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z174,Z3756,Z174,Z174⟩,⟨(R u91 Z971 91),(R (R Z4811 u8 8) u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),(R (R Z6088 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2915 57),Z6996,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4009 u8 8) u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1194,Z5086,Z1194,Z1194⟩,⟨(R u108 Z2255 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3118 57),(R (R Z7167 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4296,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1394,(R Z5414 u56 56),Z1394,Z1394⟩,⟨Z2433,(R (R Z6690 u52 52) u116 116),Z2433,Z2433⟩,⟨Z3300,(R (R Z7453 u99 99) u104 104),Z3300,Z3300⟩⟩,⟨⟨Z804,Z4612,Z804,Z804⟩,⟨(R u91 Z1591 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2706 37),(R Z6853 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3510,(R (R Z7684 u52 52) u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z7774 u99 99) u104 104),(R u65 Z23 65)⟩,⟨Z826,Z4684,Z826,Z826⟩,⟨Z1642,Z5852,Z1642,Z1642⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6892 u99 99),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3816,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1021,(R (R Z4866 u8 8) u36 36),Z1021,Z1021⟩,⟨(R u37 Z1974 37),Z6256,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2946,(R (R Z7033 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z548 91),Z4076,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1247,(R Z5156 u36 36),Z1247,Z1247⟩,⟨Z2276,(R (R Z6553 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u94 Z3199 94),Z7338,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z727,(R Z4384 u36 36),Z727,Z727⟩,⟨(R u91 Z1430 91),(R Z5474 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2493 57),Z6733,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3331,(R (R Z7508 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3641,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u74 (R u65 Z63 65) 74)⟩,⟨Z896,(R Z4752 u8 8),Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5993 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2819,Z6931,Z2819,Z2819⟩⟩,⟨⟨(R Z348 u69 69),Z3861,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1107,(R (R Z4898 u8 8) u56 56),Z1107,Z1107⟩,⟨(R u121 Z2106 121),Z6310,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),Z7092,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4156,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1328 u10 10) u30 30),(R Z5216 u86 86),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u46 Z2341 46),(R Z6592 u99 99),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3257,(R Z7374 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z757,Z4484,Z757,Z757⟩,⟨(R u94 Z1533 94),(R Z5616 u36 36),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2563 u52 52),(R Z6784 u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3384,(R Z7543 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z931 u86 86),(R Z4783 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1791,Z6055,Z1791,Z1791⟩,⟨Z2856,Z6956,Z2856,Z2856⟩⟩,⟨⟨(R Z403 u104 104),Z3891,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1177 85),Z5066,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2188,Z6353,Z2188,Z2188⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7141 u52 52) u99 99) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z621,(R Z4237 u56 56),Z621,Z621⟩,⟨(R u91 Z1381 91),(R Z5369 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,(R Z6619 u104 104),Z2404,Z2404⟩,⟨Z3283,(R Z7425 u99 99),Z3283,Z3283⟩⟩,⟨⟨Z778,(R Z4564 u36 36),Z778,Z778⟩,⟨(R u27 Z1560 27),(R Z5748 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2606,(R Z6821 u104 104),Z2606,Z2606⟩,⟨Z3462,(R Z7655 u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z186,Z3764,Z186,Z186⟩,⟨(R u91 Z980 91),(R (R Z4828 u8 8) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),Z6094,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2924 57),Z7000,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4021 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1203,(R Z5093 u86 86),Z1203,Z1203⟩,⟨(R u108 Z2260 108),Z6398,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3138 121),Z7171,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u46 Z675 46),Z4308,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1398 27),(R (R Z5421 u36 36) u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2438 46),(R (R Z6696 u52 52) u116 116),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3304,(R Z7463 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z809,Z4628,Z809,Z809⟩,⟨(R u91 Z1598 91),(R Z5798 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2722 u21 21),(R (R (R Z6859 u52 52) u104 104) u116 116),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3540,(R Z7740 u99 99),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36431 ok36431)
