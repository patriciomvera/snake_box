import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 129757271130206) (lf 57349)) (node (lf 15503515783) (lf 9371810775139363586092) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728441) (lf 120954265763920) (lf 141300197728441) (lf 141300197728441)) (node (lf 110621361578709332567638062) (lf 738671708118220820) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122891) (lf 3342691) (lf 122891) (lf 122891)) (node (lf 61026184060971) (lf 16576307208) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449731087) (lf 990873288056143880) (lf 7449731087) (lf 7449731087)) (node (lf 16712114405) (lf 882790194729222170) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838659603) (lf 6346436649659320827928) (lf 5838659603) (lf 5838659603)) (node (lf 103916265447573) (lf 999897532962947084) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950489) (lf 130849266335752) (lf 16711950489) (lf 16711950489)) (node (lf 139104664395965) (lf 12616957994) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218076311) (lf 954865386053599290) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738222026805) (lf 90165322604580) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497681061) (lf 108861046964236) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227913) (lf 1062952873400860732) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 101166882300070) (lf 1080987067549089838) (lf 101166882300070) (lf 101166882300070)) (node (lf 11953940559313576148996) (lf 16577691740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856716849) (lf 7305757411287486660628) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044522893318) (lf 3342701) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221927) (lf 12012830728) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 792723697592205320) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023655) (lf 129752707727386) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 774711505353801768) (lf 3825410069) (lf 3825410069)) (node (lf 1515699) (lf 9530433550) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 8781289767206029213708) (lf 1810525) (lf 1810525)) (node (lf 141304358887615) (lf 122052099571754) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1335331) (lf 1135017067730141256) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 135804450734122) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407143526599) (lf 129751768203276) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522835) (lf 1062957271447371844) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 9298122889031309770816) (lf 24741897609229) (lf 24741897609229)) (node (lf 126458200121478) (lf 17180917811) (lf 126458200121478) (lf 126458200121478)) (node (lf 958515) (lf 9932767252) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 135804450734088) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295802005) (lf 130849266024456) (lf 14295802005) (lf 14295802005)) (node (lf 8255135803) (lf 8707655926492527198244) (lf 8255135803) (lf 8255135803))) (node (node (lf 102265185861787) (lf 837764099160358956) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120639541) (lf 12013699092) (lf 8120639541) (lf 8120639541)) (node (lf 12913288357382577569822) (lf 738667310071709708) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 70926889590897) (lf 8707709976285125509168) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 55528894308389) (lf 1117024659453182064) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592287) (lf 990895278289027123) (lf 4362592287) (lf 4362592287)) (node (lf 62129722712165) (lf 90169483231246) (lf 62129722712165) (lf 62129722712165)) (node (lf 3244321) (lf 999907975236288582) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79187223900077411688054791) (lf 3473751) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 90673421238059478307651596) (lf 9298239987019668127816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1810629) (lf 78068144259080) (lf 1810629) (lf 1810629)) (node (lf 2056371) (lf 8117306067439661121562) (lf 2056371) (lf 2056371))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 738667312688955404) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 107757508788232) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658419772) (lf 1062939679261327396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282651824268) (lf 123156980531246) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 34638710399019) (lf 84667764465690) (lf 34638710399019) (lf 34638710399019)) (node (lf 7181475939) (lf 8707655913298387664908) (lf 7181475939) (lf 7181475939)) (node (lf 9482770506746634698944) (lf 8781650074967428808752) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8412526037914533249156) (lf 1008916278968647720) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9371810785588751483038) (lf 1062957276212330564) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16175177901) (lf 9530114062) (lf 16175177901) (lf 16175177901)) (node (lf 3326251) (lf 1062970465587003472) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548869) (lf 3391803) (lf 130857722298476) (lf 548869)) (node (lf 26940786663433) (lf 8855392013067104190508) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 655411) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140203773452463) (lf 891794094777778196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 147335430619140) (lf 3539301) (lf 147335430619140) (lf 147335430619140)) (node (lf 25841409253391) (lf 2023475) (lf 25841409253391) (lf 25841409253391)) (node (lf 184725470322766) (lf 1071938082556772360) (lf 184725470322766) (lf 184725470322766)) (node (lf 16980549845) (lf 891797393983979546) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893319) (lf 6862999526919656341528) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 16577036300) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117015867253227672) (lf 1071977664975962120) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9335178535360133824700) (lf 107757508788266) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606218043535) (lf 1116994972639232058) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860085) (lf 16577232932) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705543946405) (lf 9395896332) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 8707863105269526151228) (lf 3195149) (lf 3195149)))) (node (node (node (lf 89070240841860) (lf 3260741) (lf 89070240841860) (lf 89070240841860)) (node (lf 32438747488291) (lf 8412553066105004310580) (lf 32438747488291) (lf 32438747488291)) (node (lf 15369674949) (lf 14899634270) (lf 15369674949) (lf 15369674949)) (node (lf 70926083956785) (lf 882786896194338836) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 95668115988614) (lf 3342703) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403384938639) (lf 103358119960584) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 999889283538255880) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583224) (lf 9445795899922336022554) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12416393365) (lf 864783497901375528) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 135799618486292) (lf 1564851) (lf 1564851)) (node (lf 191323345494106) (lf 81373255860236) (lf 191323345494106) (lf 191323345494106)) (node (lf 9445881521099734106334) (lf 140746078945322) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6644129827) (lf 123159664885846) (lf 6644129827) (lf 6644129827)) (node (lf 106115557138605) (lf 2023466) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108012517094375590) (lf 666610812995141646) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3326229) (lf 120959433146436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 1135030264285593664) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 76968632614920) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 120956211920916) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 3539321) (lf 14161207443) (lf 14161207443)) (node (lf 11879702697) (lf 1466376) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 999895880608120840) (lf 1761367) (lf 1761367)) (node (lf 139654890217658) (lf 882795692287361060) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 103914386186389) (lf 963864888726962220) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639529) (lf 1062947928283119636) (lf 8120639529) (lf 8120639529)) (node (lf 139653010940118) (lf 8781388846397831544844) (lf 139653010940118) (lf 139653010940118)) (node (lf 14167680481138641338432) (lf 8191237171017337569328) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 88255274414894044026257412) (lf 1144050655263965304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 1062952878165819452) (lf 4228243487) (lf 4228243487)) (node (lf 59930565189677) (lf 1062927584633110542) (lf 59930565189677) (lf 59930565189677)) (node (lf 3195173) (lf 1153030364848586822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3195229) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 1117015867252473942) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810573) (lf 990869989521211400) (lf 1810573) (lf 1810573)) (node (lf 2007157) (lf 990876586591207450) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 94568469520428) (lf 99516339658901) (lf 99516339658901)) (node (lf 417811) (lf 846775145632071692) (lf 417811) (lf 417811)) (node (lf 14430150809) (lf 1062957271447273480) (lf 14430150809) (lf 14430150809)) (node (lf 141304224768221) (lf 8707854084876131860516) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4228112411) (lf 1116988375569465390) (lf 4228112411) (lf 4228112411)) (node (lf 67624059232283) (lf 10335182874) (lf 67624059232283) (lf 67624059232283)) (node (lf 15504007331) (lf 103363488743436) (lf 15504007331) (lf 15504007331)) (node (lf 3195139) (lf 7305793462074738245692) (lf 3195139) (lf 3195139))) (node (node (lf 2751782947) (lf 1008901985585709100) (lf 2751782947) (lf 2751782947)) (node (lf 8657575999) (lf 135802974240838) (lf 8657575999) (lf 8657575999)) (node (lf 1957999) (lf 8781641049076476379150) (lf 1957999) (lf 1957999)) (node (lf 3440943) (lf 1062971565098647632) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548871) (lf 3178813) (lf 548871) (lf 548871)) (node (lf 10920724719606218145828) (lf 1080987067414872108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 565315) (lf 129749620490291) (lf 565315) (lf 565315)) (node (lf 1144046262788341934) (lf 1062930883167993876) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11610988677) (lf 3457383) (lf 11610988677) (lf 11610988677)) (node (lf 61026049810447) (lf 98416222961672) (lf 61026049810447) (lf 61026049810447)) (node (lf 6107619411) (lf 882790193923571720) (lf 6107619411) (lf 6107619411)) (node (lf 16443416757) (lf 10335420442) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546503) (lf 774706007795662878) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759972) (lf 1071933684510515212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 1071978764487606280) (lf 6241869907) (lf 6241869907)) (node (lf 70927023726655) (lf 1062957271447273514) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 999903581552459926) (lf 1026926278626541632) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311917) (lf 103358119960618) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099004218327990436) (lf 8191345237617185357836) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326221) (lf 8781713131959281877052) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 8412580087702768582708) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 98530627489893313900199942) (lf 1071978764487606323) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303419363505) (lf 8781532965983954173972) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1441934) (lf 3359091) (lf 1441934) (lf 1441934)) (node (lf 8781505959783715618958) (lf 108863664209928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509764628) (lf 103358119886856) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153058410315284664) (lf 90165322530852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404224882845061103626) (lf 1026913084487008296) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564823) (lf 891794094777851924) (lf 1564823) (lf 1564823)) (node (lf 16980353181) (lf 8117261023746805940236) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 1153042459476590634) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15235080355) (lf 131956428996720) (lf 15235080355) (lf 15235080355)) (node (lf 7084401006900703232156) (lf 130849266098218) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7315742819) (lf 8707529813608332689422) (lf 7315742819) (lf 7315742819)) (node (lf 3162395) (lf 8781650085962545086532) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 9372026958916594040896) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490503876) (lf 76971182751752) (lf 13490503876) (lf 13490503876)) (node (lf 2007267) (lf 8707863083279293595668) (lf 2007267) (lf 2007267))) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686313) (lf 135805524606984) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419007622332438) (lf 882808885621522440) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727731888189) (lf 891802891542118436) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 121508719730843) (lf 1080958479038808108) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622837) (lf 806234503587856410) (lf 16711622837) (lf 16711622837)) (node (lf 139652943757470) (lf 76971182997516) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304358904001) (lf 108863462883376) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 125906229436579) (lf 8855220868584682405918) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 1112497972765573188) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930605) (lf 8707709957593427836942) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408169) (lf 8707863110767084290118) (lf 3408169) (lf 3408169)))) (node (node (node (lf 40133852209159) (lf 3342685) (lf 40133852209159) (lf 40133852209159)) (node (lf 130303739076749) (lf 1144046261780856944) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1071934784021839880) (lf 6376005711) (lf 6376005711)) (node (lf 8121131061) (lf 7305703371390492999706) (lf 8121131061) (lf 8121131061))) (node (node (lf 6641530511650192507012) (lf 864785690951942188) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 891811141905858572) (lf 1466515) (lf 1466515)) (node (lf 16711868617) (lf 999907975236206600) (lf 16711868617) (lf 16711868617)) (node (lf 141304224719085) (lf 130852890460196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6375596047) (lf 864790094971142196) (lf 6375596047) (lf 6375596047)) (node (lf 94905178124558541550665754) (lf 1062947928685772826) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930162520101) (lf 8117450174931155845132) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326211) (lf 891816085681651772) (lf 3326211) (lf 3326211))) (node (node (lf 11342766243) (lf 9297969755648862617644) (lf 11342766243) (lf 11342766243)) (node (lf 8657575997) (lf 1112510067527876678) (lf 8657575997) (lf 8657575997)) (node (lf 62129856897071) (lf 129751902421006) (lf 62129856897071) (lf 62129856897071)) (node (lf 3309873) (lf 17180917840) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 101716705222821) (lf 9372062976718496792620) (lf 101716705222821) (lf 101716705222821)) (node (lf 1613893) (lf 135805658841168) (lf 1613893) (lf 1613893)) (node (lf 62129856946257) (lf 8117360107336654782484) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 90163376324616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 999883785980035080) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 8707854079378573721626) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 123155906789406) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 693632411363393550) (lf 516147) (lf 516147)) (node (lf 8255168603) (lf 1071986461069115400) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711701987074490430) (lf 13288128554) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 158333969612824) (lf 123158725361736) (lf 158333969612824) (lf 158333969612824)) (node (lf 11658900734477227950124) (lf 108863664209962) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 61029808365639) (lf 122055186694156) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260687) (lf 8781541999571487998020) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 1080987068354396218) (lf 33538393350187) (lf 33538393350187)) (node (lf 127007083520135) (lf 16577822828) (lf 127007083520135) (lf 127007083520135)) (node (lf 140753663541424) (lf 108861583835156) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 16576544776) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785941) (lf 120952453414920) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 1062939679261016100) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008792731) (lf 1134999475544096808) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 990890334245060628) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 6493992581253686394892) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 15972810794) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 55528088969251) (lf 1080989265364385892) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808193998979228) (lf 12013928496) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449960491) (lf 8191048001141289992206) (lf 7449960491) (lf 7449960491)) (node (lf 3326235) (lf 140750642741316) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723173) (lf 1026943873765376072) (lf 59927477723173) (lf 59927477723173)) (node (lf 745539) (lf 1062926485121237000) (lf 745539) (lf 745539)) (node (lf 2023651) (lf 8781713109969049321492) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645284720658) (lf 3539325) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 132504104607913) (lf 135805658841096) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134471) (lf 12616957960) (lf 14430134471) (lf 14430134471)) (node (lf 68727329366109) (lf 8707755005684329529380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990878240020267148) (lf 837765198671986734) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416524441) (lf 846775146571595802) (lf 12416524441) (lf 12416524441)) (node (lf 17248821469) (lf 1152998479011069964) (lf 17248821469) (lf 17248821469)) (node (lf 141303956119745) (lf 8191345257408394657840) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 125906229436549) (lf 7084324435803647606824) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325179) (lf 13153894451) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314407980) (lf 891790796914212878) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162411) (lf 8781713137456840015942) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 9298276037806919712880) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 846758097832804360) (lf 7449731143) (lf 7449731143)) (node (lf 7852564565) (lf 96767358402586) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230220957683957892) (lf 139653010145347) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 990868890009886732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239449) (lf 120952453726216) (lf 15101239449) (lf 15101239449)) (node (lf 141304224653501) (lf 11811553322) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52228882882575) (lf 1116991674104348724) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004373065261234) (lf 98417296883748) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162274341) (lf 8781532961585907662860) (lf 59930162274341) (lf 59930162274341)) (node (lf 3383707) (lf 8707755018878469062716) (lf 3383707) (lf 3383707))) (node (node (lf 11745419427) (lf 7822284272944942678060) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421873) (lf 16577511494) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438324271) (lf 84672327663636) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424565) (lf 122060555403356) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 130856782774366) (lf 90117)) (node (lf 8486285992611741450374) (lf 1008916279237083180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728433) (lf 135804450734160) (lf 141300197728433) (lf 141300197728433)) (node (lf 110621361578709332299202606) (lf 90169885884436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 221195) (lf 3375461) (lf 221195) (lf 221195)) (node (lf 26941189316623) (lf 135802974158899) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271052884099144) (lf 999880487445102600) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16712114389) (lf 107762474844186) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838725143) (lf 7379472332187444281368) (lf 5838725143) (lf 5838725143)) (node (lf 101716973625493) (lf 9395658764) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711753881) (lf 999920069864292360) (lf 16711753881) (lf 16711753881)) (node (lf 139104127525053) (lf 1062952873400696874) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014032031887) (lf 123157785837626) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026797) (lf 90167940087844) (lf 35738222026797) (lf 35738222026797)) (node (lf 125909316706469) (lf 8707754992490189996044) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260681) (lf 120958896275516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 101166882300068) (lf 7084387492795500675124) (lf 101166882300068) (lf 101166882300068)) (node (lf 11953940565910645915652) (lf 1071977664975962163) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 70926084186193) (lf 103364025614356) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671480967) (lf 3211631) (lf 10671480967) (lf 10671480967)) (node (lf 105015240155279) (lf 16576233480) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327672045637) (lf 882795691481792520) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023639) (lf 130852219371546) (lf 2023639) (lf 2023639))) (node (node (lf 3825410057) (lf 783718704608559144) (lf 3825410057) (lf 3825410057)) (node (lf 1564857) (lf 16577052686) (lf 1564857) (lf 1564857)) (node (lf 68725718605909) (lf 666609716033650700) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204578824415) (lf 655402) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 2885984291) (lf 1144024266984898632) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021045) (lf 122052099334186) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143526567) (lf 130851279847436) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195157) (lf 1071964470836330564) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 1026943873228505152) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 639588113840177160) (lf 1646665) (lf 1646665)) (node (lf 1007699) (lf 1062930883168305172) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661736) (lf 122052099334152) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16443416725) (lf 140746078633992) (lf 16443416725) (lf 16443416725)) (node (lf 17114833147) (lf 8781442902787499622436) (lf 17114833147) (lf 17114833147))) (node (node (lf 102265051635858) (lf 864785696924631084) (lf 102265051635858) (lf 102265051635858)) (node (lf 4362543145) (lf 9933086740) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357382309134366) (lf 8117306059743079727116) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 70926889590849) (lf 8781496952580097933360) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88253503491431971867082756) (lf 1135039057962696816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 12617932860) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930667) (lf 78070694625294) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277089) (lf 13288210502) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 1080987070099226708) (lf 103915728511141) (lf 103915728511141)) (node (lf 1941701) (lf 792711602964119560) (lf 1941701) (lf 1941701)) (node (lf 1859763) (lf 90170288537626) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (node (lf 434227) (lf 98415686270988) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 990899676335603720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 1071946878650286116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 1026916383021891630) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 84670381948954) (lf 34638710399003) (lf 34638710399003)) (node (lf 6778806307) (lf 8781442889593360089100) (lf 6778806307) (lf 6778806307)) (node (lf 9482770504547611443392) (lf 129754184122416) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 8412526040113556504708) (lf 1080987067146436648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1071964475467087940) (lf 1581121) (lf 1581121)) (node (lf 16980484325) (lf 1062927584633421838) (lf 16980484325) (lf 16980484325)) (node (lf 3457325) (lf 1071977664975962192) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 90119) (lf 3440955) (lf 140753327095916) (lf 90119)) (node (lf 26940786647049) (lf 9150539918246993887276) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231151792) (lf 1466448) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139654084813030) (lf 81369229508628) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1206988890263601156) (lf 3359079) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026049810471) (lf 135805658841139) (lf 61026049810471) (lf 61026049810471)) (node (lf 184725470322760) (lf 84665214124040) (lf 184725470322760) (lf 184725470322760)) (node (lf 16980549813) (lf 108861986488346) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 9298023787849274884120) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460757) (lf 1062926485121556492) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867253129368) (lf 1153042459476590600) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9445872510601273245884) (lf 990899676335603754) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122608365592719) (lf 1135009371148746810) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860077) (lf 1062939679261089828) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008066820260036) (lf 1062926485121794060) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244301) (lf 129754989428796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 8855274923874838855732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1026937276696404100) (lf 14899142750) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13577380161132323242032) (lf 8191237155624174780436) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11879440525) (lf 3408241) (lf 11879440525) (lf 11879440525)) (node (lf 131404458745999) (lf 103366105989128) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544200348022960848916) (lf 11006148616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1693423836756623416) (lf 792723697592254500) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 101165338640532) (lf 900812294920405032) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466535) (lf 792714901700608020) (lf 1466535) (lf 1466535)) (node (lf 1567320846287716436) (lf 6936669403027247153164) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445881521099734106302) (lf 14764703786) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87650737709102135901454371) (lf 1026938373254447190) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115557138589) (lf 129749620252714) (lf 106115557138589) (lf 106115557138589)) (node (lf 1108016365720617126) (lf 666610815545278478) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375385) (lf 8707854102468317904964) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3260753) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 1144037463540351040) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 846753699786227720) (lf 44535120437257) (lf 44535120437257)) (node (lf 111830139851395718072385586) (lf 8707854076080038838292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 974856) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 11811553288) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 8117450188125295378468) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 123156846313516) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 1062930883906732052) (lf 12953526453) (lf 12953526453)) (node (lf 123160269340830) (lf 792710503452721164) (lf 123160269340830) (lf 123160269340830)) (node (lf 141304359002337) (lf 107763951239216) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517145063587) (lf 1144052854287220860) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 1062952874139287612) (lf 8523341871) (lf 8523341871)) (node (lf 68726792478765) (lf 96766553096206) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227941) (lf 120959567364166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 1080990369439416422) (lf 130304812916909) (lf 130304812916909)) (node (lf 1941645) (lf 999877188910170120) (lf 1941645) (lf 1941645)) (node (lf 8389599349) (lf 10335109146) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516071190661) (lf 136349911810059) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 846753703746043916) (lf 1482931) (lf 1482931)) (node (lf 15101255881) (lf 1071964470836232200) (lf 15101255881) (lf 15101255881)) (node (lf 141304224768189) (lf 9445723847825856102436) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6375596059) (lf 1135002774078980142) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 12013748250) (lf 34638576050203) (lf 34638576050203)) (node (lf 126459139874978) (lf 8707709956493916209164) (lf 126459139874978) (lf 126459139874978)) (node (lf 3227907) (lf 107764756545596) (lf 3227907) (lf 3227907))) (node (node (lf 3154452519) (lf 6862999537914772619308) (lf 3154452519) (lf 3154452519)) (node (lf 4362575929) (lf 990900775847247923) (lf 4362575929) (lf 4362575929)) (node (lf 69826572574827) (lf 122055320911886) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457327) (lf 1071978764487606352) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3195197) (lf 155659) (lf 155659)) (node (lf 10920724715757726105608) (lf 1117015864433901612) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 581699) (lf 129750358917200) (lf 581699) (lf 581699)) (node (lf 139654017630382) (lf 1071938082556952596) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11611119757) (lf 3506535) (lf 11611119757) (lf 11611119757)) (node (lf 61026049777679) (lf 84665818103816) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 891797393312530440) (lf 5839151123) (lf 5839151123)) (node (lf 9298276040562678857908) (lf 1062934181703188506) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429708439) (lf 783713207050420254) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 1071955127001006092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255152219) (lf 15838576648) (lf 8255152219) (lf 8255152219)) (node (lf 69827243663455) (lf 1071964470836232234) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 999903581552459918) (lf 1135012669683630144) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570810925) (lf 103366105989162) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 120955675049996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 891820483728162884) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 9298023803242437673012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217785703672605851654) (lf 1071978769118249054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419347121) (lf 9445615752638705991700) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1441932) (lf 3391859) (lf 1441932) (lf 1441932)) (node (lf 1071961176664227982) (lf 135802974158856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 107756703268872) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 990882084149346340) (lf 2056315) (lf 2056315))) (node (node (lf 10404368998033136959498) (lf 1035920283741765672) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1368215) (lf 891811142442729492) (lf 1368215) (lf 1368215)) (node (lf 1135030266232471708) (lf 8191048000041778364428) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 14898937898) (lf 2105473) (lf 2105473))) (node (node (lf 1017911383462019235) (lf 136354475507832) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401697964) (lf 990888681219186736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8255283307) (lf 6051225688587089690638) (lf 8255283307) (lf 8255283307)) (node (lf 3195163) (lf 9445732872617296904260) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 59927477755949) (lf 9298276011418640646208) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 990868890009567240) (lf 745551) (lf 745551)) (node (lf 2007251) (lf 8781650059574266019860) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 130849266098184) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248573974) (lf 891816085010481160) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889492573) (lf 8117459195324550135844) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914386137229) (lf 1116987276057837612) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526441) (lf 84665818234906) (lf 12953526441) (lf 12953526441)) (node (lf 15101321437) (lf 990868890009813004) (lf 15101321437) (lf 15101321437)) (node (lf 141304358772929) (lf 990888681219424304) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 99517145063557) (lf 9371729702649489375262) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 107760126132292) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 882783597659455502) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424553) (lf 129755660517446) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926082057) (lf 3162463) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 1135043460572610680) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 693635708220506120) (lf 7449747535) (lf 7449747535)) (node (lf 8389566565) (lf 792718202181648410) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822122132367603810436) (lf 123156845584428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 891789700019830796) (lf 1482805) (lf 1482805)) (node (lf 14430052505) (lf 13288128520) (lf 14430052505) (lf 14430052505)) (node (lf 141304224719069) (lf 140748495257636) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6375858207) (lf 123157383184436) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559963) (lf 1071941381091909658) (lf 105016045559963) (lf 105016045559963)) (node (lf 55531981545509) (lf 8191237151226128269324) (lf 55531981545509) (lf 55531981545509)) (node (lf 3416479) (lf 8117459208518689669180) (lf 3416479) (lf 3416479))) (node (node (lf 11745435815) (lf 7084387488397454164012) (lf 11745435815) (lf 11745435815)) (node (lf 4362543153) (lf 999907980940656710) (lf 4362543153) (lf 4362543153)) (node (lf 69826572574767) (lf 130851414065166) (lf 69826572574767) (lf 69826572574767)) (node (lf 3326257) (lf 1071986461069115472) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099802173604) (lf 9372080991117006307372) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 55531042054213) (lf 14764703795) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856946225) (lf 8191147083631627206676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961593097067773902854) (lf 3244397) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 91277957943850287122137102) (lf 98417296834568) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117661972979858) (lf 10334978056) (lf 117661972979858) (lf 117661972979858)) (node (lf 974935) (lf 122056126218266) (lf 974935) (lf 974935))) (node (node (lf 1677910037) (lf 1026907586928869406) (lf 1677910037) (lf 1677910037)) (node (lf 417831) (lf 806229005224329230) (lf 417831) (lf 417831)) (node (lf 6376087579) (lf 1153051255569743880) (lf 6376087579) (lf 6376087579)) (node (lf 141304358985967) (lf 1062958370958917674) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 19327598616) (lf 1026930676673052744) (lf 19327598616) (lf 19327598616)) (node (lf 11658900736126696718380) (lf 5369126954) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 61029808136231) (lf 8707863078881247084556) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293455) (lf 990899676335702084) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 1008916280579260480) (lf 26941055131661) (lf 26941055131661)) (node (lf 126458200129735) (lf 15972810803) (lf 126458200129735) (lf 126458200129735)) (node (lf 140753663525040) (lf 8707754996888236507156) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 120952453488648) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 122052099260424) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523833435) (lf 1071946878649974820) (lf 8523833435) (lf 8523833435))) (node (node (lf 102815008776339) (lf 1144006674798854184) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543157) (lf 999880487445356564) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357382577635406) (lf 6936714439023520940044) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 70927023808625) (lf 17180917802) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 29140078370853) (lf 1135032460892930148) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 882808893070671932) (lf 1564735) (lf 1564735)) (node (lf 7181459499) (lf 84671925010446) (lf 7181459499) (lf 7181459499)) (node (lf 3440927) (lf 8781713136357328388164) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1080987069293920328) (lf 59926403915789) (lf 59926403915789)) (node (lf 876611) (lf 1071933684510195720) (lf 876611) (lf 876611)) (node (lf 2023635) (lf 738675004102967322) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174686377) (lf 140746078707720) (lf 16174686377) (lf 16174686377)) (node (lf 14967038151) (lf 1062952873400696840) (lf 14967038151) (lf 14967038151)) (node (lf 68727329366077) (lf 990882084149657636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282651873428) (lf 900815593455288366) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16711622825) (lf 882803943590625306) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668572) (lf 792710505600253964) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303419248833) (lf 120958090969136) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6641602578041397330052) (lf 8412490009113151242280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 13154803780) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 108861181181966) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195179) (lf 9445795924111591833670) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152083657170950) (lf 3342687) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26941189349415) (lf 9372063014101892137072) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302181903) (lf 882786895388639240) (lf 5302181903) (lf 5302181903)) (node (lf 7852564533) (lf 8117414153830718210074) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309060) (lf 756690509506084888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 990890333708189708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295834777) (lf 122052099571720) (lf 14295834777) (lf 14295834777)) (node (lf 141304224522429) (lf 1062946276330831914) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 52231030431759) (lf 1135006072613863476) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227824150620029082) (lf 846766893926080548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328208785445) (lf 9445615748240659480588) (lf 64328208785445) (lf 64328208785445)) (node (lf 3424519) (lf 8781541995173441486908) (lf 3424519) (lf 3424519))) (node (node (lf 15503515811) (lf 1008911881190506540) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744829) (lf 1062958375723958342) (lf 141300197744829) (lf 141300197744829)) (node (lf 69826438291503) (lf 738671705568083988) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473717) (lf 129757136912476) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 140752387571806) (lf 155653)) (node (lf 1384489) (lf 8412616112101741101100) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 122052099571763) (lf 141300197695665) (lf 141300197695665)) (node (lf 110621361574202983892762670) (lf 792714901499232276) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 352267) (lf 3391845) (lf 352267) (lf 352267)) (node (lf 61027123601455) (lf 108863664611398) (lf 61027123601455) (lf 61027123601455)) (node (lf 184723389923400) (lf 9932275720) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712114357) (lf 8707745992987516633114) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893331) (lf 7822194189957278826520) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025301) (lf 12013633548) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867253227720) (lf 14764703752) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9445872513900345000124) (lf 1071960072789655594) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218076303) (lf 1026922980091658298) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311931) (lf 11006271524) (lf 68723839311931) (lf 68723839311931)) (node (lf 134706081079461) (lf 990868890010124300) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326217) (lf 8707854098070271393852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 7896044232040197341236) (lf 32438747504683) (lf 32438747504683)) (node (lf 15369576645) (lf 1071977665580089436) (lf 15369576645) (lf 15369576645)) (node (lf 70926084186161) (lf 8707709960891962720276) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (node (lf 131404458762415) (lf 98418102239240) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995510293) (lf 90165322481672) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756623476) (lf 140747824168986) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10330428896601853558792) (lf 810740302372831272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515687) (lf 806229005626982420) (lf 1515687) (lf 1515687)) (node (lf 1567320846287716436) (lf 8117234002149041668108) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 140204578824383) (lf 129749620490282) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6644080675) (lf 1117009266290393172) (lf 6644080675) (lf 6644080675)) (node (lf 103916399599773) (lf 417834) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407143297191) (lf 140746884644876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227925) (lf 1153029265336959044) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 1080987068757049408) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535120453701) (lf 666609712007053320) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007667) (lf 1071938082557263892) (lf 1007667) (lf 1007667))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 122057803939848) (lf 11879702701) (lf 11879702701)) (node (lf 134704470204565) (lf 846773490995822600) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 7231970443788607258660) (lf 16980598971) (lf 16980598971))) (node (node (lf 102265185853586) (lf 900814493943660588) (lf 102265185853586) (lf 102265185853586)) (node (lf 8120705081) (lf 16577101844) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 90169349013516) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889525313) (lf 7305793455477668479024) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88255274378863047984037892) (lf 1144046257217454192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341807) (lf 16577429564) (lf 4228341807) (lf 4228341807)) (node (lf 62129722712109) (lf 990869989521440782) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326241) (lf 1062958370958999622) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 9298239993616737894484) (lf 97318390243469) (lf 97318390243469)) (node (lf 1613965) (lf 846754799297871880) (lf 1613965) (lf 1613965)) (node (lf 1728691) (lf 792718200034115610) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 3211649) (lf 117110136283283) (lf 117110136283283)) (node (lf 483379) (lf 135799081615372) (lf 483379) (lf 483379)) (node (lf 15101255893) (lf 999906875724562440) (lf 15101255893) (lf 15101255893)) (node (lf 114852565098911132447113276) (lf 1153011673150914596) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080595991) (lf 1035923582276649006) (lf 2080595991) (lf 2080595991)) (node (lf 33539064422427) (lf 990890334647713818) (lf 33539064422427) (lf 33539064422427)) (node (lf 106993846205060452603936802) (lf 7305757406889440149516) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9482761497348356702400) (lf 130853695766576) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8412526040113757855876) (lf 7379481350381815316524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592317) (lf 1153029268759904324) (lf 4362592317) (lf 4362592317)) (node (lf 15906676909) (lf 120955809267726) (lf 15906676909) (lf 15906676909)) (node (lf 3359023) (lf 1153042459476590672) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 9298113870836938735660) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231119024) (lf 974928) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131957436235950) (lf 990873288056324116) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 147337511018506) (lf 3408231) (lf 147337511018506) (lf 147337511018506)) (node (lf 34637770743823) (lf 140754065293363) (lf 34637770743823) (lf 34637770743823)) (node (lf 5839167571) (lf 792718200033984520) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 990876586591518746) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546515) (lf 1080987066072694808) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 1062947927746248716) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867118911640) (lf 14898937864) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2089087) (lf 999906875724562474) (lf 2089087) (lf 2089087))) (node (node (lf 855771350710796430) (lf 1144016570403504186) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221977645) (lf 1062939679999754276) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820260004) (lf 1071933684510752780) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260685) (lf 130854501072956) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 9150422829054728552500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 16577708126) (lf 1630279) (lf 1630279)) (node (lf 141303419363565) (lf 107762072190996) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1163404) (lf 3457393) (lf 1163404) (lf 1163404)) (node (lf 855780697969049742) (lf 107764152565768) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544308438262509879316) (lf 1071946878649925640) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114361) (lf 846766893926006820) (lf 16712114361) (lf 16712114361))) (node (node (lf 1269787) (lf 954855490448949288) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 792714906264010772) (lf 1466519) (lf 1466519)) (node (lf 191323345494100) (lf 7231817308207136849932) (lf 191323345494100) (lf 191323345494100)) (node (lf 9445881521099733975230) (lf 1062970465587003434) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11208532131) (lf 125359359230052) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472885) (lf 129754385449002) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076870067985174806694) (lf 8191020979543525720078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408153) (lf 122058944790596) (lf 3408153) (lf 3408153)))) (node (node (node (lf 882795696851353733) (lf 3293521) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941055082509) (lf 9150666030031676768320) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142154308) (lf 882782497342062600) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023669) (lf 8781641052375011262484) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 2023432) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672326) (lf 1062946276330831880) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727732019293) (lf 107763145932836) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914386186381) (lf 1026915283510263852) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 1112518860265586708) (lf 12416622761) (lf 12416622761)) (node (lf 139653010940062) (lf 882782497342308364) (lf 139653010940062) (lf 139653010940062)) (node (lf 141304359002305) (lf 8781532981377116962864) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125905424130211) (lf 7379472335485979164702) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575611) (lf 1071960072789655603) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 7305757407988951777294) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309861) (lf 8707854103567829532742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891803995751956615) (lf 3277149) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 103915460010125) (lf 1117024664016584816) (lf 103915460010125) (lf 103915460010125)) (node (lf 129757137633420) (lf 9529573384) (lf 129757137633420) (lf 129757137633420)) (node (lf 8121131109) (lf 1062934181702877210) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136316053) (lf 136349911810115) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 882803942651101196) (lf 1532083) (lf 1532083)) (node (lf 16711950551) (lf 108857020432392) (lf 16711950551) (lf 16711950551)) (node (lf 139105067180221) (lf 122056797306916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2080563215) (lf 1144009973333737518) (lf 2080563215) (lf 2080563215)) (node (lf 67623924883483) (lf 10335739930) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876069) (lf 8781496932788888633356) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 8707746011679214305340) (lf 3252619) (lf 3252619))) (node (node (lf 6912548903) (lf 7084360466799689891884) (lf 6912548903) (lf 6912548903)) (node (lf 4362575921) (lf 990900781685899334) (lf 4362575921) (lf 4362575921)) (node (lf 62129856929839) (lf 8707863079980758712334) (lf 62129856929839) (lf 62129856929839)) (node (lf 3178801) (lf 15838576720) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3277117) (lf 286739) (lf 286739)) (node (lf 10920724719606218145800) (lf 1135030262943416364) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 680003) (lf 130849266335795) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 7305703368091958116372) (lf 1974385) (lf 1974385))) (node (node (lf 1417357) (lf 3539303) (lf 1417357) (lf 1417357)) (node (lf 61027123585039) (lf 98416625664008) (lf 61027123585039) (lf 61027123585039)) (node (lf 6107586579) (lf 84667764260872) (lf 6107586579) (lf 6107586579)) (node (lf 991351) (lf 1071941381092147226) (lf 991351) (lf 991351))) (node (node (lf 14429642887) (lf 837756402578964510) (lf 14429642887) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 1071933685114978316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869851) (lf 15972810760) (lf 6241869851) (lf 6241869851)) (node (lf 115457138711704186634747966) (lf 108857020432426) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999903581552427150) (lf 954873082634993736) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11658630518499585720364) (lf 135802302988330) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1099008066820014244) (lf 8707854071681992327180) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211535) (lf 108864805060676) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 9298023806540972556346) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 15839158380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140753663541484) (lf 891794095449096212) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 5369126920) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 108856349114376) (lf 14295916741) (lf 14295916741)) (node (lf 8523849851) (lf 999889283538305060) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404369013426501148682) (lf 1080956280015552552) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2023591) (lf 1112497969544347668) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 84671790792716) (lf 1826911) (lf 1826911)) (node (lf 70927023841401) (lf 1062971565098647594) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1351717) (lf 138553498763388) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401632412) (lf 990888683031461936) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315742763) (lf 6936669404126758780942) (lf 7315742763) (lf 7315742763)) (node (lf 3277083) (lf 129755526299716) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 9372062987713613070400) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 999876089398525960) (lf 876623) (lf 876623)) (node (lf 2007219) (lf 129752305074196) (lf 2007219) (lf 2007219))) (node (node (lf 10182836929063844724740) (lf 3441021) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686381) (lf 130853897093128) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038389123694614) (lf 990895278289027080) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926889492541) (lf 8191246171619522560036) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719730837) (lf 1135001674567352364) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526425) (lf 792718200235491354) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 9395585036) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224686305) (lf 11811815472) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125906229469349) (lf 9298023791147809767454) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 990899682174271556) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314408036) (lf 107761669537806) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457321) (lf 130855172161606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740061028098481635332) (lf 3211615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877965025420) (lf 1144050659827368056) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465167) (lf 81366679191560) (lf 5436465167) (lf 5436465167)) (node (lf 8389566549) (lf 8117360110635189665818) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957885309074) (lf 123158187761728) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538930286613) (lf 76971183071244) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711868569) (lf 1062958370958917640) (lf 16711868569) (lf 16711868569)) (node (lf 141304224719037) (lf 96762392346666) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 52228882915351) (lf 1026919681556774964) (lf 52228882915351) (lf 52228882915351)) (node (lf 138001394393243) (lf 1153006175592538138) (lf 138001394393243) (lf 138001394393243)) (node (lf 64328745918533) (lf 107761535320076) (lf 64328745918533) (lf 64328745918533)) (node (lf 3547567) (lf 8191246184813662093372) (lf 3547567) (lf 3547567))) (node (node (lf 11342766215) (lf 9297996777246626889772) (lf 11342766215) (lf 11342766215)) (node (lf 8657575985) (lf 13288128563) (lf 8657575985) (lf 8657575985)) (node (lf 62129856700463) (lf 140747018862606) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375413) (lf 1153051255569743952) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 96768366002340) (lf 6862999539014284247086) (lf 96768366002340) (lf 96768366002340)) (node (lf 11953940565910847266882) (lf 14765416540) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 70926084202577) (lf 96766955749396) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9961593105863866925062) (lf 3260781) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957943849737030778894) (lf 135800692178952) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 1062934181702746120) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 8707863086577828479002) (lf 2040055) (lf 2040055))) (node (node (lf 1677910025) (lf 1080950782457413662) (lf 1677910025) (lf 1677910025)) (node (lf 417815) (lf 9529876494) (lf 417815) (lf 417815)) (node (lf 6107586587) (lf 1153052355081388040) (lf 6107586587) (lf 6107586587)) (node (lf 141304358985951) (lf 1071965570347876394) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 19327877150) (lf 1080973872201597000) (lf 19327877150) (lf 19327877150)) (node (lf 106115557187765) (lf 120952453488682) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400242012121219110) (lf 8781650055176219508748) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3326223) (lf 999906875724660804) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 1008922877649125440) (lf 59926672416811) (lf 59926672416811)) (node (lf 117661167575174) (lf 15973376110) (lf 117661167575174) (lf 117661167575174)) (node (lf 974965) (lf 990873288056635412) (lf 974965) (lf 974965))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 120958292295688) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443482325) (lf 344072) (lf 16443482325) (lf 16443482325)) (node (lf 8523833403) (lf 8117360116132747804708) (lf 8523833403) (lf 8523833403))) (node (node (lf 837756402579759250) (lf 783720903631814700) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 999897533499818004) (lf 3825639465) (lf 3825639465)) (node (lf 12913148743045081579550) (lf 7231862344203410636812) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 70927023808577) (lf 1071986461069115434) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 24741763391493) (lf 1117019161895043174) (lf 24741763391493) (lf 24741763391493)) (node (lf 4362592315) (lf 891816092325429308) (lf 4362592315) (lf 4362592315)) (node (lf 8255266859) (lf 8117306060842591354894) (lf 8255266859) (lf 8255266859)) (node (lf 3178785) (lf 9445795923012080205892) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723149) (lf 1117015866312949832) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 1152998479010824200) (lf 876635) (lf 876635)) (node (lf 2056419) (lf 6493992588950267789338) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645284720644) (lf 3383707) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16174817457) (lf 806225706555179020) (lf 16174817457) (lf 16174817457)) (node (lf 14967038103) (lf 1071960072789655560) (lf 14967038103) (lf 14967038103)) (node (lf 68726792364093) (lf 999889283538616356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282651873420) (lf 954858788983832622) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9150449853405299277976) (lf 891797393312735258) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1859683) (lf 8117360102938608271372) (lf 1859683) (lf 1859683)) (node (lf 9482770506747171700960) (lf 8781641067768174051376) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8412526040113757855906) (lf 6862999535715749363752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 13154312260) (lf 17114325167) (lf 17114325167)) (node (lf 16175177957) (lf 8707754993589701623822) (lf 16175177957) (lf 16175177957)) (node (lf 3244331) (lf 999920069864292432) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205152083657170948) (lf 3514795) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34637904994347) (lf 9372081028500401651824) (lf 34637904994347) (lf 34637904994347)) (node (lf 7449862223) (lf 891794094777597960) (lf 7449862223) (lf 7449862223)) (node (lf 7852433461) (lf 8707709964190497603610) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080579607) (lf 774704908015599640) (lf 2080579607) (lf 2080579607)) (node (lf 93091568007182266614972436) (lf 990868891822161932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852185) (lf 655368) (lf 16711852185) (lf 16711852185)) (node (lf 139104664527069) (lf 882808885621522474) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572064459407374) (lf 864793393506025530) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998078618) (lf 846775147242684452) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426148) (lf 891789697402585100) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178761) (lf 9445624781828193304636) (lf 3178761) (lf 3178761))) (node (node (lf 11745419399) (lf 9150449846254446313516) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 1071965570347876403) (lf 141300197744817) (lf 141300197744817)) (node (lf 110621361578709332567834702) (lf 6493992585651732906004) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3359031) (lf 130856648556636) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8781713150650979549278) (lf 286725)) (node (lf 22542605918217) (lf 1008922876306948140) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305118384) (lf 135804584968272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507192058031) (lf 882786895388819476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 16576544819) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271052884099144) (lf 1062930883167813640) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980549861) (lf 8781532969282489057306) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671562903) (lf 1008900884731887640) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 9396215820) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008923978503880856) (lf 1062970465587003400) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9445872513899808129212) (lf 891820483057057834) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122608365592731) (lf 1080966175620202554) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064504365) (lf 11006828580) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497435301) (lf 999876089399083020) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178765) (lf 122058407919676) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 1008908583192444980) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495621) (lf 14898937907) (lf 13490495621) (lf 13490495621)) (node (lf 62129722499121) (lf 7305793440084505690132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745353871) (lf 3309935) (lf 11745353871) (lf 11745353871)) (node (lf 131403519221903) (lf 135801497583624) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327672045589) (lf 990882084149297160) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 8781713113267584204826) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893333) (lf 837761900137103400) (lf 10268893333) (lf 10268893333)) (node (lf 1515671) (lf 81367283351572) (lf 1515671) (lf 1515671)) (node (lf 191321265094740) (lf 8191020978444014092300) (lf 191321265094740) (lf 191321265094740)) (node (lf 140203773386943) (lf 130849266335786) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2886000675) (lf 1135023664799907924) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021021) (lf 1466410) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108016365720846502) (lf 9445795892225754628108) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277077) (lf 8191345268403510935620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 1117015865776078912) (lf 59927477723179) (lf 59927477723179)) (node (lf 40136939708425) (lf 693631310173929480) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 1153002877057892372) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 417800) (lf 106114751783081) (lf 106114751783081)) (node (lf 9003002017000365523092) (lf 990888681219162120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816699) (lf 103365099356196) (lf 17114816699) (lf 17114816699))) (node (node (lf 86322065875085) (lf 954857689472204844) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825541145) (lf 1062930883168067604) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 8707601870102859120652) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621089857) (lf 882802289357127728) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 88255274414891845003001860) (lf 1135043456009207928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 1062952873400696883) (lf 8523341883) (lf 8523341883)) (node (lf 68726792478821) (lf 9529802766) (lf 68726792478821) (lf 68726792478821)) (node (lf 3457315) (lf 1071965570347958342) (lf 3457315) (lf 3457315)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 1080987070233444438) (lf 130304007577765) (lf 130304007577765)) (node (lf 1941725) (lf 891790796242665480) (lf 1941725) (lf 1941725)) (node (lf 9224480056518695862450) (lf 84667764391962) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86321931657349) (lf 774702703288090648) (lf 86321931657349) (lf 86321931657349)) (node (lf 417827) (lf 846753699786547212) (lf 417827) (lf 417827)) (node (lf 16711868629) (lf 13153894408) (lf 16711868629) (lf 16711868629)) (node (lf 141304224768237) (lf 120957285662756) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2080595983) (lf 1080959578550435886) (lf 2080595983) (lf 2080595983)) (node (lf 67624059232299) (lf 999883785980239898) (lf 67624059232299) (lf 67624059232299)) (node (lf 15504023779) (lf 8117414146134136815628) (lf 15504023779) (lf 15504023779)) (node (lf 3162371) (lf 140749300564016) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 7822203208151649861676) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 108863664291910) (lf 4362592305) (lf 4362592305)) (node (lf 1135039063399366828) (lf 8707854072781503954958) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3408175) (lf 14898937936) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286727) (lf 3522875) (lf 286727) (lf 286727)) (node (lf 31339370061833) (lf 1026943871886327852) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027620096901296) (lf 2023504) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 139654084812974) (lf 9932455956) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1206988890263601156) (lf 3424615) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61027123585067) (lf 98415686025224) (lf 61027123585067) (lf 61027123585067)) (node (lf 6107603027) (lf 846761396367736840) (lf 6107603027) (lf 6107603027)) (node (lf 16443547829) (lf 999883785980477466) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 1117015863091724312) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 1062926485860220940) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376104027) (lf 1062971565098647560) (lf 6376104027) (lf 6376104027)) (node (lf 70927023726687) (lf 13153894442) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 999886538786652302) (lf 123158188490816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723839311925) (lf 1071946878650048548) (lf 68723839311925) (lf 68723839311925)) (node (lf 1062975421309026468) (lf 1152998479011381260) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293453) (lf 140750105870396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 9297996781644673400884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217821735768226848834) (lf 1062971569863491678) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507192107185) (lf 8707745989688981749780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11812323468) (lf 3482023) (lf 11812323468) (lf 11812323468)) (node (lf 1071961176731410598) (lf 108856349188104) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308434414017740820) (lf 96760244813832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018041) (lf 891802890870800420) (lf 17249018041) (lf 17249018041))) (node (node (lf 50031738707987) (lf 123156577878056) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564839) (lf 882803943187972116) (lf 1564839) (lf 1564839)) (node (lf 16980386013) (lf 693631313797922828) (lf 16980386013) (lf 16980386013)) (node (lf 9445881518900173848766) (lf 1071977664975962154) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15235063971) (lf 126458870857830) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 129750358917162) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449976939) (lf 81373390077966) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 8707863109667572662340) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 9298239982621621616704) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 891789696731021320) (lf 13490512069) (lf 13490512069)) (node (lf 2056437) (lf 122055723565076) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 129754385448968) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856248672278) (lf 1071953475719790600) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732019261) (lf 8707745998485074772004) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572230797) (lf 1035922482765021228) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 1071938082557026324) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621446814) (lf 891789696731267084) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358969537) (lf 8117459201921619902512) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517413499043) (lf 8486285987109820284958) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 891820490371940420) (lf 12953575599) (lf 12953575599)) (node (lf 62129722662957) (lf 103363622961166) (lf 62129722662957) (lf 62129722662957)) (node (lf 3375401) (lf 122059079008326) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541666164743) (lf 3293533) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304812884133) (lf 1135039062526099568) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465223) (lf 1062927584632881160) (lf 5436465223) (lf 5436465223)) (node (lf 8121131093) (lf 6936768489915630878746) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136348821) (lf 123156577148968) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 891789696731340812) (lf 1466531) (lf 1466531)) (node (lf 15101255833) (lf 990900775847247880) (lf 15101255833) (lf 15101255833)) (node (lf 139105067049149) (lf 129753378816036) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4228112399) (lf 837768497206870068) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124558541550665770) (lf 16577151002) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 59930162520133) (lf 882782498147827724) (lf 59930162520133) (lf 59930162520133)) (node (lf 3318163) (lf 8781532987974186729532) (lf 3318163) (lf 3318163))) (node (node (lf 6912598055) (lf 8412526040109193527340) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 990900777659367494) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826572574823) (lf 8781650056275731136526) (lf 69826572574823) (lf 69826572574823)) (node (lf 3211569) (lf 15972810832) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3309885) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 9298276000423524368428) (lf 97318121824421) (lf 97318121824421)) (node (lf 811075) (lf 130849870561360) (lf 811075) (lf 811075)) (node (lf 70926084202605) (lf 792714903646765076) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 95118293049477) (lf 3178861) (lf 95118293049477) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 84670381506568) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150867) (lf 990876586591076360) (lf 14430150867) (lf 14430150867)) (node (lf 1040503) (lf 120956614574106) (lf 1040503) (lf 1040503))) (node (node (lf 7895918115861830975622) (lf 900806797362266142) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466995) (lf 1153019920293822476) (lf 466995) (lf 466995)) (node (lf 6376087635) (lf 17180917768) (lf 6376087635) (lf 6376087635)) (node (lf 115457138711704186634616894) (lf 990900775847247914) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362330137) (lf 963880281889751112) (lf 4362330137) (lf 4362330137)) (node (lf 11658900736126696767532) (lf 107764152565802) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1892455) (lf 9445723834631716569100) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 8707755023276515573828) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1008916280176607290) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 15838666860) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507124990128) (lf 8117459186528457113620) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 7986610184) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 5369053192) (lf 14295916693) (lf 14295916693)) (node (lf 8389615707) (lf 11006197796) (lf 8389615707) (lf 8389615707))) (node (node (lf 10404369013426299748362) (lf 1116985077034582056) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9076653869361316282518) (lf 81369229582356) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451415) (lf 8707556834106585333772) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841393) (lf 15838576682) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 29139809902627) (lf 139653010391166) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298010295745849426076) (lf 11811577904) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255299691) (lf 693632413309550606) (lf 8255299691) (lf 8255299691)) (node (lf 3293467) (lf 130855037943876) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 9372081002112122585152) (lf 33538124849165) (lf 33538124849165)) (node (lf 647179) (lf 9395339272) (lf 647179) (lf 647179)) (node (lf 2056439) (lf 130851816718356) (lf 2056439) (lf 2056439))) (node (node (lf 10182981044251920580612) (lf 3473789) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953460905) (lf 130849870561288) (lf 12953460905) (lf 12953460905)) (node (lf 14967038163) (lf 999902477677985800) (lf 14967038163) (lf 14967038163)) (node (lf 70926889361469) (lf 108862657576996) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 846763051944411276) (lf 1144008873822109740) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711688377) (lf 792718204798894106) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 1071933684510441484) (lf 17248821471) (lf 17248821471)) (node (lf 141303956250817) (lf 1071953475720052784) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 125905424130181) (lf 1080987066475347998) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325087) (lf 999906881429028932) (lf 12819325087) (lf 12819325087)) (node (lf 13429734148749317144620) (lf 8707745986390446866446) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522857) (lf 140750776959046) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740205143286557491204) (lf 3277151) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 1144052858850623612) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 792714901499052040) (lf 6375989319) (lf 6375989319)) (node (lf 8389566517) (lf 8191147086930162090010) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 1080973869248479243) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 76973800554508) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101239497) (lf 1071965570347876360) (lf 15101239497) (lf 15101239497)) (node (lf 141304224653533) (lf 990888681219162154) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52228882915343) (lf 1080962877085319220) (lf 52228882915343) (lf 52228882915343)) (node (lf 855787295844221082) (lf 90163376373796) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328745918501) (lf 8707745985290935238668) (lf 64328745918501) (lf 64328745918501)) (node (lf 3358983) (lf 108864268189756) (lf 3358983) (lf 3358983))) (node (node (lf 15503532199) (lf 7379562415175108132908) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 13289021510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826438324327) (lf 6493947549655459119124) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391797) (lf 1153052355081388112) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 101166412513444) (lf 1008916279371300910) (lf 101166412513444) (lf 101166412513444)) (node (lf 11953868501719538221060) (lf 14764925020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 70926084202545) (lf 8781442893991406600212) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 9961593105864873598986) (lf 3309933) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524477583) (lf 3422896136) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 1071941381091704840) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089207) (lf 8781650062872800903194) (lf 2089207) (lf 2089207))) (node (node (lf 1677893641) (lf 1134993977985957918) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123072213014) (lf 12013649934) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 78074720927756) (lf 8255135771) (lf 8255135771)) (node (lf 141304358887647) (lf 120952453726250) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 19327877144) (lf 1117002669220626504) (lf 19327877144) (lf 19327877144)) (node (lf 106115557187741) (lf 120954265763882) (lf 106115557187741) (lf 106115557187741)) (node (lf 13208400238163494748198) (lf 9445732841830971326476) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391763) (lf 13153992772) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 9298113881832055013440) (lf 33538124898341) (lf 33538124898341)) (node (lf 126457260597382) (lf 16577839214) (lf 126457260597382) (lf 126457260597382)) (node (lf 958547) (lf 999880487445594132) (lf 958547) (lf 958547))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126824) (lf 120954265763848) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832803989) (lf 129749620178952) (lf 14832803989) (lf 14832803989)) (node (lf 8255266875) (lf 96768029491236) (lf 8255266875) (lf 8255266875))) (node (node (lf 86871888846994) (lf 810742501396086828) (lf 86871888846994) (lf 86871888846994)) (node (lf 3825639449) (lf 9932529684) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357382577635358) (lf 7305649320498383061004) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 70927023743041) (lf 103365904662576) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528357437477) (lf 1135033560404557926) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592303) (lf 1112497972228702268) (lf 4362592303) (lf 4362592303)) (node (lf 1941613) (lf 8191093037137563779086) (lf 1941613) (lf 1941613)) (node (lf 3211553) (lf 990900775847329862) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 1135030264822464584) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12175328519692063621130) (lf 693632409685573640) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056403) (lf 738675006653104154) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497320616) (lf 738667308125552652) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430036119) (lf 891820483057057800) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419804) (lf 11006509092) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414155484147122316) (lf 963865988238589998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1531963) (lf 891811142845382682) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 96766418878476) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171700928) (lf 122057602613296) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8412490009117514285188) (lf 7084360464600666636328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 16577495108) (lf 17114325151) (lf 17114325151)) (node (lf 16980517101) (lf 990869989521752078) (lf 16980517101) (lf 16980517101)) (node (lf 3309867) (lf 14764703824) (lf 3309867) (lf 3309867)))) (node (node (node (lf 106507) (lf 3228003) (lf 106507) (lf 106507)) (node (lf 26941189349391) (lf 9372081032898448162936) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375989263) (lf 81369229328392) (lf 6375989263) (lf 6375989263)) (node (lf 16980582645) (lf 7305793443383040573466) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 837755302798901272) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447589) (lf 999876089398845452) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101141145) (lf 129749620490248) (lf 15101141145) (lf 15101141145)) (node (lf 139104664527037) (lf 891816085010481194) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87421577519247) (lf 900822190525055034) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548349) (lf 882803944261713956) (lf 1548349) (lf 1548349)) (node (lf 13134604253569890156580) (lf 8117459182130410602508) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211529) (lf 12617121852) (lf 3211529) (lf 3211529))) (node (node (lf 15503581351) (lf 9298023798844391161900) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 120958292295760) (lf 106115557171377) (lf 106115557171377)) (node (lf 110620845065368920025317422) (lf 7231862348601457147924) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408183) (lf 140752253354076) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p31681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8a3f6c8a50f850d8e485874902c60614649845506c63dd23d7c7d911961fb21b1c3ed08e611d422b8453112e226444e88cb119a22943d887bf0fde205409a813303320b04161839b06c60d9405c80bb03d60cf414e81250f5e1fa27bac5d919e91fe646688688fe31d2423a8473121611543f885d91fa51fc60c281631132227446688a50f7e1fbc40a83ed05820b0c0f5820f041606641cb839b023e047417283c50c7a23143f4829d06ca3a2a31ec8010ff20c7c31e82fc8e9311cc485874908e211543f88f751efa3de47bd85d913aa22747b990f3914a21b484dc4530a511fc6520845512160fb43f885d908a62274452886d0a523f2a3f8c90b0fe23f3277fc89d209214a2520c46921e928fe2ab854c93ab1c7c2aa854c921723947bc823d1dfd239612982391e351d2687a845521e6176444e88a510da1ccc15a874919a6102c22983ef11ca14a467748e588e233c42a989fa8e933ddc15a87330816115487985d91132233442390f511ca1fbc23883ef0586083c234870713aa122c3a48a4900e6242c27c84ef147e426c52050ed805a43b287ac2b5016543ce23a8ddd1ef20fbc87a90f30e660ad420589fb812a27ea87acf79056a360c87a88cd0fde0b041618279040a02a400e802519ea00b4105808b1db21e3c43c881707360bcc13a81daa1eb360c22b8789011943ce7bc83ef08e23f443f885531f9943c6061813e8fe3114c294886f10da21a443c88a5119a1fc442587bf0586122c67a8073033d43be016808aa1db115486b50eb8d461a7c2a450e981121e1c3c488cb119a1ec43bf8133001a01e2873c4bd0d5a1422872c44f20b1438e0168078a14f433405c90a68f6b22943da50e1897e055429950df8c62183a37ac4db0a911bae37586f50ccd435e86b808aa1bb1304079501d8dba09742ec901d0119436e2ec872d10dd436617882ef0051435e80e85d8a1ab082c0e150d388e23eb2868c8790fe1433e4278871090a114c29350a38072428a866c07f006a0222837c1ed2019023e01a808f203a175a396c879113d0e86025842a86ef1a7c1ec906e86231a7c39641cf85da0e84189831106ee011c0e790cb818600a2864c6b50d2e1cdc2f98714a18f0bac074834f062543160d1901a8f271e4c465877c9087210c22f50c3904a211a860c039217f022c85ec48521771e4440c884ea173022c3c580790f0322f43c050b7919a22623a8c3d30ea2103285ac4ef0aa10dc61728370a1670c9c191818c91b7237446d50b18a3605dc09950af86621032856c0b9026542ae850808aa1531e54412c8cd1049429e09990a5a0421e1a851c089083e42863c888191059427e43988cb1089207e40f882111b1427646287f8900f237440346ab8d2a1aaa84dc10310b542661a68220a1270f3c8495097866204aa3b9c7730fee0bea84ac103091a1342849c1f3058e0ab2836c69d20d9424626d854aa11f0d64095508d8966199a845c65f0e09422634e835b20d9421e197832304411ac634e835b0d61420634e86b090b71a54337874b0d52420442d502d84220c7c81687ce85f70b8c17d50858d3e1b0c394485391a6214a841c2eb075a0d2c3458312a0e71a84839508191ba22fa10ac3490d2a08523eac8af0fa941fe40e88c3918a230a10ac2150d5241f63ea88af118d064e175834b0625063e0c78331032541ee0cd90798f1241de46687be8eeb1dd440f50758ace162a3d7c8c50f5d224643088af112141c634e868120e60c9435848b18d3a1a141a886b08ef31de4458864a8f5b41c43d650738ace16a240dc81b20e3234c3fb506f8d8e1cb23fec7790ffa0c7a3e9c81d118a1f4a445c8dd111540d681a874aa0db19fc35848ad915e22b2330c661066d3bee2228ab09ac30bac188431585d60c526a5cd611df6096c6a54d618482090c6b0506b878a089435c836f85ca0dba69ccec11a7209247555069837e0842833c88b11ba1f3a832c2490b6a1762831c8dd10b54186361872aa0bf06b41014a7b90521e9e45287a68e170bb41bc8657066d0c3e175830e8e0f1c2c32787068b2b0bb41bb458f8d4207ec2b485a6881f163c32885948817103c191840a94f3292c538874714e929365268a790e7229ea82ec68d0b15416e20283fd066d416626d843c9137226c413c8bd104d134e34d84d2a0af0a6c82ac31f20a71fa446288008e331a5c1e58719053623843f5c8af0fd5088e178810d202d087610e8325044541460ff85670b4d08b6042822ca09f232c3ec476d81161e2c3b68827084141361a58408a0971e34824c8a510d9411e208857908411f7e2088579007e10823b7c76f0fbd411601f841108420724821c82b0f9b21e43e647db919a1f6a820c287013940fe04e901fa03e1f6a80dc0372036022e03f808aa07b00fc10584472077015c03c50398b720a04116409d8102027281bc4cf206b192c42e903391a622ca417c8cb105d40c630d85d6a05f16d42eb47f5863e1fd4816c8dd0ff940ae08f819aa0531f644658786a04f017404e40e787be1b0c07350258f0e408e4658792a043232c3d8501f919a1e5280ec89f10f21e3a80dc1c520331e2c3e5c8bd0f951d2e24684ce81cf1a7c2a2874b0e59037e06f80e70051405e35081f7066d40560e681d70051404e0fb85a6a023157c2be500f86760e041fb500d8abe1672352c6950d49) (ReplayFast.packedGroup 6 0x20861de900e811301fc044408d80fe02323c8c2ed0f2102fe41080be901f208440747d790421f5a40cc8c510751e7e462879e8ed323143b4477190321dc23f0c8190fc11ee640c87b88f5320643d4479d90321e723ffc8cd0ffd006e466801a8f9323343e4486390fa218a42bc87d10ad06ae45781aa90f322bc44347e3915e1f8a31ec8d30c791dde469877690e7234c468484191a62212404c8d31011018646e80608fcb23743f2481790f2205a401c8bd10051dae45e876a906722f441947a191961e823b3c8cb0ecd20fe46588728c9722ec325483d9172192a41dc8b50c9520e645b864a8acb22042b2480390fe159222fc83f08bd200641e845e8fff20ec22f47c79082117a3d0c83908bd0c7e401831e8f3f200418f477b8ffe0c7a0d5c7c7035502fe3d080be8eef1e7c05f40618eee01823b4c77b00c1006e3b4801a8ee31dc400d476b8ed6006a3b3c7670035409e23d8081204d41861e590c8a0a31a7c83050138d424142394c69f0e510df6176837c8e631a7c398472b8d3e1caa397c69f0e5d033617880cc86270bac18945a98d4216a22d6c6a10b59229635090128b4f1a842d345ab8d4216aa0d9c2ef0365138e35184e290ef229443b51278b4a080a892c8250efd448e2b681dea2430a7c82f48a790f2229a88fc70f0c0106de0db80d4a2370a9c3065119808e077a88bc03904b615e43b650e980fe43a288ac5af0c01444e871807722230d1c816510fa0ce0842885c89b0bad426e22280392136121a874c02d21d11e1640c8784a1d341dc84dc8470f12022283bc449090d414e22990338dba14a21b1c05721c507961b181e51efd0a7618f864b20661ffa0f2c29d08de189c7bc41dd83ca00840ee4fcd82fe0cda1b1c363053a3f348878fcd1f853f6e87386669f9b11bc23886271fa129063b787b6900b22fc35247a3863e2084402436394820a7415a87a31fb611bc1f683631f9a414c205870713fe02cc0498992a0a71b5c36e8ff49f9b3f843128fe48f47155c3d147b3919a1eca3e1d10b0f851e8e3d1871f053a185487e87a30e3e153251fc02701ed242e46186a48f4743a43d1488f833e21a683b88688f47290414e90530e3e242c3d1909b147e058c0c2888e8f470a748298a410c2a0ad43138fcd07da155c38f84530f461b2c2948869119a1efc0ce81630a99223e7448f1507da223a7edd1111f8a18a47ed51118c4a189c7e450fd814e183a874c46f08f23fba829d0531f8a11cc7ec50538c36189c7e34eff8efe1e2646687889bbf0fd47c7486d90da22944144db78dba17626d5c02d21d12d8e72a84a51f691f6687e87d891671c84155860e86f70bb41eb837a913b1abc0948508913311542298efe911f0d9422b481587da0b023fbc6dd1ff91fce462888e8f6320643f9436384a6444a14ec36308de0a747bf463d9166192a14ec36308ee11bc14e8fe688af115c2299110853b0d8c14e846f1fd90a7687a8a4106c611ec237845508a6094c1f6911702c60a746ef86dd0bb2226444e88cd114a1efc40a886d07360e5c29582f3093a18f433e8dab01a6066233ec041028e030c07c463d88f611bc6db429da22e06140b183ed04a611bc22a84532232176444b8899113a232c46688a50f621efc3f7881510da0e5c88a852b07da0e6c33e839708f211ec23782c105860664069829d156e414c64a429d867a0f140f582e3023a082c17e863d0fee231446987e90ffe0a7418f836516c5445e129847b08de115422991171bbe3bfe36e8eff0bb1445e1f6825308aa445c88d85d91132227446688a50fde2054160839704f20d7c88ec0a90046051288bc3ed04a611bc22a9117223711bc88cc6dd1fbd445e2ec889d114a20541cb8f2306ca3a4288ace8d06ca3c7a6e1c02503bd36de6db83651b85444e11c8f24a2230e5c09a90211021414e0f5847908f6115c229839707360b9419e83c502660d9405d831f20a60a72887c4771fcd44361b28f228f471c7c3d1510b914a1e0a884c7f9108d441e44c88cd108d1e8e3b0875d06ae101c0c5854c86c70d8c7bb407d919a1e8a03dc07d000201ea882c78d0fda067a881c7610eba0d5c203510181b61e9645e87a4a1ff1ec487ec8cb1045217e462885e86f30bb41bc50fb8f62232c3de436386c629047e986dd1f9543e638f8a3ea1ef122c0cf90ad909e1f1640c87c4a1373f1436e8fbe9efb0fb40ce4f7b83c23dd6181833686c70d8c7bb4ddd8ada0bcc0f14dd9823e00bc05c80d48e13046407946518ca2197438448e58e3e183a3c8c6c506f10d8e472879106c637746ec827f1e2937761f6845505821fbc46688991bb9204e46688129ee30c0c07b489f88ae114c856479186c63dc41b1879102c60fb47ba84551f8a176444c88cd0f7e06723c8c3ed06c61e447ba8ced08aa3f142ec8899113a227c46688a51d121fbc40a82c105860e6c1cb8279040a082c179835f01523b44011801d004a04f404981da8f230d8c3c88f709eeb094c7e2489f913a229440a839706ca3c523c8c3631afa1e441b1845708aa02343c78879113e37762ec8fc49b9b229440a479184a609446c1474990321e421b1c45508ea242c3a483631bba37342ec83ed113223343df816303390d8e48583631ef2334c22a85d9113a229443690ed1aca426c2348f728fe30fd40ce436386c611c47e743638fe2)) (q (ReplayFast.packedGroup 6 0x143c29450478f161e24413904723821082944c03704b6022a943c62f0c194a1638f8610a50749144575281a486121289bd1370b3949fe174801aa4fb20bc3c09216a4f7069c0f7822ca383015c3bf883100ee01e42198347238149e63c09218a42f015c2879216a4ef00cc208811f219a460c3c588b9001a01543c087a5104e12a406a807b084249d619e81c105f208443fdc7d50ff547ce8f990f0a4e7157c0919271842215f442087d0a4df173c210519d8aaa454a262c02f233912ee26284baa4db051c878526ba17a40e2934d14f0ef9499e3c482490119499622f90490a4945d603f8241034645d2931c76b0f1549868a78844a4bf059c92cc47524b2121292ec79d109d496e3d08844a4b32114811900ea4af00bc8ce92558f022124242525382ce026a928c785109d493e00d924d8eee1dea862c2412189492e02b9183805a460a924c7910289491e0d181c4a48b20cc4245243a1760222920c847090948fe85d808aa47b14543ff523b801e483a3ecc03f0fb2411a91cc825083d48c623e861b246148de019847b088e403c854d0a9084148d60c290f0a467030419b5231850242c685887c6a45f1084415882d0f9a1e140e2922d801e01e2915d169026d48a613c91d8a44f046407b5043a0860712912c3c520ad463e23c918ea4471e8c4645221807e15e4211521f8b6a1e8290ec05d08f6026a90dc4df08794866019841f243201da90bc5130a2200cc223843100ee03fc90b5219893a1c2290bc41f084210c421984a30abe40da90ac5b50ffd484e29e9211899210f2907c5b5047a08b2906c5b5045946860a191a1027d481e903841ea41700541165209894a45e4903c86d22c94816369852ca4070a44813520189b6169c22051ff907e219a8fec829105a1e9c3c291fb81ae003403b51f98172473a1ecc6c707b21caa8fbc44320b147d6028803d233a44948bc51f387ae050a8bcc03d22f147c60b1819a8f871f0c0cd51af82e246ba8f7d16523521e74438479b914e1e6a8f6c167201d47ae03a82f3040a076a0d9c1fb0ad206ca818c5790b5e40c28f4c7892199479e28a91cf204244ea8f2c47d0f41478e1a78312a3c306240c58336a3bf052c8eec0c30285476e3c49038a3b3058c05451d784ce02ca8eac1d10051474e1b8880f0c9547460948336a39f05ac28d8132836f06dc3b35183a30646727b8c1291ee147362dc822ca397018c03283368a3f060c7e6451d8a3a147c8e4c4ad238f215c41e51c5891a157c25691c38afa21e442a51c183da443c43f51bf891a133c256885310b946f64688550a3771e8c43284cf0e96144429351b98a2a059c09990fba1f6066a8dbc51502ce453409951b58252049c19b51b38b6a09241189029011946c60b1809aa35f46a40cd91ad8fda1e628d5c06b066d46a623f81710135469e26b849aa34b017423d8167204b026c8128088a34716bc2f885d6a3430f5c3c8519f80a201da8cbd1970111467608f807686d70dac1b6829ca337428486451998f4e1e328cbd0a1084146560b1813ea32710cc13c85970c19464612091358b72068c89a518f8b721ffa8c6d0730c19462e1028078a1bb012486e5189818a126a8c0c02703bd4466126820b23020d8a07dd119062503d607d801f01e9461e02381df004e03ca8c2c3d50f2145f68be8088a3073bfc04451819dfe43ba8bfc4a51171456e8ad90eea2fb1e2c3c08076a2f7129406b48bd8f1e1e1c3b79023117945e6252841ea2ef1e543c4808ca2eb1d9c8b85173a09e45c63c3808a8e630f643638730a2df159c2d3516d8afa21e441c516b89020a448065041890241028b4c7b508bd459e28a8136a2cb143c2935163905a45863a48088a2bf1e1c044515d89be045a8adc039088e0d8c8acc1bf0841448e0d09122a2af1e2404447058d121c128aac04101f1454e38f8548a2a304340888028a29f408c04d514d8f6a1e6404d514b817204ca8a4d01f0459451e34684c6a28b068c11651438da618942ec514189b610ea89fd125084144f6223841ea27344e4116513b90ce149a89cc7e1108541060289040a26f18f44465135852208b2899c50f108544c6033912f84f202a2896c1ad005144ae28a8134897712ec3335129901e238a88bc0350115444e2ec90e988ba14a22c4c5830b12199a864c4a5084542c645385fea0ef408428a90770265429e3cf88dea14712742935095a042145409b9077802e1e82837c515017204da81cc02d0111403e028809aa01b014404e48dd80ce02a2469c54d11a31b1c1ec8378919b0a1c813488182ee2204465c00d0135231602887872046027245ec09d001e08b245dc02d222522e603f90a2916f020c853408f80fe023a3b6c0390ed922d623790e8915f11bc83b48878822445a442c69b2129220604190b090ff1a64837422b810a08aa118c085046121f634c900c8b3f1a642cf459d8d32167220fc411083d08ce0428232845f0214117483b810a40e2211c41108451076208841c8843104421044d58d361352266c69b0999133e34d84ce8e971a6c3a546a78d2a1a9a354c6950d51134634d84d08e2f1a5c38b47158d2e1c52098c083026104de0418136826b020c09a442f882610ba21ac413086910ce20984328267020c099409f8102027a17cc2e305f10bf617182fc81430204050409b8102026a218c4130861) (ReplayFast.packedGroup 6 0xfc44b9898f08164c2c16b81dd129624bc0dd8ece85fb1c0434386890dfa1a2c980852f0cfe4c8423481190cd202cc15a8cdb06821efc3e087890f024a9462c8d8b25f2112c02a89ad05fa01ea1a0c3f10232067a17ec9b312e60d040e082110ff60bf298dc84b0909336e66d8f7f1ad6112c95289b30f1a1e243f688472636067a991c3d103220c9c204532181ea395298fc3f51e814c761519050a6371d1c245479380a211d4807879325f14c66928807aa62f019c21e531586aa1022989c41b1f694c460df81c107354c3e2258484a61b11cc3108486a12f0d5484b8408a6170b4c2055309808e03dc01381e0a60f11ec8a5530588ea1212981c25701154c0637e86f320154bfe0aa80f4a5fb19bc35352fb87be1cba4facdc11baa15e46f84943928224fc1c0894293e309744f849f393e63cdc12e8f0093e709241228f8a93e3091412b8eb893db27b44ff89f1070227d24f6d2fb13e60e244f652fb870a0e3c4f54bf9981e11145fc513f806644fc97c41098212041401452f9889600cc03b52f78072022a97ac47501394bce564844b17b5455617582f122a94bc6019803116fd1bee37d8532a5df488c35352ed908a1222975c5791ae92206810902308fe2202974c789108e121a8cbc039232d4b9e0878028a5cb168422052e38d421a7c30952e19a8a15e46d052df88ea027a96ed0c3090d4b6e01e841ea5b33214716844b1c814b5640388cea15700e4855841ea5a711bc24352c58d421a7c305525b80a201e2919c04701e11db6208876ca2ef39e43138e90916b011c07a80f305d648ca2e2c4e3086e14322e0c5c11d9a119476f8d450b8a3bb48bb925b108e122423a846f1b823b5c45a90e4a4b717049628ecca2ef17047668edf0b8a3bb492d84631dde11946a286150c4618643138ef31de23afc38f854d0c1e058c13c82a71d6e3704124847522ee027a967c5af08e61e82965c6270911453e028914f0f0d4a8e221856d0855437e38f90dea4b7170476684631dde11946a2925b2546211a92dd25b2596155c77952cba4b6170476684631dde11946a28edf0c461224245847508de110c6e08ed7116a4162962c4631dde11946a292a38f124a8c046525b9dda17162e08ecd08c23b9c2878edf08ca35142318eef08e21714294925b0f0e01fc3c488470912170c3d084131dae00443138ebf0c323bc430a9023258a21dc24284432352370415380670c1e02a421e870d258f058c2648542a4b701fc044808d001217442e5925b09114b163c6884b011a174424445c580fe219c43890490e92212c044808d091200242e287a08b83170476f52c382c6152a95cc51502654abe866904b0a4d170695c8e03255e4b0c77385c11dae4aae94b84451cc7211c41291788b834abc95c8e0325863b9c9678eed2596170473192ab00ce3704655844b23e94aae95c8e03094a4b146a2846b029a3bbc76386dd255614b2962c41123ee45fa961d2c3255f4b149578ee6a58b114c95c8e03094a149c4358827258a45e22e0d2b91c061704229847508e211bc6e08eed1dae019c9578ee7094a149c955c86b104e47dc8bc45c1a572380c2e085151dce11a46a290cd0f12211c96284848b834b4c77692c72572380c0968083007a10449558ee702b2129423585271dde219c43590490f42209c42590c90b821222955c08308ce11a47778d45219a1e1c95587a0a5a74ae470192cf0a3605ac77388b708d2351295cd2c525724abc77392d50f7e211c96952d5a5aa3bcc95c92af1dce114c3c487f9254a35142358eef25af1b4c29452d5a57211bc76b84731de211c495e8eeca5a711bc76b84731de211c4776848b25a63bcc95ec55725794b4e2378ed708ea370403384731de2114c31186291dde3afc23582a71a8a02a495281630f1a067482487450a514ae695c8eed258e121442387890ff24a946a2846b08d2054c0a38eef1dce3b1c73192d18dba4afe28a8528a5734ae4773846708d24afc77752b9890a143c42387890ff24b2c95285291a8a11ac0a992b91ddd4b3e9629208a5974b1c7768411258a12144238789254a4b2c6a252c7a58a4b1a966c50f08e21ffa965c50f08d63bbc964ceb7242b021490a52c7a55e3b9c24288470ff21e2420c8411254a35142358eef081e4b1c73180830a2a1ffc29486d30b8e3bcc2ab89aca58f4abc7738485108e20948bc8e03108a408c91a90f11b82058c8078caaa55f119c23484611dbe3bbc6a28ecd258e3bcc31192af1dbe11849628ecca58f3b7c963847108e611bc7768ef11dae155495e52c788c23b3476f92c3a5864b162258caaa587119c9618eeea55f4a8c95752c39dbe11847668469257f351401c90bd257d4b0602e8432a57f4a8c04552bd89b6454a95dc70f0a81452e02e843090db14548a5452b90da14aa95cc6dd1d8d4ade20f886d0a4d4ad685d8488a5670c0407852b18b6a08c2957c03901164ab63c4884709154aae2da8eb6a553015c21852a7a186107a952c03901114a8e1248eb6916b019c65588b51dad4a863ea88388f5b0bf43d68124a53f07b4109529d83fe169a0fcc02921b207e419b529b87961c5294cc01d004a078a94bc44509094a56208844b0ed919c633886a8a5271af41b8529187561022947c6b50e290dee09c837aa51b11544248486a51711d4243925d01391b0e3618310a383))) (q (q (ReplayFast.packedGroup 6 0xb9c0d5477785d21dda864c03d21914d3e1e1934ea58311ec9605349878e4d22949c3c72525442e8858420a75b062c1ee80a8a6b30eb49ac46b18d021ac29d5c2e505ce4ea62dc8230a74f4e6c24340fb81f607729d2c5b9272d4e8e122825716ed4e862dc939f81164e768148230a737430c21053998b721dbc9cb53938072095c9c9808aa72f0b94173824504614e560838194a7271e3c3e69384a723143c29e538f8be615022fcc50f0bda17e493b909fa13e15029c6c41b22c94dee2088081158e014493152b382524aca128c25126f54e2e0279262a7134a94852916785d20b948b3526385d20b9c01c926325494e1e0619335005122962b388a4a20300e417482e3219a12948805325808e4c928cdc039233643329c2c2e705c600dc0e45101a2021e2a9c1c41111711dc623a841101020ba41738051089600cc2438771109d4e0617482e326ff047c06a537d829643c286ac2e705c643529bdc2e505c60fb41ca537980ae4be2731ce6309094d1e2378449146140c61279030a22f428488b5311a68e122291dc8c3101509fe4229023108e1f6c13f923b26214dde0708028a6eb11c42424f75a25a3dd29b9c05123514dc60a592188dc71de446786e2a6df051c8fdc0c324311ea62258033094a047c86787850f5247ea43cc147246920e641c88790afd4db603390e4a6d711cc30c8486a6d3104c28784770f414c6e293847120924c6a521c47f148523ee08f88faa087410c210514b888e452a999c17108fe143c9995367828205140618160a6cb143c8f25129878e1af41b791290e2948ae04183650b7248aa9b1c0c3027944b6035912ca6c31644231858c885310a42c58467098d4d7e397837707a60ed29aec6730d72173437042fb8cf60bea8f1c69101da478a355c3490d55242e48588d4a6b719ac353535986961a2c6b05357820e06329aac25b04923ac29a9c6b906e14d461ee872ea69f1ce435a8716a69b0f54307514f88ea453c81c534ba09e4084117822b08ba005409b5019811640640e451e9a3d2211a9a4c6bd0e2d0c561a6868f03aa0c529a3d0bb01194d162b691968d0b0f44204435186a21a146b0509788f6425a9a1c36501160e646e6cdcd0f194d0688385d8a67f236c3e7533d8f9e01643fe533b8492022a999d3330a794cbe3ce887a9e830afc1a182c08de7068c41d43e78de60f9a380c7010ccd1dce26f86e98b4a0cda1f9c3e307710f9e3748666861f015c224932f115d0b0e1a7830e838b00c4105848b108e213442487c921a21e041618f4100f201ec1f983e7001e014c02a811f038607143bd867b0ee5180e033884d0c06229c22e85fca6730d94118509581060d942dc9094a66f4424294405980b205b404d5269a4d201da6e1c01d1b854cd6012858f087d4cce43d879d01354cc623a8051090e4cbe9288078a65b14540b38134a6570efc82b47b78cba1caa22dc459002e116c99383650f6e4ca63b78230a64f0d9409b5325860e076a990c14924694c7e825808ca62309fc04e530b8b0a16043335301a56a4332301c84d108a229c41f85410a76058c26480a9088209e42cb8602a4ef11c4244525588e611c47d8524188de49022cfc1ed0abe167a912c16f201d484e03385a1087d46ae23986190911464e2398486a1ef08ec04550998b5e16dc8b6509780ba408c417919301390c260ef81dd035e0c243334f81810616d4123836508be1f1c3da876f026e00549584f4187da0b0a760c50f2065378e11e86270b6a122488385d69ba300cc225841e94d300e420f4a438a1e20fc81191a902e2013c9094a3da4f621f2518c057086527ee12a808a93bf14a4487d16110e123260ef81e303ee42623e0d0a501111bf603390588ce30ffc16f463f8df2179a297d225046112c615d819c895712c431f84aa87df01a48d541bb8ce24c0437e870107de1bcc3808671147a1a1c37e868b260214bc0dd840b0f8227ec05947c182321f0448788c91f01243e11a8119019e092c487908f03ba2324770490f864e0ccc11081dd1ddd232631490f68f83033c7a087c106b2423c3ebc33304411f0611a81dd1d820bdc3eb8a3087df1f041f7931e8f830fc47a04783830a0512338c6fd0ce211847da4689811219fe23790bc8ce328f40dd852f26021bf434487010cfe19c467f8f8b0f06114c238847508e611bc6878c6f1a3233d405582a700ce31640548163030a22dc64e4783807a42f40448c59015631bc1f88485108a213c41787c5033e067408c81710a12343c26484db229633d2338c671148628f40dd93010dfa0fc408f819f007a1efc3e087890f02022426280510f051f5e0df89de8f07362c0558de28ce3290c0dd8a3d056a14bc980867f0d9600f41f8811f033e1fb43df884b10521e0c03e8813090a108420f84c500f611c4250800d00a6015498880d505ea08443e787d720c62324267867114d22974279890e948728f40dd86fd0e023e0401e82b5023e3db46e880ab24ee35aa51ec6fd0e023e2c98083f10cfe1c0437986870d121bf429781bb08c23ed422180cf0a1a425c521841b14793db602884751d9f495403b453180ae111c03b41bb8a6206ea66dc027004203da51fc047147e078a4b9c21120fa1aa23fdc443232d19a60558da08683123425642fd87a24c520ddc7010de61a1c37e868b260214bc23082fd1eda) (ReplayFast.packedGroup 6 0xdee01c8b7b18764e8c9de808b08e61e3c3c4876f108e4f0c225848686b30b3c03841c780e218cc31782db059e17740e3835903ba0c1c61d8dc30152062c1bd41c7838e0d64286c2ff03b90d6628683588b23030c0a2450d882201fc9c541c7838e07741838c3b082201fc931804f127e14320e3c1c700ca0d62286c0a916d206141bdc03901121e2c3c487a5108e426c2c89381166d0d6649f8c3b16d202a40c28358862b47a424541c785c200e461d8a89066e018c49f8b69011205fc3c788dd0ede2abc9e040e78d1e3582038c1c70ada01c40738223a2e625d48cb41c780e2039c2f386cb171d01c603880e7062a071c5d2856d0072104403f808924c6465c3c784430ede088c46e82df17fa100c5fa4223809e0b941738279202608cc21f85b917f9071e18a837f00e2039c0e381b5056a179c0ee82230dda1be41d783a3075a0a8c39587d2862b01c41648223882201fc374407181ce305405380e7014624fc0b181c70072088c2b68b69030606140bf831505be0f8c1ff840306f606b499284670072104403f850d0112498c8cb878d0f121fb4423859100e206622c8cadb156914366119101169d0dee1708a89066d0c5617082050432085c16b88a503aa04e41a683370df211045404223814e071c2f38c310bce1be438180a701ce028c49f81c70432085c16b908904460f7c0c1818b16e62dd45b3855b0e1e29e2111c5e70df24224102870305c2021c18a834d0882163c80b8223005205fc0e9804712ee05641d8434d8d46044c19b431582c60b8401c8b5d15023f32073c41100fe0a9c37482a70c1e071c0b1831501ce0b7c1f1834d0ada0b941718039082201fc0449263232e1e3c3c688170fda06640388aa9153e09141ca434d8bce07743a68bb081cf0a9c30783df01464a1c10c8223202a179c07381cb03a600a218ac2a70c1e0f7c05192c5250e071c233831505be0ffc20186490622156c26a865f0c9e19742f390810ada0d3419981130b521fec21e434d85c2106419b81ad0b4a4c9422884290256143218ac2a70c1e0f7c05192c5250e071c10c82230c92135480a85e6838f1f2c0e38a8318760c54543856d174a23741bd4315838e30ec54187cb014624fc5b48185062a0b7c2018358862b1f2c0e380a3127e30ec541834d0bce15b45b48185174a0b5c4528139062a05241da873106f6110421f835909d61d821bdd3b918110d6601c80890f1e1e243b7884721364f021a6cc3b00721be4044878f0f121dbc42393c1213606145b441c78f96104403f86e9038e1f2c30792870bd20ad49bd831706360c6417282e30832028c1ef834d05be0d642b385910c9e1a1c340868f06f228b450e8a2b145e4d6c14d87eb118d0d6617282e30bce0dec9ac8a2913d625e44ee434d87be0b94171841100fe07dc10f834d06b2039c2f3856d0ace4d843279263232e0de44848071158d039e1ef82e505c61e440738a26838f1f2c208807f038e1ba69c580a8838f1f2c30792c5250e0f7c0e382df07fe100c32484d50622179c327865d26c119260b182e1030a06243748b5c838f1f2c30783df250e0b5c0fb821f064e0d340e3819109aa04e61d981390771135637c86c2838f0ad49bd85e906320c6c3e5928703ee2a2c14d87e910be087c1a681630c1e192418e82e505c614d40c28547038e2d74512842d09a92a2e10f834d05ca0b8c0e38a1c8f970b941738279054e2a0c61d8a870ada2e942dc82330fba2e143e59384950f00e42f386f901121e3c3c4876f108e4f0423993bf09112a0e01c8b7695032a045438a8b15062a345e6c61d061d2ec605382df06961a125c7c2e505c600e48b980890f1e1dbc40b8c41179a4ed45d84b7796f64e8c04593b30f1e2e3c9cc8b7696f70b941738039179a2e445bd85b904824e7a60ac16305d20b9401c917301121e3c3c387890ede40844238131182a31062398c4127872aa49d28a9e986307741d682de97fb2ff402b8ad2982b2b4c60a8b73089606149ba8c3096bb0ba4172803901121e1c3c49021108e04c45b0929716b91f4e18b831b06320b944c3898d124e25f4108873f0fa60fda9c2c24127094f065c08b9b04824eaa84dc473261e2b6e56d8ac30c3a49da557c473155e3106225926a955f11cc03f8adb155e187484d497588962b1a49fc2e905ca00e40448787124b40848ec813086f70b8c2f386c526b202a41bd8975127e24944bcc1bf1709071e10282d7043e0d341ad89770ada071a4bbc2e30bce1be41d3897712f225c43a38c40838f071c5c08a990896465a0e3c2e705c600e40e387cd0f1e02224bbc3a7074625da88fc47d223d45ce01c8b9b1efe45cc60a53bd80723dfc8b98b9a97eb30249df93bd17e94efe30e8c40a77b00e4222939b25a54eee21090c326e94ee617382e317ea2e14222824120894ede9bd8b1ca76b09141cc53b3807202243c7881705ca0b8c12b9393073215b49d8c6cb0bcd45ce9d2824522e54ebe18381dca687211c94b45f988aa17e2821c03f20851eb61229342867f0cfc3d65175806e45d283bc08320ed4d7e842935ea52f11bc94b513f889644fa8c7c085231d407603f901ca70300bc9c050d5806243528a5c47b22954c9e28a9326a6b71d049ad445b8032116a948c34b25214a1e1539286a2ff10448bf4803882e200a2b2c4170ac902fe17480be8357)) (q (ReplayFast.packedGroup 6 0x2fd43438fe7083218947bf84691fbe27e496c8b8f02a60c1c74883b702d60d7c89544e5974a2ec42218067087e3c8c67e85a1087a13643438fe717ea18942728f7e97eb02545d84bc1847a40ba5dbc61b0b5e229c868872d047a0a042ec86010bfe0afc1608f41269e4cfc94f4bb19b122e96225844519e609d4413884900ce112c22189791a26332c3139276974711146c04b9d8c3249da13ac275181610649794869833e21a42964b9b84da0c1c0a983b697230c1c1d94b8f828e030c021830701e204a493680a316e9004e433886b26ca1e9400980d696f73dfc0f28f8096ef051c91983030a3e49b25bac0c3008600a493681ad0a3d2dce155818b01512d9e28784a522752d7628f80a720bd2d4e041851509122d3e9678844966f09b49924a15891241dc42248a9818e05122cfc627047a0a044548de3057e3d042cf9067253d284e0b5851b0a792836041851b22d247e2505cec10dba436a404c37110121dea504c0c3028e03ca503c0c3029248ca4fcc4a522c91da6041876891530a0411e80850b5e186c208847d216217fc28b8519114622a485b87db0f6240c42eb883b1e820afc2ba856f034e4a8410949e9850217fa13ac275120d279e0b188dc82770f5c09d8190920f181c482cfc3088e33f2303c44b088a33ca13ac2750c0e36240da821d0832103c7918fed1eaa33f412185790416276c04989308c0f019c221844b1a2632f466589790af22cda13ac2750886019c21f843d01662d3c3438fe70b2e104476f8f231fda3d5404285b50c4a3dfc2348fdf0a1e181c9188fee8c0f13642d086068c4b16d47aa823d19fa10641f684691fbe1b74760886f10e21cb440b87c5072e3df40cf835f06ca058c08f92d90c4a45dc2ec4625828e4d8a303ccfd1eaa3fb411e8033083211a47ef84e50846432424e92d9060e054c07a84e789de252a272cf551fda08f46048c0d083615d42738a090c4a17347f886eb142a139450644e78c76181c3998905140e27a427484e704f609f44838a130246047497749058e6613b427784e50eb6282c48289e713f20d14353811d04f609f49114b4f888610442258d13197a25e466585b5010a11c43138489108e4b3459dc4691a09282650884e514112cde2388de296633b044348f7c84eb09d459880b304da32aa598c44b016609b476f4275812a09d2593c3f103392b6e0ec91d49587007c8c04aaf85d60bbc0f14aa984320c0c0ee4a9f809e462c6e14a99848a095c7584a8d82c216440ae4a8b80724afc825808a95133b6c7f189eb1e3d2a1e0c2911c95071a84351806708812a0601c8365274129e628a850f193128fe8bc90ff10d928b630e8ffe94573b9c2528e028e0709ac38185e69453445c8bc4a278072289691f8486943b15142a38508824f018c0c484dd0182049c08b49eb834647324bcd0591a1925d623c92a8927f18cc15388e492133b7c1208f228fcf11c43b4c51b0f411ba61838a3f03ba0464102807a8dbf25dc7484687888633f422386fd1f85191616d81dc8c8332dc67d8d010a1b143c2dc91e48963047c262800d01a90e6610c850c863b146c0b58134863314a429684530836121218bc2f105da050a15cc4731cad0a6e086810724650946225804703ba078c1028027246603e408c849d00f644946e8406180c24eda0bec445090d01c622292d280c3119c14d8061121200e4208807f05ce0ba4038823501161e1c3b3804f0f12211c3c687ed0f1e1dbc0be868708aa0b94173822b127e12240b184b082fb09445c840618536306c9c48b6900e209bc11a937b0b7e302401c808b0f1e1f3403090d5170901860be803901161e24423841100fe0b9c17487870ece1e3c3b787cd05ca018415c822a82fb05f4990831685730b9c17182b903862e12030d10106fe0c74322831b0c822c9c0309297029248d43b4817d11aa18a4370429b80e208d49bd831d05d20c6c18c82e505ce00e4208807f01161e3c3c387890ede1d9c42387e70dd209ac1cc89750dbe4e249cb93a504562d8422a829b252e4c3c3b487e88fcf021c059897926f601c411a803901161e3c1cc841100fe0b9c17487870ece013c3c488470f1a412441f876f04ce1b7c4ee87e7173645cc6029397054e18bc054860f0a1e11540b1870d0a8127760c282c501511f9e3f3844b26ea2e8c2428455272d1f9e54c8ac327264e349ba46df8072022c3c488470f1e1dbc17282e71efe2e441188455261e2aa21ccc8170ede08d4322831b0632190417282e705c616fc5e08b9d07320e549d2822b07e20a6c36f88730fcd25e6038826b176d25de0618149008e0c1c07c497596a64e245ce493f85ca0b9c897822a92133dfc128d2a51b9a09423e9c1631ef91f2e23984888f77107c3d5d0c309151ba65aa938917651a1e17282e7007208ec9ce90f680e301c41acc08701650c5e880841100fe4a943c49263108e013c94b927709162cc48fb8b3a844742ec87b417d85ca0b9c952878f0f121dbc423848924ee11545d1823b04610496423927680c34a94030878d089643cc9354061a2024e2418e831706360c64208807f254a1e343c492630fda41244238529252e143c3b480610f761eac0be81250335071e82491c080e34edc038862f038e088c2b6835886f71f84427435980e218bc0e3835905b618541bd8dc3182a02a2324d2b50111) (ReplayFast.packedGroup 6 0x10445e38f851e062f2c04285b9050a1ffc7bc851507aa39f2160cc731c4908e60da8f9107da3df40b182c104723cf2160c2c1153a09e446e8fd88b7700cc4238825084215b46e8849d10921e0402181b504da1ba454f8ab31cb22d1c5a582851c7616ec708c4db0882163c4644c7387da44ec7084b9ba61a4022560c3ed22752afe082846915822afc9ba86290c2a2e6c8004bb7893a4c225cdd00b0e3e155c87e854c957f18a401981b50bd2211441788490f02211c41284211ba219e454e849d109e1f14559804320162afc7c583ed0fa62e6c80047d38e3e155c3e94abf95662afa560c48b15822acc42388251ba2127442787c5008616ec8008f8b07da2e6e83b8e551d421c260a380c30e12067a2ddc847104a374401984210cf215b424e81b5082244747088b47169639447258085093e4b342dd85bd22d92b065598847104a37440198421093a2b0439983f51736102c3838f8b1ff618ec36b8a4e973715b488e8e5495832acc42388251ba200cc2108679109e1f144248781108a20bc2f481b5157e2a74805871f0aae3e2c3e9cfd309b61f4c2a74abf908e20946e88033084215b424e8419223a2d8c7254ab38f523fea551c36512f92a762378057146201e42cfc2091115084e13c8235058104160828a8315a22acc313846f1e82121c54e8847109a21143fc90b7105e11a456082a90426167c551421380862a0c34f86a10c262a8c13c82129577020c88b4105820a344c7a08caa8b8f0d7c1cb44e580ce136c220433fa38e0d02082cd13020a0cfc9868d14867f14942348845105e213442381b50b3e0cfc001803d0b8e139431390b7157610443ff8cb9259a145455f825319ae21e46474abf8bb21b746584abb98f2322464082530dba16bc2ec45c7836a211c4268845105e11a42cf8c7509ca054c208917319710cfe0da8847109a211441784690b3e213c3e288251026107c21086790b8e32e47318cb104a60fb419f45c7884215b420f849d223a31d48bc8cb88b3f104404285b50ffe167c73192cd0a2a2edc6888c9f10f232222cfc6271a122afc55d859e8a4b11cc68a44e58b5e3302082cd130c4e122c6898105197a11c422a8453108e20943ed87b3216e1fe43138043047a2f042ec856d0d9611a42928c73083e001c002920f256209e41af91131736079446e81630b8e019c66a8cd72572139464751138a4e3202639c49d190a447459dccd90b8f1b746824525a2f23412082c847216e1fe43138b3b000e000c002803d18e631d42348cb9020a32c4154c2530dba444a082caa10f66010c2088153060e45cc292849d01ea03e48bb810505560aa48e8452588ba20943fc841d0b8e14928bbc30712ee03e4645802323b24ae28b9c7ff259a145465d9235191531ce42387db216e189c20885b5047a483c95885d90ffe09e41af86cb08d231cc5cd917306ca1b747e68c96a2e73354966851519ae2a1c6474c7399024b3428a8c83150e31ca59dc84f0f8a211c4128813036a107c210849d0cf215b459d917318ea4474658825307da11a465c833f8dba3df40cf839b01fa0cfa8b9c847104a45e42348cb8a23b010c136911c9677211c04284110b6a1ffc412841f0c4e42dc11e85d90a462cea89dc28104720b0288ec153060e426607c802703c5034606887669f9b051c8ee4f418c4e3f32444c5af104a37443ed90b70c4e1044042823d05024eac907822f13d21ffc2ec8f41058249ec00786b9077a1a6424792f90c7a04743bd471381061f9a2cfd11d0b3d18066b489771a690a16019930d108e2094210841f0cf221243c08845105e2134453862108e64de451892a90b32166c2be8123023a123444188890f4642648318779050a180438984cea26300cc457830f108e21144248209104a20bc3c0841f084228c495484c50cf221f41a0885790ae224a808c6791117404443e888b11052efe0cd80b5244d084e86887db216e06d4208823d1782483c15f82130ada06841028bbf04da077a88ec8250fbe104414082128fb31f6481851178a2a4b3a880c579208543fe38f85550ec543ce17582ef03c13afe2bc8ebea1b7398c795427b84f609f43bd503586be08ca35dc00f000249bc11645378292050a02fc433085e17f4005805f259e1aec29b9034a0cf218c3a54213914e43443ed90b7010a16d490782130ffe003c5db90670c01084e2da823d1782483c15f8f41001e069c10984330f9e222c51e50c38b5e1da23afc70d0ebd42c60838336902b094c40a459fa1a211cc2cf8bb6a137030408b413b821a04ea83bc16b1ef9419e29b8430a06316d41219144a05f147c9be4fcd8fbe00fc2bc824f104e4a348854f758b5e442a6e6c5151f0131063118f66987718848044c3188e2120a1eac1850186051446e912d07aa0aba4f4c5b913d1308e1608c1582c644c2602c02703b52ff618392fe8317062c5fcc2ab11b913960c280c309ca23725fac14b26fa030c07c8ba582fe060c7ba427584ea2a0c5fc4275974a302c5d2827512092ec6019811f017245ea312c2531b6d139601482790342483a13acba504ea20ac3e68f551fda139476f8cfd007e082c2bc824f248e3c8a272cba50886019c21f8f231eaa1a1c7f3859704ea20ac45385b509ca3fbc30d847d13d113965d28bb11e4616d413a88292092208c810882b0e5a08f427285db0d96)))) (q (q (q (ReplayFast.packedGroup 6 0x11a42dd85e9261e3be4109c8490f0218dc4238535082248541098e151e9e145443c8e70842716d40198847104a10846e888490f02211441787db04264aa451893790b9e03fc3a58891147918de3d4811f26f23d3a2ddc46f1ea114360828cca899b05ac28d85408803166c93942c1820a3d8a142c0670316136c093833704f71694220420f86ca0c720e2c0c3032106ae06291a6820b06ac61c8f41171204140d58c390c4e11a42458627150600cc423884d10921fe485b882521a2229c3c08dd10842127433c856d0ade07143d482a9041e11cc444827a841f2a0c0e288470ff242dc31382a90f5200cc41284210ada374424e820f04f72ca488e8b94841f2a0c0e287a90066211c41284210ada374424e8627082202142da85bb259a44741098b34838b2fc413d8ba0835704141078469038a189c0d5848b1e8200cc42388251ba2108433c856f050a1fe485b862705523adc24f90b70c4e104404285b5047a08e496691430d9a3bb421684db14562e1c5c28ec71de620f40a9855710c613344d442859e823b9a0d5c105041e11a40e28627091604141078469038a06ac0198847104a10842b78dd10cf221243c0884d114e434485b87f9108a3d04160847311123abc2f48f410c4e015c2628eb3055237ec02084111d5a0a140a991fa8583211c7a0841105823b5476984710a1e485475742c1908e3d04313841108de084c160850f259106ae0e28033108e2094210856f1ba219e44248781109a229c8688f41080211cc4448eaf108e213486888a710921e040198825084215bc6e8867908e622242f48535108a20bc7a086270832104402b830f26f24aa42628209023a12348df874b16a6218442e81ab0eee1dac228863711ed100629a8f410c4e3b5c109c033108e20942108dd110921e04422882f08de0c3c9bc92a9146204743a5889110fd07160e29375200207141098eef04161434414882d0fda1e1403d8119023e019c21684db043a110424586291876402c72a87d3186a062c2d281271f160cdc20083010d5e0d72286c213261a10646e8849d00ce136c7fd8c3520122d8c220848b0316049c2d28629066e22748054213a52e3f4a0e2c033108e212442787c9104a1e043e28dd104263bbc105807b00f2046408f800f001a07142868e550f661f2424e90011e6e08dc0e182f30cfa473c750450d9e6e082c6e8849d006608dc0e182f30c5210b472a8c3b201603d43e981531f1507163e48f37046e435461b81c4842721243c08213207a3f4a142ceb51d76396c23890c284f700cc4238825084215bc6e8867910921e0442688a721a2189c23788890581084e0198847104a10846e8867910921e04422882f17162e3476c82851539083e08282130c4e1434234848b041e211c3fc90b704f61fdc5a3862711912d1e0198825084215b46e8849d223a383a3fbc47321b509ee0198847104a10842b68dd1093a083c13d87f7216e1fe43138f2f05523c123fbd11d1c2509ee3d48f2e841f189c2458627006616d411e910b0ade15d4423884d109243444538781041e11cc444420f8c4e00cc2da823d221615b442388251ba212742ba856f109a434445388490f02083c13d911d216e08e43fb8f8c84f720946e88627216e08e42da808508220ae444487ff0a463932107c847104a374431390b7047221243c087db006616d411e910b0ade15d43d4811f098a128403d800f00a6083c90792b110760b9435c8c250c7a09ea55fc11f0e1301ec10281dd05e612c2286c213020a189c24584690c4e211c3fc90b70e121434464cf0105523caa286c847104a374424e884f0f8a213486890b708d217a43138043082202142da823d047216ec03390d90a1a232455f92cd0dba3e1a55fc04300ce43643138f831ff2392440a907704f23a5c46e80c3174a19f2464c06709b6062c22085a51192450c36e8f8f1567155c8a948c99f06392436a81271ffe0cdc44ec557113916ee3138847216e08e42da808500662094210856f1ba219e420881e50b761ffc29186b7091e0b045f58bef23911c26021826d0e123cac0198847104a10842b688490f02374424e86e90f52383a384c8490f0200cc4238825084215b46e8849d0dd2104404285b50e12143472492cd1c9d14363138847216e08e411e8033104a10842b78dd10cf221243c087db0f52047c26284a1183e306c03d800f00a61432384c627108e42dc11c86cb047a00cc41284210ada2abc4248781153e374424e86e90fb61c2426d818b0882169446481a1241e4ac413c835f11ba062419b82ff03ba0d4c1d947098c4e211c85b82390b6a02144128dd10bd210442dd87090a461ffc2378e388e130b0471b45bb8c4e211c85b8239047a00cc41284210ade374433c88490f021f6c3d4811f098a12841608beb00f6003c0298bef0a1b083c90792b104f61ae431e42c188de015c89842398b6a08f42ec4213820a2afc2348b9b18762acc2dd8847104a374424e884f0f8a213486888450086084c11c82c10a1a0fb489d83ed1e6a41dc3848e6c8a1b10447c28f891e060f56042850c84733e448038e5907da41dc3848ea684272acc2dd8033108e20942108dd10cf2213c3e288490f022114417884d21a2010c11c8033104a10842b681b505820f541f6913b175e2eac1428f7d1e36058c03388dd042638421eac473036a) (ReplayFast.packedGroup 6 0x3ada61bc2491e452f2e24080510f0e1e2c8118781013602745e580768ee71d943b086af0e420fbc21e8773087d30c61f79058984b44b419b40d381a60e0403b800f2365301e2d786190bb1300e2d786190bad1816386860497ff120414888bd917a022a5fec04f20b12fc6953848697df014401c8475251640342e790a897d7127491c4bcb81fa0f2414988ba968f00e45a34bc788ee411a5dfc365269645c2302c5970c0912f625e908c976f05ac3f84bb5a39e05ac5df46978d2e1a642fe4a07860e281a5d9c6191ee929a601c842114d215b45db4bb18c3211cc96e4baf8c3211cc5124bab86ca4d2a5d2c14b24692e8610282f303b91bee0aa86fa8a3b145428e485590aa048c3ea821097372a947484b95897e15642e241c5818207125c3cb871c812e3e2238362971b0d8414e40d181a201da5c5c0471ee12e2623b8768970f3f0c9258cfc970b14643bc4b7b8a3e23724f4c78f114e27a23e0c7c1239d2dde0d7802896eb0bac07b4b638af23b7a5aec5b70a321e825abc5eb0a750d7617f835c8bff11cc2ff4b5588e6289a5a5c249195d2d1e2379046820b0d640824b3586960cda598c23b197d2cb627984409657499c4234b298072455a553c24d04763ae2552c47d0ed117fe2d785fe953b12746e84a0b8992058c9c8489d894a149a44dc30301e921be2398d1090af021490f483da42a35523fbc34110ae21fa13ac847242a31220f2c74d20a1041613a810503ca02ca35dc033023e0bdc553904483cb07947aa44578842226c2ed41e599fa3fb43fb8b2919fa115c7f68033107a3dfc0f2877f0ff2204c412841f093a11a459586ba86d3473c18e8369017a472235dc3ed04a63f7436e839b072e3c8417983650cfa3a3a0f2ccfd08ae3fb4594883d1efe0fb4129803308d23f9c44e8a9d0232079478f8ec10dba481c437849d102e0e6c179867d1ccd079644e8f7f07da094c0198411010a16d4552850f1d821b749038b31141621bc433886b093a058c396876f102e1e8441385db073607942b682f311ba18dc13c86ba954b01040198c0317fe3a34061814701e648cc24e8303083e208c5968fbf00ae01e41028aa4965b030c020912d16ed2a964178bff18063efc0f284330b2e43c428f806516b92a761f68fdf111f223c760489d9efe05ac44e8b311e3d22767bf83ed04a610447ef86dd1b9a0d9444e8396907b01040198469107a2a944158823105a003c027800d00ae1dbc810878521b2218424e8a9d165a3a445c78a8317d12cb68f38fde953b010486c8469180e3f745c78e8f2572058c0548a9d1e412ca667e845716512cae7608fde965311a459484691fbe48247204b299fba222471f4aa7802a0352552c033107a449403c8077040a04645154a9d84f2483a44ec81710de414a22bc457113a21e4748489d99fa11a444e4a7b882220bc90b87a0913b3f7c408c8891c81115e67e8fed08ae1fde44e8ede88af33f47f684690fee29ec22b882b105220b440b90490f0a20447bf825307da1b74886839690231454851886088af14540198411107a3dfc12983ed0dba2a740338f231f020d941cb84571022058c897934a953b00cc41e851508222dec7914a7b88d23f7a515c153060e2cdc01392328fef1fdc72048f78b5e11e43d048c98b5e11e43ff47f78fee3f7a44ec0330fbe15e4127820b105a410c3c2922c9123128c24f9036911300cc08f9179094a47f2430c30702a6010c07a80f90232009c03d8205166d20f6210841f0ada127488e47f7a2f229ec5d847d387a61cba31bc07700f204641029308835712dc0d542c1897e2ff2109c04717e9041613a80b3020a084c160850d88e63d92160c1050582084c31b87d30a1a18dc2088469090a211c41287df1ba23b0c75e84a50c322d4c6fe88791cb91f4e08282c104261f4c0218637006610444308847108a212423487f9104a1e046e88421093a15b4444883d0fee224488e80c3028e19f490c91550606013c936814303060de432b8b749123386470d83d51c091fde2d787f7223a224455d8e771d8239ba448cf590ed239d2444cf5d1ec21ea47608e1f223a3d0a430d375090e18647b047f79c361da46fb47d388d218dc24280330086211c85b8825084215b42ba856f1eca18642d7883d0fa6019c708823504da3cfc6db8f5a8fa71fdc43c884508221f4c77b8abb1cc91f4e42388251ba22114208921510c22aec7388b5516ae1f4a430cbb3176a147473a47f79c322cac5968e150fa6381231bc411199e186423985af0c6e332461888450ed232346188847104a1f7c65087f9154a2a9c2348cc724123b0463b8b8f198918de31b8469198d18de23986190822120c4238845104a2aec8bc8c8d10f231da286c0331d7e4eec7af4213820a0b0410984690a1a10447af8f5b1df216ee242850f242a211a286c4711ebd0a1643f81ed0246443a109c50d0582041414282130066136c5598ebf0842209c4248c410915084e23485bb261e17a44238213104a1f7c75542858a1a0b04082863708d20a143fb88470916136c5598c40907b1ea47ad47f780661fe44128dd1084212747ad856d0f52387488e90531e7d0a1603384690086436454184111eb63be43d484851c3a211c1428825242a0c0c6e88515093a19f473c46378a1a0b0408286368fa7104442388451092209493e92148c6f)) (q (ReplayFast.packedGroup 6 0x4c9c1b28015001a02ec895823100ee42e41e485bd0ac20d1c0f5829c9943060419b4c8d84d618fa63bc2a10c192dbe2398dee8ac716e45b741e983d2158c9384c3fa3da48949264c378dae14b25ffc0d31f152fd60b392b88f571eac2104bcb8c2a2f1e9d8831897873b841208f24975f3bbc1208f36974f3b6c1208f1e96ab0f4c30742a185422d525bac2f116e92e860a490f096df00e45ff4b55854a0cda5a3d305168b42ec9524b3584ba37da4eac04704c60c1c0aa9098918b011c879802500c63dea443c1850b211f4606193708edb03fc8df46e985d62cd217ad2a10421034e0698cfd01a60ad401c8c0d1812221c462876d011615b43c5878d0f021e943f689d51bc23c8c17a85b51fde2d1415386e9170e390446e811f230612c40b1807b0332014c02a833d26551ba64ea8de105ea3fbc1538039110e1db42b68edf01161e2c3c08f230b6a2d143c390210f1e1dbc855849d1812303c6068c0b056a1ba47bf87d11d222d1c46e80a91f86013c0328063153e2f1c31b82d51cde3f9a5a3c0c31fde221c76f8c0f18160ad40c28fe7178e2e2c7e18c3d0a3d1f4672e836507920594958800f034e22ea17ac039110e1db42b6808b0f161e043d28f231812303415a85af168a0a3c14582f51c82047c8c184b100f6014c19e902c85eb00e4443876d0ada3b7c045878b0f021e944ea8de11e4616bc5a28279104e1e1c855849d0ade15d46048c0d056a01fc20886e91efe1f4474882f511ba4df47e18fdf08f229ea17acc09181a061417a8fe68fa3022c3c390210f1e1dbc6048c0d1cba1f440b188dd1f851ba613186e8968b022c3c587810f1e1dbc76f8c09181a0ad4117822d001e069c8c190e300ee3904102811d18ee22ec1b08f7e94d32e8403d49d58072022c3c587810f0e408c3c78817215612743b6856d110e3b7c6048c0d056a01445e58c8d1942460c8d490e31fde04647e18e411fce081498484db18ee0bcc7bf839b15663fc2462cc3701a7034c0938039175e022c68a8789108e38949ba8d171a1a18c438f930518da1726153860e824f092465e40d3856a00e42e48b55252a42ac045878f0f0e1e2c3c68789168e1dbc81087810f4a1fb482488471b82049c58e8e2526ea30fc5a28263118a058c4ea8a6916de034c6fc4b6f9f1e437c7c34a69974e3cec7998e0f1c7218c43d482d31e561abc87f49d5a52a0ad45aa803901162d1c3c690490f12211c71293751b822d1413188c50f16209c5348e76918b23747eb8fcf1eee27544628fca94d3370402382630072022c3c4884726ea1e34824878b104e1e1c810878f0ede0ad45aa8b472156127494a8163178639744628a691f9e30b46148e9b17ea3fe2534c1631cba06145b58b6f043229a25e1c26317863e1c7118e749cef3c645d388dd1c72388e1688a68968b00e40458789108e4dd46e0878b0f021e1c810878f0ede0ad45aa8b472156127494a856d153e1c240548163168a39dc7078e231bf3393c72e81851bf139de0b1804715522abc71c8b6f1f0e3f3c6168e5d187a147c74d4b6f82c6061473a8e5d16de39347454e759eee2f147264e399e322ea47268f32968b0e643748b41168a38e47278e4d987a478261fc03901161e2442393751b821e2c3c0878720421e3c3b782b516aa2d1c855849d252a15b479c8fd5200623740c281631d4639747c682630dd21c2472b4c3d80ce085c2d29120963b021c05648c58dba0c62093c5c91b8200e40458789108e1e2c413878f0ede4a542b68b55110e09e44628b1d053e0a9c1518f39187a30fc2da822d26ea003c80191832172395c1028126963b022c3c587810f1e1dbc15a8dc7163a2c842da822f045a003c0d39183217201dc6d78205023a31dc45d83611b9d370601c808b0f12211c5aa88871de238949ba8ef31dda18c438f860f110e09e415388c51b8117261248e751cee1722725c047060e31dc9928027035e417407c45c9846a09243848e7d1b8e0ad47258e0f0bd2172472688dd1e311c2601c811f219a465c3c5856d0f021e9438445c9849239f46e391970b7e27cc183824917522e9c11a807f082215b42e4839918ee094410b814923c240e47358f330fce1e1a73ec47524d539e61608119227d39de13c88c51b8e0a9c725ce4b1e7139d612488871d6d049e5348127066d2f1e01c8bc68fa301fc02b88f72306147217ac07f08fa4d943d08b5d0a2e18f43bc87d110a212b408f9183096201ec02a82f5042139c683c80889cdf0c0c736833681a7047c25880d3033129a6181812914d139b6393860e9ccb030c5c54e5d86ca4ac400a81309cb715b46e14e4d968e40e2725d36b1c6f476c423439b8daa0fc41cd4e258c46122a70fc55721212fbe083812a918b00e423a8bef118a022a70ec44517ed386e1ea917096ab18645aa439984c60e6270cc56d18ed25ce1a4897288af15e422b4e159a2e111c7eb4e138af23bca708c5790b81381687781c7838e1e326fec26305bd37ee30b8ff09bef09246584cd78c2e3fba564cacd15920cda667c5af0c2e1752664c05124d1184634f8610969f2d3c9b54021804e008407c4cc7a0ce224a662c50f19ad28a663f8a2919f1328601c8ca0995f185c2d786d521ad328623d9046991b43bc77f919e97972f2c8774c7784c64eba639c847216e301a620c69d0d3e1d8a61dc24904b6) (ReplayFast.packedGroup 6 0x348c0db84131e5e16bc08f9183219a110c7cf8c0f18163f7c3c787870f161cb447b93650f021e9428a8fe700ea3a4410281851bfe15b46678ff10aae152c2a684d70e3a16226ffc04b0742127406e82f31bfd3cbe6918f9f08c63fb275bceb70f153aee3c3878b1d7320bc3d08781104e485a6ffc1dd03c200944ee4d239a4637fc62b844508f2015c6948e63098a364c3c0884926d6119c6d045198a32133a02fc82f0c3216bc23c841300bd380e423884510921e84412927c9c0306142a54dff9d56348e6918c571a52112402b847924ad348e23c890919ce118c57b9301190933e68668c8495ef186468941b7836e2bdc67c8e01194a28a46a04cf99a8a32ac651c445174f476c9204af7836e106436781b715ee2e9c2228c01976236825d3c44508f234a473184671b252bde75581b7836e3b7c6558d450892492c70141b7974e06dc224805708f2242492b8d289213112423c926a836f06dc6c44783859202a20dbce4115ee2e9c230807f0062015c209811f1fbe40e43c787870f161dbc3c087a500ea06dc05a80b91d223c8c48483d51d8e1e0c7f34ba795ee33f42318c571a26096c30c847926212bde5d38ca31d9237fc57b8d3c974f339c3678d750892492c7164b8d8c3a122257bc44924952bd62248f9e9453111c92546cf815617da320c23f0d9d17de7cf85651452348c32085f71b1120067bf8d85019e11e42098d511d7202142dc8ba70efa208c400851506ca210c3f08ec690032bdc57a8777888e00fc20f849f084215cc2bd81a30b72021402b8479082601dc03c8123023a081c3bb87dd10023b1c2898b8c8eef111c20f849f0b72021402b8479082620cc3b592170eee44e4147877a974f354475c8f7f1b0a11e4209904f07aa42547638d871a5e0d7c0c28a8d246917de06785f70b6f018403f8057088e033c01f847908262e9c81c87870f16465c45c882f107e1e04413857b0ae6127c518897500ee01e434c85b6974f0184544cc0100fe015c223803f08f2104c2f48f1f174e16e40d190ab01161e3c3c3878b0ede20bc3d087670f02209c5448ec7146225d4247810100ee1084147828b0d821664091857b053917de03f8057088e00fc23c84131822304c7f09039232e22e43c3878b0af615cc24f882f107e1e044138a3112ea01dc03c85b794f6485c2fb811d037216dc44887670c9602fc0b585408c8300fc6288cf90c8232dc03f8479082616e4120808b0f1e1e1c3b787a11d8e14541af8ab7192919066288cf91efe3bb43c787870ede095c03f84130bd232dc3208df91d8e32541af88869a4728a47cf856519fa119c02b803f1b162b9603f847908262f0c792808b0b72068c3c787870ede1d9c3d08ec7025e0d7c8ef8e9290b3148406788591efe14840678d8906d3015c223803f08f2104c03f806111724a948cb87870f1615ec2b99021105e1e04518897500ee01e434c836890b33dfc02b8447007e104c6088c131b163bb403f87870f1622e48cb9021105e1e042bd857312ea01dc03c8369891a0d0408e81b910b246fc3b38369017d28a67cf842d15ca28a42238ebb1a4622246c24ebb888e492c7204a2998a232dc120890514512b967cf856519fa111c02b84671b16460c721478386be1e0a2b2cf9f0aca329422380d30156350255bc0c30a6d2ad60d185af0e5a1f343b785db03920e2476346cf86ca3b1a2b2cf9f1e5e02ac23c8565088e034c3ef8823105e1b3c51846db8a2a4b5a2b2c579007e033c2d78413085a2adc6288ab500fe096c069808b0f1e1e1c3c5872d11ee209c2eb85db2442185c36585231c2a33e42b2855921c23dfa367cae50fbe20ac39680d30af2468c75d456584b601fc2bc803f0b5e104c045878f0f0e1e2c3a4872d11ee209c2ed92210d9e1b6c24784ad10a21de42cc81a5834a15921cbc6d5072d3cbe7978f9e999f1b4c6674f2f9e5e3b7a7a0c01504653cbe055842d1e823cbc22380570fbe44942624f419a4631fc79ac44701a53cbe628890501a53c6e1a482108f4f1b7429646bb8fbe20a43d3857904b21aea782c3d510ce4702781cea11f160d9479b4ef387d6429a778d0ad03353bbe1208f268fcf146c0b5807f08fa1f0404480170f0e1e2441f87e7108e15042f592769ddb00dc9814d4d84b63532766cd7504b63b32773c03b1dab0bdc06a4d4d84863532763c1a327513b1612e825b1d8923fe1b288fe9d870bdc80c4ebf848e3972520ca4102612d365a68b49066d3af68248ec097632ec43ef4ebb8fb23542572c2431aa12b8e5728ae3066d3ae66a8823f1efd3ade413842297472e8c6c44d9d88e611c46ce4eb5877204e40ac4a9995323adc1228ec69d5f194c8454ead8d461422755cb45252d3a3e41f93908bfb213445385fc8e0302e409846ef8dde1c025e1d3551785198632b86609cfb0c1c73e4251860e094273ec0471cf908c60988135002a1174118439787e20e5a259c4b309353a2e10c8217066d232e0b388cb257139f6210841f0ada127484c4e77897e1bea1cfc39f02892a6612082571e0107f654c8f7e83f307e40fe833685670c941594e75837207a2663ccc710f939be1b28e3885670c8c1594e3988a61154711c137002a08c26fcc1a3150137de36b83189bdf1b5c8e04dc1a6ea31aa2b0d0ab093e00e4045878b104e108433c87810f0e40843c7876f177e))) (q (q (ReplayFast.packedGroup 6 0x11e420980bf12ea10cc1b18077034627ac763869b0b36083408e8767051e0d94249924c83fb3dfc02f81b7056a06d438e8d89048a02fc877878f0e5a3fb42dc8443048a011c7ef86dd0bb615b425981e9898210aa05fc5b900ae11e4016824521de1e3c3c3878b0ede20bc3c09397146201dc34c859b023a22ec1478361045d017e0558033088e02fc344805f1aa9073e9708420817f00cc223841900ae11e420982b5017e132c06988b9254a465c3c3878b0cf220bc3c08a3121c601dc2cd8599024634bc93840bf80be00cc223805708f2104c15a81b5017e16fc6a888b9254a465c3c3878b0cf220bc3c08a3121c6100403b40bf80be111c6a880d31e49017e05580bf0b7206dc23c82b5039e017c2df846703d23aac6c941e9810a00cc2238057082612140f48847108a21240d18825003620bc3c082e9268e1a6453d405f810a16e40fe805f1d5616e4042844708f2104c11f8485108e211442490b70ffe1e04412882f268e1a642dc808508f237442918369180e090c56f9216847f350c5d88d9480bf02142dc81fd0066111c15a868908f2017c4138849261d017e2908033088e033c6e88421093a08fc02f8d47037e2f346d385590df5017e33c85b9010a00cc22384790826090c30c936b0ade2b8456f830f108e213442288490ffe229c3c0848f00be4de4256859b10a908fe6e884470066108433c85210b720214067847908260cfc6a38b0b161e068c1bd85731a6e14748c791391062211c9a385f1090d07f6128823f03fa364a11fc44700ae4904412823e84a306d4019844708f20ad40f484850c32211c1878825040a386421041fd84c6015c0aa82510ada39e20e7c0bf0b7202142238419036e11e4209827709960d0406981cf03fa40e403085b70f0e1e2c5c18eb8868306dc05f827708ce0d02265c5f71a810d0601984470832015c0db834101a62b9477043418aca362a13bc44700ae362481c90a1047f0c1c0198421083e15b424e86371dfe4a920fec4131b1630446098ebb207102fe05580be839f1b3c76d40bf836e0ad40e7827703fa3aac2dc8085088e11e405f8d6715ce2bac6398484817f033c1a085bf0b7202142238479017e12140f48847108a212411f87db104a20bc84a878127564d1c34c8776817f111c06784790826350c57e8af9047e132c69880bf1b2206142c8835f1d8e1dbc426930e899708fc2dc808500661f1a05fc1a30b720214019844700ae11e420993bb26ea15ec2b98847108a20943ff801b105e2d746e8848f12ea192c26580be83fb16e4042844700ae11e4209867f03fa43bc93187870f1620bc3d08781104e28c434c921715123b6a33fc8011a8109de0e781b704ee3aac0da85b9010a033c23c82b5068216fc6c981e98066111c02b8413090a211c4228849104a20bc3c08dd108424d1c9bc807909461a640918a7b03d249fa1a0c5b9010a111c23c83411ad6359c5738aeb18e64daa1a0c5b9010a111c23c8413068212144238845109242dc41287ff0f0237442918d2306d10d061a08d9486d32c2c5878a7a84ef06d42dc8085088e015c0db80cf08f2104c6c480d324c622e495291970f0e1e2c33c882f0f02209c51889750d32166453d8368839f00cc22382770d1206dc13b81cf0cfe119c29080cf0fa235ac69d8243067d1f4629085b9010a00cc22380cf08f2104c1a08d4716162c3c11f837b1a6e1f1e1b28ec70fba1dbc41387c71ba237fc210437ba3be2e941af837b1b3519fe01984470d12119c067852100ae111c33f8da1010a00cc223841326d60d044238ae715d634ac41288c91ba22ecc210467f808e00cc9be91df02fe119c1eb82ed06f2195c3278e8b0cfe4dac4238849104a1e043e8467fa3be0bb45d280c31b364eec25f8b8b0ada40bc0d680fa8683091c19f42778a4216e40428033088e015c0db80cf08f2104c13b867f24c622e495291970f0e1e2c33c882f0f421e045188975091e01dc34c8599068204744288b85237d19fe20c81b71a82159442c42779e8606d42908447036e033c23c841304ee22e495291970f0e19e44178a3112ea16641b4d1c3068109de2338d8a839f06dc7a7836904ee08d433f85b9010a111c23c841304ce073c69b8d6b06ca3d646cd85531eba4084827882f275225d400a84c9258604c27aec845261d19fe01984470cfe022a7acc51b22d20c721b4cf7f1e9e08d429085b9010a111c0db80cf08f2104c7af8f5d04ce0da46978d4117062e047ac4f5f836e073c13bc46704ed34be20c86ce86d334bc1b48e5e9ebb16e4042844708f2104c6c58c1118263a4c7acd0ef150222e48cb8787035219e428e87a09e9f08d42908447036e033c069833f1b112ece2ba856f0a39073e02380c326fa477c0a580a307ae0de432784bf01f20c0c0e7433f8b720214019844708f2104c30c8bb326d615d42b78847109a211485b87db104a2324453882f180e4eac6e8869712ea1adc247833e9e87111c0698d8898e7211c4228849104a1e0453d44838c321b7463984829e5f015c4579251098937fe2bd85730a390dee763837b26e9348e1238c06999f1b3c76441b7815606da259c42d120a3e7a0dbcd23036e362219ec0cb09650bd619e82f4836f348c0db8cfc970f061405441b79a4610b40db8905170d06de69181b70e3b11847cf41b79a463904016805700fe) (ReplayFast.packedGroup 6 0x360430c85af00fe08fc6789277108e1e241b4846119de0bd49664369847e0b0666f860701a5073e0e7806700ee43942df846d00ce18642d7847320b2136c2a984430882152424385970e1a17f20e7c077002617a4160836918ae16bc24988451b32120c2508847104a1fe40968d751ba2073c6c9849d1d821802241cd99092621144238825216e16bc25f8483094312841f98d2c894316bc2088aa51a69120e54191df05da084c24184a1039f16fc2258033039d120e60192eb1c2234f2160c5e906d20b0223cccc519a90b0603f85e9047e12a442388450f124a24655848300ce16fc25f847902aa275413182c11c962294596843e8953186493b8d0c8943353469e44938c3249dc9b5844b1ae5120e044800900724b3c672850f19c511e6952808d04ba3342226c44b01a501de02f8fc300ee33f21b4c04900ce0da220bc787254910063e1807a86f7019c541821704320dea1f9d021154a005c8e743eba042091c737909487cb030c1ba853680ef01dc6c4437ba3c21e0a19ec2c511b901de033807721ca0cf482c407780ce004c2f4807700920da6260844f085610fc99a916f202600a419781c511b90cfe227806700924e1a03bc01300ee00b4044833f0f0d0d061318b90867f01fc2d78fdf1fce3e7c208936480ef01dc01685af01121e1c8108341097e2a0c2d785bf0bd2052c8ef833f05da1cc42ac82131fce18d420789c513721c3c5b18fa480ef00b404480770ab237ea1a0cfe71736104400b91cf1d010cfe541814b23be14cc17686cb04264d5486b433d8886034c7cf40778f1e1cb43c385af00ee3a447f38f9f08222a9203bc4bf1506052c8ef853305da1b2c1098f9f0b822d8c12d85da8027017c03b84730c32004c19e8c7d2602313a19ec01300be01dc11f8d80834b4ad481c40138026019c87281a4836f002455d41a5836e01dc0d2801285eb002404441a58c32113c0d28c8324ee0bd428784611901069622781a518aa1184629850f23560bd6033843f0b2e4c5c264861908e6213442288a7107e17fc60a853c836f019c00990e5036d09de16788dc836f06dc03b801300ce1864239844f262e10fc2648597047e349c93b884d108a229c41f85ff04f223740b1939108c2349211fce37235506de0098077023e019c227843f0b2e18648d5884d109e1f14453819b182a17fa0d2c61908e64c0203bce4119fa017c7e18d89034a019c00990e50832017c6068fe700ee3f7a0d2c461002502de8f888dc811f1a3c3334077a19a1e2c3d293810f1a41243c3807f0b5e4d948b291c1082e004420a84a70d9a460c3bc88370899004e02f80130c3201dc0478c4d18f6337c86680670f12211c93b936b23ee3392047cc8519e618640338c5701a643342218789024a25e203bc0771c5a01dc02f8f9500ee004c30c84731aea43343c48847090e49dc22186fd1f5901de009861908e616bc2df82b50822112c01980d31802121c6948b071a8a211c424811f104a1e0403b8dd10842002c25484a10ada15bc3ff861908e6121c4248781108e01f485b808f157e1adc11a8c06811f131402a811f00f612c49c082f48027017c0db80b7009a3e7c67e8d8900662d8c20880670b5e17a403f80d30026110c3438521266a10fc7208c09181a3b7c7f380290b2e047c866825b08fa02d43c787870f161d2404788430e5a2d743d281a50c2e145c2ed833d01ae12a437141b79f2624140db40b799fa02dc6c4415185e60fca05bc0b71f3e004e01685af01a61a1c7208fdf1fce047c00940b79f3e16bc20880d308861a1c98b8e411fce137c08f90cd08fa1e3450687ed1d2202dc7bf826302a23c8c12488fd211e09da05bc0d30d0e3f9c08f90cd0f0e01fc2d7841108fa1e843c687ed033e0f8c28b8a0d1d221e2c3d28b5d0f1e1cb40338443087e165c98b84df18163034604802d04ba32bc7f8855907d60f9419f8015016e08fc20d80dd070246cc791423f904e019c541808f0846176c401861509521b2c32587650f461abc0f3823e867f035c06a841b071e176a19ec02d023e09742bc8ee7002a3b0a009c4a50822004c4fc4277924209dc039819a84ef110c98b806702c602a4162892100e6139c47e425189b20cf211fc51f066e0a8c05441b79afa034c7c9405f8156017a05fcabb1089017e02f81b708f2104c05f846119fa315c682846300fe2bdc68991ab0b5e2d4c4229369203a326c686932119b107a62318d12824f049c04640bf80be02fc62b8eab19cd02fe67e805f815602fc48481e908c607a405f844900be06dc23c841308c2121442388450ff242dc41793470d3216646d08b031b262aec69a823f1ad2052491a8d9907aa355211fc6190b5e1b7424185290baa14b412c85110a2619e441c41fd818605720f4c0bf0892017c23c926b1ae902fe791805f017e04be2318f9e817f017c0db80bf03d2333c6c48bc31fda00b42dc808500ae11e4209933b0f1e1e1c3b787a108c204bc1ea85151fce4c84748412f810a3b6c0d18ec70ece0d7c05a812f0a6e3a320f4cd890e3a3fb401685b9010a11e4209933b0f0e1e840f48fdf0982145436f41e99f360f5428a8f9d26423a0205fc05f036e3dfc0fe8ccf1b123fb415a80cf048a43bc3c7876f278202fc221802d00923b7c55a856d03d102fe12290ef0f161e043c3882f0f1e1dbc016808500ae)) (q (ReplayFast.packedGroup 6 0x2de412582b506560c8410d8aa1041601164ec8093125100ae01584a9163e2c742598b05039e0da417a847505de0bc428e8147029a120c027805115222b3c5558029008a010c04b8aad02ae2a6a241d02305da0bc4241809a8a3b12cc5b54369862e2d9454a846516b61ea4225836885eb073c58284b30f7a211443382f5062e2daa17acc1d16d6051c0a6846508ea147417a8b2f261e2a4217ac55505ea40ac55645558f5212943d38aaa8a3b0cac1948321065a2d345f087a9159d073e58284b3039e2daa259c51d160a059c23a8081186a12cc05c85650a2a46dc95c80110f6a4084425845f10ce1554244456588ea159481191ed157915963be8abd00a2047c97c846517a912ce2598c348ac31fe423a80810a2a12243ff85558b8614a2259c4b3167214f454844b382ce11d40208555157a145425987bd10ce066c2938119093a2dd22aacc1d0a7b11d40b3900f204621143ca87f900a2020428a91b7091214a400b85c30ffd14762348b04899721148d544b3a046408446544ad8e8a0672254c02b08d602b2249c2450ac5120e0b1814486d300cc58d8b25260a3db402088470232209454e8b7485eb0bb4178816302ce05145ad423f847e026a170c849260908fe81188452609055e2df86630caa0bac0da82f704b215e42c989ee829f1e24412878522b500ae5dc802b029e055c614936d047e124c2248bf6847f08fc02490d9009e0b8454782f515622a842378485108e2114933882f159e12b421942e1847e012486c804f160a012417582f1005a130407b811922f908fe5fb82e100be015c11f8b0115ba2c4c26282a70efa1e04417884909664d1c45786230b2e18549428b16847f11bc925823e85c32a3c5488ab108de0b020abc14f00562ee4170815706d2120c26584a91d562a3a265caf1166645fc2658bec8953328c582448386d22ab45768b2f24962f3a1b4ce1d155a11245e74157a5e612a417782f100ce00a4026836917b6055c57d8a8f0f522b720abcbdb05de0bc40338029009a120c0ab82670a3a2a4459c92a524d6465c3c68453057215b4824862f0a6f179c36585288a3b1c248bf8abc89530bbc178806700520134979836909522ab45768b2f219a047c160878d08e61fb45f1819b054e279a254c2ef05e2019c014804d08ce055c0698b0482af0cb4190812b05da2c345678b490e12047c13189dd02ae2f245b888ff17590da65628bd7167a2c041b4870904ce30ba170c14f00562ee417084a9155a2f5c57690390f12211c28e8bcf00ce47dc5eb806705de0bc4014804716fe2ab417691df16b640e43c488470f0e40843c7876f00fe0264242845308e62f8c153846711ba2e5c5f081630482397471290311b562eec5f281eb0e3205542aa871f136d1476556851788de139e22484848997139c23384ca89cf113477d80d289972fec6518ace89530b84582848308ce30d2170cb0517b612a4195832906420cb4564841105c20bb42258c1d1d564a9493588b9232e1e343c4845308e612742b687ed2092211c294848b0d9618542658bf3150a2fec44385e716be2e6411a826b0ac22ef2265c6cb05d6019c26582a711ba058c0cd819d02320f8c07a8c2905da0bac443815d076609ac61a44cb8cc60cac9008c328953004c2548bd5157a113457d44a985da12a45568bd715da2f8c81c88870f1a2d6c8248515257e4b5c36586dd17ca2eec318840309631c7c2ab876089532c14241d2f301a50da6562844d1601053e0558bb880572ee40a780ab06520cb429a819105de0bc45b58483151e12a417a836900ce00ac01444a98a3605ac0418471054e23745508ab1082612a4307870d0a8221d43c487b30ffe0234113831c89531854317848916562b3a241cb05017b146c0b58471005a1f9c3e08017017a02ec81c87870f1a1e24810883f0ed21fb4423831d1426150435f819d26ea49dc1de873f0e2a112446f885f09a10da656a87e7151d0bd656a805f1561053e5dc814f183a0bd49ba88471092213c3c487f900fa1e043e284830952145c0558add005e047c262902b096247040cf805702c60e3c3658af106d22ba2241cbb9029e307417a9375108e1e24238848309962b3c273851781562a3a273d2a508c62ab2265c7890a1e2a8490a800901564cec54744839772053c60e82f526ea211441788470a1e11c4195832906420cb49358483099602ac5788413242a2b8a265c0ab09672bc4586805f268e2c4c256c597250d120e17782f100ce00a40208b0485eb0bbc17882f509261124225848305d60bc45e780490982118c33e80f917f62bc40a49039177a3af43c6448380ce00a402492f285eb02ac5828443029e11c417682f10906058409e816309521e1c3c6883f0fda124c22482f48953433481c8a908943455c43a44838906124e195832906420cb45644483888611c481c84490f0e1e3441f87ed2092470436582f502c62fdc1b4c2ed05d6237416282cb07650bd69c8902b09924c5c599414f85da0bc48ef8317028a053c0b18b0516820cac1948321065a00d4044878d0fda066c08f8ac8858300d4940423f952249ac56e41cf829e0c5a0dbc0f3069e03e203bc2451c35004e02f801300ee073c17a8d810c3211cc2d782c1047e1184677901d0912334c423884526421e2464981b701110b06160844d1f290bd60e7807700be) (q (ReplayFast.packedGroup 6 0x478c1f182eb07fa245419a8e8a922b0ff41a791e307c6245419acc21178a1a7419a86a302322b242828557185a223c5068c3908d62c2248ac34f06263584175905b035a245403281f4922b04ec1a7831301c2431c0a18a8505d6245482d4a7d933e24ac355907d1e351656483859515ea3e5248ad0c705a62a243ac874f09ea153c48c8a7d1d363ccc6f5836502ce2452544c34f1ac20c4c07580e1225a06b40f38733218e077c0da82b5015a11ac232858b005219440278a89120e3a0c7da8fa91f3e15846ea4a89933e2684529892a950b0f443854a7f85961144056912d1506237482d82fc94fb153c48c8f869353126c36486668d3f1a7c1e986e8930b0f3c35081ff0dd11c2e0a1818c8873159c38584390b511e46074812a819b0c4c32980cc8ebb26ec4c2838b12991c2e0fd875c82770d3c1e6813b0e1635823aec20103e916564838ce682770f341a79315080e26a42ca879111a20de4330875d0275294e78d866b14a51d762ab82dd0eba13d42a44a7b8c323ff2529d07d0d4929462e88f8a949f26744d089450ba230e24d4c70b218d165652783cd21e2165248cc919135214e44db4a4f869e0f34189870b8c9e0de209dc3cd0e16065409d80650052011c095470b835a1c2a073cadb01cd07d6075937683e307d40f842b183e6029c1584a4d8d7a201c46d84a905024a6a517c1710a1e11d43ca884710ea027c9c78488944b1b4c8e04a2380a24cca3cec79d26e52836882903893df11d413f92ca8ac311d40b391b70136005c3ca9023108a15820f8c1f100511a9e33686a693cf16d499449d988220f524e9c4a5255d1a4634881e293a3415414b49cf8af23ea222bc03f08ad208614889d3139e17bc4e842fba13a0bea40dc33b10420e0440d82fa91c322b447049d59f1e3a941b28f3a92fb07042e0432b865621c24bdc4750c024c124b8d21d24ba4a5a469c5911742234a4b7c82524f11f9e01c87e689974b3c2654943a0f64a92494c05d11711c7602b871c9213219c8b24905848644d2480c2ab0151207e3a2838507ee207c9ae48ff8d721b8496a837091f707ac15b906891ef402c7098fb891bf1cfc53b439391be0e1c1c9898a91bf25bc1c5897a91970e4c1c58a229193352c69c438d87060e441c68a2e8d9f1b7c52686cf14a122ee221937491734dd492e91a8914b46a492e927690b300c4105903a90ab082c2e0478582d61e1236fc70d0dbd1afe39e86be9077188c66b483988262e2241bc413231d1bce11b86f28eef16043bb451d86ae1472401c0c323e512a61e384a8900318cc64647e186924d6a1b5c2e506d51f760418daa8c0711f43014309a1e60c223e8c18521f11f2e0b387c28f8f030c0a391948f8711d40289261261d1ebe23f808120461e8400891a88f0b47e408f90fa8bff18642ff477d882623da300c8470c0221123bbc1af0b4215aa3b4cbcb09151d962439251233d1d8642391aa8eaf00cc3c0882722b2496a38ec46f08923b3a362c255154d0df6362837c8e330f743954709849a095477446fb8d9e2934371c6cf0dc51b7e37d8a4d0d9e1b7a37dc73b0e7e1cdc52942b187b60ac2371c74514fd1b3e3a3873d0d9d1b7e39d8735149d1b3e3a18a7c8d7f1cd452446b780723adc04544238072458c21146898f0e408c8d44687a2ca47bc438800122c119fe83d90cc81a300bc068467d823e46ba331c0990159195608280ae8c6f0ad41ac462580be3b5a30bd01f0465181e81192ec8c031ecc81188ca8bfb1e848af45f78b5e186c312454d830a1532154c6270912211c3fc90b7055116de31780b28b3702ac08245998c421f2a2b2c1fb0ad216a22b1c16724391556046878f0f1a1cb482490e90bb514763ab908089d3250c274896f070625c2274c38d070e25f2259c047060e078a254c6bd06dd0da62248ba6865b126408780cc86571ee43f08e2286534a0c9a3432180ce10fa18bd01f13d50bc69868621108e28943ed800710750bbe23a900c857712fc07a427388964c3492e9040827b08ec2b140458f5e0afa015c02b008a43d2052c06723ed025e856819c812700f473184a508a64ada048c46f2555011609e846500560ad4194832105da02c41b48093062e011454a8aad020a09cc2038aab0952025a022c02b08ca04f415a80b106d2024c18b84b3046a0c84195821b0652082c0488273080e025c0528b5907da011204bc2b506520c842038b9307da025a048c02b08ca04f415a80b106d2024c04883170966082c97882eb05e204145f0832d0c4e4554078830f09d22f3c27d9316814b00ac232813d056a02c41b4809301220c5c259820b25e20c84195821b06520bbc17884070a3a00a403380a5124624a45de82bb061d14761768365124d12ce15a832906420bb45bf8b51020a09cc2038b7d09522de21b4c02b056a0da4058448388de12121b4c46b06d10cb6196832102560cac15a821b16fe2ab4597820b11f50da6190832b00560ad409e821b08ca0bbc19682f1020a2f845bf8aad0c4e093c1058031061e2f3c0338029008204ac597811f120104f6232802b056a0cac19082ef05d6010c24190d90162028c1b482b506520c8420382ed05e209c40498105172e04f45dd8b5b09530fb45514483808600ac15a832b06420bbc175826d06d308840ed42f588923cba0e7c2b50161055e22484c4812f) (ReplayFast.packedGroup 6 0x59c48f41bf911e03341d483ab07fa03ac18380e1069e1c5c0f881bf0b811c5e066839d07fa0eac0758359156e086c21583070a720d3c08c82eb0cda216c058859b0e2e3e7c7a586271339223e06683ab07fa03ac10d842b069e0bac4d6899b10b713bc2ca843b262e10f435080b107f20fba38bc7090162166c7da4709815617047da8df11fda3a84689803f02ce23221acc54f07fa033418383590a720ea41d583ad0e121c5c6d08da50da626ea38bc4031abe36842e0824f12991c261fe80eb019a0c1c10d842b06b214e43848d3d25d635da384c53906b203341fe830725c106fe4a581bf125d153e06683fd060e0d642a78539073a046447087091dd2365401f859b1bce2adc7f089151d311c264708717019a0ff418383590a9e14e41d4885b0b3612ac6a18c53007e223c6ae87090416276a447c4031b2e3614311844b0f55216e38b80cd07fa0c1c10d854f0a720ea408c80b10806245c502885b111d245e2a78fdf11c2153c2258d0490b7216c50248e184360ff4075842b0a9e3ea238bc21b07fa03ac21580cd060e0d642a78539073a1c5c55b88e11f56273c76548e18232166c4708ee91fc23a646f3803f122b059c68388c988ea2322470c1190af23b6c7308dbd08ea059c65380331193112c66447179b2a35c42bc8d428d8b0fe47b3466d8eb618ea2e6c8bf100e12a21acc34f02561b1410d8539019a0ea41d580eb060e12ac1ac842b128a2534989894689570b5c10e4359843603ac21580cd060e1b1429c83a907560eb41ac82dd0b822514496894c86b3086c06680cf0d8a0d641d483ab073a0eb41bf834f011a254c4a2894d12aa251c4a088e912421e1c336841b0b9a1ae41a489510d521d4445f88c112ae201c46d88530e6a0f1c2548717251e0f5425546c5810e14e406683fd01d60c1c4708baf04b6092446486c491c3021c16b86c491930ea41fc85c10eba2ea43744359819a0d643c8c4031161086e10d84ff0f21216e121885b006232e242dc25b0486354c65c8f3101563c7c42d8dc4911f329c7748eeb1d6609246a1846501563b2c76d8dbd0066216e31187648f2303341a7812b060e0b5c1d483ab129626b449781bf0b81086e3c880cd09fe0ea41d5834f10b6170409580e1129626b40df892f03e307c410d485b819a0d3c183812a8f230d3c075812a8ecb11d43b247098e1236541278d428eb32e8c6ba46c58d8a23222a7c469016603341d683ab075214e42a7834f09fe04ac230839d23be11a42a9864d07f202b416e82cb015223740328595149e1ba22a7c0cd07560eb41a7853301da04aa29cc0cd075a0ea42f382dd080d10e685a855a880f11ac059413b8896289a066c34f019a04ec1978406827704ec06680b287d72384315438b9312271c1c58952858719bc33a89c6827711a409d41e586924bf20adc099016104ee066840b069e033411081e523c6216c0ad846507a204ec34f80cd07c60fac161854f09b613cc2ca899885871194235811905850fae27f84ef0eb202c446e8595132a268c4cf892b122e14e44cb42c385860cd608280b085fb260c53e89b482b703a40ad42c39ed63eb47d4888f1f6907961a780cd080d04ee066834f079e101a066c1e5069e216c0668439058613cc09d91e305d604ac05681f508d211ac23282fd0d4207ec2b481b30d3e416c186870713510bf6220845083cb0d3c42d80cd0872039c16184f3066a1e448f183e302320bac16580a905a60b74055816305fa0f440c8812b21d615248a981f520b607940d685330bce06643df87bd0f121f6c48a8d351ad235546d08d9307d6368a48aca99011920861228bbe8c9b0f440c844398276193416b82c309e6216c06683350f220d3c16982cb05ba04ac6e18425122a2a142a5843908a21834035869f1041245616182d70c9a0b4c6e18425003a216c06682eb015629fa410c4f3150a246474d8f331bd6400c0b388208c9b0b0c27983350f220d3c1758d6126b2193416e891500d60194056846508a1245634f905b0a92245417e8919200903361a780e1019929f61c5894a84f701ac13d4a518e8226d24eacfcf00be400a3c8c34f0f21216e09d83fd01c203a40a1475d835a077a19ac4ff05870b7419a868f23c6216c16180eb085603a4345813b05ae0b4c2e085e713aa24b44dc894d0eba29444dd492d925a25544a389510b9a4c4a496c1bf126a24b42e7931293ab24ac4cd81bf1289216e19a830d07fb0d3c0954335a18e0cd41a783fd0626118409d80e101d6358442d8595225a1a7c4ea4a5398ae112c6c449d5859611a430780ad266a019c0fa485b85a60b2c234897f128a256c4f98a8887fb119c19ac33507f914e61a481030a72216a4e8c1eb14a524564d889b50e6e26da1fec34f05ae4c541e783d302760c4c86382fd26c603ac6b082b521022454235846504ca183c0da83fd0b2a4cd40ef9075087613bc4c189d5136220ec7814915869e420416b9315079e0f4c1dd813b0626431c17e936307c6046448a8a7d056a0f8c16989d11d2e3e0c1b28f2a93a329f40cf87bf0ff21ecc4e88c9b141a34d24e8d16713a227044e48737257d274634a8a8f126a25444b3891d03d60d24112816702ca2742547c741257d2a261128d5494fb261c4c4873b1319245668b8a0d1b490ff64ce892b12b6267c4d181eb0e7629f219ac34f1ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ba062c0c5008e055418384b901f10e3e22580510eae1e5c97a438980d6169421f436f93d243da022c0450de50d662da82471b6d0d2636e89de85c718b4472411585c60f043fa811485f30d5c84041158cee0e3c17c4109822a4b9a066c10901990b962398b8c858703cc07b830702b90af62d7848110850ade12381a30af216d43ef8457208a20ac1c489e6855f143c4ef42978aae1bd2130c6df0df6295a12fc44f064108968c8901f22d5086e016808b1dfe2e3a10ac44b2661080e44688410afd079680f92f4837f00ac60541758fde1f6c8a24103889600cc02884750b9e121c9458765266221140f58347204623ec04d87cf01d70f2407e87fc81c3112c3b240cd869e0334075812b060e03840df80b281c3033407081e50596100c08183a907560e741f1811902ea283466140e185ba033408180e107560eb40de41e5819a0eb41ce83ab075203ac0708103069e04ac18381e505ba06f20f2c2cb080606fc0ba8d58839319ac4b941bd936629444d841759296260c1128960820703ac08181d50955040e081834f02ea0f1a081c103019a0eac0de8923039213fc4ad41c9819a0eb41d5896b073a256435c80e112d219ac0ba837f069e0af445f88c1100e21cc0e482b5081a0eec1e9836f12da08f439a86e0839313e406683ab12ba03844b483ad12d619ac15e88c110e6214c46387d5117e418c1a48695073a256435c82e502ea03ac347837f069e072410a8211036a04ac27780cf12be12343bc84af0aba10642238593110a16fc48986e1055e1cd44b641c9875a0eac4b581e703da1a7c4b2896d0d421cd436286e8837b040c0ba84f901c203341d483ab073a0eb41a7837f037a10341dd83d303ca0adc49b8939124e24ec0e4866b149a20120f2cf670392271c4c48937044a41ac0f5880d0fd6056c14b41c9839224e439a893a839307244c589a71396089416185cd057907263358735131a0af491d906a837b0dfc15a83f905ba07940de89c71316269c49c82c303d6072445f82bc839308941e288070fca086c25482990d6607244e541bd8ba2080c4d288ed11d6262449b82c30d720f14112906b03d6203440787eb0fc6236414c825f04c21b942fa85ed037a148c2fe42038e820d64493906b25aa080a1acc3590fc107964e089c3126a079415e83598cd622fc46388c1100e22b4439906b130e1d042e883590dc218ac35981c98bd21caa081c17501c203341d483ab073a0eb41bf834f12a625544a089210d2a0d241e3893d03920b744a883fd020622fa0e4c3c7127a24844a0895512a610341e989570e6a3d9c52681c8878f0f3c165840c8207236c1729061078a07ac4ab87fd09de0abc4a4810312210b361e782cd08190af61a486a8855f0f4c2a283110c9a0f9409541e58cde19ac5324175819a0dfc1d5873308060fec3ad83ad073a0ea407084f90ea60d640f289c112a227144e186b902ea22fc1e84175878e1a54172880711b6086c94993490e2a259c09685350bd21934157891d03ce07cc0ba893506921ff20f2c0cd06fe0eb41ce83ab0752038427c87330eb61d4c1ac81e512a625544ab866b0d720f1c15e88bf11b61c5483085ef127a26144a742bd8d4a254a0f2c1e5019a0dfc1d6839d07560ea407084f90e661d6c3a983590406271c4d389cb0586201435e83c7100e236c10d871512d617bc4c289be84071ae42e886e1058619ac4d241e5819a0dfc1d6839d07560ea407084f90e661d6c3a9835911aa233c46b88c3100e22b410183fd03ca1ae43f0821b12d2261415e41e5819a1ccc27c80e107560eb44e381e5134d0af615e87e10ba226f44e485ef0c550ff64a987e112a9080e46788db05d60d3c066837f075a0e741d583a901c213e439983fb0eb61d4c1ac83fd0406255c49083c7251e405c2f7894e87fb24e44e59017078e1af438a85ef137d080e46788db100e03341bf83ad073a0eac1d480e109f21ccc3ad875306b20ff449d8203078e4a3c4c285ef12650ff646788db05d60d3c066837f075a0e741d583a901c213e439983fb0eb61d4c1ac901707fa26f44e483c70bde4a3a1fec8d511860f4633586a486b325044c3898b131a26044c485d10d6a0b0c48586e0840724ec1018922843708941e2836e8407089425441c9917e1aaa070c50101c103b61e9831081c3033407583fd01c20c1c07681bf88d6119420740ed815a02cc34e83f905961ba403280a881c30bac06683ad073a0eac075868f0a060ff418381bf09ea038434e83a907a22a14374931700ca029c076894b1332072420180ab05ae41c410181b1156e19340d586670a921c8c1ac805f043607c42318449136a34743698d1886b3260c4b089af044a17c478e421b80be07c4224844519d507c67718eef1b19072605984650b2903b606683ab07fa0eb407685331fbe03341ce83ab07fa038454280a705e604641f183a901d615b418383ad01da14cc0b1850309ea4c5c0e4868f037e086c0f88791080d086e10d84491296329c1218cb8843726842e8894483e3341c796844912fe2514112895a839333bc7698f170062068c0cc87bf0f121f2481c81c91afe090c23584650b363eaa0dfc51d136103ae07580ed07f903ae44780cd073a0ff41d580eb06b22adc2a7821b08560c1c0708539075a04640df840301562a144fa870911ee17042bc86d31d06) (ReplayFast.packedGroup 6 0x1db20f7c46f0826112402b85170e8600c4423884510921c744178781024604749a380790d32081c0f7857d0d5618642488413010a0b9c147457d8d321f6c2488577810a0b9c1e444919df202ac6e341ef9be202ac7b1416f8b8211bc7fd8d05089205bc6f28491090905be6828ffb0b8200c42f580ab1eb505b628b88452046409c417934703de1a64224846f255221243c088470ff249640b6816f00ba22e404084130062496c173820d237515c6717926d1d0910be153857c84fb1a6434d842e849f1f6c85b824f034616d45e082392062485495887670ae215dc366827d0a22474a267c18519c91246224805d117200c4040846f082621144249023105e0b9c3c0902700b248949a392a924b61a640f7820d0f46225443284cf0c8e12443be859c85030a0490747cf80be34622dec5bd0ffd0a16222805700661c749a38079050a10823d5c833229503ae02e936b0c322114945902301d648723c8c84520461e423cfc40708d6315c2248517108a20bc9a385970f3e368c3179287212e347a3cfc517108a408c02f8d1f0f23480c6aa476d888a4a5c01f939a898b00cc02b844508de211c4228849104a20bc3c08dd108424aa49bc84c50af61db21f6c3ed1bbd1dee8d68b268ef306cc01447438a2e49443a1477588d6316a3b9c46b1ac5157e22280570e3a4d1c03c81230abe07b4445862124e11d9e041923c8ecb0914046476180fe0abc9b485c324ed1d6e31186488df74a243c4876082eb093c0ba4359a20e0d62360c39f027d1ae6064930a8a5714ac20e46a186be3f3205fc0bf26d505f623a817c8ce7480c92e936a8c234534895417d919a49740be460994824ac222dc45b1b9917662cb911a8afb1a84308414f9062053c41a40d18062211c4228849104a1e04210841f00f206e406843298e9a1b0a075c32903de11241878765068e03aa28cc71f0afd123e2378449082622bc19493a717e20c3c42388451092157c2ba887f242a20bc3c0888d1126123c95485310c7a218c07f8518892b478428142038abe080c51e43d1a74e40445f843c98346090c2da852f20610a3e3ed90b7048627ac763883706b20a3c3608808853311bc224841326d616bc701407188de112403893a717e20ca442288490cf2157c0f6882f0f0215f444589750a62220c07f86fa851b188c36990ed0911026e0288475010200c49988765090e4a2c103820d108e211485b87db2046026c07e83c90ef61e7c3f482990346090c2da92b10bb2175c35c86730ae218f420a801b092a4852144c3d10ea64c9211bc05108ea211442490230f02027404d925b233e0a3414480fd22210116140820b046e0112174c0c3009200a2173c2e705d21d9a1eec3dd0c1241423a9c1f720e51d4614892de82d3059c0b4905681bb145445b40d981ba001406c474f80ba11ec8db800523491d2e92182e4868b1d1c1a2420183f6080401447438892216207cc0f909f603c2138c27123ad13e60b884f88e7f11bc94b924508651cf67e98df1200224a47f640e18066038239ad37513b22112392c3d306ae1d3c20441f383e6183238bcc9d1a0e25ec63747098e1211142258cf08e131c247e04715a126183a158c2b103bd1a7634e8eac8e13111c67d46fba0c61d2a379cb3b1a250ef61de88fe8dd30c9c3eb43f78eea0fda353c3bd103d00ee01d86a68a6300cc29843918722232a34ac73f0d291b9601c84208dc7154c84846e180822822158c2c905611b1622992168d7b0ba461f46b598821dca358c0831eb11aae30c8b528d53026458e46a784ae3b0a352c06511891a8e1248e5c8d2b1854371468d805e4dfa345c2451bf11a261228a8088531a3421443ad875a4132342c3cf16a90f360a381490296102434283cd151919de7668fb48cdf3ed43118f9e85b30f7c82842cd85b20d4c16686128cd73edc78782911ba9190e0b890248c03170c9b445fd8f661f6c75f45f586ca08c22f8cb1d1b4917be3ca896f0f2d05f6310817c81d703ac3e782108bdb0c9c85745eb8c4e215418745878a9234a42c384671b2636246ba87a918ad152658485871aea2c142b68c57006617ac2f68d8908424eec4138d99109206ac98593050916121428b8d1f08e636046d184db0e46183c2a482a70aae357c3148da48bdb161c5298d748bd7161c6ba8a530ada161c30a8c571aea00cc6ba87ab1b111736019844b277516ae392860e8b2727646aa457f8a0241cc30544bd897a469a2aece6d0b55153e34490cc8637157c3f98819063621f216cc35305b21d421a2c3450d4e41fc29c41758b6a05d229cc3bf07ed147635885e689a74ba4046431f8d360c7c43184d28a07472c05441ff8d4207fc19b45018c1607fc30744f18e3e18c48a984f10ec513e62878475010228bc96685ed0bd6027c997854089730cdc745905f03f6076a1fec4750c0212221fdc3fd07f512ae2b68800895329b453787431489115e4fd90bb259510ee35186a1087510fe53a8a770e86292a1fec3fd13fe1cd44fe43fd8e7a1ce450b43fb943628043a18a1887a309bc25943c78c4e11d413f8486857f112c1e3417582ea0afa1e3c033245d0c4e34583128783236c83187150c86134211fc475047d0eee90a8f008757143c98d41e58b5e11d41248291117a001c00081e524190e3e2249118862f0a4497a838f062d0ea606181470082)) (q (ReplayFast.packedGroup 6 0x20bc3c092a902ae1324694816d1aea118c6d082031abe0a9c6aa80850b6a4b343b38d991a6a06143238a868407145c2f481b5040635520b6c51710921e04422882f108e20940b685bf07a107b602280710122364a075cba111a1024614182b503da03ac11c85e9036a119402e856108de1654242823f108e21144248163104a20bc3c080911d06339c93684c4812302441428c8524da326a141c15b047308e423282b50bd206d42378595090a211c4228849104a20bc3c080ab1baa0a14636423988ca16540f680eb08de12142f481b5053208e47a58ce70407189c101423988de12142df823905050a662df8f0f020a371a11cc41308de121442392150a22144c2da8767108a20bc3ed90b70c4e0aa45e08239047a15d429187bb000e0004958822d08660f149a986990636202a141c8490f0221144178847104a04141428c628407104c2378847242a16d485b8bc1047208f436c8523108a20bc42388250fb64d1c6e8820283db03ac0f68465036a306c60f8fa905060ad47958d05088a11bc019823709090a0e7d484451eb6189c1e38299061e017445c85e908de4a2c2438847108a2094811882f1dee3c2c7068059260e4b04141803d25b6331c9d3430f8c4e3bda14cc46f090e21148118563243a1f1c73442818066123a0f6c46501d616fc6f2859b1f5103ae23280eb05ea11ac7da8445012225c44bd8e5502c649b475040eb81d611ac6f8416da52e21243c08845105e211c412844500ae0a140198dd1268e108403c84a30b3d03ae23280ab08d604147da4071808a05b403880eb1a3e368c3c891aa81d711940f6805d061e158414091ab108a408c90e81630c3216bc237884d114e1a5c04088490f0201742b0829924da03ac67384c582ae38b2075c09101d6321214ccc9b1d062da414c42819f6e0a04751809112e2395c0b190f0861f3ea47fe84450ce63caa0f6c46f082637cc6f28dd516421aac04892971b5e211c42288490ff22094417878103da31b20f7c803066d07b622280571ba24be424e811910c21b8458c8db50d8a40ca038c16d008a01c4366804502da01c46d18d751a3e1e4494b407188ca01c42358fb5088a1cf2038c07103da11ac0f742819f6e37cc222809112f6395c0a38ea283df31bc6748971088a02440b1871724da321a0f6cd0500e314d40da844900ae07b428b807110921e040ab846b03de375a0f6c535036a01c47d4416d850201140b681ed1b46017c6cc850f1abe166442388371aa90a06022816d1b2607b626281ed08ca16fc2098281061e46ac2b8884519ca0f54659430f88de104c688850f198233ac90a9342850316fc237841300ae145c423884510921fe43ed878102ae15f430c85af00be15c41408ec107aa4b34001871d061e04641028e0714563bf2140cf491c560aa47c38f0d04da0a022bec51710921e04422882f108e20942df81b508de104c1e88fb10a1e485478943d18bd604120f6c4c503da02ac1e884631ec640042cc850f108e20dc79b43d183da118c80441ed898a07b41e88ce7252e343442289d919790f4628b884508d60f422afc03327750f4620985711f5e0f5478841ed9a2a06d42be8517108a20bc9a388490f02211c3fc81b522ca470433a8fb7006607b42af85cc83db00cc224846f061e07b41e8457d80e23ec2262c465098a0bd62358ffa82db0114237841302da15f439f8da30c32004c3558d5f1a6a0aa46b493211a520bd462b473f808a05b46c9457d8afa01140b686cd88c63682323d321237915f6022816d1aea01140b68d9308de104c0489297108e21348688da31a52017c6af8d550c4216e456087671ad24c8469a416d82da16fc232857d0c8e1b340828ce68d9b11bc209805f198233ac2da8091252e322442388790ece327a323c46502da13162df84c48afb11940b685bf036a015c2628517108e21144248825105e1e040ab857d020a15c42f5457d88de104c7db8e2d0d5621e474144c59ffa15c47d442819bc60a042b681a1096505b60b6828f88d611947da416d8a6a06d4038846b098901c694b88490f0221144178847104a1114019816f00e2374421084a30abd01160b6857d008a0a3c2308d748bd70ad4142428f8b8217a4290828f18ad05f63398d54808b15f4331857d0b82347c6d18c5700be35540228d5e80e300cc038830e81d705f42d7846f0c3211149b5884d114e1a5c5d880330ee203aa2cec2b5066915f6234816c8ae3017c08244c58f9e04121f6c3ed1ece0fc479f4431888a10642ac846f252e1c744238845023220944178dd12552127426484510a0d0b9e68a805f18d90a3e0188057089211bc38e873f252e047c423884510921314412882f0f024eec6e892a900f215ec3fb40458c4201120b7c057089211bc01992970e7e1c744238845023e20944178dd1084210c433c91c482db0a3c173879f02de17040b68c568923188c369934109110d660a490dc851f1e7c0b7828f0b82315c68f8b070826112402b85170e8600c442388451092357c38e87db105e1e0402f8123023a4d1c03c81ed0aee3552173c79f02de364a147c79f02de3682127c359091107be4bd823f02c615c20b7c5c102de07bc0b68d13051e119467341ef8b8207bc6898c6d197a11bc12782a905cd093e5658ac7049e0b9e0558cca849f11bc20986272596093c423428f9c22) (ReplayFast.packedGroup 6 0x3eb422583a1232e4e0c18c8745200a18ac4558675232e127c2b685730c7a20043688f8680f314543ee40319b26315c018844b08c635d2018c0310a1e11c40bd807926ea211441f80b301d718bc15380eb11b900c60bd807918ae00c40598a83005618bc15392870c1e23742d285a11b321c8c0b191e10a8e061423193171a6a35d42218515147e4adc694849d05c706ac0948a1d0d5a199a10dc4c90a7501e662b84631aea347c028844b00621f2c3d4930524b23db469a8d29108e21240b18197102620943c087570b222e84210807906be35a40e0839482f705ec02e8fca82f7086c21a80b3006e017423784d3098a112c153862f05c602243c68789232e41244238df702f60bc228bc26b0ce1134e237803708e213142259280898b01742318f9488df017467942e39f9e0b8c7eb443580ba10b658e8d8082f709ac7bb417980a2190a0bbc1770f85034622584110062014404093750f86211c42480d102f205ec41287811ba2108492d849f041a081c0dc924e87434ab4952438f8c2a49da1b4c47126ea284c2219210861f156435a42fb81124a043c3844314850bc62b68bc68513143c4e9423b84f60cda10dc05d1b0107d6306860f0aca1c848a8901682db454419b414fa492179a09bc62f054e061430788d126cd0176233805c82034a94852820e81d7058c053838f0a8101760228fdf08c604dc0b6814f020201147cf80390c5e017423d80450e9e4a9474890250f0e058c81190270b2209e4075860e82db011421685950475053e0fa80451ea9040623185bf02da07d4022842d05e23d546f08f9f250e33f422885950b2e015c79181011efe09149529383232e086c3c787870f16128c3b7882f0f0228c421a853108aa11dc26483471fce055c73a93391d2104060228de11eaa10b494385651e4633f402b8597054e303460485e9082609ac14485c1029e068c12092a5146210d410d89e522ea1e3c22a8207041a04043b7852e85e316fc0b68045085a3e7c720859522fd09fe17d81c283eb16fc31b816d826e01147f640e5835e011c3528b7703c207d407180e502d90956019920683fb011c07b81fd02d908ee7cf881119f904de23580451b1101c60d5930a808b01c41b4830f08c23414022823b0a2e01c468a81e51979011612a804504760c3c09b8517088601c403f8cbd098209242da83a1011a0bc42b6878f0f0e09e439693690bae343430a862311ca345a12ac2550476145c038807f08de321465e803504fe09242da875b1a1a0bc468b82e784f2437a12ac51700e211bc12a8cca84770c3c11d8461098a0b9a11dc30f08c2131468a8ccb047632f2262c045061e04dc2698d050a2e110c038807f18da32f426082490b6a0e842b6808d0f1e1e1c39693690bae188c26244d39a0a01c428b846f190a43343c3803500fe09fc3ad8c6d098b11bc2098cbd1a1a345c2da87d10f42145464d448388c6346213ed33b197904de24188470f1201c40938136844f4dd468741378ae209f4920830f008a01c4237841309a6341c65f8789219a321c5688137193a05bc3b28f8a82df030c0df804b04c60c1c0b78b770b064a6209bc7b30f1214543b38089011a089c002813684fb09f43c4884725a6131428b457188c20c3a28bcd1309a7118c18744c58c4e332a13ec4c500e211bc13e8b4b01191316038808d061e01c42318b31199908ee11d80708977034c689430f80e20da41878ce6886307e4281430f9d5601c2178c07108de22f4813800722910a161318e4a80434174010425584aa0a12140c2010b5909f6313825509a508ee11d808d0f12211c2cc41ed84760bc20bec2630a2d05be1f284bb12ed01c6038827d02de0a040f684c502f901c6230807084fb07b468f827d03da0c3c02f8da2861f07b40594281861e09f6038846103da10b43ac81ed1aea05bc13e862300e207b42168da50862315a13ec46f04fa05be3cf80710a4201140da81ed1aee05bc62c427d890e2114417827d0bd207b45818d751aaa0a0462b4517a64a055418380208a273154624820f188d139e2ab869d0a121abc8f041e984de07a2218c033086113162168758891f1abc3b143d1846e35521e3c5b918910c6e28985bc8497092c0e141e98c5a18fa022c1e900890a0e311809a83d33aac2e0803703d20904247808883d30c6c1e886a9006e022c1e38369098a07a43c4884708de0da414186fb053231b46868d151a2e0a9c86f44c5806e022c3c4884706d21e1c3b081e8878f11bc1e38d04891f11bc3c4884709ce32f2224c6cb055d0f461b48ce68637118418d43c7889242fa18dc42d08de165418d84671f690c6e01b825b217d0a0e0f6831b1abe3aac141431b863601121c7c70d0c1d0c6e2e0846f0506111412690c0824b4b34092430f83da368a141c045050617047a5838f19cd0a663118488850b189c9884283808a0a0c1b48cca85070a0c2e0838f03d10a0e2e0803708de115a13fc50f08de00d4866930113be18043c342398a1e4cdc93b41ed88d2021c038c42d00e105b644d88b482af4c844438185237902461ef860e80e30114038809108de05b402e8c570892145c92c925f1172211442481631a6a366441787812552055c26481ed1a51080e13f8c4883db1544075859082db07b40228071012217a40da846f0826347c62b844900ae145c42388451092))) (q (q (ReplayFast.packedGroup 6 0x8863a28741148d07f639b8a4a83e73ee42258d1681eb130c07a4193830624020c4c43f0d7e29cc39c8a46829f1404156860e81df03bc9c18fad07563ea2077cd990756364a074c6e901d20882075c3df07b6183a074d01703e501c603880b281cf363c7f28e4723363e92038c62f258a06fc01882670eee0244038815d02c2030c023912d01d603bc074830d06060fbc07385e7029e0f4c1a691890cce1b9c458855b0a1104de12a819281d701c40b0815d031203ac09b80ac832735bc7cd8dd30d0e3e7209bc031037e18bc962804704ce030c048838d03b600942b6912d08c60a9c09b88dd0c1e0b7c0b1851f0e1a0d540fe849d0326110c12a8d6f19c23e6c7ce82a5a072412c8b24255a32e36146c3825518a1064e018843d0992064c6b78ce1072a0b8a0c9c56d0846161a0c4c03100e205740b08047018644b4048862f258a06fc1338aa9029e147c0564071812201c40c440918c5e0a94056809111b901c6038803104ce18bc18985e70b0a07540c9838a86270c4c841821907170b7c17ec2a70159062603880eb1efe06fc01882670c5e06d405682a70312237430788d109d20e2c17e840887170c9c0c880c7028501c631792c5037e0e2c1978323054a02b446e851f00e10e2e018862f258a06fc13382a10716134418183ef15b51346018804704ce06fc31792c5054203c407c838923690e2e0188267037e18bc96282a1071601c405644ad89a23362237c9b30e7626da150c0470046009c0608e8b03b60c0c19b82a1224d0e4626d855086530ca44f6839114660e1c51a441d89ee41621e9c0c304ce2aa4650814e87270e4c8cb8fb31c6611c416043939b3e35ec2af8c5c84c31b7c13086cf0d2a1d0452a438d84320fbc80a40c78c5e4b14133801f004e031c06581db03c64c2c10c8e8b054216aa1c5d1a10bcd095e31782a504ad0bc61788471012e1212178c2f103390ca61f1838d13d90bc63df87c5104a433c20e8fa681d703ac05642578c1e0f4c16f41cb869a0fbc21e40eb8062099c31781b500ce0a9c46e860f07be2344075815d00e206240c88257064e04340898329262e110c1c58f87039633520c4c0310c5e0a9c30788d111ba0f7c61e8267056a06fc0da837b0e4624fc0c4854505be4c54392869f143a1c1426a82f11f1d095e075803104ce0574038862f054e183c46888dd07be019c0da8191064e043412b8329071713a417e932286532b6c18985e685fb1ccc15a84e905ae1d3439282f187260e2c4aa892113a224f212bc2a711ba18bc30783df0322044c98b84431f0e072c6b380bd1cf5072e287825680e30a9c46e862f0c1e0f7c0188c3d04ce4b140df81cb0e4612540388aa88397011c1ef82670322454414d81d10396179c19482de81d700c431782a70c1e234446e83df187a099c96281bf08c6061428f817f04320b7c20293150e4a1a7c2ad86c303ba15b417882fd03fa11bc24e84ad08e2341428780eb23fe149a256cc551976145c67242fd82c20bf2237c031187a18bc96281bf054e237428f826704320b7c202860f07be4c540bf869f030a07741f1816308c607f424e84d308de12b42258fa8895b00c461e862f258a06fc15388dd0a3e0864133860f02fe0b7c34f81dd0ada157c256446f88de152228bc2450d6d134e269882d1ba23eb2269c7c503390bc615388dd0c5e183c1ef81850d8630f496284631f0e3e3c26a84d3189633441788cd489a711c426884852176134a26ac1610379134e0fe849d075640e46b344d188963daa262c11f00a246ba0bbc11f1c9103460bb80d0894323449a68378825f019c097435b8c5a22cc881412f864213ac22040ff889e4c5a018c46b0b8200c402e8fc3006203fc09742e39f360b8c7ce40ff88ce00c46c4803119fa03fc0594305860a1ab434940ff806202b431782a70c1e1c3403380a902c64a1c2d085a5258a3f7c81c8787107e03fc221931720b213247f382e38a1e14fa07fd0390f1a41243f68787107e30343868163037e18bc030805d1022465c9c1856d0af615cc24e849f01fe3f9c39182e323c103fe28791c10a7e066c36580ff09a2179c42e826b0c7a1b447bf403188ce00c2178c0390941095e31782a711ba183c0b1870d04ad00c62e082f10062341212bc471213e1212126c051117100c61788031095905ee05e8e96806305ec01882f106b6095c2258471006e3d6c12690be84af112c2388535006e18bc58e82a711ba183c1ef93bb218215b411a82570bce13547c1435b82f600c417880b306b612b62318fa886b718bc962802b08962c74153928711ba183c2d28ff902c647842a385450e3e3ffc81c93830f1a12743f6819d03360fc408c8f830a120d6c28b42fb88ea0bea178c0ad006205ec1788037016612862878471094203aa237c50f08e203ac1cad1db10e90bc6018803702f60e540598a83005618bc15392870c1e23742d28d0d0a8a06148f085470112326c19c8463262e1e343c4851519ce110c824884705e2277a1cac17b006202cc153862f0c1e23741ef8163250e16945418037005617a41ca893f092a15140c285470672118c04493170f1a1e2422187ed2092211c242848b08a6277c17884ad1f710bc624582b5232e0bc413582d311a205744b0898f13060efc40f4395856a00dc2df8c2b184e02243c687890fda4124423819d08c6) (ReplayFast.packedGroup 6 0x1dcc30e82138156368a0fbc61d034a18740f4c77508e24c3c422902326e611ac69041a588d635e2087c47103ee043c0fb8b1d08e200c40d28f4d0e1e01142448f45108a019c10d41a588e200c40d2870f00be122442388450f1220fc111806703d2084c3014223a072337a10dc1e90c0620fc109c2790b2e2374963844083ef07dc30e847100624a943c48847261e34520fec0390e9507de30e81d883eb29c43e99085039208820d2c1a519d507ce22989de83d3019c30e847d0e1e21344228603114e20fc2cb911f0882117410d41e7889643020ecc0311f6d075e53887d31489075636b89de83a700e403b41d1805a00e467041cd827e05041d1834c83931cbc39483230c9e42020dec2ab1cd906265418b7a82bf021418d414f8cf649d209bc385077903ee33280fa822b1d140fe410d808e0b0a084c69b112103ee32d84bc81d3155c27840e786760452066c4730d5501c6541821280bb020415e4031880e11ac018826700ba01c407380cd01d21bc437c862d02121d3420281370c16183c2b282c701f50426018826708c6017403880e7019a03a437386f90dee18b425092c5031222cc1539287021a0e2c0fb82190a0607d428f81d3008e057c2748108826f03a431680710a32017403880e7019a118c07486f70d963f3c7ca8d811f96143c18640e988d601c402e80e7019a00c407481370c5e099c34283ad05ae178c0ee40e988d603a402e8071026f04347e18cf31fae3d4478c8d810c52122c016822281d303a431792c50062099c02e807101ce06241539287071607dc2ae8219092903a6235846308ce02cc02e807101ce033409b908901d200c415a862f04ce04342288189054e156c50f860f14b6280c52e8a5914760ddc1a28383146d04de20380310c5e099c235838a81d3017403880e70bc60332073c02b17cd0336038803101ce0724066862d0e3e1a142bf81e901d2053c2ab835a81d318bc13385e6819b07240388031026e03a431780cc826f06f40e480e7006204dc31785dd0bc207746e1834b16e6103209bc1bd00e2118c2288467006204340e480e700ba04dc34292c500e2118c228846b006216142bf82f90e464c2c0d584d701660a9c943907306660c9409585030a8a142a074c0e904ce0b1c10b918d0bcd072607381c90c5a12c20e4c0710392118c22841c988d616dc01881c908ce01c4086805d026f179c133826f1fae3ddc7a88fcb026e1b5c53041c98bba06f423585e5016601c49438753071506f6235818980e210d2084cd651ee63da48bf8e2081cf00c4138807101ce18b42f3856d08c60174084416d9162062209bc6291f85043e01c864881cf11ac07380b2821b118c2ca41099f8633cc7e785cd1f29039e018846300e2165422882670c5e179c2c0846708d60ad40da805d085a4a1c2ad875320e216a44f08a5f14ba079c0e440cd8bda421c1a99017059901c623380708193061436040c781d61c9c2a8407188d601c4059409185fe07440ec816c80e300c406681bf08d6042431792c500e209bc3bb80c70bce0e6437f86ed0cce138413d809107de0cdc20e80c90935031e01880cd08d618bc96280710bc60434048862f258a06fc018826f072a039c0ea82a10772031c0ac4109806201c406681bf0c5e4b1413787770212179c1cc86ff0dda199c270827b0a9647840564109806201c4066862f258a0424086c3ff037e0b2c0568e4d11b9042601881bf012218bc962839501ce075c0e68e8b021a04242a5403d806600f401c8c4481df0e2421d810a81cf18bc96281bf006202441c68394819b01c406686f90bbe11ac07386c304aa024405740e781ce101a076c1f31fe1039e06685df0c1e11ac17e40cd819a18bc20340cd81de00c4038826f0eee4b142f3858501ce0bac17f81d103b204dc1ce8685019a0fbc014823b01da06f420640eda58a100c17c855b01da197c2148509021e171463b423ba58a140436486b9066d04de2358137016506f638d872126160fbc01480c9093208ea09bc03100e209bc2f380e703aa11ac1ca40e788d6039c059411794e229bc39c8a4481cf00c4038826f0bce4b14077846b037e039c10c8091071a3a2c1f780c7019204340ac930b0f060edc1dc86c70e29039e0df803100e209bc2f3856d258a03bc231846b04ae0d34073849d228e197c24b827b072a0f8c1ff840307de042c19b80ed088613ec08b860f02c60a9c178813681cf00c4038826f069a095c2f385850ada03bc231846b0756110c1ca83ff08060be42ad83d3073e06f407343d3a58a06fc1e9827b216214221e9d2c5022610dc63b439f873e05621d5c389006201c41378257037e4b14235810b07fe0e52085c3ef24360cda077c46b0b6e01c4018804704de1ddc96280ef0dfe1bb42f184b3155e009c33384d9096e126a077c46b0166042c221803100e209bc2f392c5060e011c2358091037e0a84896838d236a4c9466d849d0ada118c235854901de465c7cf410b80e200c4137846b0bce02cc1c48031258a11ac1378091037e0a841c69325004a10f41ca83ff03960cdc085915c872b0bf46fe407188d601c21c9c4e91efd039e1c980e681c7038c1a6c01f180903a6843835301d10c4e96280eb066e072c279827a83970e240e5430d8072277a171c4ad1efd0ab624e850884ab03ac5fc42218952088453987471491)) (q (ReplayFast.packedGroup 6 0x11cc009926b0b2a00b40a8847320721e1c41f926b0e9617a413f8fb4838740e43c687ed0f1e1dbc3e6802d0b7209040d191451d8e09e446e8163033a40ac0cd8073218a206c0e1427f88860c8403391f704523eb414f828882a307647db8fb500b60a9c81c878d0fda02641c188dd019e058c0ce819b0246047481c8789108e1e3c3b787cd005a0dfc2e08bd917ba096c1468f0f04b6068c81883c90a7207ac40e827f218903760a880dd1aea339c1a990390f0e408c0bc83451f6d0d4e02383530bd211cc1ad4353808a3e5481c878720421e3c3b7804700ce0d4c01883571ede3c4c935824524aa13942c790cb1cde3a1a1a9d0390f1a41243f6804706a60a9c05481631ed62c9c7da83859d824b447d68e830fa23ee21a9d0390f1a41241ab8f6f1f76414c93540dd9aea03740564345868a3c3a06ec15101ba339c0228f9508e640e493587870a42058400980671ed63ed48fb82671f5a3c3c1ea824511d10376022835318f6334466f8ceb219a019c01882a70f1a02a4674904902c63b0426780dc86a714840b0804520721e343f68353054e3e541c1c8dd02c60dc68158e2c86a740e43c687ed008a3dbc7188f99023e40ac0b188dd1e260b14122894b11fa13fc277931682a305440564179806200b40228dd51f6a3e5423a81790eb63eb495e85f082a335d40a8835319ce11cc2f4804706b749ac1abc4430b2a019c9c380bc86a73edc290834b806211b20a8cd75037e054471684730bd200d498082c10e9618640568ce7219a1e343f68443008a40ac0b18fb51f2a03b419088dd20262002114c0ed22de200205ece8323ee02f47d64151815a011416381510452389c7188c7b00ce30f415390390152064c28f8789030a05fc74583ff108e38ac1c78dfc84530544290804504c600d47db82a70452337c61e88dd031206141ff82ff19ca112475a4229a19a1e343f680452056058c46e8f9482a31484022826302b238b486687870f161e3481087a52092054401882a701ba058c46e82291e0d0376866878d0fda03748158c90845300d403f88dd01523e5c73f804f049202e483788e9127a08a43b54151806a33ac743811f01724afc50680d50d9605421a2d16b1ba90cee6ee80da85570aac5d042878c3617dc14388a10f622052199c8570f0e4cea18dc76f204238e2178c47105e10c360228fca85fb18ec018863885f301147ea40f5861603d2178c47516dd0bae3108fb685a7364c69a8a3f1a51016e0228f9480b311fc2878ec100b2219c2d787ae80b305c42878ec110ce21c4811883f0f5e1f148d48059013e15042d9819d00b64a6c1e58ef2800711c498886490472172c00142cd8a1e095a163ca8317a1085601982148587041463642bd808a376a155c803272a281a0bcc02d02f1000e001800902490a860228d8085134c5c50588dc84e31bac35a426fa62e484c26c86ea84af4c7c819423b87620e4a111c02d13bd086e8a38691098d07d62ac8e7683d3119405941d78e6607d208ac11511be29220e8c463021f11ac0598467021d067e12285f482bb00cc0ae409782ce025c172415d88964e9a087c46b021e3f9c0ae87330ab6043c018900308e618740e88f8707e229140eb81e91b222bfc36b89b114de0584757861d13621c441f88a450e6601141728847109e0b5c16587f90f8a278c51083cd186e2c9c0cf85fb03d60c9c19c835706aa127407e8a6b0b8a0c7c53341e98c920b4c01c8a11048a3c320e8c10f1b32043c399855b02ba00c480184730c3a07f46b993011c5605244d8415d8e66156c087803103a23e1c0ae83f11362263c3e9846f136e0d5c20483cf12c217cc80141d18062043c1358fe72006187423981d103fa3644699851518aa00cc225930f274e211c2b687f90a6d07466b9874b005a3392087c467021d069625f8070821f11ac0d2810f03a23dfc7ef81e908221b5c7828f2283d300c47f18d8d0a1e1b5c18641a5821e07447bf83f10e66156c0188fa303d21c3c0eb81a519c2086c0558dd2843705c43bd937283a311ac08787330ab6074401881e904361c3c11181d707ea3d4c6ad81f71de9088e399855b043611f4387861f1ea6356c01c8223046a022c77a89d90f0d088e6ad850f00620a2470b8b2910ea14ec2a084c902c605ac739814926be246210dc0311fc63d5c287846b1b1a274c9528e450f1a1fb45db87f11d2a058c5d041e98e663d1c7d1861f07ea1c3c0eb41d18e66156c087803104d607440f4870f1fc63e8c10d846b1b19086e287870f007226c4680903913a6277c3c68e450e721fb40a4819d02d63a520f4c73303ae29c41f1908526a2088428e82de83a311ac0e8810f03d236247918fdf03ef276420b41e980623f8c6c6850f0072340481c89d313be1e3472287450fda06740b1816b17423a520e8c10f08d606960188f9b0e66156c7848d6f00fe143c7d1847d0e1e1ccc2dc8ce103a240e44ef87870e8a1e8447c87d311e9043e23590f508ce043c39980310ab607dc0d2821b04460dfc3b9870f14e2075c39787310fa61ca484281e88447102c1f68a4484371ccc109870f14e2075c39787310fa61ca484283f103d30fa41ef8a390d66088411189d6834b1ccc0d2821b03d1088e0b5819706e20114486880b09ea13f442f8a67110a298a0d2c733034a086e38781f483ef043c018861d03ee) (q (ReplayFast.packedGroup 6 0x1902184c0ad000a1184184432ba6ea400a194c0131b450c4e23890be861309c42318ffa84e3004c7fe425f841a0f220f4cd551b46089468f41d988aa023e28a824703b1001604780051e95023e00281e8801316241844005811e001400441739896311c0b98c5884af32ec84a8c98847308e402c40a7a046029a0b7c049085501a60228cf6806b079465a4009808a33ca002c069062602ac034808f00120c4c9b6803506260a9c62b8005024f34341538353024d001603380a902c600c46878c9d06a6022400292b90f6a1ecc4258328806b0c4c03382a70152061401a8c571a1a0d4c67c403580ce0a9c054818500622a0c1748c57006a05bc12f40358a4200d423c850f055e343a01ac03504ae336201acd0f1f160d4c3b28cbe801301a40478035062634549b68463032229e400441918026316201ac069011e0c4c138936d06260cac0c88c5b1a2232248668035089e000c24141918656118c009847318b22bdc0c8432b80ce2a0c0b782e904bf06cc12f4271865633749b6846304e10cae009847308c63e2c62c8cbf048a2bdc988432990ea0da2177c0311a250ace1fe8c9a855f09741668d0c84e3316c68c8d1104ba0b3212acc6f07fa32720ffd0231a1a029e0b880a701d507e615981f88013002468941c3803208ca0c8d301190d05ce0bc8c48801301fc30c847309960024324416199b2326c65e90950f0d029e2fc92de811f01a418980ab00d2023c1898173037e05840c880130d9a4db423181c302c6029c81c878d06a61fb48158e50838706fc239844f262e118c01684df0642237415181ff24d61d2c2f490131e6e0e640e185c08323004c260844f009210ac231832126da11cc2f48da120721e1c41f9013051240020b0c0130bd214840c8816102c6118c6d0824f1ca90586227931709be0c8446e829f05460b2c16281ff08c63e2c0b085a70cba19446d08e5506f20ca44f9811f069e23f20c8c44f262e137c190936d0bd20124260842b0ace095419f8191065e169a12ac44f064217a402484c10856159c94e88dc849f047c33f4213a35644243d341c592f63a820b9c17300be02ac6c08087002601142318fd282e705cc02284651b0105ce81c80450f0e408c6ed916b1e31023e034832b011e07140b9821283e713bc4734173849e40e4016844f26da400c001d31709921e348248787107e07cc03f8a83037e11c4287800306a60abc1a28ec10a76174414f82a305960b142e18173251e042c3d088e306720fdc478424f8426113c9b693170992093c2319006849f40e43c488470f0e20fc01684710a1e0abc9c892770a7605cc39b83eb251d071617c808f80d20cac1278357011e0714055936d1b3107160df84710a6a0a9c46e816301562a0c22793170712484c14484df09b221d443d88770ff21f144258ec120560a6469482ef1ad2369482d827104aa13bc0c881c506b1023e0df802d054e23740b18a83089e4db498b921309b240e43c6835303e61fb40cd902b0232393c8028049098218c421582550c1e071438d808f01ed0d5e1958357008a02ac6c042398da6188c11c435780d20cac12782a706ae00b40f98045054e3f5c86f8fce86af40e4016878d0fda1e2442390490f0e20fc0f9807f08e2143c8b2937500060abc24e84430c2a1b642e187a1082a0d5c0b180a9003a01948c6842a86af143c23880452056066c0ce83450a8212bc08e83c307822142127c24f006219a2127c2a7049e40e41a9936d006240021a9c4710f0e1e2441f884711760a22127c045049d0d16238939086570c4c034425784ba095a0f9c6d303e61d6a189c46501590bbe3188da485cf369495e8d9883b30764819409ba566026a147c0311d41093e0188fd280d301a46734151852216e409f814302c60d7c30b875081bb11cc30c824e80d303740a88068851b3e548fb8fac84ff047c703415182a20a3a112c05105224bd20a8c0ab1baa186423985e90cd6014430392f480d301a467340eb8a1e1eba034c15100d23eda04dc803021501a606e80ab00d2375429e809b1d063eb49b981710f2a1e643ed87ed205638b478781a304861a84958409b8a7a3a0c0348475008a03747ca8bd917ba136c5598fb90c460a6404d884523ee408c011900f02c63c3c09f814d01d507661b2832a80d305440df80dd015601141128fb703b23e542e08dd500d203ac78741db84ca010c061814721e23f34401912d03020de4327865d0cc2162c55440eb8b6a11d47b5824709224af47dc406984ca010c6ea814d0b7e01a4048d0f1140e0a140c0812905b60c4a034cbdf1c5a00bc08f8f6d23ee008c0348091027e0b6c0758e8a8123008c012806b1b8604fc0a181db07ae0242112c22502a305447db4225815607641128fad1baa014451188a50d36188c5ec80591ed508967d68dd50b8201440a682ab044a19f470342258a1e16d40b887af0f7a0dc20ecce830a7a37520bcc24708b505460188fb481bb35d467380dd02f208940bc815101ba1704239804503b23bb43c4884705ca49ac7ca81c31e1d0766171926a82f3054406e817903b217047db8fb51d8a4a243c387892046211c14685f11ed6375416682ef05ce3eb20bcc15103b23edc81c8789108e1e348248f6b1f6a414c14c838482a3339c06e815102f208962e08f0f044a37520bcc15102f23eda0a8c0dd02a2) (ReplayFast.packedGroup 6 0xcc2258047036a02f406840e982c61f0a068c97b260a2db45b482371cd502fe005801b000a379405f8033089605dc7b640bf80623fec05e80330896011c13280bf02a6040c73e40bf88ea01447958f8302963a5a05ec4750066112c93681630f26403c08c879517d61b82023c5c10896040c3ef400b808e006c00281bf017a03a46f9846b05e2112c208815d001636b46d884850a1e211442b8da88017112c00581290066112c20880bf0c324dac5f88847109212743fc878110c203446dc8ec11b690346225936b109e1f1424e81470dc204648f890f08017112c2428847108a212441287810252112c20880bf176216bc6df8db326ca002c068415d8066112c252917917e2209c30c884926ea37b2094cded0e6a3722074c0e91be503f63d48dae81d311ac07e841901d215b44fa8265155237c402080450896104405f8ddb164636ec93680c30302061c61240e988e600cc22580e9274d03f62398033089636bc2528bf101d318646f840bd808e006c00280bd01d20144225809312f64c1445c8e9f108e21241d48e5281d3001423580e900a2112c4bd930511723a744238849104a1e0406880931ca10346020936e817b001400d804701fa02f4235844b012625ec92c8e590f8e3a9a05ec0050036011c07e8033008a112c068804304ca04a40499305108e2114424882520461e04210822524b615b41028a9f0eba077c05e8e0881a3001400d804701fa170422580d1025247d47074129889611ac0e2926d02c64962081c82705c103f622580e9012614f492c8e570f8e3a8a074c475010200cc22584110b5e18649b58b4f17e205743b88847109a148c85b88a7180e1a5c0814047800a006c02382f481c3085c3ae40bd835e4802023c04714f637947fe815d017a3842068c051062d02f602881b5089618649b5928b042a03843b88845052a0a4c148834720462e7c99e8210808f11d42398de880370014225801b0062011c2268b1d054e02f406880e920720d4c80040e9808a3f44238926a81a3006c0028031008e01142268fd3037e001400d8047017a112c0188b1d054e11340198a8311ba13940b181850b4a02248f091970f0e1e343c4833920421fb48248847074249ac0ce831908a60f8c3538745026a3aa407486fc817b11340bd4047800a006c0df8047006202f46c98da1089610446cc84710a1e4dd441e8846817b00c46d080451b02364c1538a830316237427285a5092a136c0c281630066112c1698d350252145495b849d09ce3694712910925ad011e0028047003600c46d08535008a001468f842d0bd200cc2258b0716063554982823705060b9a023cd930066112c68f8b07160636649ba80d107a1006e00d80bd000a112c0df8191008e07a409d82f901fa4a943c48847065503f6225917f1cae0a840c2932104ee03f2150c44b006602243c5878d0f12209c8248847084215b4150826b0ed10a86225803301121e2c41384210ada1e24423878d20921e1c810878f0ede49ac1d083190c2a1b2c2f382351e723a8c7378f8c84ff0d941228e3881fb4d1407e41e9a01204ee225847324d5011e7fd8ffd008a3f2c2258047168a4dd47fc404789ca163c0f4813b04ce0dec0ee8ac303be0bcc023827f254a1e2c3d28e491bb23a5a13fc18504ee04fc2f383af01f907a622593448277136c033813b030a277413b88dd1c3e154498e85e682773cac239803303d22004516813b04821d2c77541e99d2e170413f8f828323006c0028d931b4601146c08473089607a40c8930e83d311cc20884db012612144238d550b721d9c69481571a69064642285931b3103f6033818513ba4d9c46e91850bcd006e58e8da300362c74150401b963a347c002844b049a001405e8d930896006c30e85f124b2155c0b190908037014423980330896104424393a717e208540708847108a128c252849f068e408c80792f501fa0a4c0288081160e39d435e801a817b001405e8013089a368a05ec005089a368c002844d08964dac422902303d1001600280bd1e95001623080051eb602f605e819119cd00d6627803518cd0b1e0228cee84ff0cbc776424f8ede40840cf4191817a00142308d048307310c0c88c5a82f700c47fd414b82ce494c2fe8794817b02f4002846501ef11a47d440bd86120d1402280f7037e00140568f9500623ed418a82a711ba058c0338045058e3ea405e817b0296093c716414b854e23740c1844301de4c5c190838902fe094401881a5029646d42e0867705764a24179830106a21e3c7b58b95102e0e6c076417b854e23740b1802d00620c341248677034a09fc0bd40bd817a0c34935824908e23c3218ac2a711ba019c02282c70062136c0c591f704f64b948f0834f1f560cfc8ce87231f7a0c4c33783151c5d0d3e26d8fa9233a40e43c488471c4a3ee2189c553035646d47ed430d805a434c85f417b8cfe381c7158249062503de0df800506120d1405680f708c20c3207bc17b08c200c4541844f24260e240338193054e062407b82a711ba058c72481770cfd03de02484c1236a030c1a7842b01ee1a3c2c6417b88c24db40bd8ff8868b00141a28d74869f1304732434588c2364a126cd1f049a3662184c00506120d147d48fb708ce004c7da4345861200146ba8dd5008a3ea47ca914f02c605c43718fac867f154c37a432fa052))))) (q (q (q (ReplayFast.packedGroup 6 0x25e2878b5726c901a60058d0c80b301140c2936711a2154402c84db189d01660c2855100b2136c03440598072153423981fd250201642ab8e1480b306141c84055817a31ba026c01b001601540268c9719aa32e41b280ab18d211d40b380591a1200c468382470296003c006860880b316e414887510f2a1ecc3ed8f410261013602a800b0036001404b841901560164018804d095a029454b8a931932317c11c8c9c814b32f401880471a250166055846b00b1025e00580970062344c0528c9b008e32f2052c00b19b1025e0058c9b000a002c00d8055015633640228097198233dc638836508ea25ec0b3844317fa184204bc515082211cc65e922b0b7200343b3879524a631b202ac00b0036001405280ad00aa335464b8c531a06040465c4055817e0a9c018841900aa025c68940bf817e10446478c99188e327c0e98c8a817f104405f8c4b18aa312462d8d9d06ca16e435840bfa54a1e1c81080bf198233741078d10817f11cc3f382571f0d0296056801b0016001405f8031019a314c68380a5058d0336002800b003602fc018804501a203346898c9b00162cd400280310de62a2a068c0d1188e034c64e40d181a2312c0b98c4903b23162068c039254a034c940878f0f0e3e2c65f876f204209fa052c0a501a502fe02280bf19aa325c6298cef1972342401c92a500ce0d9434488210f0e005413c8924817f011405f807108e603340b092a4819b110c37e8c4e817f033462380bf193d03360378c5b1982337401c92a506ca0914940878f06361e1a037c41108e6121442387890ece4a941e3405994f20134208806f0e6602dc0408059099602f412a40599a22346466e8ad715a6016205ec61909f2343a05bcc5f18de0334638404d8e2e013453c8cd90dba14a4824884b260a3702026cc971a0601344229374812f0b8c1578c5680ab025c6298c5514f211c402a4097808a034c9528d071a1e0d4c67a407ba6ea21bc242406f816e025c0378c9f1a3a31c431183fc80df01ec30c85af108e33643fc90b70dba01bc29640979f16327468c8c6f012e346a05bccd5192e34246348d0b012f0fc404b407b85ca46ac68d407188861bf467b406f8836175202acc59082209d4242405398da124c65e404d9a062204634401b9996002e0058005066a11ac00580051abe006c082844b168e372a00dc03108961434935400b803602ac0058467000a112c026804500aa014c7e8806f1b050156002800b0036013422580551b424004037cb4526e9015622581bf089a004c037805526ea368c4278d29054e1f1408f80b680df1134019844b082201542e693751c22211c42288251aaa107c2da849d0e2601c469a4055889a3662026c005008a01347e98053808a11346c0404d8036002c0028053009a01bc225855309b61b8c7008163232e4a943c3878b0f1a40843c087a50fda39547509183023e1c0405c805500f606643468381029d0136029801b037e01341bd8a83001600145d2806f0276139425f833f09b61b8c0be83df1f164a943c787870ede03441538c3d0b4202f2068cf3d048a040a05fc473217a4a92037cda100a7006c00580050896113400980531b460a9c46e8163067e1c7c6948da5023e3bc471240538036004c002844d037e0134541800b09ca368c1538c3d03161684068404d808a006c002844b017e01340298e3b1b063b648c190cd023e00343c591970f021e94074404d800a106405f804d003601bc6d080fd20120a9c46e8163030a1704952878720423cdc1478e550482227c0f340fd80ce112c2f484e50b1e00a405a9197254a1e2c3c087a50b82395408f80e981d21a32037c0050016006c05f80670832013404c803308961134009806f054e237427292e1030a06cc2108029104e0cb4424919d1c4a3692074c1c100f502fe022801b000a02fc7e98053808a0264019844b082211340098d3f15e62bbc0298d4e817f002c00d8005037e2a0c03380bf02aa03f409480e9201104a62f48553067e1b8c0fa82d921c103f600581bf000a006c05f815500ce2a0c04c844d002601bc074c2a716e613942d28495060246d415d406f8066112c2088d57162a352458880538486068c3ef8053220220ac411811d024601bc103876f0aed02fe0338a83174a02fc7c58da113e24bdc3c787870ede03f40748103a0423cf47538bab182a067a07ecf370b821a2c75040bf80ce2a0c225844d002602fc074c2a716e613942d085a501a3125419f84db0e460c4a05fcd571ada0adc6a440bd8e460c4c24a408f8fbe170200dc00b08d22c7400d80050896093200dcb1d0036347a029c44b0af21f7c12187d9227e20ac15f81eb00a61dbc12f401b808a0014005842d01d21b8a005c01b0156002a023c5b5011d002e0058031008e37c400280bf008e03f402380bf0016006c002844b082203446e380bd1bd5034600281bf057a03441328041006210645918dc709b609ec0818153060e0a1410c82db0592031c1f784b9236a0a6c84d41038b6a076c6e7808f1b7503462e08005089600cc20c803113ea108441388491c4a20a4824840f090a37d422990331b8e373c121855704d2283a05ec4710b75011e05f800b0062006c002844b008e02f40498e54817b112c05e897b051d011e00280bf0036034402381b50066112c0499305167e2d0c11b8e0e81a3) (ReplayFast.packedGroup 6 0x27bc65e4003809a01a4022800b0006313c4838b4680d3014c005806f003601a4055800b18d901a6022800b003600f40298070809b014c034403580a6167401a846900f60114000800b006a020c0a6806b012e33bc65c8291014a110c056804d1a0502b6239914120b2165c053879b0bfd029614886190b5e464c9458847108a003c3ed902304661d441af81630281025e0358081006a0004041814d00f618642d7800b08e610440928489108e21143ed9023012e32ec148875125ea058c00790350281025e239807b0c32002c0008035010601ac2d78097088612244229023108e20943ed87f9029a011405280a720b232d463e8291094a432497a852d001e174c11640a78046013c8d8813e814b000402281bf24da058c3a880551969025e03d86192326211c41291790016321403d861923262114811806b006a020c005926d02c61d4465e406b801601ac63640838016341403d8619001601ac159800b0bd2014c20880b718d101ee029800b1a2501ae03580348017014c2ce800a806b01ec0418053006a0ad40828c4318b2188423982030911020e01a84730072115c0298035056a041403d8c6f027a32fa01ac04500f6014c00d803d19ea004c01a407b80a6112c0058273261a0ad442381050f1240e468f406f856a0b0a034c2b50ca9014e029804519e611ac034406b8156006a034d0f500790166611819880a711ac87a800a807b000400d800b000a06fc01e800318ae02b4541803908ce014c22193171a1a11c426c80831a26484c37780591a2e0a64423878904f901662018631061d014e5a280688007002c62b8b1d000a002c01e80531a0a001401c803d0036002c20892a50f0e1e24423806908864c5c26480590006049c6894003800a002c00d8039254a1e244238069088634640018d1080b301fc23980130c920164687405398ae014c682803100724a943c3806b1a220bec638406b83fe31b2029c053088634140188d15254a1e1c98b84c900ce00e403f841108e619244bc8059907e025a029c031254a42ec03d403d8036002c002803d08ce02b403391f700a500f6000801b0016001420c846d007a315c0188419007202243c4884700b20b9468a40598062110c82c806b0452450202ad05900d60074011843b156e05241b992b3021500f601e80538976315a01ec03100a600f46298d0908e601541608c8080ab4c8458e403d806200f401893210292030c5d08163163a316c6218c49047e003c0a840538062016462980531a1100f601e805522fe0ae494040598062016462d806f188d016601892a50f12211c292848480ab024c622405383fa465c2558d0a8003000423480450036002c0028055006201c402a803100a6000400d800b000a10640df8059015a019c1538193170e315c15388dd02c6019c5418031254a1e1c3c68789107e1fb4423806908864c5c0e58979099211c459392770a86067468b86150e1a0f8c2ac848e80d3034c1134055808a002c679801b001601546258cdd196201a4233800080ab0014005801b00020154233808318da029462d8c4918b23154026c61902e2013493b40a59a2a4a943c48847092632ec5ce8cbe810734540098d1280ab000400d800b00aa0012034cf8b00260794632405580aa119c6368475067e1b8c3868163163a316c6248c5905221d4430c879b2229014e0008469015a006c005800500a601a40188419010601662568058810700c420880a5188e144c6248c5518b2020c28d87b50b6a11c422f40a5a54a1e1c8108c9b197a083c6864069806201140348071989e33d448380d280d30a9c018806711ba058c8fb805918ae4a94069878f0f0e32741278cbe80b32ffc62540538002006c005800500a6015604c804508ce060c68980d3002601c2029c053191e312c66e87e71f0d014e0298c5b193e33040808d1080a7104423980530b72343402a8c4706ca1ac202ac7e71935014e6458c490fce32ea000c00b00023412026c84520461d42000c0530036002c0028001015601341778cd900b2020465e80551a1901666308c6b010a0156238850f0dba10442da824710ae499444b88450bb6106c9ba404d800a002c00d804d00a60004055841900aa01a420c80a50b2a0162052c2ef083231b423a8059197a16d41238491257a03b202cc0931909015666c80c3028e468417786dd012a25541238cbc8003014c00d800b000a02ac05e800105e2015468c8cdd15ae2b4c688823918e1015620880550912211466c80cd014e32ec06e8d0e80ab186402a40018016345405e81bf000a002c00d804d00a602ac20c800100b201a663c84ad0125016602c84a50426344a02cc059190d00069368fcd030e23441bc8cd924da061c0b181470186010423980450002110c0348657017e12740528213052e346a066cc6101ba31ba05fc1b7186100062428847109e1fe441287c503360464370849d0f4e107c6378001047d02f62358052814b0b948848c3680d332d406e8cf480b3037463a405380163414002805308320d2a029c00b00b2014c58e8c4a80a700140058c5700a6345202cc00b000a106402c8c4b19ba00e423984ad25010166026800b000a016462b800b000a4a943c4884700f6345400292a50f0e00e4022800b082211cc3248069196a01dc384406988e6110c41f807f000a104498b84c900d2)) (q (ReplayFast.packedGroup 6 0x58c0618147008211a40df811300d2136c13d8ab302ca02b40da87070dba02544aa825903660b3c16e92e3132646d419b83f101e20c0c01d41b3a58a270c8da83370b9e03c44dd8303081d02b606192b3015a0cda089c051088e17bc90e403581ce05e401a4111883e46fc3d5407b8062002c05e80750bd201ec23480b908fe4dcc3ca818b042a059203dc37f08d201ec05c818b26e61e6443b87950f661fe423f841102ca03f4287932d099a1b6c90a912880f7054c0208033013207a45d0880302c64e540ca86e1022604448a8849d03661104483841f1046408c9b9921d00f5085628787f908223b041dd420f882244ca03ac031027a062c0c886a9042a02f410e822523ea136c252803300a2110c82c800b023e2acc05b86d3041e481443480bf10d60fc43c087a5104e06d403a80d9219209a41028e5b12f9089605e821d0b2a47d210ec22702c908560c880b9044a08742218907042a0592112c191044e02f40288224844f11a400542258a9e02e210ec0b92412059210bc3890c62156482d83e70d6908565218b6684271b5436e8160842305341368946841f0fd43698868818b03143774209a0921b6a023c091008e03f2101d07b011907fe0ee80f680db085c03641fd829a06d20fac29112d507ce3b3879524a507c6048817901f907b6541826e83d3052415541d18a6a074207dc65f01f5039632c80e483bb12040ee40039dda46640014037806e3b520f3c25d0115079630b809e83bb0a4481f89048003000411d41db800207c20ecc00116c1074e0008c16839f00047f941c580023fba0e0c001181906de0008ab8836b00047bf41af800236320d1c0011b15066e0008b80833300046a84191800239020c7c0011831062e0008fec8307000467f417d80023f120bdc0011e4905de0008fe882eb00047fa41738002390a0b8c0011fc105960008fde82c300047f2415d800233ea0aac00119c105460008bd2829f00047d0414b80023e7209ec0011f3d04ee0008e2882630004705412f800238fa094c0011c89049e0008e3c824b000463f410b8002391a083c0011fd5040e0008fe2820300047fb40fd80023a4207bc0011ccd03b60008e9281d3000474a40e78002397a06ec0011d1903460008c94819b000474440bf80023d5205ec00119f902e60008fe6816f00047f840af80023022056c001181d029e0008cb6814b000478f409b80023c5204bc0011e11024e0008f2081230004791408f80023ca2042c0011e4d020e0008fc680f700047e04071800238d2037c00119d901ae0008ed080d300047e1405b800235f202cc0011f7d014e0008be8809b00047e4404580023b2201ec0011db900ee0008ee480730004652403580023ac2015c0011dc5006e0008d5a801700046c4400580023782001c2f70072036406a841b002a00ea000c02b0002339c00d8001008a00f4005800108ca03dc232800300020014313804d1ed6094c01a404d800211940338005008a000c31382b50b7e01341368f0f010a08f42da805300b238b408f805b08860a3498b812503e623ca02dd319091501661368153060e25444a582fd0cda1d541dc4053800600040028465009a3c3c11e826d036a019c2df820504120084716811f00a63a0c0a6894b11fa13bc27f843c80a7047c0008bdd00ce001402280030c4e145405c8785051a122c423884d109e1fe403e87b321a21f14294868d10da01640b280e6804309b459b8153060e06bc01081dc809b1704000800510aa119403380450006189c787817504f223740b1804d1c5a047c81584010fda0a344259276809b000c00080050b82215431384651e1e05d413c88dd02c616d404282b5043a019c0208153009a3a0c0c290cb1f5a06cc092812f11dd0136000800510aa0ad410e80030c4e285449a892f08e20bf42ab8fac807b11947ca403591320aa2001c04500063f4c001800108c6016a001c0350006344a01ac463000600046734003800600ae232801b800243d4002400b8002073c0024003800600047da400388d6000400282b5015e00047da800100623edc0018001000a006c015847308860c840058d7480570004002847303da35d200dc0011e1d002e2cb802d06dd000e018800105d60012000c07b00d20004005804c8003000403480990016006c022800280370004234803c80072c742348c4e8003002c682807b001601ac034847500024b2c422805313de11142218cb500d2002c5218cba800301ac02984430056000c034800b006a106400085951a2a343456683891486219c4fc8c850082054c00d80c30135006e000800300a6002c20c806b1a1a01a422185951486219c4fc8c8502a611d4422848902e2006c134807b0132063c8e085d1122101ae03d806900160134029807b000601a423a800b006a106400085951a2a47dc26d804f0ac2326c0a680a71566408c07688450531014e03580530b3901ae000807b000601a423a800b082201ac2428847108a20948bc87df197a02642da921501d629e46418ca9029a0aaa035c045001633cc038806b0002006c015800300d2002c029841912f6024c037407180f601a49828847104a023a037cc9b190a0534048406b8002000c00d802b00f601a4005803500a6106456c930512f6024c4238c9f191220940a680c30fbe32b41428a07100604fc0838e8a809b) (ReplayFast.packedGroup 6 0x1ec168844f012e00d405e911b0002110c83985a901ca0644005924b00d1025e459800080f7000404e803508c60264033844f266a0ba4000803500ba01ec05e802d0e6604b4866878f0f0e1e343b7883f2092025c0b881cf02ee00cc8e0847d02f600fc25382890b720f5409b82790385027e000805f00d10166000810300be016204ec001006a4db4231809981320002040c001006a18c4319808126da026604a8074810318cc31880350102025e000809580260712040c1a3010205c2046c2710001020600081cf02ee11f405e8075207203fc13b87870992058c747407d8002006c02f842f031d01d6040800080df1b5c23e80cf238101b64e689f7032e240a02dc05b036901760008173002604a202dc245012901568c380e30219014e1f9915e80a3143c0ea404f828a008c9d64045823e080a021c1c701190106287841308ee00b4199403f823e283201cc44722fd00de00d805f031d00d605580008067243c8b2401b9506014a001c11f00061aec00d8eed23061e2c00687a5006d006e08f82f7007e016c0d1853100621dfc0d7807d0f92017c773801b002a082c1254003888e000c02d40198a420064098401f8886241c00086fd0171005e00b8459026500164109229033d00060008004803304a409789d9024d0046074805f0199003e0b980710062017c09440078026041a000c66308d2059433180c100020044037400181fa000400c8001032211940608091000e110c060800f104a45e409e40198032007c09880a7098a024a00fc0c10b72007c0928033025d007e06085b90522104424084a5003e05741ea8908803f014404e80750f290066232813b02aa13140a54001813201042358001036a054c23280350072030c0a1926d10060d7c0218195008211940a9803924da030c0a1835f008606fc0608019009e007c0d584ff06160112027c04102a6119407a86e1096e13dc022d0eb07ca030c33380ef040206c4207856a8087058c0608481030245440d08043052216e40f24043818205ec0538093012e16bc0194039818201bc00880e701a201440ff403588ca11ac0608481006a010c0768183029e05ec02884110b7207ca01ac001036a01040a98307013207a400fc0c3018203e400c4001803e01040ad80c1090201bc2d786dd00220114028800101ee0a4412381dd013a00d43ca8265216e1f6c49e85db241a0b248914001803e01bc02280410186014406085af00721b740ad800106fe024c12381dd007a09948d0895480030dfc0df80c10902000404c813f02c6061c0c0870b2342403c1bc88d10f32195c32e89cb0fda07e4593896b052217ec04789bf052e0a02022c0c10b5e00e436e837f008206fc00080990086030c0db815d027e061c0c080a7234207e40fa40438182004407e401f88d603042408147003e010c076818302ce0d940288610808703042408179028e03f200fc14701ee11ac060817b0023010c0088481003e010e28a85af090207cc02e800d0f722fd201ccec101d6219a017c5b902f5007e00b91b680330244003c007001f1e541488481201a013a003c29100de16bc33187db08ca001c8188099008249b47e680c3028e058c0c082ed06be08cc11781a1046a091c86581b500aa003c992806d0161003e022806b022600e2003c1910cc601bc85b82910fb640c4232807d0b5e120400781b50dba0a1c12385db241a08bc9d5856d000e005400c81a1034e06a41b38361242a14442e0802f05e6007a017c0db01aa1294253811b0242054414e401f8086078c13280be801f198c03782910fb640c4232882500fa16bc2408001003e08d40078045094a01d401c400f829a1484021800f04660d7c0a18141004e02d406581630436027c3cb878101ae0554028802f0141035e25290c912ba15b4158400f8086001c0078015034202743cb878101420554252833b2191028608f91eb0d19007e331814d00de0a443ed903108ca20942d784810a424834117800f03420d7c0a18141003e032c0b180a10f321fb406b826d04360844252902b02a9035e0228e11219101d6017811f00e901be078818a809f16e414884810f2a228c04e9203013e013c037816309b61104302839080eb1f6c03e80d901ae01d405a801504660d7c1c381fd028503c6235866281df030c0a492b303dd033e8ff850f2575031e2d885b3226d030600081c4815b09040484095836a05ec12e81988103073c02f817c80f70ca40d1407580fa1f6c90580d6808f067c0bd403b84920242000c6a9000211940054033810211fc3ce820e80031aa400040218062062a000c13d00620cd403d800b017a062c234803b02ca000402381b4800301d4234803b02ca14d40198041037e02640a9826901fa059c28a806909b609ec000840f1c22253448d89ab2166087c4988021059e0b744b1899103d60d0c1df80950486024204ac19b063e047405d91b8804342cc26d80c7137206349ab80ef0ba2030422180f3093a14aa000c26902a60c1c01082d705b600041dc80c706f900ce03a80cf08f6025401981f1036900ce03a81530066059c07e4033888e11ec01980510082104491b921d1992044c2b787950f2e047405a8825106646dc20f914b01ee07640af8108812b111c23d803301ba059c2b1923719921e543cb8575023a2094088403b831601d49368181030e))) (q (q (ReplayFast.packedGroup 6 0x58408080772009013e01080b700024df401b8009006a02f401681b5007e055c26484db0b2a016481c81d50f1e1e1c2298817105e0284954809a807f00040048035006e008405e803f11ba09dc19e9351021e023c049403f8002002405e802d036a016402889d48073040c04281070dae0914702403788c2118c01080b7006a00dc0058009036a02f401a83f1005a09740f3878f0f1a205c3f68397033a0d7c0b19366806f00240da8035004202f40d1817502e200b404e808902f6143c3c78177102e0282004c00101560024005401980020cf413b88dd0042139401f90130bcd002601b8009003200c4034818b0102025a01bc001001200641538031017a00b4010803701121e3482480b700d2013c02b8b8702ca062c0488191003a1b4c90280390492460c2aa849d254604f2027c02d01121e348248165017228940c54037800200dc0518ba0806f00041f293210012006415380310042064c1888037027a01362ca803d81a6062a01bc2e90aca184a004c00100320a9c0188021017a019c46e8b8702c600dc004802d029202243c687ed209200f4022d02b021604bc5128126801300dc00c8031010e11b40008019054e019c5c38021006e156c46e8163037e2a0c03f8193089e03fc0e584d907fe01141318e8b00960bfc1d883750011011601880bd031630ec1018999129601cc168892e806f000400c82a700ce2e1c46e8031004206fc01b91df034a11841bb840f0c2600041f284bf04a22a0c2d085a50dde199c182851e806f000400c82a711ba058c05e8461027a064408f89428033008c23380188047021c0194019800206fc0368019030a00dc02282190f06008c00e8063028a0dcc2184045800206141318021009a0f64022814500460d345c393ad05fe0a7c3308718809b00040278037030a00840df854d0722154402e8439009a13b403a80c906ba0984167850280eb0004131818500ba0234011834d170e0e7403a408d800206140108141028a008c1a68b87252201d61678260809f000401b818504c600840df804f0aa2137402e8e8b039a0e9c1d7834d0289017600082a307f20dcc1f0404f800206141ec804f20a100fe00084e507220f7446e401980da00643658165010e02f411190390a1e1e3400390490a5a12744bb8463025e129409e40198172000403a80a70042021c2ad806d04c600640b0808d03a209dc16e816d0271006603a80a70042021c2ad806d017a40e41528787093a25dc00c84a5007e04f423180948033017400c80ae807f000405e90390f1a1fb401f902b07c6058c13b809880eb000403680bd13aa013402c850f054a40e4111849d0f1a1b4c4bb904900ea003c44e80ae814f0004010855b00da02f43e981c906ee4d4497d872f210a1ca446e833106460d0432f89d500b204ac27182ad054901b60008021014e061405680b105460a7c036806707221edc900406d8002021c05380ad016202f4016808b0f161e9405f806d0a9902fe00082a32642061401080bd07b21cac82881450c9e197416782c5059602d49b083b30bce0bcc346805c80db0004058829f0546061401b8021037e154421c84dd09d60cdc1ff82c500da16542318032816300040c2802111ba2e1c0268023028a04fc06483d9074e0e941fd854d09da1542056c0ad0b81029e05c80870042156c053807b015f118c09e40a7804218d404a808f03ae1c3c0e2408f9076062a03bc077011d024e0da8707005a016c045878f0f1a1cb482480af0426029c50d8085011e1c3c04940af82ea05c46f78176814f084c832404d800200840268100812b00040108095020102860008185036a4d9c1f882450dae171a01bc03700010276016834903aa05d2026c05f0099023604681708133045408b4095802605d2003c001000e05da010c0350042025404bc46102790256005809700fa0252041c00100ea004c0408082812b000420c8095004206fc0c5803301a60a9c221859500fe484c1288216812f025431880338066000204ac4670041020679a80bc80ff0004193833102fe140a019c095031500860008021017a00cc09e807f030a155c3e890910b2a016444488d3001d01fe01a800b004204f4019818b00f7104405e803102ca40e43c380b9038a0f540484045800205fc4544033804200d401940418b2a034a019c5bf08d90086000803500f61f4401080410002011401a80210066020403d87d1054e01f40df80ff0712237426484df0312416c0b186af0016059461d80bd005a022c3c3883f0172143c021853f0d961d7a022c001004200cc040807b0fa20a9c03e8035037e011403380ff0712064c26f905b1d1637f416f81b5046a059400582cd01710116000807b00421f4401a8041817a059400580b900d201040484021804201ea01ed02b02e500ce000808100f61f4401880350886113c022818b001630ec00085e9017a025c87787870f1a20bc8248033007a01ac02b84770bb210ca019c82f005a01fc1038165015e070405c8069006647049b4805708ee10cc95486d9091a031a04bc0bd187643bc3c5878106c601a2022c001010201ec04b82a700fa06fc0228099013a101410c82de813b000428f85028133012c21280e0808b0004040807b00fa06fc0258097054e00d405e823501320c9403281ad0a06432c0b18191008a002a04cc0010102) (ReplayFast.packedGroup 5 0x152004c08503a6001c010878720421e3c3b7800b010e020c03080bd056a00240ed8207037215cc1b5822b02d204d2008c01d0002002c09e800d0a6a02f4016800300c2007c008919701124e0c3c787870cf21dbc81080fd038207142e0805f0ae601a413b8163012216e412091450462119c1e2828b06da059424f80792572192c10680bb0f4500460058535027a007c01186e5002200cc133856d0c8a0c1c17980bd00421e2c3d28dd90321008e416874900434a9400540118ada002c00181b5017a00b4044878f0f0e1dbc810809101fa0b6c008401d801a0066011800a8023000405e800b005a001416a8dc2801b003401885350016062c230813d003e034a006c00d0c6200c400c400d8002002c88d8011001a00742b6907326da1bf43fd813c801b0004153807d037e06f40088495001a1c8c88d88e50062002c0438027004a15a42b280a921ca136c37e8545027a110c23680d301f605d433386ad21ce06ec1aa8220803b0004153807d037e06f4008849511ca00c405e800b005a021c001802104320e6401481b500b6007404580a90f1e1e1c0b1876f204200ac02380ec8057002c00180fd0d460242014c0bd001600b400181df03c2098c17981b50316024405b80fd0daa1eb2010c00301fa00040058031054e2394010936d0dfa04f4221803c804300c40c580bd0016003c61d90ef08c21e3482480b70db60592008c001001a1c8c88d82a711ca06f403e81bf006202f4005802d064a01942d281fb0b46140c0b185450a8e0044333802120da1a04341802b08a2109c2308029016a02243c3902100664ae40b24033800603f2015c00b010e141c5f780df0a6605bc2364021800201f40df911b0b46003439182a711ca0c942d281bd0a06004433385470a8a0084282850b09862fba010c00122360a9c47285a5006211442308019817a002c016800301121e340c580b701fa08240b240118a8e151432981ab21022fbc50e850b096a1142007c00b008204f2006c5c90001002e00080ab0015002600086250055001e0008011000700d40058009036a008405e802d01121e343f6800302c62c9c05b40038002000c0188037027a0a9c46e804c8007000401c80bd005a00dc01a8009036a04f400385950106034c0078089232e28a4001811f23061e2c2b6806b001a1e043d2826714d21a32003c0350066008405b8467000e119c00c803e807300d401c804f08ce0252027c04f02c602f40168009036a39c4593403980a2013c003c001001206d40c28163017a00e4003806f02c9001e0008185006e04f401a807b000d01460008037009e04f42088185017a00b400481b50042)) (q (ReplayFast.packedGroup 4 0xc741af8009027a003c09885b51d7e20e40da807104c603fc22788dd08c2137c02281590c9a07b41da400f8032002409e804b017a002c016816b01121e343f6878720421e3c3b784c100223afc00781b4802302f4005802d001204f426080890f1a412400881b51d821184052401180961e343f687872042003e1838bb4801302f4005802d01121e1c81091f9032200ec000800b01a6110c040801b083202f401680890f0e408418e835f02d61e3c3b7800d054e06fc001800f0056237498b9213036a137c18382630c9a0ecc36580c500860592003c00b01a602f412d8579203601cc4a140058002002c04380030026001423180ed0002002c04f800526da021c00980bd005a00240bb40058002002c0438013017a00b40018005000e05dc0768009805e014a003c005017204f4001800701ee002c00181f708ce0372003c00b017a00b402985b901210016000800b002204f400386fd0886034c0c580010dfa110c033800b017a00b400180090ada02243c787870f1a1dbc810904901fa024400281b504d61c0c2f381650d964afa004c00b017a00b40118420800f0004005813d001a02f401680870006001c01080830f161e04413806900be111c5148b8f0a6244f40949197040a0464091811d093a119c2b6867900b2145424f800904ce) (q (ReplayFast.packedGroup 2 0x2243c39021001a1f0400a80b502d6005c28d8007027a01240088067089e1de41904011817a002c016806908ee0ccc048400f801602f401680890f0e408400c800d23f20642006c00d0171002600c800d0172000400c80bd001600b4044878d20921fb43c390210f1e1dbc00682a7037e021c001816b23f2) (ReplayFast.packedGroup 1 0x84650009000609e800108d60012000c00100060412002c0b30007000c07e8007006200140e2400783160064004800f0b82000400580bd005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31681 : (runProg 6 (evenMask 217) (s31681,get4 s31681 0) p31681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h48 h52 h68 h72 h80 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R (R Z7843 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),Z5463,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1645,(R Z6607 u104 104),Z1645,Z1645⟩,⟨Z2830,(R Z7207 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3774,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1152,(R Z5874 u68 68),Z1152,Z1152⟩,⟨(R u37 Z1974 37),(R Z6758 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2974 121),(R Z7354 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4937,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1345,Z6082,Z1345,Z1345⟩,⟨(R u108 Z2268 108),(R (R Z6861 u68 68) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3203,(R (R (R Z7584 u52 52) u85 85) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z763,(R Z5129 u14 14),Z763,Z763⟩,⟨Z1501,(R Z6369 u104 104),Z1501,Z1501⟩,⟨Z2574,(R (R Z7005 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3353,(R Z7709 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1040 u68 68) u116 116),(R Z5568 u48 48),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R Z1735 u38 38),(R (R Z6660 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2869,Z7239,Z2869,Z2869⟩⟩,⟨⟨Z326,Z3817,Z326,Z326⟩,⟨Z1181,(R (R Z5978 u68 68) u85 85),Z1181,Z1181⟩,⟨Z2126,(R Z6794 u68 68),Z2126,Z2126⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7392 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z577 16),(R Z5073 u14 14),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1378 91),(R (R Z6155 u52 52) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,Z6899,Z2329,Z2329⟩,⟨Z3246,(R (R Z7607 u85 85) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z830,(R Z5155 u14 14),Z830,Z830⟩,⟨Z1531,(R Z6428 u85 85),Z1531,Z1531⟩,⟨Z2632,(R (R Z7031 u52 52) u116 116),Z2632,Z2632⟩,⟨Z3410,(R Z7745 u104 104),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,Z5730,Z1101,Z1101⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6697 u52 52) u116 116),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 Z2918 57),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1225 u8 8),(R Z6008 u68 68),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2158 108),(R (R Z6816 u68 68) u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3124 57),Z7509,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5090 u14 14),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1398 27),(R (R Z6218 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2406 u48 48),(R Z6951 u104 104),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3275,Z7640,Z3275,Z3275⟩⟩,⟨⟨Z898,(R Z5187 u14 14),Z898,Z898⟩,⟨(R u27 Z1559 27),Z6509,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2754,(R (R Z7091 u52 52) u116 116),Z2754,Z2754⟩,⟨Z3471,(R Z7771 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z113,Z3721,Z113,Z113⟩,⟨Z1119,Z5784,Z1119,Z1119⟩,⟨(R u102 (R u101 Z1936 101) 102),(R (R Z6735 u68 68) u85 85),(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨(R u121 Z2941 121),Z7314,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨Z1254,Z6047,Z1254,Z1254⟩,⟨Z2207,(R (R Z6840 u68 68) u104 104),Z2207,Z2207⟩,⟨Z3180,(R Z7543 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z5108 u14 14) u48 48),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1449,(R Z6261 u104 104),Z1449,Z1449⟩,⟨(R u57 Z2493 57),Z6979,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3314,Z7680,Z3314,Z3314⟩⟩,⟨⟨Z933,(R Z5375 u48 48),Z933,Z933⟩,⟨Z1603,Z6558,Z1603,Z1603⟩,⟨(R u102 Z2795 102),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3525,(R Z7805 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R (R Z7849 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z995,Z5477,Z995,Z995⟩,⟨(R Z1655 u80 80),(R (R (R Z6613 u52 52) u104 104) u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2850,(R Z7218 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3783,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1160,(R (R Z5938 u52 52) u116 116),Z1160,Z1160⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R Z6762 u68 68),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨(R u121 Z2978 121),(R Z7362 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4979,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1351,(R (R Z6088 u52 52) u116 116),Z1351,Z1351⟩,⟨(R u108 Z2272 108),(R Z6872 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3209,(R (R Z7589 u85 85) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z768,(R Z5135 u14 14),Z768,Z768⟩,⟨Z1507,(R (R Z6388 u52 52) u116 116),Z1507,Z1507⟩,⟨Z2587,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2587,Z2587⟩,⟨Z3373,Z7724,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3637,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1053,Z5592,Z1053,Z1053⟩,⟨(R u102 Z1755 102),(R (R Z6674 u52 52) u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2879,(R Z7249 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3825,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1193,(R Z5985 u68 68),Z1193,Z1193⟩,⟨Z2137,(R Z6801 u68 68),Z2137,Z2137⟩,⟨(R (R Z3076 u44 44) u52 52),Z7396,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z607 108),(R Z5077 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1383 91),(R Z6184 u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R Z2353 u14 14) u38 38) u48 48),(R (R Z6913 u52 52) u116 116),(R (R (R Z2353 u14 14) u38 38) u48 48),(R (R (R Z2353 u14 14) u38 38) u48 48)⟩,⟨Z3258,(R (R Z7611 u85 85) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z849 1),(R (R Z5165 u14 14) u48 48),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1537,(R (R (R Z6436 u52 52) u85 85) u116 116),Z1537,Z1537⟩,⟨(R Z2644 u116 116),(R Z7040 u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3420,(R (R Z7755 u52 52) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5736 u48 48),Z1105,Z1105⟩,⟨Z1825,(R (R Z6718 u68 68) u85 85),Z1825,Z1825⟩,⟨(R u57 Z2928 57),(R (R Z7279 u52 52) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u72 Z1233 72),(R (R (R Z6014 u52 52) u68 68) u116 116),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2170,(R Z6824 u68 68),Z2170,Z2170⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z7523 u104 104),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z703,(R Z5094 u14 14),Z703,Z703⟩,⟨(R u27 Z1403 27),Z6222,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2429 u103 103) u109 109),Z6957,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨(R Z3290 u48 48),Z7647,(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨Z908,(R Z5191 u14 14),Z908,Z908⟩,⟨(R u27 Z1570 27),Z6522,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2760,(R Z7104 u85 85),Z2760,Z2760⟩,⟨Z3489,(R Z7775 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3743,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R Z5820 u48 48),Z1135,Z1135⟩,⟨(R u102 (R u101 Z1940 101) 102),(R Z6742 u68 68),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨Z2946,(R Z7326 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z497,(R Z4131 u14 14),Z497,Z497⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6058,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2253 108),(R Z6845 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3187,Z7554,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z727 16),(R Z5112 u14 14),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1457,(R (R Z6277 u52 52) u116 116),Z1457,Z1457⟩,⟨(R u121 Z2529 121),(R (R Z6988 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3319,Z7688,Z3319,Z3319⟩⟩,⟨⟨(R u27 Z938 27),(R Z5424 u48 48),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u16 Z1616 16),(R Z6572 u104 104),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2806,Z7161,Z2806,Z2806⟩,⟨Z3539,(R Z7809 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3598,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1011 u52 52),(R Z5490 u48 48),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6617 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2857 u103 103),(R Z7224 u85 85),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),Z3789,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1164,(R Z5962 u68 68),Z1164,Z1164⟩,⟨(R u57 Z2076 57),(R Z6769 u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2982 121),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z5058 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1355,Z6093,Z1355,Z1355⟩,⟨(R u37 Z2281 37),(R Z6876 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3220,(R Z7594 u85 85),Z3220,Z3220⟩⟩,⟨⟨(R Z773 u80 80),(R Z5142 u14 14),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1515,(R Z6405 u85 85),Z1515,Z1515⟩,⟨(R Z2591 u116 116),Z7022,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3380,Z7730,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z5602,Z1067,Z1067⟩,⟨Z1787,Z6681,Z1787,Z1787⟩,⟨Z2894,Z7255,Z2894,Z2894⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3833,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨Z1199,(R Z5994 u68 68),Z1199,Z1199⟩,⟨(R Z2143 u44 44),(R (R Z6807 u68 68) u85 85),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z3100 u116 116),(R (R Z7493 u85 85) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z639 u14 14),(R Z5082 u14 14),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1388 91),Z6197,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u102 Z2375 102),Z6926,(R u102 Z2375 102),(R u102 Z2375 102)⟩,⟨Z3263,(R Z7622 u85 85),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z5174 u14 14) u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1547,(R Z6441 u85 85),Z1547,Z1547⟩,⟨(R u37 Z2706 37),Z7050,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3441,Z7761,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,Z5749,Z1109,Z1109⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6723 u68 68) u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z2932 121),Z7284,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,⟨(R u72 Z1239 72),(R Z6020 u68 68),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2194 u44 44),(R Z6829 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3168,(R Z7531 u104 104),Z3168,Z3168⟩⟩,⟨⟨Z707,(R Z5098 u14 14),Z707,Z707⟩,⟨(R u91 Z1424 91),Z6238,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z6963 u85 85) u104 104),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3299,(R (R Z7656 u52 52) u116 116),Z3299,Z3299⟩⟩,⟨⟨Z918,Z5231,Z918,Z918⟩,⟨(R u91 Z1585 91),Z6536,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2768,Z7125,Z2768,Z2768⟩,⟨Z3509,Z7788,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z150,Z3749,Z150,Z150⟩,⟨Z1140,(R Z5849 u48 48),Z1140,Z1140⟩,⟨(R u37 Z1960 37),(R Z6746 u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2950 57),Z7334,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z506,Z4327,Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6066,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2257 108),(R Z6851 u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3195,(R (R Z7562 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z733 16),(R Z5116 u14 14),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1470,Z6282,Z1470,Z1470⟩,⟨Z2548,Z6995,Z2548,Z2548⟩,⟨Z3327,(R Z7697 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z964 91),Z5441,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u16 Z1622 16),Z6580,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2813,(R (R Z7167 u52 52) u116 116),Z2813,Z2813⟩,⟨Z3550,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1026,Z5507,Z1026,Z1026⟩,⟨Z1712,(R Z6624 u104 104),Z1712,Z1712⟩,⟨Z2862,Z7232,Z2862,Z2862⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨Z1170,(R Z5973 u68 68),Z1170,Z1170⟩,⟨(R u121 Z2106 121),(R Z6774 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7385,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z565,(R (R Z5066 u14 14) u48 48),Z565,Z565⟩,⟨(R u27 Z1367 27),Z6105,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2290 37),(R Z6881 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3236,(R (R (R Z7601 u52 52) u85 85) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R Z5150 u14 14) u48 48),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1525 u14 14),(R Z6414 u85 85),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2606,(R (R Z7027 u52 52) u116 116),Z2606,Z2606⟩,⟨Z3386,Z7739,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1097,(R Z5689 u48 48),Z1097,Z1097⟩,⟨Z1801,(R (R Z6692 u52 52) u116 116),Z1801,Z1801⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7261 u52 52) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3840,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1208,(R (R Z6000 u68 68) u104 104),Z1208,Z1208⟩,⟨Z2150,(R (R Z6812 u68 68) u85 85),Z2150,Z2150⟩,⟨(R u57 Z3112 57),(R Z7498 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z647,(R Z5086 u14 14),Z647,Z647⟩,⟨Z1394,Z6210,Z1394,Z1394⟩,⟨Z2401,Z6947,Z2401,Z2401⟩,⟨Z3268,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z887,(R Z5179 u14 14),Z887,Z887⟩,⟨Z1552,(R (R Z6478 u52 52) u116 116),Z1552,Z1552⟩,⟨(R u37 Z2716 37),Z7063,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3449,(R (R Z7765 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1113,(R Z5768 u48 48),Z1113,Z1113⟩,⟨(R u37 Z1882 37),(R Z6728 u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2936 121),Z7290,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z482 u14 14),Z3879,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1245,(R Z6024 u68 68),Z1245,Z1245⟩,⟨(R u108 Z2198 108),(R (R (R Z6835 u52 52) u68 68) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3175,Z7536,Z3175,Z3175⟩⟩,⟨⟨(R Z719 u80 80),(R Z5103 u14 14),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1428 91),Z6250,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2473 108),(R Z6970 u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3309,Z7673,Z3309,Z3309⟩⟩,⟨⟨Z929,Z5316,Z929,Z929⟩,⟨(R u91 Z1592 91),(R (R Z6553 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2777 u38 38),(R Z7137 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3517,Z7794,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3756,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,Z5869,Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R Z6753 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2954 57),(R (R Z7339 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z510,(R Z4671 u48 48),Z510,Z510⟩,⟨Z1329,Z6077,Z1329,Z1329⟩,⟨(R u108 Z2262 108),(R (R Z6857 u68 68) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3199,(R (R (R Z7574 u52 52) u85 85) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z742,(R Z5124 u14 14),Z742,Z742⟩,⟨(R Z1495 u85 85),(R Z6350 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2560,Z6999,Z2560,Z2560⟩,⟨Z3341,Z7702,Z3341,Z3341⟩⟩,⟨⟨(R u91 Z973 91),Z5455,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1634,(R (R Z6588 u52 52) u116 116),Z1634,Z1634⟩,⟨Z2821,(R (R Z7184 u52 52) u116 116),Z2821,Z2821⟩,⟨Z3566,(R (R Z7833 u52 52) u116 116),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R (R Z7844 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z985,(R Z5466 u48 48),Z985,Z985⟩,⟨Z1647,(R Z6608 u104 104),Z1647,Z1647⟩,⟨Z2831,(R (R Z7211 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3775,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1154,Z5918,Z1154,Z1154⟩,⟨(R (R Z2032 u38 38) u48 48),(R Z6759 u68 68),(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,⟨(R u121 Z2975 121),(R (R Z7358 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4956,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1347,(R (R Z6085 u52 52) u116 116),Z1347,Z1347⟩,⟨(R u108 Z2269 108),(R Z6869 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3204,(R Z7585 u85 85),Z3204,Z3204⟩⟩,⟨⟨Z764,(R (R Z5131 u14 14) u48 48),Z764,Z764⟩,⟨Z1502,(R Z6371 u104 104),Z1502,Z1502⟩,⟨Z2577,Z7006,Z2577,Z2577⟩,⟨Z3355,(R (R Z7719 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1041 u68 68) u116 116),Z5587,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R Z1737 u38 38),Z6665,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2873,(R (R Z7244 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u72 Z331 72),Z3820,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1182,(R (R Z5980 u68 68) u85 85),Z1182,Z1182⟩,⟨Z2134,(R Z6796 u68 68),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7393 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z5074 u14 14),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1379 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2335,(R Z6909 u104 104),Z2335,Z2335⟩,⟨Z3251,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R u1 Z836 1),(R Z5156 u14 14),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1533,(R Z6429 u85 85),Z1533,Z1533⟩,⟨Z2633,(R (R Z7032 u52 52) u116 116),Z2633,Z2633⟩,⟨Z3413,(R Z7746 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R Z5732 u48 48),Z1102,Z1102⟩,⟨Z1818,(R Z6713 u68 68),Z1818,Z1818⟩,⟨(R u57 Z2924 57),(R Z7269 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1227 u8 8),(R Z6009 u68 68),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2159 108),(R (R Z6817 u68 68) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3132 121),Z7510,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5091 u14 14),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1399 27),(R (R Z6219 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2407 u48 48),Z6953,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3277,Z7641,Z3277,Z3277⟩⟩,⟨⟨Z904,(R Z5188 u14 14),Z904,Z904⟩,⟨(R u27 Z1560 27),(R (R Z6518 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2755,(R (R Z7099 u85 85) u104 104),Z2755,Z2755⟩,⟨Z3472,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,(R Z5798 u48 48),Z1132,Z1132⟩,⟨(R u102 (R u101 Z1937 101) 102),(R Z6736 u68 68),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨(R u121 Z2943 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z491,Z3886,Z491,Z491⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6050 u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,(R Z6842 u68 68),Z2222,Z2222⟩,⟨Z3181,(R Z7544 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z724,(R Z5109 u14 14),Z724,Z724⟩,⟨Z1450,(R Z6263 u104 104),Z1450,Z1450⟩,⟨(R u57 Z2497 57),Z6980,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3315,(R (R Z7682 u52 52) u116 116),Z3315,Z3315⟩⟩,⟨⟨Z934,(R Z5399 u48 48),Z934,Z934⟩,⟨Z1606,Z6562,Z1606,Z1606⟩,⟨(R u102 Z2796 102),(R Z7149 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3531,(R Z7806 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R (R Z7850 u52 52) u116 116),(R u1 Z8 1)⟩,⟨Z1001,Z5478,Z1001,Z1001⟩,⟨(R Z1656 u80 80),(R (R (R Z6614 u52 52) u104 104) u116 116),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7219 u85 85) u104 104),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3784,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1161,Z5946,Z1161,Z1161⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R Z6766 u68 68) u85 85),(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨(R u121 Z2979 121),(R (R Z7366 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z548 91),Z5010,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1352,Z6089,Z1352,Z1352⟩,⟨(R u108 Z2274 108),(R Z6873 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3210,(R Z7591 u85 85),Z3210,Z3210⟩⟩,⟨⟨Z770,(R Z5136 u14 14),Z770,Z770⟩,⟨Z1509,Z6389,Z1509,Z1509⟩,⟨(R Z2588 u116 116),(R Z7013 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3375,(R (R Z7727 u52 52) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z1063,Z5594,Z1063,Z1063⟩,⟨(R Z1762 u97 97),(R (R Z6675 u52 52) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2881 u52 52),Z7252,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u72 Z382 72),Z3827,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1194,(R Z5986 u68 68),Z1194,Z1194⟩,⟨(R Z2139 u44 44),(R (R (R Z6802 u52 52) u68 68) u116 116),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7489 u85 85),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5078 u14 14),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1384 91),Z6185,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6921,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3259,(R (R (R Z7619 u52 52) u85 85) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z852,(R Z5166 u14 14),Z852,Z852⟩,⟨Z1538,(R Z6437 u85 85),Z1538,Z1538⟩,⟨(R Z2645 u116 116),(R Z7045 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3432,Z7756,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3692,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z5737 u48 48),Z1106,Z1106⟩,⟨Z1831,(R Z6720 u68 68),Z1831,Z1831⟩,⟨(R u57 Z2929 57),Z7280,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u72 Z1235 72),(R (R (R Z6015 u52 52) u68 68) u116 116),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2188,(R (R (R Z6825 u52 52) u68 68) u116 116),Z2188,Z2188⟩,⟨Z3158,Z7525,Z3158,Z3158⟩⟩,⟨⟨Z704,(R (R Z5095 u14 14) u48 48),Z704,Z704⟩,⟨(R u91 Z1421 91),Z6223,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6959 u85 85),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3293,(R (R Z7648 u52 52) u116 116),Z3293,Z3293⟩⟩,⟨⟨Z911,(R Z5192 u14 14),Z911,Z911⟩,⟨(R u27 Z1571 27),Z6523,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2762,(R (R Z7114 u52 52) u116 116),Z2762,Z2762⟩,⟨Z3491,(R (R Z7783 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R Z5843 u48 48),Z1136,Z1136⟩,⟨(R u102 (R u101 Z1941 101) 102),(R Z6743 u68 68),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨(R u57 Z2947 57),(R (R (R Z7328 u52 52) u85 85) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,(R Z4177 u14 14),Z499,Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6059,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2254 108),(R Z6846 u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3188,Z7556,Z3188,Z3188⟩⟩,⟨⟨(R u16 Z728 16),(R Z5113 u14 14),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1461,(R (R Z6278 u52 52) u116 116),Z1461,Z1461⟩,⟨(R (R Z2537 u97 97) u117 117),Z6989,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3321,(R (R Z7693 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u27 Z941 27),Z5431,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u16 Z1618 16),Z6577,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2808,(R (R Z7163 u52 52) u116 116),Z2808,Z2808⟩,⟨Z3540,(R Z7810 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3599,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1013 u52 52),(R Z5491 u48 48),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6619 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z7225 u85 85),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u72 Z287 72),Z3791,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1167,(R Z5965 u68 68),Z1167,Z1167⟩,⟨(R u57 Z2080 57),(R Z6770 u68 68),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2998,(R Z7374 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z557 91),(R Z5059 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1356,Z6094,Z1356,Z1356⟩,⟨(R u37 Z2284 37),(R (R (R Z6878 u52 52) u68 68) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3225,(R Z7595 u85 85),Z3225,Z3225⟩⟩,⟨⟨(R Z774 u80 80),(R Z5146 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1518,(R Z6406 u85 85),Z1518,Z1518⟩,⟨Z2592,(R (R Z7023 u52 52) u116 116),Z2592,Z2592⟩,⟨Z3382,(R Z7733 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1068,Z5606,Z1068,Z1068⟩,⟨Z1788,Z6682,Z1788,Z1788⟩,⟨Z2900,Z7256,Z2900,Z2900⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3835,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R Z1200 u85 85),(R Z5996 u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2144 108),(R (R Z6808 u68 68) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3105,(R Z7495 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z640 u14 14),(R Z5083 u14 14),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1390 91),Z6198,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2378 u109 109),Z6927,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3264,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z5175 u14 14) u48 48),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1548,Z6469,Z1548,Z1548⟩,⟨(R u37 Z2708 37),Z7054,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3443,Z7762,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1110,Z5750,Z1110,Z1110⟩,⟨(R u37 Z1879 37),(R Z6725 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2933 121),Z7285,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R u72 Z1241 72),(R Z6021 u68 68),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2195 u44 44),(R Z6830 u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3172,Z7533,Z3172,Z3172⟩⟩,⟨⟨Z714,(R Z5099 u14 14),Z714,Z714⟩,⟨(R u91 Z1425 91),(R Z6241 u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2462 108),(R Z6965 u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3300,(R Z7661 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z923,Z5234,Z923,Z923⟩,⟨(R u91 Z1586 91),(R Z6539 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,(R Z7129 u104 104),Z2771,Z2771⟩,⟨Z3510,(R (R Z7791 u52 52) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z161,Z3750,Z161,Z161⟩,⟨Z1141,(R Z5850 u48 48),Z1141,Z1141⟩,⟨(R u37 Z1961 37),(R Z6748 u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2951 57),(R Z7335 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z507,(R Z4343 u48 48),Z507,Z507⟩,⟨Z1307,Z6067,Z1307,Z1307⟩,⟨(R u108 Z2258 108),(R (R (R Z6852 u52 52) u68 68) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3196,(R (R Z7563 u52 52) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z734 16),(R (R Z5120 u14 14) u48 48),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1476,Z6285,Z1476,Z1476⟩,⟨Z2551,Z6996,Z2551,Z2551⟩,⟨Z3331,Z7699,Z3331,Z3331⟩⟩,⟨⟨(R u91 Z967 91),Z5443,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u16 Z1623 16),Z6582,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2815,(R (R Z7168 u52 52) u116 116),Z2815,Z2815⟩,⟨Z3551,(R Z7815 u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u68 68),Z5508,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1726,(R (R Z6657 u52 52) u116 116),Z1726,Z1726⟩,⟨Z2863,Z7233,Z2863,Z2863⟩⟩,⟨⟨(R Z322 u8 8),Z3813,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1173,(R Z5974 u68 68),Z1173,Z1173⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z6775 u52 52) u68 68) u116 116),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7388 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z566 16),(R Z5067 u14 14),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u27 Z1368 27),Z6106,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2291 37),(R Z6882 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3239,(R Z7602 u85 85),Z3239,Z3239⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R Z5151 u14 14),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨(R Z1526 u14 14),(R (R Z6417 u85 85) u104 104),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2613,Z7028,Z2613,Z2613⟩,⟨Z3388,(R Z7742 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1098,(R Z5710 u48 48),Z1098,Z1098⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6693 u52 52) u116 116),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7262,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3841,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1210,(R Z6005 u68 68),Z1210,Z1210⟩,⟨Z2152,(R (R Z6813 u68 68) u85 85),Z2152,Z2152⟩,⟨(R u57 Z3117 57),(R Z7499 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z656,(R Z5087 u14 14),Z656,Z656⟩,⟨(R u27 Z1395 27),Z6213,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2403 u48 48),Z6948,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3269,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3269,Z3269⟩⟩,⟨⟨Z894,(R Z5181 u14 14),Z894,Z894⟩,⟨Z1553,Z6494,Z1553,Z1553⟩,⟨(R u37 Z2719 37),(R (R Z7064 u52 52) u116 116),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3463,Z7766,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z5770 u48 48),Z1114,Z1114⟩,⟨(R u37 Z1883 37),(R Z6729 u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2937 121),(R Z7307 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z484 u14 14),Z3880,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u72 Z1246 72),(R Z6025 u68 68),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2201 108),(R Z6836 u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3176,(R Z7540 u104 104),Z3176,Z3176⟩⟩,⟨⟨(R Z720 u80 80),(R Z5105 u14 14),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1429 91),Z6254,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6974 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3310,(R (R Z7674 u52 52) u116 116),Z3310,Z3310⟩⟩,⟨⟨Z930,Z5321,Z930,Z930⟩,⟨(R u91 Z1596 91),(R (R Z6554 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),(R (R Z7141 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3519,Z7795,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3757,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1149,Z5870,Z1149,Z1149⟩,⟨(R u37 Z1971 37),(R Z6754 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2955 57),Z7347,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z511,(R Z4905 u14 14),Z511,Z511⟩,⟨Z1330,Z6078,Z1330,Z1330⟩,⟨(R u108 Z2264 108),(R (R Z6858 u68 68) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3200,(R Z7575 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z744,(R Z5125 u14 14),Z744,Z744⟩,⟨Z1496,Z6357,Z1496,Z1496⟩,⟨Z2561,Z7000,Z2561,Z2561⟩,⟨Z3343,Z7703,Z3343,Z3343⟩⟩,⟨⟨(R u91 Z977 91),(R Z5457 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1636,Z6590,Z1636,Z1636⟩,⟨Z2824,(R Z7202 u85 85),Z2824,Z2824⟩,⟨Z3568,(R (R Z7837 u52 52) u116 116),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R (R Z7845 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z989,Z5467,Z989,Z989⟩,⟨Z1650,(R Z6609 u104 104),Z1650,Z1650⟩,⟨Z2832,(R Z7215 u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3776,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1157,Z5919,Z1157,Z1157⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z6760 u52 52) u68 68) u116 116),(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨(R u121 Z2976 121),Z7359,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4957,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1349,(R (R Z6086 u52 52) u116 116),Z1349,Z1349⟩,⟨(R u108 Z2270 108),(R (R (R Z6870 u52 52) u68 68) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3207,(R Z7586 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z765,(R Z5132 u14 14),Z765,Z765⟩,⟨Z1504,(R (R Z6385 u52 52) u116 116),Z1504,Z1504⟩,⟨Z2585,(R Z7010 u104 104),Z2585,Z2585⟩,⟨Z3359,Z7720,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z5590,Z1044,Z1044⟩,⟨(R u102 Z1750 102),Z6667,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2874,Z7245,Z2874,Z2874⟩⟩,⟨⟨(R u72 Z332 72),Z3823,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1183,(R Z5982 u68 68),Z1183,Z1183⟩,⟨Z2135,(R (R Z6798 u68 68) u104 104),Z2135,Z2135⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7394 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z589 u44 44),(R Z5075 u14 14),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),Z6170,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6911,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3252,(R (R Z7609 u85 85) u104 104),Z3252,Z3252⟩⟩,⟨⟨(R u1 Z840 1),(R Z5162 u14 14),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1534,(R (R (R Z6433 u52 52) u85 85) u116 116),Z1534,Z1534⟩,⟨Z2639,(R (R Z7033 u52 52) u116 116),Z2639,Z2639⟩,⟨Z3415,(R Z7747 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z5734 u48 48),Z1103,Z1103⟩,⟨Z1819,(R Z6714 u68 68),Z1819,Z1819⟩,⟨(R u57 Z2925 57),(R Z7270 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u72 Z1230 72),(R Z6010 u68 68),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2163,(R Z6818 u68 68),Z2163,Z2163⟩,⟨(R u121 Z3138 121),Z7512,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5092 u14 14),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1401 27),(R (R Z6220 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,(R (R Z6955 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3279,Z7643,Z3279,Z3279⟩⟩,⟨⟨Z906,(R Z5189 u14 14),Z906,Z906⟩,⟨(R u27 Z1564 27),(R (R Z6520 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2757,(R Z7101 u85 85),Z2757,Z2757⟩,⟨Z3475,(R Z7773 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z5812,Z1133,Z1133⟩,⟨(R u102 (R u101 Z1938 101) 102),(R Z6737 u68 68),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨(R u121 Z2944 121),(R Z7320 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z495,Z3888,Z495,Z495⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6052 u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2250 108),(R Z6843 u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3183,(R Z7545 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z725 16),(R Z5110 u14 14),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1455,Z6270,Z1455,Z1455⟩,⟨Z2511,Z6983,Z2511,Z2511⟩,⟨Z3316,(R (R Z7683 u52 52) u116 116),Z3316,Z3316⟩⟩,⟨⟨Z935,Z5421,Z935,Z935⟩,⟨(R u16 Z1609 16),Z6566,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u102 Z2798 102),(R (R Z7159 u52 52) u116 116),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3536,(R Z7807 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,Z5479,Z1003,Z1003⟩,⟨(R Z1657 u80 80),(R (R (R Z6615 u52 52) u104 104) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z7221 u85 85),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3786,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1162,Z5950,Z1162,Z1162⟩,⟨(R u57 Z2067 57),(R Z6767 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2980 121),(R Z7371 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z5038 u48 48),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1353,Z6090,Z1353,Z1353⟩,⟨(R u108 Z2275 108),(R (R (R Z6874 u52 52) u68 68) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3211,(R Z7592 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z771 u80 80),(R Z5137 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1511,Z6391,Z1511,Z1511⟩,⟨(R Z2589 u116 116),(R Z7014 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3376,(R (R Z7728 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,Z5595,Z1065,Z1065⟩,⟨Z1765,(R (R Z6676 u52 52) u116 116),Z1765,Z1765⟩,⟨Z2887,(R (R Z7253 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3829,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R Z1195 u85 85),(R Z5990 u68 68),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2140 u44 44),(R Z6804 u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u108 Z3094 108),(R Z7490 u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z618,(R Z5079 u14 14),Z618,Z618⟩,⟨(R u91 Z1385 91),Z6187,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2355 u14 14) u38 38) u48 48),Z6922,(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R (R Z2355 u14 14) u38 38) u48 48)⟩,⟨Z3260,(R Z7620 u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z5172 u14 14) u48 48),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1539,(R Z6438 u85 85),Z1539,Z1539⟩,⟨Z2646,Z7048,Z2646,Z2646⟩,⟨Z3433,(R (R Z7759 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3694,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1107,Z5747,Z1107,Z1107⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6721 u68 68),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2930 121),Z7281,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨Z1236,(R (R (R Z6016 u52 52) u68 68) u116 116),Z1236,Z1236⟩,⟨(R Z2191 u44 44),(R Z6826 u68 68),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3166,(R (R Z7527 u52 52) u116 116),Z3166,Z3166⟩⟩,⟨⟨Z705,(R Z5096 u14 14),Z705,Z705⟩,⟨(R u91 Z1422 91),Z6224,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6961 u85 85),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3294,Z7650,Z3294,Z3294⟩⟩,⟨⟨Z913,Z5212,Z913,Z913⟩,⟨(R u91 Z1580 91),Z6525,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,Z7119,Z2764,Z2764⟩,⟨Z3495,Z7784,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3746,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1138,(R Z5847 u48 48),Z1138,Z1138⟩,⟨(R (R u102 Z1957 102) u104 104),(R (R (R Z6744 u52 52) u68 68) u116 116),(R (R u102 Z1957 102) u104 104),(R (R u102 Z1957 102) u104 104)⟩,⟨(R u57 Z2948 57),(R Z7329 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z501,(R Z4179 u14 14),Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6062,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2255 108),(R (R Z6848 u68 68) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3193,(R (R Z7557 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z729 16),(R Z5114 u14 14),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1467,(R (R Z6279 u52 52) u116 116),Z1467,Z1467⟩,⟨Z2541,Z6990,Z2541,Z2541⟩,⟨Z3322,Z7694,Z3322,Z3322⟩⟩,⟨⟨(R u27 Z945 27),Z5432,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u16 Z1620 16),Z6578,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2810,Z7164,Z2810,Z2810⟩,⟨Z3545,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1014 u52 52),(R Z5492 u48 48),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6621 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2859,Z7229,Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3792,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1168,(R Z5966 u68 68),Z1168,Z1168⟩,⟨(R u57 Z2083 57),(R (R Z6771 u68 68) u104 104),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7375 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z5061 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1357,Z6095,Z1357,Z1357⟩,⟨(R u37 Z2285 37),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3233,(R (R Z7597 u85 85) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R Z775 u80 80),(R Z5148 u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1521 u14 14),(R Z6408 u85 85),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2593 u116 116),Z7024,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3384,(R (R Z7737 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5661,Z1095,Z1095⟩,⟨Z1789,(R (R Z6690 u52 52) u116 116),Z1789,Z1789⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7257 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z406,Z3837,Z406,Z406⟩,⟨Z1201,(R (R Z5997 u68 68) u104 104),Z1201,Z1201⟩,⟨(R u108 Z2145 108),(R (R Z6809 u68 68) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3106 57),(R Z7496 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z642 u14 14),(R Z5084 u14 14),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1391 91),Z6200,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,(R (R Z6928 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3265,(R Z7624 u85 85),Z3265,Z3265⟩⟩,⟨⟨Z883,(R (R Z5176 u14 14) u48 48),Z883,Z883⟩,⟨Z1550,Z6471,Z1550,Z1550⟩,⟨(R u37 Z2710 37),Z7057,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3446,(R (R Z7763 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z5751,Z1111,Z1111⟩,⟨(R u37 Z1880 37),(R Z6726 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2934 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z480 u14 14),Z3876,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u72 Z1243 72),(R Z6022 u68 68),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2196,(R Z6833 u68 68),Z2196,Z2196⟩,⟨Z3173,Z7534,Z3173,Z3173⟩⟩,⟨⟨Z716,(R Z5100 u14 14),Z716,Z716⟩,⟨(R u91 Z1426 91),Z6245,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,(R (R (R Z6967 u52 52) u85 85) u116 116),Z2464,Z2464⟩,⟨Z3304,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3304,Z3304⟩⟩,⟨⟨Z924,Z5266,Z924,Z924⟩,⟨(R u91 Z1590 91),Z6546,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2774 u38 38),(R (R Z7133 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3512,(R (R Z7792 u52 52) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3752,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1145 u85 85),(R Z5851 u48 48),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z6751 u68 68) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2952 57),Z7337,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z508,(R Z4527 u48 48),Z508,Z508⟩,⟨Z1319,(R Z6069 u104 104),Z1319,Z1319⟩,⟨(R u108 Z2259 108),(R Z6853 u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3197,(R (R Z7570 u85 85) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z737,(R Z5121 u14 14),Z737,Z737⟩,⟨Z1483,Z6289,Z1483,Z1483⟩,⟨Z2558,(R (R Z6997 u52 52) u116 116),Z2558,Z2558⟩,⟨Z3339,Z7700,Z3339,Z3339⟩⟩,⟨⟨(R u91 Z970 91),Z5452,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u16 Z1626 16),(R (R Z6585 u52 52) u116 116),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2816,(R (R Z7169 u52 52) u116 116),Z2816,Z2816⟩,⟨Z3563,(R Z7816 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1038 u68 68) u116 116),Z5509,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R Z1733 u38 38),(R (R Z6658 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2867,(R (R Z7234 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R Z323 u8 8),Z3814,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1174,(R Z5976 u68 68),Z1174,Z1174⟩,⟨Z2117,(R Z6776 u68 68),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7389,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z5069 u14 14),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1369 27),(R (R Z6153 u52 52) u116 116),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2294 37),(R Z6883 u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3240,(R Z7603 u85 85),Z3240,Z3240⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R Z5153 u14 14),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨Z1527,(R Z6425 u85 85),Z1527,Z1527⟩,⟨(R Z2616 u52 52),Z7029,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3390,(R Z7743 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,(R Z5718 u48 48),Z1099,Z1099⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6694 u52 52) u116 116),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u57 Z2914 57),(R Z7266 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z424 1),Z3854,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1214,(R Z6006 u68 68),Z1214,Z1214⟩,⟨(R u108 Z2155 108),(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3118 57),Z7506,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z5088 u14 14),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),Z6214,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2404 u48 48),Z6949,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3271,(R Z7630 u85 85),Z3271,Z3271⟩⟩,⟨⟨Z895,(R Z5184 u14 14),Z895,Z895⟩,⟨(R u27 Z1554 27),Z6498,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2720 37),Z7089,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3469,Z7767,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1115,(R Z5771 u48 48),Z1115,Z1115⟩,⟨(R u37 Z1885 37),(R Z6730 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2939 121),Z7308,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z485 u14 14),Z3881,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u72 Z1247 72),Z6034,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2203 108),(R Z6837 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3178,(R Z7541 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R Z721 u80 80),(R Z5106 u14 14),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1446,Z6257,Z1446,Z1446⟩,⟨Z2488,Z6976,Z2488,Z2488⟩,⟨Z3311,Z7676,Z3311,Z3311⟩⟩,⟨⟨Z931,Z5340,Z931,Z931⟩,⟨(R u91 Z1597 91),(R (R Z6555 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u102 Z2791 102),Z7142,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3521,(R Z7803 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3763,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1150,Z5871,Z1150,Z1150⟩,⟨(R u37 Z1972 37),(R Z6755 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2956 57),Z7350,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4906 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1331,Z6079,Z1331,Z1331⟩,⟨(R u108 Z2265 108),(R (R (R (R Z6859 u52 52) u68 68) u104 104) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3201,(R Z7578 u85 85),Z3201,Z3201⟩⟩,⟨⟨Z750,(R Z5127 u14 14),Z750,Z750⟩,⟨(R Z1499 u85 85),Z6358,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2563 u52 52),(R Z7001 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3351,Z7704,Z3351,Z3351⟩⟩,⟨⟨(R u91 Z979 91),Z5461,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1641,Z6593,Z1641,Z1641⟩,⟨Z2827,Z7203,Z2827,Z2827⟩,⟨Z3572,(R (R Z7838 u52 52) u116 116),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7846,(R u1 Z6 1)⟩,⟨Z992,(R Z5474 u48 48),Z992,Z992⟩,⟨(R Z1653 u80 80),(R Z6612 u104 104),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2839,(R Z7217 u85 85),Z2839,Z2839⟩⟩,⟨⟨Z247,Z3780,Z247,Z247⟩,⟨Z1158,(R Z5922 u104 104),Z1158,Z1158⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6761 u68 68),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2977 121),Z7360,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4959 u48 48),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1350,(R (R Z6087 u52 52) u116 116),Z1350,Z1350⟩,⟨(R u108 Z2271 108),(R Z6871 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3208,(R Z7588 u85 85),Z3208,Z3208⟩⟩,⟨⟨Z766,(R Z5134 u14 14),Z766,Z766⟩,⟨Z1505,(R (R Z6387 u52 52) u116 116),Z1505,Z1505⟩,⟨Z2586,(R Z7011 u104 104),Z2586,Z2586⟩,⟨Z3372,(R (R Z7723 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,(R Z5591 u48 48),Z1051,Z1051⟩,⟨(R u102 Z1751 102),(R (R Z6673 u52 52) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2875,Z7248,Z2875,Z2875⟩⟩,⟨⟨(R u72 Z334 72),Z3824,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1184,(R Z5984 u68 68),Z1184,Z1184⟩,⟨Z2136,(R Z6800 u68 68),Z2136,Z2136⟩,⟨(R Z3074 u52 52),Z7395,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u108 Z595 108),(R Z5076 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1381 91),(R Z6181 u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2351 u14 14) u38 38) u48 48),Z6912,(R (R (R Z2351 u14 14) u38 38) u48 48),(R (R (R Z2351 u14 14) u38 38) u48 48)⟩,⟨Z3257,(R (R Z7610 u85 85) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z842 1),(R Z5163 u14 14),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1536,(R (R (R Z6434 u52 52) u85 85) u116 116),Z1536,Z1536⟩,⟨(R Z2642 u116 116),Z7035,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3417,Z7754,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z5735 u48 48),Z1104,Z1104⟩,⟨Z1822,(R Z6715 u68 68),Z1822,Z1822⟩,⟨(R u57 Z2926 57),(R Z7271 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1232,(R (R (R Z6013 u52 52) u68 68) u116 116),Z1232,Z1232⟩,⟨Z2168,(R Z6823 u68 68),Z2168,Z2168⟩,⟨(R u121 Z3144 121),(R (R Z7518 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z702,(R Z5093 u14 14),Z702,Z702⟩,⟨(R u27 Z1402 27),Z6221,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,Z6956,Z2427,Z2427⟩,⟨Z3282,(R Z7644 u104 104),Z3282,Z3282⟩⟩,⟨⟨Z907,(R Z5190 u14 14),Z907,Z907⟩,⟨(R u27 Z1566 27),Z6521,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2758,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2758,Z2758⟩,⟨Z3483,(R Z7774 u104 104),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R Z5819 u48 48),Z1134,Z1134⟩,⟨(R u102 (R u101 Z1939 101) 102),(R Z6739 u68 68),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨(R u121 Z2945 121),(R (R Z7324 u85 85) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6057,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2252 108),(R (R (R Z6844 u52 52) u68 68) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3186,(R (R Z7553 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z726 16),(R Z5111 u14 14),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1456,Z6273,Z1456,Z1456⟩,⟨(R u121 Z2516 121),Z6986,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3317,(R (R Z7684 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z936,Z5422,Z936,Z936⟩,⟨(R u16 Z1614 16),(R Z6570 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2801 u117 117),Z7160,(R Z2801 u117 117),(R Z2801 u117 117)⟩,⟨Z3538,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3596,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1006,(R Z5488 u48 48),Z1006,Z1006⟩,⟨(R Z1658 u80 80),(R (R (R Z6616 u52 52) u104 104) u116 116),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R (R Z7223 u52 52) u85 85) u116 116),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3787,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1163,(R Z5954 u68 68),Z1163,Z1163⟩,⟨(R u57 Z2070 57),(R Z6768 u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2981 121),(R Z7372 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z5039 u48 48),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1354,Z6091,Z1354,Z1354⟩,⟨(R u37 Z2278 37),(R Z6875 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3219,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5141 u14 14) u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1513,Z6393,Z1513,Z1513⟩,⟨(R Z2590 u116 116),(R Z7015 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3378,(R (R Z7729 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1066,Z5596,Z1066,Z1066⟩,⟨Z1786,Z6678,Z1786,Z1786⟩,⟨Z2889,Z7254,Z2889,Z2889⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3830,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R Z1196 u85 85),(R Z5993 u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2141 u44 44),(R (R Z6806 u68 68) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u108 Z3097 108),(R Z7492 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z637,(R (R Z5081 u14 14) u48 48),Z637,Z637⟩,⟨(R u91 Z1387 91),Z6194,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u102 Z2369 102),(R Z6924 u104 104),(R u102 Z2369 102),(R u102 Z2369 102)⟩,⟨Z3262,(R Z7621 u85 85),Z3262,Z3262⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z5173 u14 14) u48 48),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,(R Z6439 u85 85),Z1545,Z1545⟩,⟨(R u37 Z2703 37),(R (R Z7049 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3434,Z7760,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨Z1108,Z5748,Z1108,Z1108⟩,⟨(R u108 Z1846 108),(R Z6722 u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2931 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨(R u72 Z1237 72),(R Z6018 u68 68),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2193 u44 44),(R Z6827 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3167,Z7528,Z3167,Z3167⟩⟩,⟨⟨Z706,(R Z5097 u14 14),Z706,Z706⟩,⟨(R u91 Z1423 91),Z6225,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2433 u103 103),(R Z6962 u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3297,Z7654,Z3297,Z3297⟩⟩,⟨⟨Z914,Z5230,Z914,Z914⟩,⟨(R u91 Z1584 91),Z6534,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2766,(R (R Z7124 u52 52) u116 116),Z2766,Z2766⟩,⟨Z3508,(R (R Z7787 u52 52) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z149,Z3747,Z149,Z149⟩,⟨Z1139,(R Z5848 u48 48),Z1139,Z1139⟩,⟨(R u37 Z1959 37),(R Z6745 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2949 57),Z7332,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z504,(R Z4287 u48 48),Z504,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6065,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2256 108),(R Z6850 u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3194,(R (R Z7561 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z732 16),(R Z5115 u14 14),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1469,(R (R Z6280 u52 52) u116 116),Z1469,Z1469⟩,⟨Z2547,(R Z6993 u104 104),Z2547,Z2547⟩,⟨Z3326,Z7695,Z3326,Z3326⟩⟩,⟨⟨(R u27 Z954 27),Z5437,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,Z6579,Z1621,Z1621⟩,⟨Z2811,Z7165,Z2811,Z2811⟩,⟨Z3546,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1016,Z5506,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6623 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2861,(R Z7230 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z290,Z3810,Z290,Z290⟩,⟨Z1169,(R Z5967 u68 68),Z1169,Z1169⟩,⟨(R u121 Z2093 121),(R Z6773 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7384 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z560,(R Z5063 u14 14),Z560,Z560⟩,⟨(R u27 Z1362 27),Z6098,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2287 37),(R (R (R Z6880 u52 52) u68 68) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3234,(R Z7599 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z783 16),(R Z5149 u14 14),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1524 u14 14),(R Z6410 u85 85),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2594,Z7026,Z2594,Z2594⟩,⟨Z3385,Z7738,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R Z5665 u48 48),Z1096,Z1096⟩,⟨Z1799,(R (R Z6691 u52 52) u116 116),Z1799,Z1799⟩,⟨(R (R Z2908 u104 104) u116 116),Z7259,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3839,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1202,(R (R Z5999 u68 68) u104 104),Z1202,Z1202⟩,⟨(R u108 Z2147 108),(R (R (R Z6810 u68 68) u85 85) u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3111 57),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z643 u14 14),(R Z5085 u14 14),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1393 91),(R Z6201 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2394,Z6929,Z2394,Z2394⟩,⟨Z3266,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3266,Z3266⟩⟩,⟨⟨Z885,(R (R Z5177 u14 14) u48 48),Z885,Z885⟩,⟨Z1551,(R (R Z6477 u52 52) u116 116),Z1551,Z1551⟩,⟨(R u37 Z2714 37),(R Z7060 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3447,(R (R Z7764 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,Z5752,Z1112,Z1112⟩,⟨(R u37 Z1881 37),(R (R (R Z6727 u52 52) u68 68) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2935 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z481 u14 14),Z3877,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u72 Z1244 72),(R Z6023 u68 68),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2197 108),(R Z6834 u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3174,(R (R Z7535 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨(R Z718 u80 80),(R Z5101 u14 14),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1427 91),Z6247,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2467 108),(R Z6969 u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3308,(R Z7665 u104 104),Z3308,Z3308⟩⟩,⟨⟨Z925,(R Z5294 u48 48),Z925,Z925⟩,⟨(R u91 Z1591 91),Z6550,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2776 u38 38),Z7134,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3515,(R (R Z7793 u52 52) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3754,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1146 u85 85),(R Z5852 u48 48),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1969 37),(R Z6752 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2953 57),Z7338,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z509,Z4573,Z509,Z509⟩,⟨Z1324,(R Z6071 u104 104),Z1324,Z1324⟩,⟨(R u108 Z2260 108),(R Z6854 u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3198,(R Z7572 u85 85),Z3198,Z3198⟩⟩,⟨⟨Z739,(R Z5123 u14 14),Z739,Z739⟩,⟨(R Z1494 u85 85),(R Z6349 u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2559,Z6998,Z2559,Z2559⟩,⟨Z3340,(R (R Z7701 u52 52) u116 116),Z3340,Z3340⟩⟩,⟨⟨(R u91 Z971 91),Z5454,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,(R (R Z6586 u52 52) u116 116),Z1628,Z1628⟩,⟨Z2817,Z7176,Z2817,Z2817⟩,⟨Z3564,(R Z7817 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1039 u68 68) u116 116),(R Z5544 u48 48),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R Z1734 u38 38),(R (R Z6659 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2868,Z7236,Z2868,Z2868⟩⟩,⟨⟨(R Z324 u8 8),Z3816,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1180,(R (R Z5977 u68 68) u85 85),Z1180,Z1180⟩,⟨Z2122,(R Z6777 u68 68),Z2122,Z2122⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7390,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z576 16),(R Z5071 u14 14),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1377 27),(R (R Z6154 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),(R (R Z6897 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3245,(R (R Z7606 u85 85) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R Z5154 u14 14),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨Z1529,(R Z6427 u85 85),Z1529,Z1529⟩,⟨(R Z2618 u52 52),Z7030,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3403,(R (R (R Z7744 u52 52) u104 104) u116 116),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,Z5723,Z1100,Z1100⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6696 u52 52) u116 116),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u57 Z2917 57),(R Z7267 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z429,Z3858,Z429,Z429⟩,⟨(R Z1224 u8 8),(R Z6007 u68 68),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2156 108),(R (R Z6815 u68 68) u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z3123 57),(R (R Z7508 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5089 u14 14),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1397 27),(R (R Z6217 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2405 u48 48),Z6950,(R Z2405 u48 48),(R Z2405 u48 48)⟩,⟨Z3273,(R (R Z7639 u52 52) u116 116),Z3273,Z3273⟩⟩,⟨⟨Z896,(R Z5185 u14 14),Z896,Z896⟩,⟨(R u27 Z1558 27),Z6500,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2753,Z7090,Z2753,Z2753⟩,⟨Z3470,(R Z7770 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1117,(R Z5772 u48 48),Z1117,Z1117⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6732 u68 68),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7312 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨Z1249,Z6045,Z1249,Z1249⟩,⟨(R u108 Z2205 108),(R Z6839 u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3179,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3179,Z3179⟩⟩,⟨⟨Z722,(R Z5107 u14 14),Z722,Z722⟩,⟨Z1447,Z6258,Z1447,Z1447⟩,⟨(R u57 Z2490 57),(R (R Z6978 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3312,(R (R Z7678 u52 52) u116 116),Z3312,Z3312⟩⟩,⟨⟨Z932,Z5341,Z932,Z932⟩,⟨(R u91 Z1598 91),(R (R Z6556 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u102 Z2793 102),(R Z7146 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3524,(R (R (R Z7804 u52 52) u104 104) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3769,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1151,Z5872,Z1151,Z1151⟩,⟨(R u37 Z1973 37),(R (R Z6756 u68 68) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2973 121),Z7353,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4909 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1344,Z6081,Z1344,Z1344⟩,⟨(R u108 Z2267 108),(R (R Z6860 u68 68) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3202,(R Z7579 u85 85),Z3202,Z3202⟩⟩,⟨⟨Z761,(R Z5128 u14 14),Z761,Z761⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,⟨(R Z2565 u52 52),Z7003,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3352,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z980 91),Z5462,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1643,(R Z6606 u104 104),Z1643,Z1643⟩,⟨Z2829,Z7205,Z2829,Z2829⟩,⟨Z3574,(R (R Z7839 u52 52) u116 116),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31681 ok31681)
