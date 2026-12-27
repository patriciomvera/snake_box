import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s19470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (node (lf 106113677910169) (lf 6641584557038233780252) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 1540156) (lf 106115557105825) (lf 106115557105825)) (lf 1144045712696983726)) (node (node (lf 900812294652502150) (lf 1135014320159031342) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1417261) (lf 9150620980841263448104) (lf 1417261) (lf 1417261)) (lf 7449862223) (lf 14020102025499227619388)) (node (node (lf 10671546503) (lf 94568200896536) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675520925844) (lf 9372063014101892137072) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 68725718556701) (lf 141303419248833)) (node (node (lf 121506572230805) (lf 116560715481146) (lf 121506572230805) (lf 121506572230805)) (node (lf 95509714830349899919622172) (lf 87970862596116) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1876069) (lf 3522875))) (node (node (node (lf 1597603) (lf 878287699444989976) (lf 1597603) (lf 1597603)) (node (lf 3557138473) (lf 7084387479601361141788) (lf 3557138473) (lf 3557138473)) (node (lf 1630403) (lf 1622086) (lf 1630403) (lf 1630403)) (lf 2056403)) (node (node (lf 9961593097067773902854) (lf 1080971125838446656) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11142328850567662002190) (lf 9150485875051465343020) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 14698569875) (lf 70927023726687)) (node (node (lf 101715631349897) (lf 138548935098396) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 130851011411976) (lf 8120639541) (lf 8120639541)) (lf 1135030266232471708) (lf 3244301)) (node (node (lf 8117414157133615939732) (lf 126457259802696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100905971885) (lf 8117288053041151606810) (lf 139100905971885) (lf 139100905971885)) (lf 130857387475110) (lf 3227975))) (node (node (node (lf 13221601413) (lf 900827138327379996) (lf 13221601413) (lf 13221601413)) (node (lf 15503532199) (lf 7822176178857304195102) (lf 15503532199) (lf 15503532199)) (lf 1630279) (lf 16980549845)) (node (node (lf 29139004497941) (lf 1035944475614822484) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 8412670166292385923136) (lf 1450033) (lf 1450033)) (lf 1098995421161226388) (lf 70927023808625)) (node (node (lf 981871590655615122) (lf 102265856147496) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 6936696424625011425292) (lf 16711622809) (lf 16711622809)) (lf 1144037465621479638) (lf 3490073)) (node (node (lf 122606352326807) (lf 138553498501216) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 96767761055776) (lf 8523341883) (lf 8523341883)) (lf 8120999977) (lf 3277151))) (node (node (node (lf 1122313) (lf 878300894658461736) (lf 1122313) (lf 1122313)) (node (lf 101166882300070) (lf 7822284270745919422504) (lf 101166882300070) (lf 101166882300070)) (lf 13490512069) (lf 8389615723)) (node (node (lf 117110136316053) (lf 1035953271707844708) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 9150611997831264501844) (lf 132504104607919) (lf 132504104607919)) (lf 6241869851) (lf 141304359002353)) (node (node (lf 33537319477269) (lf 116559775957036) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 8191345237617185357836) (lf 35738222026781) (lf 35738222026781)) (lf 123710025212065) (lf 3178801)) (node (node (lf 53328528793629) (lf 7895963151853741735960) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567473) (lf 9445804910420125663264) (lf 70922862567473) (lf 70922862567473)) (lf 61030076833839) (lf 3506553)))) (node (node (node (node (lf 286727) (lf 13087752250) (lf 286727) (lf 286727)) (node (lf 123705863938201) (lf 7895963154052764991516) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695665) (lf 130854501072956) (lf 141300197695665) (lf 141300197695665)) (lf 8657969201)) (node (node (lf 221195) (lf 1035935128759353396) (lf 221195) (lf 221195)) (node (lf 4094009357) (lf 6862999537914772619308) (lf 4094009357) (lf 4094009357)) (lf 16107962568) (lf 139105067049149)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (node (lf 516119) (lf 81372987424776) (lf 516119) (lf 516119)) (lf 12839492372788973043740) (lf 9482770504547611443392)) (node (node (lf 88521223348365) (lf 139650460008506) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399665325) (lf 96766955749396) (lf 103916399665325) (lf 103916399665325)) (lf 15369781444) (lf 3408193))) (node (node (node (lf 73733) (lf 878307490654584856) (lf 73733) (lf 73733)) (node (lf 10773348927599370633250) (lf 9150485866255372320796) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 55531042054213) (lf 122060555403356) (lf 55531042054213) (lf 55531042054213)) (lf 8389599349)) (node (node (lf 10604372102) (lf 954873085252239432) (lf 10604372102) (lf 10604372102)) (node (lf 16040468655) (lf 9150620983040286703660) (lf 16040468655) (lf 16040468655)) (lf 64327672045589) (lf 141304358887647)) (node (node (lf 828746454143238280) (lf 105563719991326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 5903624713299868942348) (lf 3825541145) (lf 3825541145)) (lf 69825498701855) (lf 3162383)) (node (node (lf 18144022454287) (lf 139651399532616) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697964) (lf 103364428267546) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6913040457) (lf 3162443))) (node (node (node (lf 4764803079) (lf 1026927927893983260) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 7084324435803647606824) (lf 15503581351) (lf 15503581351)) (lf 98531217821735768159698950) (lf 16443416757)) (node (node (lf 83417800140907063963435012) (lf 1144030866671910996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 9371954901322555981888) (lf 62125695688745) (lf 62125695688745)) (lf 52232641372183) (lf 70927023743041)) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (node (lf 11585104751533025091610) (lf 9445453618654073847820) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1144036915530088606) (lf 3326235)) (node (node (lf 105014032031887) (lf 138553766936676) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 103364830920736) (lf 12953575611) (lf 12953575611)) (lf 7583899689) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 1008913530189774888) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745468579) (lf 8412616109902717845544) (lf 11745468579) (lf 11745468579)) (lf 110514207752328) (lf 16980599019)) (node (node (lf 7822230220957885309074) (lf 1144039662764933220) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607913) (lf 9298240000213807661152) (lf 132504104607913) (lf 132504104607913)) (lf 16846135515) (lf 141304358969569)) (node (node (lf 51131384602653) (lf 131952938975276) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 81373390077966) (lf 68723570860085) (lf 68723570860085)) (lf 17248821469) (lf 3375413)) (node (node (lf 35736342732825) (lf 8855193843688383250456) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288241712) (lf 108863462883376) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 132507192090855) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (node (lf 1008894837821505688) (lf 9150341751067296202780) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9445602264933595545776) (lf 1605700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17248952497)) (node (node (lf 1206988891270258698) (lf 954870335869190202) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511117) (lf 7084387488397454164012) (lf 103915728511117) (lf 103915728511117)) (lf 16107962568) (lf 139104664395965)) (node (node (lf 10330428896601853558792) (lf 95667980976156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515671) (lf 96766150443016) (lf 1515671) (lf 1515671)) (lf 139103322218709) (lf 3383707)) (node (node (lf 121506840682637) (lf 125357211287616) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 8117459186528457113620) (lf 139100906021021) (lf 139100906021021)) (lf 1892455) (lf 3178821))) (node (node (node (lf 4630618117) (lf 1008913529116033048) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927599370633220) (lf 8486529180390187106332) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 125908377215173) (lf 1818718) (lf 125908377215173) (lf 125908377215173)) (lf 8389566549)) (node (node (lf 1812111379) (lf 1035937878545055816) (lf 1812111379) (lf 1812111379)) (node (lf 11745419407) (lf 9372062976718496792620) (lf 11745419407) (lf 11745419407)) (lf 117112149942421) (lf 1153061709118423230)) (node (node (lf 32437673631771) (lf 123155906297886) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 8117234002149041668108) (lf 12416622761) (lf 12416622761)) (lf 123710025195735) (lf 3293455)) (node (node (lf 52228882915343) (lf 136353669906516) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 108861986488346) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7584145449) (lf 3359063))) (node (node (node (lf 10134560903) (lf 1144021518205829148) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 8486313014205142695976) (lf 26940786663433) (lf 26940786663433)) (lf 963880284776317062) (lf 141303956283577)) (node (node (lf 83418980840616371656237060) (lf 1117010368419266646) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62126769446953) (lf 9298276011418640646208) (lf 62126769446953) (lf 62126769446953)) (lf 122060220809366) (lf 70926889590849)) (node (node (lf 51129505521691) (lf 131952670539816) (lf 51129505521691) (lf 51129505521691)) (node (lf 16845873339) (lf 107761535320076) (lf 16845873339) (lf 16845873339)) (lf 70925010329633) (lf 3178785)) (node (node (lf 7010483411371519295630) (lf 138554572243056) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 108862389141536) (lf 12819325103) (lf 12819325103)) (lf 7449960547) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 1135014319756378152) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550791331) (lf 8412679160297501147176) (lf 12550791331) (lf 12550791331)) (lf 12175328519692063621130) (lf 17114816731)) (node (node (lf 2080579607) (lf 1117024662070427760) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564863656) (lf 8855473108646722584676) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14967070875) (lf 141304224751841)) (node (node (lf 51131384569869) (lf 98967723868206) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 107761669537806) (lf 35738221977645) (lf 35738221977645)) (lf 1153045214564941984) (lf 3408183)) (node (node (lf 10625612834976808796184) (lf 9297933715856727310360) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228420168508112928) (lf 130853695766576) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 132507192058031) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 16107724912) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 7084324429206577840156) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 130855037943876) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2056437)) (node (node (lf 11543879812) (lf 954870336271843392) (lf 11543879812) (lf 11543879812)) (node (lf 61026184060943) (lf 9298023798844391161900) (lf 61026184060943) (lf 61026184060943)) (lf 14698586323) (lf 1153060609606779068)) (node (node (lf 88520954929289) (lf 116558702215196) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465954029718) (lf 108860778528776) (lf 104465954029718) (lf 104465954029718)) (lf 1135030266232520916) (lf 3293449)) (node (node (lf 121508719730837) (lf 138551351017536) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557073053) (lf 140747421515796) (lf 106115557073053) (lf 106115557073053)) (lf 131407143297191) (lf 3293509))) (node (node (node (lf 9463472261) (lf 1116999920173121560) (lf 9463472261) (lf 9463472261)) (node (lf 6912598055) (lf 9150666010240467468316) (lf 6912598055) (lf 6912598055)) (node (lf 954873085387358340) (lf 2097280) (lf 954873085387358340) (lf 954873085387358340)) (lf 16712114405)) (node (node (lf 14161191059) (lf 1144024269602144328) (lf 14161191059) (lf 14161191059)) (node (lf 16040452239) (lf 8486457139288823463994) (lf 16040452239) (lf 16040452239)) (lf 134704470204565) (lf 70927023841401)) (node (node (lf 102815008792731) (lf 139648580960286) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 84671790792716) (lf 12953526425) (lf 12953526425)) (lf 123710025162911) (lf 3277077)) (node (node (lf 88521357615247) (lf 139652339056726) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592287) (lf 130852219371546) (lf 4362592287) (lf 4362592287)) (lf 8121098341) (lf 3195229))) (node (node (node (lf 11208351879) (lf 1080971123556745246) (lf 11208351879) (lf 11208351879)) (node (lf 3288670217) (lf 8264979106917989695528) (lf 3288670217) (lf 3288670217)) (lf 4899528773) (lf 16712106168)) (node (node (lf 86321931657349) (lf 1080987068958376032) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124835161333678120) (lf 9150611991234194735176) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1794139) (lf 70926621089889)) (node (node (lf 33537051025421) (lf 95669054717996) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004373065261210) (lf 120955675049996) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1585337444088922144) (lf 3227941)) (node (node (lf 8191210140627843072142) (lf 139654889193596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 1310752) (lf 17114325167) (lf 17114325167)) (lf 1925347) (lf 3375481))) (node (node (node (lf 756688309476966532) (lf 963877534318641198) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128654538801314) (lf 8855464068462118993960) (lf 128654538801314) (lf 128654538801314)) (lf 15705260226) (lf 9372081034554964132026)) (node (node (lf 10268893319) (lf 1144050657881211000) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447573) (lf 9150666049822886068324) (lf 103916265447573) (lf 103916265447573)) (lf 1810525) (lf 141304224555201)) (node (node (lf 103914654638235) (lf 105565196386356) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311901) (lf 6936669407425293664276) (lf 68723839311901) (lf 68723839311901)) (lf 15369789603) (lf 3359035)) (node (node (lf 10625756967207516209176) (lf 8855464059666025971736) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 108864268189756) (lf 106115691323553) (lf 106115691323553)) (lf 1144046262788374758) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 13087637548) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 6862945485923151052828) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197728433) (lf 130854501072956) (lf 141300197728433) (lf 141300197728433)) (lf 1974385)) (node (node (lf 900812294652502148) (lf 900827139937992756) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4094042157) (lf 9298194933431208296488) (lf 4094042157) (lf 4094042157)) (lf 6375989263) (lf 114852675792889672658288700)) (node (node (lf 14429708439) (lf 98966247473176) (lf 14429708439) (lf 14429708439)) (node (lf 134152768102548) (lf 9372081028500401651824) (lf 134152768102548) (lf 134152768102548)) (lf 12839492374438441861204) (lf 9482770506747171700928)) (node (node (lf 103914386186381) (lf 123157785346106) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 8117288049742616723476) (lf 106115557187765) (lf 106115557187765)) (lf 827461) (lf 3309885))) (node (node (node (lf 873787397950718084) (lf 878297595049787416) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6778363945) (lf 9150422815860589019164) (lf 6778363945) (lf 6778363945)) (node (lf 1728707) (lf 130855172161606) (lf 1728707) (lf 1728707)) (lf 1859795)) (node (node (lf 9961593105863866925062) (lf 1116999922857476160) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702695) (lf 9298113870836938735660) (lf 11879702695) (lf 11879702695)) (lf 8043744303020015894674) (lf 14093889002893577404478)) (node (node (lf 6789122479188201341064) (lf 139648446742556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 120955406614536) (lf 4362543145) (lf 4362543145)) (lf 1826911) (lf 3260685)) (node (node (lf 8117414155484147122316) (lf 131954818023496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100905971869) (lf 87971265249306) (lf 139100905971869) (lf 139100905971869)) (lf 1071983720075411622) (lf 3260743))) (node (node (node (lf 13221666949) (lf 954870333855924252) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 8486313008707584557086) (lf 11745419427) (lf 11745419427)) (lf 56630687899719) (lf 16980549813)) (node (node (lf 46731190542357) (lf 1080980471888609364) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 8855446067257749012544) (lf 26941189365801) (lf 26941189365801)) (lf 9003002017000365523092) (lf 70927023808609)) (node (node (lf 981886983952629915) (lf 105564391079976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405299277976) (lf 87970325725196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1008928926708973726) (lf 3522841)) (node (node (lf 105014166282383) (lf 139653010145376) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 96767761055776) (lf 4228243487) (lf 4228243487)) (lf 6778593321) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 878307491728326696) (lf 40134926082057) (lf 40134926082057)) (node (lf 96768366002312) (lf 7896071247040891846696) (lf 96768366002312) (lf 96768366002312)) (lf 110514274869385) (lf 8389615675)) (node (node (lf 117110136348821) (lf 1080989267981631588) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766697) (lf 9298185950421209350228) (lf 106114751766697) (lf 106114751766697)) (lf 6376087579) (lf 141304359002337)) (node (node (lf 51129505521685) (lf 117659287601196) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 120955675049996) (lf 68723839311931) (lf 68723839311931)) (lf 17248821471) (lf 3211569)) (node (node (lf 35736342749209) (lf 8264898033328603856920) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862567457) (lf 103365904662576) (lf 70922862567457) (lf 70922862567457)) (lf 69826438324271) (lf 3539321)))) (node (node (node (node (lf 548871) (lf 13087801408) (lf 548871) (lf 548871)) (node (lf 123708011454621) (lf 8412471988117571960860) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 108864805060676) (lf 141300197695649) (lf 141300197695649)) (lf 17248952559)) (node (node (lf 1155085) (lf 1080971125033140276) (lf 1155085) (lf 1155085)) (node (lf 12685025453) (lf 7084360466799689891884) (lf 12685025453) (lf 12685025453)) (lf 1835208) (lf 141304224719069)) (node (node (lf 18143619751945) (lf 136349643374616) (lf 18143619751945) (lf 18143619751945)) (node (lf 1396149973103722518) (lf 84671522357256) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 123709890978005) (lf 3318163)) (node (node (lf 103914654638229) (lf 109964048269376) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021045) (lf 103364025614356) (lf 139100906021045) (lf 139100906021045)) (lf 134155788370116) (lf 3440961))) (node (node (node (lf 4630585349) (lf 900827138058944536) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923201055637508) (lf 9150593952646429409308) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 11953868501719538221060) (lf 1802332) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8121131093)) (node (node (lf 11678113926) (lf 963880284506996808) (lf 11678113926) (lf 11678113926)) (node (lf 97318524477583) (lf 9298239971626505338924) (lf 97318524477583) (lf 97318524477583)) (lf 12544308438262509879316) (lf 140203773386943)) (node (node (lf 828750302635278472) (lf 109961766567966) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639529) (lf 6936642381429482881036) (lf 8120639529) (lf 8120639529)) (lf 69825364418591) (lf 3211535)) (node (node (lf 52229017165851) (lf 123159530176596) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697948) (lf 8117414153830718210074) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6913040425) (lf 3342667))) (node (node (node (lf 1543626759) (lf 1035935127148740636) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 8412490009113151242280) (lf 15503515783) (lf 15503515783)) (lf 127008023060679) (lf 9298276040562678857908)) (node (node (lf 83418980732527781374738436) (lf 1026938375871692886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 9150666030031676768320) (lf 62126769446959) (lf 62126769446959)) (lf 1540282755446358038) (lf 70927023611969)) (node (node (lf 18143888236565) (lf 123156577386536) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341499) (lf 96766418878476) (lf 12819341499) (lf 12819341499)) (lf 1843297) (lf 3490077)) (node (node (lf 122606218076303) (lf 131956831289446) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 107762877497376) (lf 12953575599) (lf 12953575599)) (lf 8120770601) (lf 3490145))) (node (node (node (lf 79791760605869319544422404) (lf 1026927928699289640) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550791341) (lf 8486403086197690269736) (lf 12550791341) (lf 12550791341)) (lf 745551) (lf 16980599003)) (node (node (lf 7822230220957683957892) (lf 1080990367493259366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961229026328744) (lf 9372026976508780085344) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14832853147) (lf 141304358904001)) (node (node (lf 33537050976269) (lf 136350985551916) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 84671925010446) (lf 33539064438813) (lf 33539064438813)) (lf 15101304993) (lf 3391797)) (node (node (lf 53328528777241) (lf 9371702677753190219800) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268288241696) (lf 120958090969136) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 140203907735787) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079196) (lf 9297915703657241051164) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545760) (lf 130855037943876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 140753663541424)) (node (node (lf 9887652997285959254020) (lf 1080971125435793466) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103365905588364) (lf 9150422824656682041388) (lf 103365905588364) (lf 103365905588364)) (lf 5839167571) (lf 1153060609606975708)) (node (node (lf 10330428900450345598984) (lf 98966515908636) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564839) (lf 8117360100739585015816) (lf 1564839) (lf 1564839)) (lf 123709890928797) (lf 3178761)) (node (node (lf 121508719763613) (lf 126456722931776) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138605) (lf 120956211920916) (lf 106115557138605) (lf 106115557138605)) (lf 7449927751) (lf 3195205))) (node (node (node (lf 172037) (lf 1026927927625547800) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 8855464061865049227292) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 130856782774366) (lf 117111478853765) (lf 117111478853765)) (lf 8389566517)) (node (node (lf 5570207763) (lf 1080973874818842696) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 9372080991117006307372) (lf 16040452263) (lf 16040452263)) (lf 134705007206597) (lf 1153061708313116862)) (node (node (lf 85232590831888008332066826) (lf 126454441230366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 9445399575458545303564) (lf 12416622745) (lf 12416622745)) (lf 140202833862875) (lf 3326223)) (node (node (lf 86441664369572614550798358) (lf 138552693194836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 120956614574106) (lf 1564735) (lf 1564735)) (lf 8121016393) (lf 3408215))) (node (node (node (lf 11208302727) (lf 878300893987373086) (lf 11208302727) (lf 11208302727)) (node (lf 3288670217) (lf 9297969753449839362088) (lf 3288670217) (lf 3288670217)) (lf 1035937878814244998) (lf 17181909236)) (node (node (lf 86321931657363) (lf 1144031966183538774) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908654132681343016) (lf 9372062987713613070400) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 118211594469526) (lf 70926889525345)) (node (node (lf 15944730714125) (lf 136350717116456) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393243) (lf 9445615748240659480588) (lf 138001394393243) (lf 138001394393243)) (lf 70925010313249) (lf 3211553)) (node (node (lf 8191075032088930599054) (lf 139654083887216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 9445624766435030515744) (lf 12819325087) (lf 12819325087)) (lf 16040943843) (lf 3309935))) (node (node (node (lf 110511187370117) (lf 878300894926897196) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772016803) (lf 8412724196293774934056) (lf 15772016803) (lf 15772016803)) (lf 1794243) (lf 17114816699)) (node (node (lf 5838675991) (lf 1135039060579942512) (lf 5838675991) (lf 5838675991)) (node (lf 64325255864341) (lf 9150621013826612281444) (lf 64325255864341) (lf 64325255864341)) (lf 14698569883) (lf 141304224751809)) (node (node (lf 85837127663781805736280084) (lf 105564793733166) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 122055320911886) (lf 35738221977629) (lf 35738221977629)) (lf 6913040483) (lf 3424567)) (node (node (lf 10625756950164884652056) (lf 7822203197156533583896) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691421873) (lf 140749300564016) (lf 106115691421873) (lf 106115691421873)) (lf 140203907735727) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 9150359765465805717532) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 140750642741316) (lf 565315) (lf 565315)) (lf 2007267)) (node (node (lf 11544002701) (lf 1008913531800387648) (lf 11544002701) (lf 11544002701)) (node (lf 61026049777679) (lf 9371810775139363586092) (lf 61026049777679) (lf 61026049777679)) (lf 14295916691) (lf 1139548161054572732)) (node (node (lf 88520954912905) (lf 123155772080156) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515577) (lf 8781541966586139164680) (lf 1515577) (lf 1515577)) (lf 1008927827197329564) (lf 3326217)) (node (node (lf 121508719730829) (lf 139650862661696) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472877) (lf 120956211920916) (lf 139101174472877) (lf 139101174472877)) (lf 130857387704518) (lf 3342661))) (node (node (node (lf 10000343173) (lf 1144021517937393688) (lf 10000343173) (lf 10000343173)) (node (lf 11342766243) (lf 9298275991627431346204) (lf 11342766243) (lf 11342766243)) (node (lf 1026930679425286276) (lf 140753461313646) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16712114389)) (node (node (lf 14161240211) (lf 963886881576763476) (lf 14161240211) (lf 14161240211)) (node (lf 131403384938639) (lf 9150539925943575281722) (lf 131403384938639) (lf 131403384938639)) (lf 1098999269653364932) (lf 70927023841393)) (node (node (lf 120407194837147) (lf 94569274638376) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 8117261023746805940236) (lf 16711688377) (lf 16711688377)) (lf 140202833862815) (lf 3375385)) (node (node (lf 105014166282395) (lf 125359358771296) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 8191345245313766752282) (lf 8523358271) (lf 8523358271)) (lf 7584129097) (lf 3277149))) (node (node (node (lf 13355835527) (lf 1116999920575774750) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824393) (lf 9297996775047603634216) (lf 97318121824393) (lf 97318121824393)) (lf 40136939708425) (lf 17181909176)) (node (node (lf 99516339658901) (lf 1117015865977405536) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161333661736) (lf 9150620998433449492552) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 6376104027) (lf 70926621089857)) (node (node (lf 51129237069837) (lf 102266124582956) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 122055186694156) (lf 1548349) (lf 1548349)) (lf 1585337444088905760) (lf 3309861)) (node (node (lf 8191210140077751713934) (lf 6346436649659320827928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 130852622024736) (lf 17114325151) (lf 17114325151)) (lf 2056427) (lf 3408249))) (node (node (node (lf 900803497552822404) (lf 1008913530592428078) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128655344124076) (lf 9150611973642008690728) (lf 128655344124076) (lf 128655344124076)) (lf 6375989319) (lf 2072701)) (node (node (lf 14429659287) (lf 1144052856904466556) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460757) (lf 9150666050922397696102) (lf 134702859460757) (lf 134702859460757)) (lf 68725987057749) (lf 141303956250849)) (node (node (lf 121506840682651) (lf 116560312827956) (lf 121506840682651) (lf 121506840682651)) (node (lf 33538661785629) (lf 7305604288900155785236) (lf 33538661785629) (lf 33538661785629)) (lf 15772475619) (lf 3391803)) (node (node (lf 88521357631641) (lf 8855473066865280729112) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744817) (lf 108864268189756) (lf 141300197744817) (lf 141300197744817)) (lf 1080995317913796782) (lf 13087473688))))) (node (node (node (node (node (lf 286725) (lf 13087653934) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 7084306414808068325404) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197728417) (lf 140750105870396) (lf 141300197728417) (lf 141300197728417)) (lf 8657969263)) (node (node (lf 106507) (lf 954870335466537012) (lf 106507) (lf 106507)) (node (lf 3288702989) (lf 9371981909726180720680) (lf 3288702989) (lf 3288702989)) (lf 7449731087) (lf 141304224768221)) (node (node (lf 14429642887) (lf 105563317338136) (lf 14429642887) (lf 14429642887)) (node (lf 134153036538004) (lf 78074452492296) (lf 134153036538004) (lf 134153036538004)) (lf 12839366271999406669852) (lf 9482770506747171569856)) (node (node (lf 121506572230797) (lf 136351925076026) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187757) (lf 87970862596116) (lf 106115557187757) (lf 106115557187757)) (lf 134155788370116) (lf 3350935))) (node (node (node (lf 872488965) (lf 878300893584719896) (lf 872488965) (lf 872488965)) (node (lf 6778429481) (lf 8412616103305648078876) (lf 6778429481) (lf 6778429481)) (node (lf 1859779) (lf 8781641079862801956934) (lf 1859779) (lf 1859779)) (lf 137455329886418)) (node (node (lf 9961593105864873598986) (lf 1135014321366990912) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819243183) (lf 8486529189186280128556) (lf 12819243183) (lf 12819243183)) (lf 1744981) (lf 14093889002893577273406)) (node (node (lf 720660063086346376) (lf 92369580261406) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543129) (lf 140746616209416) (lf 4362543129) (lf 4362543129)) (lf 69825498701911) (lf 3293453)) (node (node (lf 8117414157133615890572) (lf 136352864600136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100905906333) (lf 96767358402586) (lf 139100905906333) (lf 139100905906333)) (lf 7584145509) (lf 3293511))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 9150539910550412492830) (lf 15503515811) (lf 15503515811)) (lf 98530627489893313900199942) (lf 16443547861)) (node (node (lf 46732801155093) (lf 1117009268907638868) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688749) (lf 9150593972437638709312) (lf 62125695688749) (lf 62125695688749)) (lf 1098999269653250196) (lf 70927023808577)) (node (node (lf 981886983818403986) (lf 109962437656616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 8117288045344570212364) (lf 1531963) (lf 1531963)) (lf 1144037465621479582) (lf 3162395)) (node (node (lf 122606352326799) (lf 131956697071716) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 103364830920736) (lf 8523341871) (lf 8523341871)) (lf 8121098313) (lf 3342687))) (node (node (node (lf 9740061028098481635332) (lf 900827139132686376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 8265006128515753967656) (lf 101166412513416) (lf 101166412513416)) (lf 13490512009) (lf 8523833403)) (node (node (lf 6641530511650192507012) (lf 1117018065000661092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833321) (lf 9371981940512506298464) (lf 132503030833321) (lf 132503030833321)) (lf 14967087323) (lf 141304359002305)) (node (node (lf 33537319477261) (lf 123156845821996) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 9445723834631716569100) (lf 33539064504365) (lf 33539064504365)) (lf 15101321377) (lf 3244337)) (node (node (lf 53328528793625) (lf 8412471985918548705304) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 103365904662576) (lf 70922862469153) (lf 70922862469153)) (lf 69826438291503) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 13423370312) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 8486258964412544385052) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 120959433146436) (lf 141300197630113) (lf 141300197630113)) (lf 141303419363505)) (node (node (lf 1206980094170578948) (lf 1116999922052169780) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879686285) (lf 7822230229749414133804) (lf 11879686285) (lf 11879686285)) (lf 1966280) (lf 141304224719037)) (node (node (lf 31338296188949) (lf 92369446043676) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564857) (lf 87970057289736) (lf 1564857) (lf 1564857)) (lf 139103322218715) (lf 3514795)) (node (node (lf 121506840682645) (lf 116561118134336) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399599773) (lf 8117414150532183326740) (lf 103916399599773) (lf 103916399599773)) (lf 134155788370116) (lf 3522881))) (node (node (node (lf 1409392645) (lf 954870333587488792) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599102148612) (lf 9298167905236374257692) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 11953940559313576148996) (lf 130856648556636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121131061)) (node (node (lf 11678236815) (lf 1008916280780783688) (lf 11678236815) (lf 11678236815)) (node (lf 105015240155279) (lf 9372026947921477763116) (lf 105015240155279) (lf 105015240155279)) (lf 12544308434414017740820) (lf 1153061709118554334)) (node (node (lf 828750302635262088) (lf 116558836432926) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639513) (lf 7305577262904345001996) (lf 8120639513) (lf 8120639513)) (lf 105784551419033653416149022) (lf 3244303)) (node (node (lf 18144022421519) (lf 125358553464916) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401632412) (lf 103364428267546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8121098343) (lf 3391829))) (node (node (node (lf 4764852231) (lf 1116999920441557020) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 8486276985408123666472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023044231) (lf 2039929)) (node (node (lf 83418980840616371656237074) (lf 1035945575126450262) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62125695672361) (lf 9298239982621621616704) (lf 62125695672361) (lf 62125695672361)) (lf 1540282755446259734) (lf 70926889590897)) (node (node (lf 18143888236557) (lf 125355600674856) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 96766418878476) (lf 105016045559963) (lf 105016045559963)) (lf 70925010329693) (lf 3359007)) (node (node (lf 122606218043535) (lf 136354877866086) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 107762877497376) (lf 12953575583) (lf 12953575583)) (lf 13282160192310947151912) (lf 3514795))) (node (node (node (lf 9740205152083657170950) (lf 1080971124227833896) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15772016813) (lf 9150485872852442087464) (lf 15772016813) (lf 15772016813)) (lf 647179) (lf 16980598971)) (node (node (lf 7822230220957885309060) (lf 1117019164512288870) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564880044) (lf 9298276029010826690656) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 14967070931) (lf 141304358772929)) (node (node (lf 51129237020685) (lf 138550008840236) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 87970459942926) (lf 68723570860077) (lf 68723570860077)) (lf 141302345474209) (lf 3506485)) (node (node (lf 53330676293661) (lf 7822194189957278826520) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288176160) (lf 122057602613296) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 132507192090799) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 15302418532) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 6641602571436743295004) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 140750642741316) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 958547)) (node (node (lf 94568470126724) (lf 1116999922454822970) (lf 94568470126724) (lf 94568470126724)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (lf 6107619411) (lf 1153060609606975676)) (node (node (lf 88520954929301) (lf 105563585773596) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564823) (lf 103363220307976) (lf 1564823) (lf 1564823)) (lf 139103322218653) (lf 3211529)) (node (node (lf 103914386137229) (lf 131954281152576) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557138589) (lf 1212436) (lf 106115557138589) (lf 106115557138589)) (lf 6912794663) (lf 3227973))) (node (node (node (lf 4630683653) (lf 1035935126880305176) (lf 4630683653) (lf 4630683653)) (node (lf 3154452519) (lf 9150611967044938924060) (lf 3154452519) (lf 3154452519)) (node (lf 125907571875973) (lf 140752387571806) (lf 125907571875973) (lf 125907571875973)) (lf 7852433461)) (node (node (lf 10134659219) (lf 1117002671837872200) (lf 10134659219) (lf 10134659219)) (node (lf 12819226767) (lf 7084387492795500675124) (lf 12819226767) (lf 12819226767)) (lf 121510330671253) (lf 1148555359906676926)) (node (node (lf 85232590957988797898440714) (lf 136350046027806) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622837) (lf 5903651734897633214476) (lf 16711622837) (lf 16711622837)) (lf 123710025195679) (lf 3178773)) (node (node (lf 86441664369572614550765582) (lf 139652204838996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592315) (lf 122056126218266) (lf 4362592315) (lf 4362592315)) (lf 8121016361) (lf 3490135))) (node (node (node (lf 13355786375) (lf 954870333990141982) (lf 13355786375) (lf 13355786375)) (node (lf 401449) (lf 7822257249148155150376) (lf 401449) (lf 401449)) (lf 1035945575395639430) (lf 140754200461496)) (node (node (lf 99516071190675) (lf 1026943873429831776) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126824) (lf 8486529204579442917448) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 122060220711062) (lf 70926889525313)) (node (node (lf 33537051025429) (lf 138549740404776) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325083) (lf 108861046964236) (lf 12819325083) (lf 12819325083)) (lf 1585337444088922204) (lf 3277089)) (node (node (lf 8191210140627843104918) (lf 138555109113976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 120957017227296) (lf 17114325179) (lf 17114325179)) (lf 16846282987) (lf 3391859))) (node (node (node (lf 110512261111941) (lf 1026927928967725100) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772115119) (lf 9298167911833444024360) (lf 15772115119) (lf 15772115119)) (lf 1925315) (lf 16846250171)) (node (node (lf 5838725143) (lf 1144046259834699888) (lf 5838725143) (lf 5838725143)) (node (lf 4094074901) (lf 9298194966416557129828) (lf 4094074901) (lf 4094074901)) (lf 16846119067) (lf 141304224686305)) (node (node (lf 88521223397525) (lf 138550143057966) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311925) (lf 1163278) (lf 68723839311925) (lf 68723839311925)) (lf 15504023779) (lf 3506487)) (node (node (lf 10625756967207516225564) (lf 7822284261949826400280) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421857) (lf 120958090969136) (lf 106115691421857) (lf 106115691421857)) (lf 140203773485231) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 6862999529118679597084) (lf 15235080355) (lf 15235080355)) (node (lf 581699) (lf 120959567364166) (lf 581699) (lf 581699)) (lf 2007251)) (node (node (lf 94568470126724) (lf 1026927930309902400) (lf 94568470126724) (lf 94568470126724)) (node (lf 61027123585039) (lf 8412616112101741101100) (lf 61027123585039) (lf 61027123585039)) (lf 14698602707) (lf 1153060609204125884)) (node (node (lf 101715631349909) (lf 125354795368476) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543157) (lf 120955406614536) (lf 4362543157) (lf 4362543157)) (lf 1135030266232520860) (lf 3178765)) (node (node (lf 6936696433977169445004) (lf 123158724870216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472861) (lf 6936696432321592819738) (lf 139101174472861) (lf 139101174472861)) (lf 130857387704486) (lf 3162439))) (node (node (node (lf 13221568645) (lf 878288799225069596) (lf 13221568645) (lf 13221568645)) (node (lf 11745435815) (lf 9372062967922403770396) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 122060555403356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16712114357)) (node (node (lf 945840594210685075) (lf 1008922877850550356) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 131404458745999) (lf 8486529196882861523002) (lf 131404458745999) (lf 131404458745999)) (lf 990909030104334484) (lf 70927023841377)) (node (node (lf 120409073901723) (lf 95668786282536) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 8191048000041778364428) (lf 12416524441) (lf 12416524441)) (lf 122610245099679) (lf 3408153)) (node (node (lf 122606352326811) (lf 126458870415456) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 120956614574106) (lf 4228341807) (lf 4228341807)) (lf 7584129065) (lf 3342685))) (node (node (node (lf 13355901063) (lf 1144021518340046878) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222793) (lf 9371783751342576058408) (lf 101716705222793) (lf 101716705222793)) (lf 4899528713) (lf 2056315)) (node (node (lf 117108525703317) (lf 1135030264486920288) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 9150666034429723279432) (lf 106114751783081) (lf 106114751783081)) (lf 6241869907) (lf 70926620958785)) (node (node (lf 51131384569883) (lf 105564659515436) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 1146892) (lf 35738222026805) (lf 35738222026805)) (lf 15101321437) (lf 3359023)) (node (node (lf 1318945) (lf 6862945483724127797272) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 140748226822176) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 3424633))) (node (node (node (lf 900812293645844612) (lf 1080971124630487086) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128655344107682) (lf 9371972902526925963304) (lf 128655344107682) (lf 128655344107682)) (lf 7449731143) (lf 70926889361469)) (node (node (lf 10671546515) (lf 85772107743256) (lf 10671546515) (lf 10671546515)) (node (lf 103366442524820) (lf 9372026979807314968678) (lf 103366442524820) (lf 103366442524820)) (lf 53332555767837) (lf 141303956250817)) (node (node (lf 86322065875085) (lf 138550545711156) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 84672327663636) (lf 68723570810909) (lf 68723570810909)) (lf 15504007331) (lf 3440955)) (node (node (lf 106113677910173) (lf 6346436651858344083484) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 120958896275516) (lf 141300197744801) (lf 141300197744801)) (lf 1144046262788374702) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 13087703092) (lf 155655) (lf 155655)) (node (lf 106113677893785) (lf 7379454319987958022172) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288670369) (lf 120958896275516) (lf 106115288670369) (lf 106115288670369)) (lf 7584210993)) (node (node (lf 122891) (lf 1026927929504596020) (lf 122891) (lf 122891)) (node (lf 33538393350157) (lf 9150666016837537234984) (lf 33538393350157) (lf 33538393350157)) (lf 16175079625) (lf 141304224768189)) (node (node (lf 7895918115861830975622) (lf 116558433779736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 7305577260705321746440) (lf 516153) (lf 516153)) (lf 12839492374438441861148) (lf 9482770506746634698944)) (node (node (lf 121508719730843) (lf 138550948364346) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 9445453623052120358932) (lf 139101174472891) (lf 139101174472891)) (lf 16376439010) (lf 3375425))) (node (node (node (lf 1409359877) (lf 878304192119652376) (lf 1409359877) (lf 1409359877)) (node (lf 6778429485) (lf 8486403079600620503068) (lf 6778429485) (lf 6778429485)) (node (lf 1613893) (lf 8781650087062056714310) (lf 1613893) (lf 1613893)) (lf 2007157)) (node (node (lf 96217938911367) (lf 1144021520621748288) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702671) (lf 9150611975841031946284) (lf 11879702671) (lf 11879702671)) (lf 51132995510293) (lf 141304358985951)) (node (node (lf 828750302635278484) (lf 94568603549726) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120705081) (lf 5682263784414951669772) (lf 8120705081) (lf 8120705081)) (lf 53332690001951) (lf 3326221)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 96767358402586) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8121016421) (lf 3342663))) (node (node (node (lf 1006706695) (lf 1008913529384468508) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 6641602578033813061672) (lf 11745419399) (lf 11745419399)) (lf 98531217785703672605851654) (lf 16443547829)) (node (node (lf 46732801187861) (lf 1135023667417153620) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 9298167925027583557696) (lf 35737416622121) (lf 35737416622121)) (lf 1761367) (lf 70927023743073)) (node (node (lf 981886983952621714) (lf 116559507521576) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414197357364871227) (lf 87970325725196) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1144037465621446814) (lf 3195163)) (node (node (lf 87421577519247) (lf 136354743648356) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 8117414157129253093408) (lf 8523341855) (lf 8523341855)) (lf 8121098281) (lf 3375457))) (node (node (node (lf 9740205143286557491204) (lf 954870334661230632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166882300040) (lf 9371810772940340330536) (lf 101166882300040) (lf 101166882300040)) (lf 13490495625) (lf 17114833147)) (node (node (lf 7822122132367603810436) (lf 1135032463510175844) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 9150666047623862812768) (lf 132504104607917) (lf 132504104607917)) (lf 14832853203) (lf 141304358969585)) (node (node (lf 51129505521677) (lf 125355869110316) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 9445804899425009385484) (lf 33539064504349) (lf 33539064504349)) (lf 141302345490593) (lf 3309873)) (node (node (lf 53330676293663) (lf 8486258962213521129496) (lf 53330676293663) (lf 53330676293663)) (node (lf 96716463925156082222497824) (lf 107763951239216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 110621361578709332567834702) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (node (lf 864779649745649816) (lf 8855193845887406506012) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7121298999747529801888) (lf 122058944790596) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16175194289)) (node (node (lf 1206988890263601156) (lf 900827140340645946) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12684992653) (lf 9297969755648862617644) (lf 12684992653) (lf 12684992653)) (lf 1966304) (lf 141304224522429)) (node (node (lf 10330428900450345598996) (lf 94568469331996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515687) (lf 87970057289736) (lf 1515687) (lf 1515687)) (lf 121510733455517) (lf 3547567)) (node (node (lf 103914654638221) (lf 123158187999296) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 108861583835156) (lf 139100906021037) (lf 139100906021037)) (lf 16376438980) (lf 3547567))) (node (node (node (lf 106501) (lf 963877532842246168) (lf 106501) (lf 106501)) (node (lf 10773348927599370584068) (lf 9371954881531346681884) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 11953940565910645915652) (lf 140752253354076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8389566565)) (node (node (lf 95668115988614) (lf 1026930679290298440) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 9298276000423524368428) (lf 131403519221903) (lf 131403519221903)) (lf 121510330785989) (lf 1153061709118554302)) (node (node (lf 1269787) (lf 117658348077086) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 81373255860236) (lf 12953526453) (lf 12953526453)) (lf 105785658228184424664121374) (lf 3260687)) (node (node (lf 52229017165839) (lf 131955623329876) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298010295745849426076) (lf 108861986488346) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7584145481) (lf 3490133))) (node (node (node (lf 9597689991) (lf 1135014318951071772) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 9371720700947792756776) (lf 1384489) (lf 1384489)) (lf 1035945575462789314) (lf 1693423836756607032)) (node (node (lf 83418980840616371454885892) (lf 1080981571400237142) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446957) (lf 9372026958916594040896) (lf 62126769446957) (lf 62126769446957)) (lf 122060220809414) (lf 70926889590881)) (node (node (lf 33537319477275) (lf 126455112319016) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685107355) (lf 8117414146134136815628) (lf 12685107355) (lf 12685107355)) (lf 53332690051105) (lf 3490079)) (node (node (lf 122608365592719) (lf 136355548954736) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 108862389141536) (lf 17114341567) (lf 17114341567)) (lf 1925227) (lf 3309929))) (node (node (node (lf 9740205152083657170948) (lf 1116999921246863400) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15772115117) (lf 8412670153098246389800) (lf 15772115117) (lf 15772115117)) (lf 876635) (lf 17114816747)) (node (node (lf 1237015) (lf 1135033563021803622) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880040) (lf 9372063005305799114848) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 16846151899) (lf 141304224751857)) (node (node (lf 51131384569877) (lf 139649520484396) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 107761669537806) (lf 68723570860061) (lf 68723570860061)) (lf 17248821409) (lf 3359031)) (node (node (lf 53330676293657) (lf 8264916047727113371672) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268019740704) (lf 1441840) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 140203907735783) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (node (lf 1008911880453062808) (lf 6862963500321660567580) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933327044768) (lf 120959433146436) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1666398940121808978)) (node (node (lf 10470137988) (lf 900827140743299136) (lf 10470137988) (lf 10470137988)) (node (lf 26941189316623) (lf 9150449846254446313516) (lf 26941189316623) (lf 26941189316623)) (lf 14430150867) (lf 9445872513900345000124)) (node (node (lf 84122774184073) (lf 109961632350236) (lf 84122774184073) (lf 84122774184073)) (node (lf 1368215) (lf 107761266884616) (lf 1368215) (lf 1368215)) (lf 139103053717661) (lf 3227913)) (node (node (lf 121506572181645) (lf 136352327729216) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472885) (lf 130851816718356) (lf 139101174472885) (lf 139101174472885)) (lf 61029808365639) (lf 3260741))) (node (node (node (lf 565253) (lf 1080971123154092056) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 9150620974244193681436) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276696404162) (lf 1949806) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16980582645)) (node (node (lf 10403094675) (lf 1135017070347386952) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 8412670162993851039802) (lf 16040583343) (lf 16040583343)) (lf 134705007206549) (lf 2105473)) (node (node (lf 87421711769747) (lf 138549069316126) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526441) (lf 6936669403027247153164) (lf 12953526441) (lf 12953526441)) (lf 140202833862871) (lf 3227925)) (node (node (lf 88521357615255) (lf 123159664394326) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 1261594) (lf 4362592303) (lf 4362592303)) (lf 6912811049) (lf 3539287))) (node (node (node (lf 10134610055) (lf 1026927928028200990) (lf 10134610055) (lf 10134610055)) (node (lf 335881) (lf 7896044225443127574568) (lf 335881) (lf 335881)) (lf 1646665) (lf 140754200461496)) (node (node (lf 117108525670547) (lf 1035951072684589152) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678124) (lf 8855464086054305038408) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 999917328870719638) (lf 70926889394241)) (node (node (lf 51129237069845) (lf 139649252048936) (lf 51129237069845) (lf 51129237069845)) (node (lf 16845856923) (lf 9445624755439914237964) (lf 16845856923) (lf 16845856923)) (lf 12987084341976450695200) (lf 3293473)) (node (node (lf 8191210140627843104910) (lf 139654620758136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 122056528871456) (lf 12819226783) (lf 12819226783)) (lf 1958123) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 878307492130979886) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266259734690) (lf 8486529186987256873000) (lf 102266259734690) (lf 102266259734690)) (lf 1925339) (lf 16846119099)) (node (node (lf 10671562903) (lf 1135043458626453624) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950966136852) (lf 9371981942711529554020) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 9224371956933029675162) (lf 141304224686273)) (node (node (lf 88521223397517) (lf 102266661453876) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221912093) (lf 5903651739295679725588) (lf 35738221912093) (lf 35738221912093)) (lf 15772459235) (lf 3522871)) (node (node (lf 10625756967207516225560) (lf 8486529178191163850776) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744829) (lf 140749300564016) (lf 141300197744829) (lf 141300197744829)) (lf 140203773452463) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (node (lf 1859747) (lf 7084360458003596869660) (lf 1859747) (lf 1859747)) (node (lf 1614019) (lf 122059079008326) (lf 1614019) (lf 1614019)) (lf 2056419)) (node (node (lf 1171471) (lf 1035935129564659776) (lf 1171471) (lf 1171471)) (node (lf 11142112670088899641358) (lf 8855337969871575646252) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14430134419) (lf 2089087)) (node (node (lf 101715094446217) (lf 136349911810076) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 1114120) (lf 3825639449) (lf 3825639449)) (lf 1135028616763703452) (lf 3195149)) (node (node (lf 8117288054694580748428) (lf 125357748158536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103915996946589) (lf 87971265249306) (lf 103915996946589) (lf 103915996946589)) (lf 127008761233574) (lf 3211591))) (node (node (node (lf 10000375941) (lf 878300893853155356) (lf 10000375941) (lf 10000375941)) (node (lf 11342766215) (lf 9372080982320913285148) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276495052932) (lf 140752253354076) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16980549861)) (node (node (lf 1220629) (lf 1026937276360065108) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 9298194943326812946490) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098999269653364884) (lf 70927023841345)) (node (node (lf 837756402579759250) (lf 98967321215016) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 84671790792716) (lf 16711622825) (lf 16711622825)) (lf 140202699612319) (lf 3424537)) (node (node (lf 88521357582479) (lf 136354475212896) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 140747824168986) (lf 4228341791) (lf 4228341791)) (lf 8121000009) (lf 3162463))) (node (node (node (lf 13356032135) (lf 878296496611885096) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802173576) (lf 7379562412976084877352) (lf 828759099802173576) (lf 828759099802173576)) (lf 4899512329) (lf 8523849851)) (node (node (lf 99516071190661) (lf 1144037463741677664) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849705) (lf 8412724220483030745172) (lf 132503030849705) (lf 132503030849705)) (lf 8255152219) (lf 70926084087873)) (node (node (lf 18143888187405) (lf 109962706092076) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026797) (lf 140746884644876) (lf 35738222026797) (lf 35738222026797)) (lf 141302345490653) (lf 3440943)) (node (node (lf 35736342749213) (lf 7822176175558769311768) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221944865) (lf 120957017227296) (lf 35738221944865) (lf 35738221944865)) (lf 69826572574767) (lf 3449251))) (node (node (node (lf 7379454317793297612932) (lf 1116999921649516590) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124066) (lf 8855473075661373751336) (lf 128655344124066) (lf 128655344124066)) (lf 5302181903) (lf 14020102025499227619420)) (node (node (lf 14429642899) (lf 92369177608216) (lf 14429642899) (lf 14429642899)) (node (lf 134153036562613) (lf 9298276037806919712880) (lf 134153036562613) (lf 134153036562613)) (lf 68725987057693) (lf 141303956119745)) (node (node (lf 103914386186389) (lf 105565599039546) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 8117261028144852451348) (lf 68723570745373) (lf 68723570745373)) (lf 8634112179769926238370) (lf 3506491)) (node (node (lf 123705863954589) (lf 6420223628153316507676) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171361) (lf 122058407919676) (lf 106115557171361) (lf 106115557171361)) (lf 1144046262788341934) (lf 13087522846))))))
set_option maxRecDepth 524288 in
private def p19470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x340e20f8d029b1f1bbc6684c91883e32426c6c4a50a351f4602d8c648f831f443e04d8b8f261c52273c4e909cd0aae15583188fa71f0c3e94d89880e35e2108c0870e2a1cac03380a10212069c1084d7980a235e26c3c28d013535e602983189a77064438dc039012d020e3c2871a81030204007808298c3175c15482788ee315a424746178616185c63087708577016415d80aa9a6b126427b47e7838e0c62273c4e70c491dde185878f0eed1c1e3838d350e111d1e3f38746978f176469d4439883e10e25cec4f1039635e25a0cb9d16822cdc0a88b4e973b2e740a6816717552e765e3815b1739361638a871f8fce1c7a6c1c0251abd36061f28c049aff226c45386c311451eee3dd87d10f2d35f6272851a9af70cdc10b4d7982822eee00b80a896c32eec5b0815d16792eee0ac8171177535de33886b09aeb009412c808f18fe0b6a6b9c2b5063135c602b84d49adf0f4c1ac4b35966a05940a7816916752cd66b7817102ba2cd26b7cb4502b22e826b6c67d185535ae2b18cf49ad3266c4c786c3132d141e235867d0aa6141a69cc0a9015a006c69c47458e8a032c3f287349acf0f7c16b4d658bb618926b1c5d704f5358624b86249abf096463547d58faa185a3a7c7cd0e9d1f5e6a7862480df03dc67f406d80de00040364765862a103a38bc2db0e2e1f5c3b24d57883e355c28c4d5d896612bc2e94d5b8eaa07e26acc33704c1355e25984af1a8935562a08d538206134a39bc7d70e6d1f263ee87c89aa31d143f287909a9f10942ec84789a9b176c6a5c5d90c49352600c82769a8f0ae468f4cf189ca33c26a2c4790ba717542e986249a870f7c0fa4d4189de175423c4d3f8ad6122a69ec4f1028534ee10f827e9a7317b423c4d378d5217f269ac6370d3534ce21286249a6305dc04b4d2f8672103a696c54d0a0d336e2b78cf488db11b42358cda9a57046c03d4d2980220512693c41f08ce340a692c563091d348e02780aa8e4f1e1439347558fa21d52690c29304f51ee63f387b89a3f175c2fe4d1d8bae11e268dc6410d29346602780a89a2f175c13f4d1589e20502689c191012d3446012808e9a1f064c10b4d0d855e02aa685c02500d134261a781428c1b18342fe46878d0e1a343124c8184aa3202683c3fd08160c62682c2b901551d9e3e1876699af00c466b4d03808612d421c4d01810a00b40af808c99ff01f403d833d024d33f60df81c3063117ae2f5847899f703fc268476f87aa1dba67cc0db19ef0ccc1804cf58c16123a394c7290fca1c4a679c311061a076a678c5610a391eae3d5847099df0f3c2084ced8e4201a4665c7d70e2d1fce66587f2997f32fc17b4ceb8682195a674c3cf0dd6105a673c13106913396188830d03a1338e3fa87f299c30cfc32a4cdf89c606c40994cdd862a105a66dc0b102651e4e3f3879299af335c0464cd9892e134a66bc42b0f431c9c3c2879a8e5b1e843eb872c8f1b1e343c787f099ab031417b47798fea1de2669c2410b3d1cf639e82f699a30cfc32b4ccf866e0f3c17484108f63332c3d8416f82de2cea664c6670d591eb63f687ac822333240884ccd872e0cbc321830099971fd43ec478b8f161f763ef87dc99931c343f041d7865e0c020e9c1d3062a075a663c15716692e3638f87e70ea52de65bc815b1719331632186968e1f1c3c3c6473f8fbe1cfa661c63d066a195239ec10f0ed61cf2660c5750b3d32fe3c4876b8fda1daa3b7c6730d611c46388876f06153176087830b18ba1cea65ec2490be216825bbc16716ed32ee323830299731e1c1f3474182b605345c1470d8e1a1d0265bc6730c490ef61de8cb58cc60d1a659c7f50f6132c633386ae8e731f4439c4caf892e130234ec4eb02811a6634e86190d3132b607d8cab892e1342645c639191532a631f869b0b1f187c2c345898c821a6a20cc6190c4212fa096c5890c36163a092c12d0622049220ac419061a1052653c33f194b18ec32c4aeb95922bac36d8aee99472b2c57f86bf160132860c684b50a35327e0de8c9d816e050264dc1911933010404b4c978c8a16123e7c12b025206260c48409807e025a1fdc40907f60c62385c70b0f9d1e563eb8794992b00fc0cb809699270cec32d4c91808210ea3afc30b0ebe1f7c3b944538842114a647c0410131131619f865a897b12f430e84c4991b186431084ba84cf09042d0426384c60c3c1334c8b867e1962644c3410cb5321e1a08658990b15d42ce4c838c72194a640c02f050a023c16a8c7f8e3e1f9c3b14c6b88ba31aa63ec2a90bf531ee3918c798fa21eea63bc63f0c4931d6014825700d131ce31f858a8eb71e641a6c7c30eb506ee1a681bb027d31c614c80a298df13c423c4c4d805e3134047c085011d31b60098c6898d7012403446578c6e195a051c087014508ae01b82550b0608aa634c28d0131319e2be82450b39319615380aa98c70cf41304c618fda1f523cec7e50f39317e185876918bb1fd43b74c5b8042004c21d4c59809a028a62bc71d18ab1f943944c5382320c62628c7e50e89313e3a387e70e55313611587598e421f5c3ac47cb8f9a1f2a625c4930995036606980d9004531261ea867306b10fbe1dc81e707dd17de2fb8c478492168a543ca8715f616f45404a878b4a16ac5434add8b4a16a456e4c4584821672621c0fb09a1310618e835d07d1) (ReplayFast.packedGroup 6 0x39f434187a90fed3afe2928c4a9d7b338c3e34435886a04b275dc36f02622ea275cc7790fd13ade02380689d6b11dc04e801304f9371e0158dc69d670b5c3b08c588113313c0444eb1852609f2757c60b091136a60238da90e391836354860c9d5b069c2a14eab800e04ca754c16d1d1e31ec28243d18f26373a159c27d04f20f441598318888f01342234e3b829638ea753c477027a09fa080c10101ee01ea752c0311cd9318e03d807d047a318a751c19b1d430a4404d4e9f809a111274ec135019e0da42844db189c236c274dc46509153a663a487bc9d2f06e40544e95823e3a4e17c80e49d23007413e4e8f805a05b40464e8d82b638f6018808c8e6b042c0a580b101961cd462a8c511c793a2e05b8e89869e0512351c5f104921672121c02304860c62335c0f103ca044a334c6690cd611e21e2c3c50d450af615e8e87838602b2653c1910a35322e6458ca708793a162b5848e9d0719941a44e8187920d6273fc05b015539f632f86a287d70eec1f54e7b8c32187429b84d1062a1ac26b7c5ef0d6533e62f586ae95b70e8c67c4a6d818a043a535c1391add29a656d8a6d14d6169c5344adb95b617042da8ad495b72b6c2d58ad88f171b44193864f0f160faa696c4db1a5939e627284788e17000404645cd8b26173438587a49cef0f6c35a4e75830a026a739c17b09d6146a738c29518b1382e0138e0a9b1312e46c44e6f804a39b60b3808c9cd713ac0a24e699b521c4a64fc175193d39960bd8e649ccf07140544e65837a084a178c40d05e1398e3d984ca9cc301246ecc0251bb1397e6ff8624814b0b54052876198aa1d8272ec57508a5157e2af851c9cb7120c0d780a49a8b10846a24e5989e2076272bc64705fd379e2eb8de69cab19b41ac41cd839a02a2729c01904f138fe2778e3e9ca3013423f80a09c9f14b426384509c9b0a640524e4b807231a2638c48518e139260c280969c8f129c6e787bb1b89391628e851b0c8219a43124e278162389a1eac67307aa1aba6e7c0351b9d38860d7854f1c41390e024802708ba2b746db8e0a9c83371470c87330f7938fe2ed84789c7b011c2364e3b804e011c70587150e261d1c62a846c80df01bc03d4e398352047271bc10309a938d60278c649c6718fc2c342ab81520aac0554df39be6024a6b9c2b11ae538c60e681cf06310aae1eb82aa9b8b153c6e24e2f830202dc0a24e2d89ca1462715c7150e3e1fb2714c30d03a9389e0d584e3026537660af8dd91c152b7623e8adc8fcf07243f344ab8926132c25587ad0f65389608f8d789c47174c6374e219c3207cc70fc7550e5d1f7e0c087de9c3b017c18c4e1989063862236c1a908da028270dc0b1019538660d780a09c2f013423f81a9029a38560508c570119384e12b8c6a9c230ccc0954e0f808e019a706cdf30119382e08580669c13111c39680a09c0f175c6374e058f423102701c7390e453806142808e8aff087c2bf4df19be231626ffc0e50c92039a6fec66d1add37ee0e28d189bf30cc417f4df780620a146fac583011e37ce3d0842c9be31cac38f808e9bdf191c1824ded8162054c0444deb888e0a542c885fa9bd316fc5084de7857209fa6f2c41f08f1378e31184d09b7b11f46de4de189ea0d5c0a24ddf89061f926eac45f1b1503b62418dd481d303b400880e89bbb0a141298d111b0a342a6c5c02504ae36fc6c58d0a9bb736140474dd7850a360e6eb8d829bb336140464dd79b0a3442042c16d094e02126eac1b10141374e22c8dd18b0610b26e7c4a70855373662b80929b970f5433986b49b9302a402b83189b2f12146cb4dc784b2117c0348d8b0855371626d850498a704846294dc38f361c9c0464dc19b8210aa6dec58308b236f26e0c79d0f2136fe2c1845f085936f621685930f221e742234dbb87a20d626dcc79f0e3e02326dbc79d0e2536d624d80bc9b67015403d4db18162055c0994daf8cee35ba6d6c3191b5703f408080229b5331540504da7816204ca6d2c6230b19368e1468c609b4310e46cfc6450b0d36763238d9b86660bfa6ccc28d191d365e0238c709b2b11dc2fc477b87d61dec3c44d93854e02b26c4c4b10c491fe63c087f899bf05b4016809299af010c21f4c41894e10ba08cc11904b504d627080b102692b762c984468feb0fe46c447ed804a02323f5c043096a10fa08ec0470141045608a811d06311f9602380a28fbf02dc07347d58532316212ec1b10112001e00380a084b7096c12e83188f9b016c05447c3808e1c7462a80a2810b021466b450782d2141a044c08919bd1d060a987408857106c215442f883610ba216c41b0859112620e8448826b022409a4447883a111a3c7c5a715b904ce0448132814b021c05240a1810e0282222c41d08891e161da8c40811b02140464091810a0242049c08501251e063c787808e871e3c3a147738fbe1dca3a4c7850e911cce3c287328f6b1f343da47af8f9a1eba3a5c7cd0e951efe3f687d48f531fb43f5477b8fda1dea3aec7f50eb91d363fa874c8f071f0c3c144718fca11c23bac7e50f7d11c63d4847086171dd418547738ee60c2a62cc47f010e31626c8c03d087533ee37e8c92893f127c67d4ccf8dd6333a22ac42108a9113e210844e8947108c2514451884211422bfc4250afd10de20f8436887f107c21f443d883e10f221dc41f0875)) (q (ReplayFast.packedGroup 6 0x3eee1a783ac9f730f342074fb78fee075216dc3e505b53ed634584e69c5f13ac7174ba18aa60f8c0fa4b77809e016c23447418e822ddc0af816d17412dde3a08b7716fd31ee63d8092839b015c0e642ab80b20aaa6a8cdcf1aa236c26e2c1671b893ece16f80aa9f6313ac745469d82f606e45dd869c9f5f09f46dd82789f5b007409f4fab838a02b27d4c0b7028d372667e8dc89f4f0bac1768fa5866e099257ec5930c0a1a8457e4f0181ee049a763c0331d8d11b60a5846c86ef120c780436786ee0d9a6dec0371b793bce0128ef28e6b009c39a4e9580763a526e9c6110ee136fe01b8dd2883700a46df408588360212620c0351881104e1e68412888f11fc2234f4987823d22765c56d1d953a0e1e08e82826b055c09a41d7872a075a7abc3971ead3e8e02084388aff17642bf4e7d866639f256dc64315b503ee07d8cd89f4318e46704f9f93ae266c36889d89f3b116456e4f9b88ca12327ccc32f082d178e30e86548a5b136c29641bb8bc614ba0dbc0b7037610040ba8e8b069e0a2c23b8f6304fa0e9c13d81b70032004c17c82429f2f00ec03d4f9588ca34fa7c9c57518893e4608a8e929c0b158428d4d8d80623814747442b8856363471e4f8f88c636427c6c4671b213e2e3788cea9c8f13ac0c3851e98a7058c72341bb82f206ea08ccc5300f6046403e4c5380a60144629825b01013e26145834b054a09da754c4db1d513e1e3de87271d1d3e162ae848e9a5700ec6954f838682195267fc03900aa119467f4211808e08427c0c0d50045143628684789eff011c70c4d33884634ca6cdc6431b35389e0a58e269c37052c70d4f7d88c212327bdc63b0ca517fe2fd85ff07b617547bcc53b0d613dde2c08436993f13c464f4f75824a23fa6d7c03d08c610e209ec13d1b5d3dce060806c9b6f06bc241854f09b636da7b8c48301413dbe24b84ce9edb013c68c803d08ce122c7b5c20300f53da622e8adc9ecf183c233848c9ecb0a1404944138402104a7b1c0b7027d2d062b7848e8beb17d423c46838cc61a0a340c62f0cc61a0259acb3516813d862938c4a99ef19240708cf69ebf0cb454f4f5d8c52193a087c0f3021d3d6e3bc8cb49eb318cc17b4f57865e3d5632182fe9ea71bcc19d86569c3b036c0ce462d8c5a38727a8c6370ca53d3e33183489b53197c35247ed9b521fb27a6c759045d1e2e314878a9e971a3c28e4f498cca1a925dac1af176938ae01280471c5601a27a3c5bd1c193d1631e8f4488d711ac0994f45866a19626f5c47f1bd53d0e3078e8488d711ac05041d78c92038c0eb4f3f9e7e3d065cf815b17a93cfe0a6816717653cf679e814d02a62e0279ecb7d02be2e7a5b9cccb00c92db679e8b6d03562dca79ec1b103522f5a79dc15716713b5e21084231dad3ce640980229e6f0f5c03d807d020201bc08f823d06313cd631d8c868e5b1cb456e4f33991213140404db79b6e14b2798c4c5191201e2797c399082902460b380909e1300e47844d678506359a700c02f1c013a262758e889e5b13947964d0989d6061c6844e8b82fe3a2a796c55d0a893cae0be84088ec3365c14c87609e2f3c5c68b4ed389063b4a3b0c76105a9180623a860087c30cdc20b438187c20e02794c56509153c9e2d389529e4b0ccc17e4f238bae180277ec05500f90a3623a8022835b0a3477e404b809606b40504e699cd2019a790c01918ce114a709c0291c253c7e2cd85a10c3e2f1c6a7831309e20d6278ec46500aa114a78dc5750b3536de3e28733014101ae6db806a9e3309dc00e81449e2f1dbc3004f158212152c10a4f1380720262788c147003a09da787c04908ba31ac6db8adc870319f41c04d0f8802343a786c1850e353c2e19882fc9e13063c04a4f0782d2350a782c03d08793c0e1df87769e0306bc5484eff869e09ea74fc47f1d3d37ae0268c550f3a37ac0514efd854e026400780aa9df7013c0378d189df313840a881329def00e477ac28f01313bce0b28092885700c42154ef188c210da727c4db0eea31542a78e19035e01147274e9f8f3a31540268e9f0142131c7564d8b88be011c6c54eef8aba122a6c6c1491b19140e21587bb0a053bb6054821500ae01646834eeb82061342774c461087133fe03d845101f633fa773c0bb09453b960e287cc94db0c7c5364c4b81ea312a70ec3210c9d017602e8e1c9dc718f419a82fe9dc3097438e4edf808e376276ec4e50a8111f6020843e888b11f42224617884211e22b9c5730c2d3b6e0a68e3c9db3016c22844138672104a76bc0fb09a53b5618a830d0255244e47e8913018a2462769c1b102392dc61448092956b245c48c8429123926764ce89ab085226ea551c19101352a860cc80e8953f18ac3274a8b8a2219043494a198a760f6c3594a178b062dc21bdc32d01e21dca1bbc37706f60dac55a4a15942e0d9c50a835d14310d9e50b836106ce2a2a548c0471cd201a2544ca9f153a16e45504a17942e2a241b98a90951f2f945a64a8d951e2a8c3198a8c951f18d43188a8e9da3064c1d64ecf98223b36610845b163d12ae29384aa9cfb038473e408f8062023a765c1931d931a3c290425d98a23154241825c9d8f095417a82309d8b29ac74082149d871d6c1184e0d8062383207fc0ff00453b0610f84e697cb0a141448be49cfb192418147f787ae0f4c68b47a98cbe) (q (ReplayFast.packedGroup 6 0x91c08a8fdd1b91060627581810a3500066e281671c821ef40008e478e4e39b21a9c4f506a5287e7c7846300aa397450f436786ce391a7b4c1770e353d3601e8d91087219146d74f3789e2185a78ac05508a63e4c03e4ef98aba3efa768c4671e51063625a818c9d43003c02f8c8508753a562338eee9b5f17642c34b4f832a102259bc18f1d412bbe3078f7c95a73e8c564cd5d1d2928862b18eae943f3e3c6cf8dae943b1f3424585391db1285601280928afb09142be859e871706a47284367833202dc1c58e2e86cb0bdc0b9874b0ed90d7e50a836706ca28741af8a1e86cb0dc41b28a208d8f2b243638ac50d922bba363c6c70dbe2b4a564c6db0db21b0456440f981ee03e40544b2b969e2cac0ab8b369d871ae44cc4db599be270a09bc0fd026e035c6da4e95883e39e2746c0ab07ae02a2332c665068d39c629984789cb3056c0464d87830a361a705c0471ee125fe31d8654927b25444a182cb127925e64bc897f06d22662117c033045d381614881a0977713c45dd4df581ce0ccc0754353816e0d4c7e24dd59956147a6e8c57b0b3937061538c078516301a592cb250f4936f619c812a9b4b12947d14d4b86663f5a5e4cbc90e41343e0248f68981302dc7e24add84ae3c3a04ec291013901ae22e804904ae01ac56e4c0789d6061c768417d82fa32625b8cf6d180d1f160178b708e931d243e24c07807a119c79b487390e6089443a4bfb8c421a52117c2f5045d2f460b582f51e9a024a5e4c795085d2ec6792808094972a9452585b5154d2eb67e385831d852e8e0a98baa96f32de40ac817116fd2da67e88b80964b1f4c2f34b1581ee0752587c68f1fd92c2e145827896130ce409347a18b061e82582c6451b4a12ea50bc0471c151e6672c8144836f06dc0188df48d13129c615422d809a36f2107c1bd0aca084a0dbc1b7041e08b47f5420f9fd62dd410781b7006205245ca808502d6054c3448c07175a3e542b58f4309d62fec604851b009a12946e08adc8d1306dc5ca8085185605241408401041e2dd40db8b9502a600c47ca856b1ff6343c10986910242069c18183a70d12394478a872a8d130d3c5d8422d972a057c5ec420f836e08b41078d8b1fd62c240af8b0e841f083c7f584011b160a045848689161508b6018842716d22c1450b82571f8e375470687990f3600241a680831ee608b2003c1a9000e3be24cfc99f02ca05c45ef499f9792059c60341b79a962dd40db8b15084e04b41408fc70b061e443cd8e0d18aa1c9c4cf8465164a37447468ea517462f447388efe964b2c945ec4dd182920a0474a8bde964b05347d84b159b16160c58790111c1906de0db8d4a841f362c1448b14836f2dd45928feb00623814200818b0236083c0d3815b203e37443c88c551ca206dc5d84f158f263742702c11b203a15ac6154b259fd62dd4592815b1b16403a592cb75164a362c5914b258802062c213812d16ea0a046c585830ad6374c7fd89bb13222c947028ff89aa3373c3cb8c790e72129c6a880b11fb6069c78a80ca9e33015423284509da30d3c78c4d4b85123002585cb09010a2c8a344c68902a62c2a344c4eb03260d3c76881450d121a4400e80bb1a9609f280fc05508ca34aa7fbc55d1fed38166758f53042d0f0e19480470fca028411a83c2831b13940c68e0498f700c40b88c7b0cf940760c58401042d19f633e8d2ca03711dc28f4c5d85ca0b7c13c43c381e20f0c62e5019843609fa80bc4831cd135f62ae8d7ca02b02dc0ba80e4a027056c5d14e5f843e03dc72f438b871603aa74ac03b029a059c5de80b71d163bfc1a78de11d2a11dc27982a5054609f418c821f022e397a7d8cfb1176d40460a6816716163ec4591500f836e2c2a712c03b00fa3894040500d8682049a805c3cf0bf940260bf8c9ca00f158c2485005839602a277ec4651df931f62eb8c7c9d13061c744500385163bfa7d2c2a701560bb417580591f49347e1548d1e9dff3a2c23b8efe99bf1a7c6b486c50d9626fa3d0ccdf0f423102800c485090630ca630c28b18c13ffe3cb873901a13ff600c801300f53fee200856b04260eb47f683d30ad63fcc1098cf103b539a60238e689ff31b744e341b79d1611cc0db4ff789ca3a7a7f9cff3042d3fd63088b409fe703dc1094ff18c2215bc248442b8e3e1e4c2154fef8ad23aba7f6c4eb030e147279bc04f1a463cdc68c4d6584fe2f1c6b24e2d8aba38b27f5c5831c193b260cc8ec89f9f02d47e74fe984b23c3a0fbc55107ca07da519c5c114653f9e12485a09d7b1a9475e85569fcb064c2904fdf865e0c62698cfdf1a613f8e05c84ba9fc305e423b81429d333f6c74c8db09fbf003c74b4fdd8152005c072832f041d3f6e27084a702ae14122a4c4d30a913f660078d0499630e141c6821687631b9465843ab876209ac1d54fd799ee0c0432185209fab08f41304fd387961042297c3cf0d65138e0d584e30a5d3f462538bd49f9f02dc0ea455f89ca157a791c2b91e453f361e68399081d3f2e1da835d0f153f260018ef89f8f00dc6e84fc582fe05127e1c0f706313f0608b80b5020d053e0d5814e9f7f066428d414f829e350a7dec3d907961c125ddc1cb1776051a75ac13d04fd369e0a58da69c4f0f942a881f48e8b042c713814b01621d12694c28f013b0d3c0c18eb51a5202727d4c4f11f51) (ReplayFast.packedGroup 6 0x18342a38ed70b7624b434b89890cd233124c4c149130e3e0449cc13117651a5e27f869706de2614497c6cf185d1a5e27f8c0517561b3c09889848b77330c4c189bf138615142778cc513820dbc2dd460d82923d8c3068189145118363068c430c3a188434b892f130626ac49889c1026214041b78baa925f24b429489891d762762496c92d126a24e427e86c3185d183630689b9127214944974a2996c22ffa513c14919ee0ccc4db49b98a4e14a44dc4a2387963f7a50dc3cd03a9074610081d094271b0c51f4a07945628b435c8a2e9407036c792415d82ba280c5bc816d1745280e0ae8b2a939b3d8c79249b79eaa14823c7c52b1895096e12d8e248c1b270c4db852b126107461e681d08b8b17142d985cb1419171650385b5144d128e25186790c4916be1e78fde8b3b16d44e54463879609247ef44138b6227320e8c79903a10db65148a110b6e28da1b5c20d02550bfe231812a85c71604306841282df0ccc093415d85c605bc593815d166105be0aa816e85c705ac5bc42e1940e1704514426585c629a2126c33305fe186c79280db1eae3b8c72b82a3049a3f7c1fd83cf05c20a04132836b1ac616721b5c36d0b5e2af45188af315ea2bdc1b585bb8d7230122d7cc9d138d0db61b68c050b5e16ac79345af939a170454186b915090b8e17185a90b8616fc54042e385c616cc2db8a7a85c729dc2e58af284cb0ccc17f861b1dc6395c1748265140601dc17185bb0b5e2bc42e28af28b5f16cc2d78af88b772b6456a85ad15ad0b8e3c789a10b7616fc57d42e1879e0ccc17f861b1dc6395c17082e905c6099403b8a8914062a743c785bf1551280e68f8c4485c33c9406d83cf06660bfc30d8f571dc6395c170859d1a3e0b9c6b142e189aa0b9c5258a03180109361998f2501aa037c7718e57054609346b88a8709aa0b9c1708d491e4a0ccc72b8ee30546093410d8eac9407280c2d385c11499280e5578a1b06de2a4a1bfca370b5628421b6ca1306da0dfc50185c11445284e52d836b1426170451d4a5b957e16ac52d4c9d8b6a25323ccc799027d2a1e1229022849b008423a824d05ba09fa126c02100362a1c12682e109a92a1e1248a7988ea008413f460d8b8216e4436441390de23c42de88e485470ccc1e48f251cae0bfc77180db0c323f7c740821b204a409c1518a79003611cc23a8c9d04f2104c10082e3204209340ec860d1e3d29e6151821b01b6035406f8ead1ae2092c26a82e704f211dc64e86110825135626a8a8715f229e457950279e4a0ccc8128e5719ee103c106811b19ae11a424550258666108402e8eac917b140427f88bca047092c756502180b202aa80ec50109fe26aa526ca0d149a0dfc54150179d5a11cc64e8bb2a023035406f8cf71d5a3ce440787fd201f13f45fe4ffb9f02246c27d89189f0324844d984fd1381112e22584d29d5b037c7c04d71847e35c26d2c4571b49391e74f87128f7b391c3de4c858ac6184a2eac44f08a215d41258625190a13d42ea86168143021c62a8471014213647564faf835e405a77ccc571c313b4e0d78e4c9ac70aa46b14d718476008a6a8c66f0d592ed611e82be8ebf118458c429f8ebe0a7a5cfc1571aa12dae3e68d71015108c65b68b9f176a2daa114c02900c900161188005045137b633b8fae9627095412b8b1298d300fc6344db98842107c234458f8c32163a311c6230c3e13da614c6111a4929fe2a98551185103de07b853b03a929e62d88a7a89ab13546dc8a790b4e29fa6dcc5c10b6a2bc226ac5c70b5a16e453b444d893e008c226810509a90f0e0d88a9080cf0f0c033468184ae38aa2a1c565038a0734056848f0a861a042694c4f804a36e4223469589ca1fac25a841f1df238b431f86690d291c2e24181670e1509760a6825d0e3a3b6a3a4cded189e3b4a296cdb10e9214b27fcc28f034132be3208cae9dc3126c24c81449d7339640ad8ee09adb3adc38a879308351e363b78d168d0318842768b030a89150e2a1854709de2c0a1f4c6d506c60fa43c68680997f3ae41a44cb586623d521f8c3bf19690fb61f8830707d90fae18e8cbf07d535966b68c0086af0d5c6b24fcd8e2a01a203fc03d08c6015403f4fc183fa3f323a2c0270e89329e2b08ca68ccb0f04332405180a23f02655c1031955391623b8e449c9f19bc23c4db788b206da5b9c253004a3804626872100122dca035c02900d51c2e7278db70e3a1c2a7f6c4a50001329e2728ca69fbb315c7374fd78aca123a005c483010e3154238800b1c313f5620f8d1c9fa306247c68fc78c8a12fc7e2c6230b0d3abe2b78eae9903181c14c8c8085b7182416d4fbf8c46186c25f4fb199063dec66b413d9a0a175c15c8019003611e4056813d1a2d3e3e25a8f7380863ba2726c4851c993dc6233848a9ed7144c7d14cab8a7232aa6a8c0351aa1370e1988cfc9a3334640278f6a97932f240db4ca3998603925e4c45918412c0e2f983d90d5d2ab67cf8bc919462ab45814bc98d821b2435d8ad0955b1b6c3628aac96071b0435c8acc955b1b445814aab97ce2fac2538b88954f0b7419b8fd2952b2a5455586bf1559024e0188bc9012510be0188dc3085d2a962c18c10953b2a9454e85b3154d388616f8fd49c1f058c7104de380d20f0c70746a39db2016c229848d0f9a02ac0818de30d45390605480ad001e)))) (q (q (ReplayFast.packedGroup 6 0x91671a804f18c602aa0f0c143041a036c1ca8245123a087406d839507062f7c0f0814d02be0f345de8f63173509160918f45043a09dc4d289b10852091213bc1230286087413b85bf0b72268c3808c3e84ef048c0a1820d0b7e036c1ca8397134e245c35c81e1079e26a20a1cf450246036c1c989b901b60e541cb8313024608740a18245886e305a0a1cf450246087406d8395072e267455a84ab028608041e681e1843a036c1c9838317be3f7c0af8b9b01be09120a1c393072a0e0c0f08143027e11dc74841e181160e541c18bbd029a0c1c5ef86cf054610042028bf68247036c1c983830666078431e8655080a0fdc0938123048f3f7c122c0d50435048e19980df00e6048a0f0c1e1048a09dc12382c3043a036c199812b08022fd2161c24503c209dc123821d17ea036c1ca8393043a091413b824700e602545ac833301b60e5410e824504ee091c03b807108020fcc09380d5070638d43cc84570586107c17f8ead0afa3cfc1bf42c3836e303213bc0db07260e0c199820d06d601dc24384650586105c1e582770afa1352161c2eb08c61352123c0db072a0e5c189421b8602086c123827683c3091410e80db07260e541cb833303c20834161812901be025419542c381b60e4c0f08f0902360fd4100820d03ba091410e839507060e5c19983030c320b0a195c32b12da25ac189892f12c90b0e19582c30d6234f4189895b121e24e4493432b86260a8a161c31312da25ac4b7892712ca1ae41e341e18582091410e80db07260e541cb835b0666049c095841701be01dc1d983cd079e0f2c04a81e106560a8c18982c3090e128c5018910894714044d785b913590b0e4aa82c312e90a8e1428b6283c30784189848712d225ac2e3893a83c3078424384a283c32f544b2890f03c2249a122c21d01b60e4c1c18333080a049c09580df01aa01dc038824505460c042d742a387260e54201840507060e5c1ad831305450c0610d828d851a09f2151c09516b22f5435b82a3029a0c042ef828517e9177e4b6895b12d618a4341424581b60ccc202812707ee1bb438084d501b60bec06a80df07060e5c7ef82450bbe0a3433c8d33150d177e2398022895726cc4e48429134d10261e582428657254c11189c6843b036c1c98409041a0cac1cb839520360e0c748840901b60e541cb821d0aba310c24e8dd4894725644b4896d12d625bc2ef86290d761ea210ec409041a0cac06d8395072e08741e786ed0aba35dc28f421d81b610241068333043a0bec093421d81b60e5c1ca8409041a0cac255901b07260e0c19984a30606037c10e85bb879609ea10ec4251fbe35e410e8022895710241068e108947139c251440981b60e541cb8e7d0a410cae19980e1024d08fe02c823e862718347fd4307923e2614098893486031fbc3f487dd0ef20c0474189d712ae246c4da4301930a250448d89808547243448e8223121d08fe189823e849b2cbc79d8b58847f090c055423b82da3a3c70180d081b7093419980db0626103c1068201040e0a8c6cd8f2519ee148411d823f017e037c06a8ee3060218342048b59202e056480843019ae23b5c421883d109e211c42289cd09f603d425542a386663d5415142c990322014164880085473b8c1518301060e261c15189850b760a8c1958940878f197c29483c71d790cae199824d01b60c4c207820d0546260c126833301b60c4c208840f03ba140435b869712350c1e1808333049a036c189840f0b76104435b820106561404318836f0cc621243f787e90fba1de43c08307049a0ccc06d8313081e080449a4781877e339a183c91b153e0c1c1a4813112490cae199824d01b60c4c2078201126e16ec151824d0666036c189840f0402081c1068cf70a423c947b18988860333dc4d98333049a036c189840f040e083467b8521135616ec199824d01b60c4c20886b7081e081c10082a319ee13fc1958a4515760efc098836f0cc60d245d587811ec61fc4180862710910cae2dd84ff0666093406d831308221adc2078201054633dc31487c9065617042da889110921fbc3ee864e912333dc1998891156e2ae43238a87060121261b786828f93290452a83bf02620dbc3318cbf0d051a5e3f087cb0ab5155e3e485568b773d146ce8333049a036c189840f040e288a06dcf45049a036c199826082df212401140db8d2e036c2dd816f1b3a288a1bfca2906fe28d2514ca291416169c5064a298b6a17045184a2780c204aa512c92112461ae448f4a03858624324e6c62b0c6228ea2ddc2071c39036e50180db0b76083464a8d4a92370cac54f40db86663d540b785af049a036c20a820719ee246420a8207041a2484661891b09f630bc2e2c6cf0d7a28f206dc6971a0e036c38d8d071c210b864e682e086db17141b64a23923a247c2e0890c939b27342e18de8939b28d42e58a0a81b7036c0d049b992be25ac2df89668d2f280c34b49b789d61462496c7f31e910b861708a248d2f0a8c7ef83cd139905be7ef83cd054605244e6816e8b773f7c38d8ed482df33dc151824d144605bc10684150df216ec7928149081116ee0a48b35203634820b7c1491fbe0f341518cf7066616ec0b78f630d2e26dc59a4697829216ec199871b025505be0b785bb8b763c92306c149203a3e022ddc2a30b5e3f7c1e683fd144e330c0a48f6319ee) (ReplayFast.packedGroup 6 0x2616239801f028a26140a048fb943a1b4436288fa9303260428f4a698c82296e20f842309750c0e1998302949b293446f86c511b5293636e86cb11f1292e112888a948b0f642f98bb49393272461c45378846108429b4a4184c2388480c4a3f9c4209e251ec63b097528de1d2827c909f30e4239841f002a108c00f884f0a3e1b44426836b198618ec518c0e5098128be23a8021070d28b623a83cb201528ae1c2827e9453107c60849858a761dba476c425084223b2443c5b5102d0b8e171898490e7109421085f1188d088e43982210446221a511ca2311f61b2c46e4a238dae1afc46f49c98da2206a47bc9c911ee1b7446e42c38c820b0a50ec8f90d7e23da501cc3913921b4435f8a1911f127362088387870e0e6c13e49c98da21b5c46d49bf90721b4441449bd88ea00847e9841111df0f2413f48ed8bde166a29bc537099d22fe47685b911c1227e2d285ab10d921fe3338d328c032a9c667860090ef22a42d488be90e321fc43b486390c621c22dac5b51001162e212841f0b1521be44f88ee90c7218c368886e913f23b4368889e916b225c45a86d1116d26e64dc88f311e21b4445048f591ea1b2436a88fa91eb23d435f88f2937326e445286cd114526e636d86d511ed26ce61c881b0d9a20724d8c47f009a26be0d78e14933b133c40849899fb6386c0f28db08b6b16d440d49878c0612322c5c6390b1517262e48f46848309042d1498591c621ac2e388e49307005404c8399012d260632484c092fb008400a801b003e3ce2306c18f012d05560aa80350c1925d600a801b1e61256e12b845f1ad90446079832d0222193a4acc31119b91f160b587c48f93139420f84b3095e1f2249ec61d17f524e670f8d42926f03a47f180e4925f134479b84d2924b011c6e3450389b61534281491b8b26313a48bcf870a110dde12c8376856f0adc2eb827f04f20d2c14949119df23402487c6ef0d311ea619e87a8861314946718cb31b520c2475f41fd879a07f42074891818a211a440c33705d233a243fc8810da221fa3f3c3cd079602b23dac0f107721c4239ec3cb05ba105a1bec31f018218cc1be873c8b330b742cc477f81e629b22c4c7db0c590f4e19e8f008603145c2c4413982720f4c1804207840e34ba3a5c32f0726103a30ac4e50a39043e19686c301e6043c39d874319661f8c26586150c9d05ce7a781730e961dfa266c7e7108d0c2e18587b5099921267278cf889fb2dfc0a98b3a849b09340a984fc836704c40d94847863e3d62422c50116fd1fbe06380c310491fa60788f028fcf3d6c3b447dd865e0e4c20847d799ca3ee2124c5f9049217f2148c2911e251f2671f87d68f8715f42cf842500451c0601e843887d703141f546a38e021a8a3d8c16517511ea611e83908f1f2b9c57486d1158515b62b68f4a8f171ad4382476199063dec21f424b8b4232f412580aa8e9f1a842408593164a343a0a9c153176d1a3e34786128e830a145b9470789ce12bc2e98de489fb2e4c0ad8b7c86cb031c27e83648e031c0454c86b9152d1c0636286bf155d1a8e5598a9b0da22ac234bc25512790d9e02184b506cd1a0e2328f148cf311d401083c9079609fa32ac4591bed18f612980290955183605884e1094e373c3c8879718a21ce463c8e9c8a7b19a468d43498a7a3baa0d9c3bf069206cc3a7877e8bbf0edc3c545bf88c20fca2ddc4a51eed16be1208cc08b3b198c3c04599866e08f412f458d830e39aa2bdc593137913b627684788a1f182c3b844ad8c0e09643b044539d1a075202fc05f0b32114a255c0471d6e1ca463844a38a26143c28b8d5688c700bc6ed8e12887b323c7028c98881331b46d143f78bfa15ec2cf43f3943a1a8a100c2011e010f1e315878f0f62193a1d9c3cf1aed0e5e1eb8dac87230f5c7e1437f89260314256436b8c763e0a089c0f302250cae37283970821041631e8335060503fe08280fe860f0e5c379841086030e4472a42ff80220502175c46509110b0e28884ba85471aa4383428d9c76369439a42778f863442123c45f036d08fe0128fe884771184648421d8d8a206a095c953129e169c4a641298e363dc42338f6a81bf063c64c409592fa0d744c3407180e20ccc04a812a81b726fc4e086b91385025606d83f500e20e4c1c183330252037c1234071812a0ccc038811b1975052e029807c81ab16744e7407181b601c41fb80950c8e0ccc0a58d79012a0ccc65d80d501be036c3238393070610246d7827a80e3036c1c18333012a32ec06a83930c8e037c10e823b00e208fc2bc8586847f0e4c1c1828c84770fcc12d8cba843b105c6d785ba83a31ae44ab414b883e10942c64143806a31042538ffe82471d0413b8b3b1662052c5a240959cfa08ec06f80db07260e5404a821d02860e5c0918b47041a0c4a091c33301b60e0c1ca83930246050c11d80df087a087404a80d503a22d4455a8151167d07467b18c0903a21f9c239823e84770ccc11d812684ef09dc6638b2884ef058c0a88b268477036c1ca8397041a0c4c10ec0db028608741c9839501362d620f0c02d0475050e1998143041a04ac06d839503c2050c106854b02460f740848f0504ee00bc151816702da2e12151cab5011a1c8c6ad8bcc84ef048c78280db072a07840a1820d043a0e0c06f80d5048a07447b18277156a304213bc1671e81)) (q (ReplayFast.packedGroup 6 0x77e2338700836b12741a44173879e0ec2057c67b015d051e16f8a44820f0a245e840f3806e2eb2075c169174103861418ec681872074057cc3901c202bc01080150036007c40d86cf1e7102be0578487018630e43668818818703844d988f0815f123406380c301d611cc211801b003e1084079833705d2220439e8959082e0f341e4885d015e051c2a4823081e720340798a2881c328a408380e102e606ce2c581a3890e04c20b9c70d09190506111886b10c2089c42f4131902a2034214880e820f30e401080150036007c0b98cfb018d03de3d7876c8187031c07b847303460384105851f0366030c078c0eb103d030e1fa835b0416007c070820d040a0cec00d8537020e0c6411980f11012330c06140f188ea00841c282b307a9030e00f801501ce11cc0a080f110a6209441f88850262030c42240f1803e0054073809708e605040da87ef03be14044168855063e03c442383bf18bd077e27e81310ffd06d6421883d10420efc18f80f118be22420d9c20b003e005410680e7012e11cc10281410a96057407d41a3891e33ec07b417390321b4c79c41278a32068a063c0c7101503de063880b1872206c36780eb0042005400d801f1e7230e436780fb02921b340ee8473003e0814106814110321ffc40f87fb024e03dc404412781e20f3c61c86cd1032198c1b783bf0f0206cc3be852306f614bc6b785f3102e08e440240fb92fa082c3fe40f7989211d40108673070a2c0c13c40eb81d6207461c86b9103503d629c81d481e7005400d842100fa3b32075cc930d3e031c5148c39114a226c35d80e1114222642c58487113a10a444b40c7945230e41ee80c70d3e1afc44d88fb11ea121c070858b116e231c21488e6818f031c40e40e1883e0054211801f06d618ec4bf80eb066a28c2063cc390dae272407a80c714462364581861919c2049a063c0f5018e272451480f70b1603ec2438873036a14dc1ec85f31606286435986190cba19cc2918f8319c205cc07083b903be219c460882d01e622ea0efc42910d6238441988cb01e70c8c11b80f308860c2a0b9c865115222bc41588ab111e22c419182370c6203cc24983b50ae503ee2c58c390daa109421088f511c617dc47584c5113d03d606389c9187228a407a817301ee131407d88f5090e162c0da40fb98721b545148a190e1a162c0ef88b310ca22bc2f780fa83bf191c2f781df085221ac2db88e083bf21dc46041b5917223a421488c882e730e436b84c5187223640938a2281eb272461c86d701ea288c46c84c5024f049c2c588d4824f21a447685ab11ad03de20f84230c7603ac42784ba81eb03d407b40fb8b5622c207bc9c918721b54212842311ea21f442c83b701ee238c7d0863910da3e0c65b8323046a0b1c41b889303c60d8c3da8cb881ef30e436a84c510da330c52540f5818e2724514841f00420054211801b003e121c07a884f1082162c0b78429147a210a07ac9c9090e20340758a29101e10a4077c58b102903ae20f84230a2628f2070c85708522152063cc390da20f7400a801f02920de406380bf040626e447b88fb130a038407288391bfe039c50e81e9112a0ed4075885b07b614ec6b780ee81d7107c211813102e613e425d40e1829230e410188f711f626141ee89b9017e0de4368842101ee216c0ef80eb0772038407d888d024e234418e8f59112a03d43b4876b0ce61dbc388874d0f122c0c29181b507ce0a5c43840eb83be02fc1bc8149002a007c07588c5143a140444a83b5026205ca101c149002a007c101836b198603aa101c149002a007c65140ef90de03bc0a48c3911ee23ec4c283dd137202fc1bc86d1084a108c27c84b7196e22541da812701c220e419281e902e604c442d8a03195617cc468887101e608e43b9877d0779049e05f83790292005400f888d01ca0c747ac87690ef2167442d80f787b6080c07b40ef987223ec47b83dd13721b4420f8423097632343248e7b160622344688871063a3d641db82390ed21c4407a885b07b63de2063c14918721b441ee8a2908e610840638303137223dc077851f118a14045c88459116903be61c86d1114e03bc093888c81df30e447b88fb07ba26e41bc86d1084a107c2118421063a3d643b4837d137e03ec46884c10c32191458188e510e20edc112886319a60cf443780ef04721c421becc390da223dc47d841f084607a42608e7b11a203cc1be464791c610a446143038606031c661814911ba229c51484210e1a191c22c845f165a1c6c5834303818e330c0a488dd114e30e436a8a2908420c0c5c884590c8e1c364ba8db88c8f0de461c86d7115a220c45488b919120c747ac853710561db445581e90e1a1dfa181c1491452108445e850102b6230c4648487130a22a422c8b7a818f031c6618c390da20f7451489b911ee049c4c088c5018626fc181864711ca10a445a4981883e108c32484c2824f0524239841f08462602063c14918721b445148473083e108c063851f11ba1304322858311c903be07780f5024e080c42d40c79872031c4538c890fdd031e368841f111a031c25e88c48fdf1fbc44280c11059229e20f84bc9137288c45388a50d7a226a479c63710fd2376239841f0846147c31d84c091b3236447986df11b9236636a86d711b122d624388b4949b29346bf4a1d884a108c62482fb196d) (q (ReplayFast.packedGroup 6 0x1034201880f0ffa19040d1c62508e6007c3368685028a2cd2077c0710346190443f881f01de06cc40941bd80e2107c21182c2836701c420f84230586068a0b9c0dd02e5068e03b880e82e71904063415d80e201dc20f8423101e190428b84ba81f701c461c862d0de6206a063c41f0846145c26140c3884a10840de859a80ef01dc038842500420054211801b003e030c61c80c70cce05cc07d8f3902ba206436c862502df18dc40d415d80e2199c1278425084617bc31288170c6e16d207dc071018e05cc03b824f094a03ec40c80f10bde221a07dc071018e199c03b824f084a108c30186250c7e18dc17140c7818630e4038881f01f6206436080c681f701c4212841f18e6129406180ef1026068c51440f1836628a2077cc3900e21b0c063cf531035030e03886f701dd02be06181fc80ef01c4400807702e6207c0578819018e03be37c848e818f01c461c86c119a2206a057c07105d21bdc3094077900201c423a84250042108403b8cd30dee0e1c3004077900206f45168077066e01c423a80210dca273203bc475084a108417482dd038101c6038842508422074057860b0b36205c03b88010b5603bc2da40c38a4614940ae881080e301c4063822501863d1438140c380e2031c24780770dd20922038c22500e20e0c00f8473072a05144c180fb052e030c3fe8bc3169a05345d340c3880a030a038c225065e0a5c0388b4119de03c2038c225065e0a5c207831500e208f207dc0771002207405786b7044a01dc0b7832f052e11cc00a801b10320b2416683cb10061d2c1c98e57102a09ac600862f10120dbc33187fd01f6075c7e082070416203c3ff80790ff6146427d8329164619fc12887e90fe1092640088190b8e206a120c0311be5089640c8241044a206a120c0770b8e200211ec077002a006c03c8db9091908962c580771002201c112881483fb14a43ff41bd88ea005400d801f084209243e185f882df200440c82d1101504461da877b060503166008283151d01de088848d083e1084234842108460444247881d015e158c267816f047a12340de87710d6e0a5c20f806100ee098419f8331060e07f45828241103616b446688891182031441a424191e2233c41b888b018a230a0fec16f047a0a5c0888261067e06f40edc1db11e2076c47585a711c5076e45f85a50b5a23920dec4250842167a0b7c11108ea05bc2fe81bd10320b1c40b416f82222074057816f0dda123a0dec425084209020b7c81d015e0444405816f037a1ba424741bd900a206416583b708ea1094210881b037a070666985fa837b0c9c6e5880907d220547c985ad102d05be0888d25015d044640e84250842334c0578111090e1bec40d88170b6620320a3c47308461084267811389a6040c2a24111828e05bc1848113052e06f419b8475004228fa062c0c5022106f619b8e21066e11d401081bd1456103a0dec475004223ba0b7c11317b1051e159848a8227122c210841f022601dc2344113852e044c057816f0c160ff400d80a9176a051c53c416f852e044c19b80af080a051c00a81fd012e02bc202847500423ac20aec4230842040c26b4147815e044c37e8325080a0ff437583370c161adc212842119a60a5c16f81db02ba0d640b781bd119a234c41788d110f2197c0a387f3061506f62118421099d057614b80af0c16044c19b83fd03b6109420f8021084618642c2835702b905be23981bd0a89057605781130dfa10143758337084a1084669829708e6008400a801b003e0cac2a08545038207f466c80970a3a039c0ae884b109a169c0b7432b815e044c16f86fd084a10846698423099e233446885a71195076e00d8bb501523a5c73381da85bf02bc08986fd064a0ff437583370c160a5c239801b098e150416f8bb501523a5c0edc1bf03b50c96212841f0c4e18a4317858511c90b7e23980af02261bac2638541080a1bf419b81dd084a1084669829718620b7c41d852510610b7e16f80af0d6e051c3ec87e119c61f2c19288d711be21ec32f830a864b02bc35b85250a4e156c42e84ff03fa214216fc8f90a4a236a0a3c32d0c9d044e0ee80af0c16109414b84750042108c00d8217042a0cac38283db0226148c73386a7176a1894313814714d632c413c4147815e1adc0a383251036193c3f087cb0ab2204a089c0af0c160cac382821505be20446e5811314f10c9619683251145051e4148839104e208c1b185de822702bc30582151b96077411e814719fa370c18d8113105220e44128fcb104d0c1e31986291119044e0ee8307083e122c2108113066b0184234432b852e0cfc195847514810cae19f8215042e11d4010832b14d632c451f432b867e186432c41db80360c640ed8323847a02aa185c5e507890c2601080150036007c4058f3903de1fea183c0af0d6e1cec3a187790fc63d7445188950607198c1da8363068d0b7e21184211aa50ace03b8db8852f1084212829719a6205c1598819058f16b42d280ef10350ace23a802118b90a5e400881d015e0a5c40d85c70c22206214bc0af1002107c00a801b0842184440c848d08d201e464386390b7a2052083c457036d00ce01981068403080477d42398d7a0c2211bc1930ad908d621184ec84670f3c1954223866a0c1a106c31f19a9080e233875e8403346424541e9806210b20f1c3390401) (ReplayFast.packedGroup 6 0x5761b5815d0b8e16f44e3409592f202541b1837512ed0ed63638aeb15ce1b14561436f86de0ed42e38a32876b28e42de8a3481c3160c07042158b060852051c04709063adc39480a28767042c0238e0e8763062c7c843a3808e031a1cbc4530151053e0a881a90906153c1ca814e81c3038462043958ea61d443a38c551d550e2e2598706820300ec1bc405180760404028421598821eec10a40f384aa0a0c17a80f28713105449440e18eb603821c3c3b30bf90e060b8838087070f942a981f486fb00b40af8dcd1c310dee22c808486f302dc0114373835a2d721b8c0af1821035606a85c708250dbe5078a0b0b7228421b5c951129a16e44a940bd894202f2176c213042e1ea417643659d3e1c4c6af436187a21e7a18ac3150349000e17a816b00050226058808882230d8c088435d8e3a34021acc1710cf90d5e2eb8d3685d30ba467843498056256a151c24905450d1e18682fc81130134044432d98aa0e2c5db432b85063002194c4eb05850c9e2eb8250864b0c0c5f983e317c50c8635f89d2862b0a2c1a78f1086170cbc17e4309801a08ba183c10b1f5d0c0e1ef8d8081d7387c075427b86a209ea00ac0151a810bde00a884885d3005429e42e3802a143216fc0151b550b7600a839681ff005407f42cb802a1132164c0151ce10b1e00a85f48587005468e42b3802a381a14bc0150cd1094600a8e78848700541214249802a38fa11ec0151c4508ce00a8c6e844f00542f54225802a11e206cc01501b1008e00a8022844714fc0b7421d9e162ec2076c58305120902044c08901d908562538504840f37b413e41fd9a1a0064630813c83db0a3c09e41e7802a347c7038c4883b705d47b141d79b4236420e0c1b10906056c70a41bd850a023a0d9c4f51a89068e3228d6080ff3c6478e8f8d03be3e4c656807e81a30a3c64740cd8d7e1b144ea400381a2000c0664173802a0f54703876e82df00546bb8e4f0d6105764e285c1139d051e7c68fc703bd050600a855d08f2353c722413985162fba098c34f02f23eb413f410f88c21144750844e81f7117473040f184fe0e2413c40ef804a33b450a40c782ce26ba061cbd9186206bc5ba40af8d122e5203bc3110ec901c658f802197b2042c5ca401f8a4a30c200dc299006237c200ac015003e01c407880710042006c5144071837a0052010c01f090e005200dc1310346006c61c821d00e218fc0a3401f803630e403b80711016206400f86db11e6206a00fc01b187201dc40588190d92207a00dc01b0b22005403886f10dea109420f8c7303b5006e00a80710dc61bd40618816802b01dc4058021002a006c00f8f39015e01c40ae86dd02dd02be61c8071015e1a143458d32815f01c400a80ef0132025c1d284730042108c00d801f08423ce4247890f0366206c35b86e1018e201c057862d0cda04e43ec83010ffe1514659880f1ec22672063c0ef091e01c400a8097013206cc370881f00ee202c1d2890f10361adc010801f00363ce43218adb018e1a6c3fd880f0cba075c7af40ef80e203bc07d8637038230e4377848e81f7008400f801500363ce403b880b058201c440d86dd187203ec403864310fe184438440fb80ee202c40d83270dba01c431687e30e1e0fbc3c287ff101204e43fe81ed06e60fb2077c48f01f630e408780ef00e21bbc37081a30282079c03b807108e6108c0578139042a15140b98c431036207c3ff880f03fa2042057c021002a006c00f8f391036207c40480af100e24b431641e780e20e8c65a414183ce01c408780ef00ee11d4010814115b6085409c827c8283079c0388425083e31cc0a041fd864e0f1a0f3c07101de0e9414940c781c6031a0ebc3bb0fb2338c05786a481f701dc0eb880b01f6204a0ebc0710c6e07020d9c3a50d31043e0d9810f03830574409410f9872043c038848f0dde206a087c1b3021e30e40e08bd8821f193408741c180e203bc03b830902e62b6c409880b0d6e01c423a8021064e079c4078807153e1ffc31587db02721dac404835d05ee02fc51b81a4836701c431b81b31036204c61c80770dba202a0d9c0ef036601c43218806836701c434681a50c6e206c05f80710d1a1adc31f862700ee18b419087db0ed60a4c17b81b310ea0dc444e41b3844e200a0d1c0771015043e03b807110fe2932077c0ef0042007c00a801b1e72043c0ae8c3900e21094211868682bb01dc40580710d96051e43f881e821f01dc40580710d1a18dc61c80fb8dba206a077c07700e2008400a801b003e03bc0978de110161ff479c81ed01f6201c18e83731a66189c3208365101d03ee03884250846190c31240ef81de01dc0388021002a006c00f82131bfa202440587fd1e720d84534900f101d03be59a87fc80ef03bc03b80710042005400d801f101e05740ee81a301f633dc666832f04661fec05f881f0cf2088c208881b0df23ce4057810f028e204207dc1a300e201dc407864101de0054010801b003e296c2888f3901f606cc18689bc81f7008400f8015003601c403b880f0c82057452d85111e7213e440381dd0d6e1b9440f80af0aae03ea0d9c1a300e201dc407864101de30e4208833b10fe206c361881e834728bc038415d80e201dc407864102ba1ff40778015012e11d40108387084a108c0d1841481df00540ae809700ee01c4212842301de))))) (q (q (q (ReplayFast.packedGroup 6 0x175c19482c304a213645aa84751ca21cac3a38da7167113467258b5c89870c9449442eb85d62c7a235c5831b190bae60884c30942027c2c18bef172a0a1470082551b1a1c746268c2b18aa31441948009001a3e541758bb71e7a08c423544cf835e389a261cb1f16ba082467f40c9808611847b9810f1e420322238c6e10a8111462c1825514dd112e7bd8c8308f90ec627284b7044e3b72104c0390e36112c1048e9a80bb003c00b83b100b90f0e23f841d010e11c42e78dea866309641e141739e8605ca029c03d08ce11440a38f4d03ae046c695808100a609841128331202a188a1c3c56b098509fe7bd8c831de105ce66d8aef0c1e175c154838718fa347c2be817304fd0e1e577860f1faa0aa463e8623070e334c17744c39ce635741d1402f805e085a259cd891ee510d626184650869125e2ae84e50e3633fc0cd8d6b1f0a089c2598541127a125c71644cd8c1e123a0cbc71b032e33fa1d1c4eb04490e2629a82248607120c58d83a318490006613800118490b0616089310ad20c0c1c4449d894a077a225c4651b6501de20a80770fae182c35485631442151c2a2849d08963652261ce9b1e3a3c647cd85310bd2185a151c60b0ac60a8a21ac48b086a1232248c129092113067f681de896f35f46578452896715742728d551e590bae2ae82eb04a112be77b81a085d73c742f482ea89570aa42eb8b0b0afa31f2250c60f1f351246233848d086a3dc21f4cc6907d111de1b88906886b182c2b8440d88ca015420644258c063492145c23b091909de14c828504ed09f67ee8d9682830a2c1a78e8b08ee09f4009831481fb061c74480fd0176050207ec0fd180d0d4e230810f1dd23c8421d80ff092e19146a684d10c2e14c42454315851602dc745900306a605fc1a7847709e60a943cc8f631cbe09f213dc28b04f50c3e3089006860b345427883148347118477481a3087508866f783050c9211f20abc22114dd02c60ab80b083b701840ed430980c210420d9c62103650aae18782aa85db13cc7734035894e00d2173c2970d250a0e2b7861105d908ee642848a819303fc212402f8212069c0128e6880070a243e287250e420d3439b80030b760c2401780c8814b0b9c0528b5c843b0f7c14182d2814b2dd4250821d014a08ec58f8c110597117c31e423b97ce0d24588421d807212842ee871b1e260b2c0cd828117de0a643038c0118420f7c75940a5814a177411d8bef04aa2c7c61080291e1d02960208a1f08ce10d424886031f1a052c78681dd1d2a074c78982811a4e034410e8485046212ac14c80a489572fa45f18b890b260bd452144a196ea392c6cc8d8718d2124e5ca8bb718222c7c22f8e3a88f315a45874475835e06a459e445b88c23bba229c55d0c290b2e78c8f1d08ca3c8477782ca889f2f3c22d8bca886b3e8c2898c9885cf30ac1738bd8847708ec020810f08c23ba43228f21095e03fc2688daf04a10b9e5ae8d3b089e098c68982e708a634fc21a82550b062532229cd3b15460a0464d8b17095a2dba173c2e708a5113e64d82c105ce113a239c0d91f2d11a601c8f131f360b9477e42e98476043c0208ee903473efc0d142e79f2a2fbc742856b03222a8c7518dd31b0e0b9c10b82131fe61f3c67982e9194d114e64d844e88a315ac7b8444f9a7611a469f43e988ce0fa2206cf2102010bc61428bc085db103417682f0889b06a470a44438ac23992216c7f91e910d2e145834b1ac51086200828b0841037602180dd08710d562eb8f16804f096401342ff972e042c5ed4027804e12aa0edc2c104b2098c4a84185830a13ac17f8e48826b3b6c0d4813482eb06e40ed817506aa3902214c2ad1d0d038e07184bc83b306e46c940fd9a123a2415280fd03b10e9e3a48c30830312d40c041798e3e1d1c7e48e6c82ab05e4200828b069e10841d386430d26176c0aa43f18cea0fc2212c4b109a1108e10f8278884305e47dd4301852e0c04654847c8017136c00543f18cee0892197c1690a9e06bc49c8ed285fb0c1477182fd065e18643c5431f94a228042cd8fe70c3e3b145e340c985ea05ac06440a584aa02920aace911bc104d662b8e4c819f055460040b189c202c46d881350a12032c06783f1063e1df439f866a87eb0ffc1fa8318883f05e41094413805e3d92208cbc11622042c5c4440384de38ba10ac16304290ff624183a3804a0e8a1f7ce3716d50fb6136822487d300f47d18fbf03ad0f8e30e8fc4829733042d7814a87ab152c75441a38832068a1e8c4851c710f3e6a886ad079719c4112400585ea1f143ac8004877f0efc6648362876b1b1c1da83cb0dba1b2c58043cb876a1b1c56786c315950e061438380829f13840a7438788ee0e1a0a0c4e50281081e23b820686ff0f2c0ef420d8c6a083201ac03513110da61b484cc862f18d41bf42ab862e0aaa1e6cee50a850f2e69d8fd08793268c4d285ad13410f1e5b48bca877f0efc1e386d50db627521e3c9970d9a26621dec6d307790f166b48cdf1b6a1b744eb435f86be2f8a190c995064227421b1c363078a1b6c36489d6878b273c36289d2877f27444e786d113290ef636c86df15a10eee3c783bb15da1b6c56343bb8daa1b4c3668ac4819b3e7c0668ec3132d07464aa81d112a50ee61ed816e86eb281c2e28a1314750dae66f8f9e86c726544cb86c11335) (ReplayFast.packedGroup 6 0x782000cc2700021274181419b97de066c117802d184230dc61587d518ae39b20cdc22f005a308470b819b069508be117802d1842385c1948bb6845f08bc1438c2102be00b43ea872b0e3e3d92143c22f02be0a1c61183590e3a0d52143c331045e00b46118c331876013470b837d17720a1c23c8c02866308bc611815f009a0cc41aa871d18660d660bd8ff686ab00b47b24331899e387c70c422f82da2fa411784e5044a2fc45f38e431622119c7a6422f97d201344888bec8377117c50b41b7836e05ee22b8eee82db308468087210f2a36fa098c2890b0608ba005c54f09b606bc00581bb1cb500be72283a2804f0d3c7f08130800b05ec615802f18620014747871d18aa1c8c63c8331004e05b46ef82951c16069c5f78d97186e3abc2eb8c3902620d64600416d9d1e1c8c63c816d066205ec0138ff1187234b433d84211ac90cc601380051e520e9c5db42119a1e30820bdc0271a7d02266878bae805f3ca4013c33108ae00140bd802f004e0224107c05518310226002817b005e115c01682591d6e1c5438f8e8f0e26009c2308c2b184230dc7fb8387011230c20bdc33108ae00142b58565090e30442308c2b184230c40b68e8f189e136c38e8593078630da017c17b17de00bc22b8681000900be22b8005029205b40a9816b18021004017820f090630f20bdc00502f605240a9816b17de3d0c6008457080200bc221900082f70d545f783311e86304c7a18457000a00b42308c2308fe023438e871f1fee0844619817b0e922ee21aac457000a0d542308357923630821aac33118210d162308be88663362c00242cf9e360f244e785b31395055e0b68916828739dc3824005800a2c7c60884671a7e30ac6088ed103be122c61884a507a900160028b1e820f3e7422c8360800b0b3c002809399022fba002c09f020e024c7f88f33049e109c01580bf013e30e42c1812d1b6e00146108c011e3a3e542008c45097a02bc30d861f15c22b0434986d115c5024e04f80931f2a2f22049c33101020424615816d017e02bc21384bd0b0604b4049815702850cc604f8106800b160c1448004859f109c0158c36859b0a1c77942c5871a2eec0cf4255859e0b3416289f513be16644f94185830a0152115c05504563d0c7b38b1f16ba2f645db8c69051a2e52115cd8716b9087e1f28d7483cf175c154860f0bf617f4164848908c212ac2be81e71a2d086612a819784ae2c420c2c60f1a3e31f42eb82a9065206146248bc72032345c1c5859f00263ba20c2c60f0bae12ac0c284611fdd014e76880528203316c10f8d9e819f15d41aa407788ae0cc202acc11005701dc0158055203e06245ae8d8b163d0156067805506ae00c45ec8b1f185639b43908ccb08be0d1202ac07708ca0d5c0cb80cf00622f6461584a102ce39b45f787230eaa01545db81a90706288461c4055819e2f640188357185639b4392834d005601dc2508bef00aa0404142821904550d5e1938196868b00c404f8b1f036e3adc12c8bee832f033c0cb834506932f6458f8c3107fa30aa1a2c0cf06520c1e5ec8c3104ba2eda0cbc0771e32131c23280cf17b230c412e870b176e0ca461540cf819e0d2458f40cf80ee2d740cb843480ef304403b80cf0caa3082067c07706ae2fba03bc02b00ee06245ae407780ee033c6108bd9182200c470b8bb6819f0c1c03b802b09e20ca46088bd9184230ac018847f009a059c7528e150e4a1c740d3878318aa3ea48048c59068a300414a835717de0e040678c3886af30841518c10860f2f6403b8357060e027c1188e510e561c7c6088edb176d0d5e03b832918423044018834b809a11fc61880c718550c1e0798c0a8547027c6db407797b20c1c5ae802b192a31a41a5809f169e01dc61580eb98422edc60082a3035203ac61c434b85660c1a075c0eb1ca10c1e5ae830717b20d2c0158f2b186200ac5a7814f985630040a78bb6860f0c1c5f7400d801a08aa1a5cc9500550c1e0158c6916b90b0623f804d1c1109ee0b39012836311fc22e8a90830b347c154834b04f61ac2079cc1f04ba2eba015c02b1821021622e8364806b391c50b402f805e084a015cb9501e600d40158047013e06142b2845f03622d7404281b718562fbc272825908563f320d8c03501e6061422f85650056011c7eb84cd17de096403487150f26373c1608c2a830b03cc01a806117b20acc24940f3972a00d4079818516ba30c404f8749176e117c04281b718562fbc2b58e73094a24920c2c0f3186200ac241845f060e2fbc12c8eb715221c540d381b10f262edc6e7818518550c1e66d8c391e862cdc61586891aca140a079c02b17b203cc61842eb97de2f640fbcc3103ee30e2160c191076107de08581af1efe387c0fb40f388be0c1a01ac035163d033e3058356806b30445ca803505d630842eb80f31862094406740f381120ca4067c37b185502260a98089176d00d65ca82eb16ba00e40798c2b1842116401a8bd91ed218340678bb6806b373c3cb8c790e721e446288c53006a074e618819b85662eda079c4d101e6066c5978d3b1701066e079809f03ba11d438d8f131e1a066c5be8b89092e2db40e982c088eb2cbc079c47516ba1c6c69d819b17822f3c5e2845901e511d604f81dd08ea1c6c7898f0d0336125c0e9823117de0b060ee82c10a9633d479784c288eb)) (q (ReplayFast.packedGroup 6 0x7740018485000200240128b95193e2edc72c871f004e115c794400b8016012c01a8c2a8097000c003804b161900d60018007163e09f45f7400b800e2c7c005809f0057091c608400b80022e540058bef00373204001400b8012002c02180030bba0d4a005c00b1e7e00940238003090a023470a871d0f3a01bc0d480888017002c0018c21133e11741ab400b8086027c18a4003800e001461b805503ce2fbc0048c3700aa001c00280031ad600045ec8c39172a0acc34a8bb71e7e30ac0d48e6f171a0e0a004c007163d000e0038b1f186e001c00282b3001600245db8bef1d5e056c001400b986e01540038005000230ac0c68b948013009461b8007000a0154159808b000213e461c8bb7172a2fbc0ad8e5909c2010c12c87231c5631e422b845d049210ec21c8c2109661294080805f056e3974284805d1ac9001e00d8007001630da003c009003600ac0038f8d03be12e46d7811b08ce02047f886531ffa34ac7688d270076177408c87f5054a3e242c7869904f21ab41728031955a30e2003c007182100ae003802b08ce3042015c00718221774004803b00363e343418f1b1e9a075c2bc802b091a0c3c6418c5d1a4e020406e82331e7e0db2015c00900763e344c381df0972177400d86831a4e3dbc028825b061a196401586110ae2122a015c5dd059d001e01884850036027c015812f00a6385c76d871d18aa3144003803501e606dc60e4035890a00ac029814d006a011421385dd08ca3c742c1812d18ce2474239800880a72f6400d809f0012407c5e4403580621132015c02b0546006a015cc2100121774029401b806a109c0158c37001200d45f7806518420a1400d4065884e00ac80f8bd9026a014e2068bb6806b014c049820f00ca014c0498bef041e00045ec8b9503be12c47c681df0c8a119c0008285186e00d4618823d02ce02445108bb70e4630e40d48755070501967688c3080a70194608805317b101960008c11098200d65ca8c111a4e30aa013c025008e000438a872b1bc5001658f8027182200d400280090bba344438e879d0192084201acc31000a009c0048025008e121400080351822340c7c784571842343c787859300c900d60138c11000a002401a80b700860a042ee809f0512300477f834f02fe086c09f83d7057e0504141815480cb0b043d381af01061ccc0334027800a121413b802717dd00d60128c2b1d722eda013c09f048d00260008b94800b2c7c61b8005004a30c40238001172a002461581c1176e015401a802702e62fba013c259004d00d6021845708ba10e421d8c21096212e42ea81b30966174c497857901fd009e012804703822edc2418a911c56028c0d38171052a009c6004009890601547a183291a062fbc03b8bb6800b0154012800117b230c45ca83491a06061422b837717dd000e12c84571c5500060048b1f000600143908ccb0376000460840059a02000a000c001186201fc023891100050006000845b000900ce12b826311fd00b60cf82e0800b00cc000800508c208ec7be400580060d740008461061e00cc05f810f03460044000803300fe09fc0028485186d001662a8003008e3144236810b017e00240028125005a022c08e87e5034e0a5401a8e6d1bb21c8466580a100c901fe0048b1e8067002458f8047000a0024000805508c200cc01680bf04ae01c45ec8c2b0452361473640339fde3bbc0c282eb163d00260008009143e0152004c0b300021194777800300fe00040598f19093e160c0638c311a021c7462a89111da600240198c01000a027c5f780fd060d031e0018d010e4a0d34619825d12222ee40048e890262300a03fc00100fe3042059c0b308d630aa059c001143e3042050c5cb121501be6878bce8097121413b8bc080030004001400b9ece0152001c00517b1000600280bf02da012c0008003008a01341018c1f163206bc7c6803d029601f40378c8b125624cc2d989348007012c4888c308003042c023804b00160004242819b02da057c002809f1bb21fb422b823101fa000c600404b801605ec02540879c863082025cedf02da002c74a8b1e801705b405f800b0096051c58e404b8002002c7218c1c806b0c145d9400b8016148c000816d184200d422e8523005a39b438e8c5518b20a7414d879d090a0134728804b0e4631e40af8087021a07943bb87b70b2611242658c4b092a1412043c087094a077c58f40878a4600b4736871d0f3a12140268087083a315462c804b0e461d5439087370e4e057c0f080cb016602840ab87ab0cc218cc2e885e10f7e398c22440a198aa316414e829b0f3a1214026841d0096148c23785930892131c26580a10f6e152c3bb831d03f100d60168e6d0e3a315462c829d05361e74242804d010e10740258727088a111c2f085970f56137426f84cb0f661edc3df822f0eed002e000802d006a031c736871d183e1dd462a84850015031e60e8035805a0d2a000c19b02da00b401a80fb000211fc0268287185a031c6194287800a0a1a000c0fb006a05b40cd800500020a1e7b3834881f700d40b6819b1842079c05f80fb028e2c8201ac28705e630842ae84e51dde115c01a8b1e85e70a1c0cd815f030a0bcc6138b1b090606bc3f642f3830a01344888c32850f05b40cd815f005a3a547b38c331362308a0b6c16d182108be08684a905e6) (q (ReplayFast.packedGroup 6 0x643088b4117b2024c15583fb1ba630ac71a8b1f004a39bc3908ccb054e1f441778c21049e31aa019c06b0066279c2de89f680d727ec4f485ab13f100ce2d285b113c9006601a81190066183c6868019020100ce01980350fa230e401a82ab0b420464035857100e22f5c6198c1f14fe15ea038c0350556168408c806b0ae203443598bd9186e308453f808280d700d4035869d0c06034408c86b31c6a2c7c61c809f18622f6461b8c110d42154422f8070813f00d408c806b0c060e8c2e78c391c6a2c7c2df8c31186e1d3c6104093806a015c0e380a880d700d46c9803500d6319401a81b902320aac71a80a71f4e123c2b88403074501ae01a812f0372071c0d380d102321acc155813f0502050c1d18d87091a123c6e8854b0256003c5bb806b087e1d842bb8e33155a0c6419b80d503a101ae01a8e35163e024c02d811b1b82301404f806b02163442035cbe100d62f4a0a1c119028315c4247413f806a38d47d2412f806a06e408c82ab1c6a123c2b88513074604ac00b80a71cd609bc7d3412b98ca00d2085cb1f0e3a1c8c3ce875503e6042c17f8d0f171d017e61a8b6516a6017c59940d1806a0ab40e480ac8067076401a400b806a06b4052812f00162c7c09280d10ac63494245812b0066096409ac02111fd034601a8c2b01a2025c04d8c99001e0a3c25e80a901561a6413683890625034601a80a50016049458f8c2b02920684068828f097a026400780a90156069c14a8c3917b22fbc1f283830eae1d9c12c82d305b200841b88254806701840928411006504c612c890c825f32647fc8c8e825700d41318b771f6501fe03f8034825300d4233803d040104760e684d282372d5c0358b66823300d40e58d9282270bc45a1410f814a2f62086cc73192e38b2083c55d09ca02940ce8453096e11c2081c465163d0406154878d1a3d03fe0198b1e81fb05bc55640fb9d1a090c05540f58372107a079c2b91a0a01dc056801900ae3a2c7db40f18ad23b22067ccd70ad63a147658fe5194201bc3488e3305723b0406740eb98520aac30782af091e02b42ff853b07ed038e6328019054e02b41128b0b1d6903761a382fc81972ddc63240c9852e31da041c6a10105031e15c8d050bae07b472940c39b0a357a052c035079a159c0e28eed02123b940528dfb163e30840358c368167095c09540a585723eaa051c6370d25028627d852504721f1c2aa409f813e2e1c0b28b32813f05840b58b48813b160c60d409397ba042c5cc409188be3faa046c05b0f9a3b64746810301e9022620c8d34810f0ffc0c58115010e15bc10b408787fe062c08a82f9042e03a40258c8d01562a2c1d540858ad201bc24740838b262b9203fc1cb177608cc13a80ac80ef0ae468280ad0032015c3fb8ea703a9019635781cf00c901c64e189a9090e274a037c1930ad6184c34782370abe1014274806f0286084a037c19319f6085c6448f351d9501a61ec816e80cf39dc35a806587b202b2014c02900920f7c38b806880bf136c2a7821480bb1ef46e2400180020a7a02ac0010541014e17c8d7301e1013613980228097005c00780e4808f00646f3403580022dd2004c269004500162c98a0c800300040238c20800300246158005013e00040528c3700aa01046898bd902522c7c01a8bef08c23e3c7f78ad303ee2e52023c03517de0014004809f000230ac0528c3700aa04a458f82530052010468981b1018615742728084806b0024000809f185608ac0528c36801712bc38d4009801630dc02a8005006a31a400481dd013e2fbc02384911862030c58f854f1efe1cbc3aa8f070095011e0048005006a31a402a81dd09f2011c789871b143e3cac5a78d6b1e5e03aa023c00500aa00d4634803f00122fbc58f8263008e288421d8fa318723ec41f186451b3e08f42ba8bb709c205440d4836d070606543a9839518021ee42834047808e0154004845708c231d41598c21065a1c4a01ac009000a00d40268055172a2c7c1d9828d03a501360058c36806b002c61b84f9028e0152005c00903ba001427c800b025e00d4634804d0e360a440d0404d89f20014005812f0012077401a8c69087a2e541b88735163d012e5a78c00806b121400584e1001206a40a88395025e001427c8bef053239341c1872b0e621d1c3b38da718722e545a78c01029e359c2128c30801700d400481dd000a13e45db8bef18d202745ca800b18020bd40258071024a23f4481822101c611da025c00509f211a41f48c21045a304201acbb7000a00d40258d291801012e6cb87310ece0a640048253043900d658f80051a520a640048f131e5630041ef832f18622e5411982f504da25c4185897280571884277802702261502013c4ef0cde089200dcb95186e021c58f400b82d2058c5c540098012001427c8bd9186e062402a8b9519b6037c1bf86991872300458f8d6504420bd412b8a530812098a004c005001201345ec8189172a041c6088005191e0a040c484f9028e2c7c2568d9917dd00262ee800509f230845ec820903122c7c17484bd06e230441658bef166e3fd409685830d3230e46b28ae2800f1534296400580022d72001cd4d08461892000c007013e006c58f8bef0056001c58f8047001200142ae8001172a000c681818d1f1e060422b8bd918422edc39683d0801330ac0058007000a) (ReplayFast.packedGroup 6 0x7ec6008c21172a30dc2c982f5063d00a6003848b08c2123c00082811f1a180c22b8b1f180230845f7802917b10056052802b0f9201fc6c481a08003122c2308013002a3e3458f80550001005601a8cd9039a3dba000c007006a0d6c009848b0006123c230824b0afe3e3413186130d6e005404280a10166186414b85db044a01c433884f5017e00040538f3501f236f43824001800e3e34131848b08c200044aa894112ae0e7c1e08369127d02ce01a8b1f1b12019c0108125014f27ac4f189e113ba149421686648143001c01a80130916000c2478461049615fc7c68263163e00ac6c480211ee9021601a848b0026000c2478461049615fc7c68b1f07e236240484015806a001c001848b091e184c20280f5010a0294147828100263e3422b8b1f002a085c0a4818b0112089413680ab008a03bc5ae4015800e00d4001848b091e184c20280f5010a029400984611e6a00041d2818b01a20052009c007006a122c7c68003091e184c2308b1f08fa335c21f800f1d1a02a405582b100260a4c135826d044a06d402a80a7014a37240dc80a103f60002050c0070636102c0ee82630d6e085c1cf83a506861b9c059895501aa044452b8a550142297206aca6314c2028453340b394b229d40888a648027001c01a80130916000c247846104963e3413180b3163d01de2908fb50a35004e01a843f001e02ac15880a90026335c23e80031f1a035403b800716ba0a145f740c5800e031206ac341072101de003848f0c261bbc67d8b1f00ee035401a81b9042e081c0934077800e123c30986ef1e8a2a343738cfb04c61adc58f835b00ee077404280e312c2095c5238a4907d6293a071c00704c6276c4f789f113da13ec5894077963e008403b40d580422402068c0350fce3ef438283db0159033e07d803480e3126427384be805b00d402c8322802b10643c54003800e3e341318035000601c400a85bf19b63e3401a83ef057a05bc58f802d04ae252c4a9895712921b0c2928c34805b00b401a40c7800e0862038c01500063e3467a8071018e00d4003806919ae12e41738fb1163e033c068836b01e61052068c00704b22fca067cc39006a001c1b580cf03a101a601a83b900d202b2067c7e707c100b67bd802c818f3e34053cb1f012300840928077800e03fa038c03500060054038809100ee146a048cf8d163e01ac3f58021065201c400184a5163e02445a18b39165e1d145ad4091824a3cf447e4071806a128c016406b818e00d200ac5d7006a089400a856f000601da00ac03500060054243843b086e003c02180ab0bda089428584190ae23a5c69a4015806a0054016cfd9087d005600180150ae2142c1614015806a000c15e816f1a8d000e01a80c700060acc00a802d008612c425c843b090e00d42e982c91a8d00b60038563002a3dec2ae80a51f1a09340cf826305c2121c1b74015800e15740528f8d163e11f466b819f024601aa001c2b3014a3e34001847d19ae0c9c04840039ad62b2400380351f1a029403889591b7a1054159802d0866029c0018f2f070a0e4c072801d1bcd000e7c682b3014e12e42588015006a0ae40014071806a3e3415980a709723dec1738c3900e20dac11385f30d56088c05640cb806a32f405540a7814a002c048c24d033e001c58f806b84c6095c486402d800e0acc0528f8d192210ec21b8a2104c6010c7bd8ac9049a00b202ac2590271014600383ad1f320eba01ec035007a0912002c007047e2fba000cc9916ba00d40038001174a2ebc5b882851b062c7a000c03519320fbc0008005009e04a42338051072d00160038b1f04c600140a68091032e2432002c0070226118c5e74001806a32647b68b1f00aa3a14000815302b200140358dd717f101ae0038e8500de00d47b68b1f1a7e115c68280451bb90016003803517c62e2425a80ce8003001c01a8263012200045f48197027a2fc4125800480ab2c7c053805502b6000202ac00717d6375c60e4001800e00d41ad826303ba0fbc048806b17d22fb40cb8295141202ac05684c900b2015c67e83f5063628141db83e700021e1c2ca875d141a01542ee85a0814f001c13180a70122065c5f2829313f901ae00380350122065c131806b056227fa053c15b02b22ff2035c00704c602440cb806b13fd0246003826302622c7a035c035000e098c5f4819705722fc42d0800480370fcc01a4007806a1f4400340198b7e00d2003c0350032001c06a8e35163e30446108c31014a30a40758bd9186e343c00d879f0d2a1c7c7378c2a803300d40688e35163e308423d80a7186e343c2c9879f0f4a1e8c3e987c100322f647fa8c390c0a1a8403585e6803303540d5817901c630ac6e98c38800f00d406a80191c6a2c7c5db845f000e2f640a68fea800f00d40038c2b084e032c69f4007806a38d458f801901aa001c13d8090800f00d40688007080e0fe41558dc881a300645db400781aa056c00380350556034408084f9084e03545ca8dc9010e03b46004101806a38d422f8b1e800f00d405284271c6a2e7c61884571d9e029c7f88ed90f9a30dc61c84c7034e120400340e389021a842a884e281ab0dcc01a40d1885200d2053c1fd0069027e12b894c81070c44714407187760ef403886d70d9e2b2a038c3bd159a1b7457f405d804a0172035c5cf01c5006601a8373006a)))) (q (q (ReplayFast.packedGroup 6 0x4c5ae800d0ad6029401b8285015a258c4b7801f12c900de01e800c802700345518d13001e0224136822500d602940198001025a06442b58257006e02ac6188583002500de07a833d1af500d607d8189009e031c01c8091013201c4134826d004602f4112400d801a00b6000812c801b0034052802d006a013c0488131034e30c46158b95176e153474c4035801a000425e8c2b172a010425380a108a100b6000800d097a00dc2c180e318562e540578c3901c23104228856f18021e443cb80a1005a054456f8c510e7231e404680b1176d0036052800103122d7402c805b1862038c61584db006a040408a8285176e021c0ad8c01082631ec392871d18720d34628856f0256069c0068132808b0b546858295008a0222055c1b5025d016e055805b012903064bd80c1120d016602c80dd011103de09c840b020103d601680a681e301041298942807b000469f803d066903be027807b019d00f6742803d000d03b61a08a26807b03e407685f10bda00f206fca9515321aec54d40d18d163532063c04f01110026027803b00120222061c04f0076024404480b580a61ea402a401b8206006a030c0610249029e03080a681430184050405580aa2c7a029c053163d01260248b1e8103020458f409f82422c7a03ec117163d01ee08f8b1e80eb01d458f407380e62c7a01cc039163d00ee01d8b1e809f013c58f40798002041a036c6b701f9019e0a981a480bb000408640158c820052013c027079d0156027807a80a7013c03e4049809e01e2021c337016501060108427025a00842c180610142027a01ec05508aa06d430b403380ce176c1e54027804e0192012c5330a760b1c04a400b80fe002a010c00101bd006658f80d501fd00164c889930b4e265a001c57718e50006071800100422d72000c005163e0964050800303ba00042138c8f193200641f18025086200f44a3894900660d6c5a7839f024a24fc47f820d01ee0c5a019c00501422c7c12c800300020f8c00c8025007a25242188947191e109c019894307be3002019c0330d6e077409c812901a204f447f833b127e0c5c4a987ad0b1100ce0ee814b017e250a012c041006610e2010c021000a031a010c0e3004200946818457096a000c0028b1f0086042403687150e321c7c3b382cd180203c41b3828508260b6c0a68bbe8087009402184b50fbe001468184571f1e000c58f80010092066455080e705f6007405a85870aee014a024c049029a1ec2024c28501de01246104025804a00860018005163e0774000858100421d02012c003000a2c7c000802500aa118472e8f73094a3624615805d049230c2012c025185630840618e6c806b05d401a408d81ea00d2037c08d0069019e033803480cb019401a4007800e01ba043c0870069011e023803482ab0fbc01a405380a600d20a9c2c5006905460038d58829f0e5c01a414b800e0c920a3c00712b1050e003868e827f001c3ee413d800e1d2a09cc7e7006904c674b8034825f2dac01a412b9dda00d2094c0071a5d049e0038bf2823b001c555411b9d1a00d208cc1cd0069044e8028034822338c401a410b9a0a00d2080cdc9006903fe691803481f734c401a40f99cfe00d2079c0071e5d03b63e6803481d72e7401a40e5800e184a02cc0590069015e02b803481c7001c5f740df800e2f9a06ec2b10069035615c803481a3001c20740bf800e1052059c007082d02b6003829281570ad401a40a9800e0982053c00704bd013e02780348143001c1314095815a00d2048c0a900690226055803480e306fc01a405b838600d202ac05b006900c6482898b00c6250a001c035000e01c422b8bd90b7e001458f80010b02000c5a08cdb0c062fbc6108c3704b20152001c035000e2f6403880a50006326464d80df089601a4018848f027a184a018c699090e082c0184071800e00d45ec8003193634c40c48c99014a122c2468fa30ade07fc0448d390c25000e0028b1f00062d7202ac5cd1a1d00f601a811d07dd00ce0038035091600043228daf044a142c24c8c991b3e163c01980ad007a13dc15c828a807b00043228daf044a126479584be806714d409d8622802b1bd428882e6800b119c01e40038006375c0038003088200945e0800515ba2fc2002c035014a000466d82bb00d233047918034800700d42df8c20800300d4003800100e2158c2b78055002a3e3413180030b7e00a426a8f450dfe1bc40198cd7194a0c441868005169e05f46478be303aa02b41358094800b015400a848d000e000c7c68b1f16962fc40028344810b00d402580e51f9e02a2019c007163e0494184803280e300d40038055002a3e3413180030b7e00a40008b1f09aa112c7a28f7b19123ec464986531ea210fc0198619001e0c2405480ab1d2e07fc1d58dbb05260d7a02ac035000e3e3413180030b7e00a40008487087610dc02180551ef6099202acb1f0ade0242014c0351fce40842d04015806a001c7c68b1f04c6000c2df8001006a09644a68015090e092c4a285a9129d005612c894d02ba076c30386090b4a30ec4a786ff1fce1a5a000c0071f1a000464780c717de001c1318b5d050a24ea009ca7114fa149453940019f1a031c0038035091611842478003049615fc00980010526326400a81491f1a098c309802902ee326c0c4808906020374112826d015a) (ReplayFast.packedGroup 6 0xc00084bd025a010c55289ac8087000c1b8403f8d1a192a01ec003001a000402f4031801a000460a402580723bd200ac0030072025c0d0800f809e024406380390132025c136813b0449003600a8281004a026404d8039008200340c1832a801b000c35b8015001a00441408025013602640078091007e002c02980890342020c0188105075209d41a882250bc613da018c003004a00541408099007e002c0078091001a004435b809b00a6010c0664027800603940a0400d8006003400a82810d6e016401280990136003c01c803f008a1a64048800b1a52020c0538bd900820f94078402596ba005400cc28501c5005e0018c2a801b000c00a86b7001a005c5ae8021050a005200bc2810136063c01e40138032004c19c8080802b000c00a8001001a304200ac003004e1adc0308015051e1a6402586b7004a011c03f811900ae010406680ed00620c84262801705a21b544aa4031819a010435b8487098a01441f2803080af013c033809080a30004243806f089e1adc2628041134e26a435f825914bd011e14786b7008d012e001828f0d6e15c40348047807a019200ac027015a018401380470096014400a8057021e2d7410f804080af010400b83e5021d005e35b89990d7600944cd40158006011c00086b7074a0e8400a8ceb01d2323405140158d6e011c0258057074a01441e28363002a005c02e4057871e199c02d40518d6e009406380d50d6e015c027809100a2019c1b540578076015a028c04f012200ec00086b7074a0e84028806300cf14d41f680c680c71adc07283b480a3000c31b8ceb126d012e023805100061adc2b88001078a019431b8ceb1986195c1d2838f062203a4025814f1dc212ea028c6b700d1011e03186b700ce01441c68047079d019e03186b700d2000c07581230006000425e8915123204741f283c680c7000c00084bd0d6e018c1d283a100ce15c40758b950246244c48a89231f161b1448f40678006000435b8067023a0f1c1f283c5122a263c67581eb1209019e0018001097a26d44c686cb1355018e00186b700c615c4032c0651336266435e898e80cb01944ec86d71385019635f86cb1381018e001805101d6048c49189150d7e2482030c0270d6e03cc09c80bf0032004c09f839b06760ce4021806300c2000c00084bd0d6e15c41ba80db062629fc1e380c11705018e00186b7004e010c00c833b017e0e6c07980eb144a018c005812280c71adc0138013017e0e6c00c833b0672010c030c01f04ae074202ec091011214d41f6405b808e019202bc65b06820cfc0244053817e051c0c18a1a807b000c34c402780a625bc01e895d0d921afc36586c512d225b44b2896b1b1e3e2c2438026807b014c4b7803d0d6e006400983390676009c4b586c10d8625a4243896480a71adc021c02500d1009e480893b12be018c0404025804e0094355848f05ee17cc29f8094807b1adc052803d00d225ba01ec69f0086000c00680a5000200f44b586c512ba0814097892712c614ac607403d807a25a4243895f0d6e1314641893b0b86259a01ec6bb0d821b2401e4047808e042a028c003014a019a022c39d017d010e4b2896f0d861b2c35e803d92d625747a9896c8007000c020802f007a000c5ae845f1bed00f60088003192a01840208259014204d200bc017001e015c6fa8a2701cd00de0008bca806700445ec402f80023042001c003002300040038c108007000c0008aa480070044247804f021603940488059018e00cc001825100fe04441368275005e01ec0f1833300f2050c1d4402f8022122c00182510bb201745ec8457000200cc01e8c1080072f64008848f009e042c07280010066010c27584790746353c0178045192e000c28c402f818e0e8c13984eb1a9e0044245810302aa123c027810b01ca024402c8073005e00da022c0c5121226ec4b381eb03de02b448e83991321010e02780910022000408d8b15025a2f640198c110086129448489bb03d610bc5ae403d807a24240f589ba80870044247804f0216122c01980011822040c065812d0afe039422b8077029200f67068b5c806f26dc1d182ed01a100be01182dd093604dc0178082806700e47248099009e031c048826d04d2094400dc2df029d00462b4855d009e00440a781470122020c085801b008a010c02780910aba046c0858569018e000424380290cb601b4171800304e60b7c03a84d4802301140198569009e042c01380c709d60e8c13682751cea00dc243803d002216340a280c5017e052c28a80de807b013c0858045018e0e8c1368275006e121c7178059003613ac6a785a304e6024c2ae811b012215a401180bb007a01242628013077d00f6780900d16120cf403680c909a900de7178e75012613ac027811b012215a40138037007a14540a2801100aa0f4c02940458ad230e2021c0e5091900ce2b4803317b900f601e80c5017e1a8a01ec18700a100de262900d010100ce027810b00362f3c2b480e5003600a4013855d17ae2bf45ed401f8076012200cc1390165004e09c8042800f004c00c800d1a7e004c74280e5000e013c08d84570ad6016401a8b5d020203dc04f8217018a160c0a482408027004c5ae800d014a016c019801f0082003469f84571d0a180c2b580a5015610ac38a8763050a095c02240338066143c0b7401f8082)) (q (ReplayFast.packedGroup 4 0x2c0344025801a0a140188007004a1e84029402580ce01a40b38b8d009900560278061005602d2004c02b004a00e400a8097013201540698008800300ac0008039004d000622b8031001a0004019828503d21e6c3938069811e00c2013c04f00c20354018800701320394013826d0712123a033c1a700c1019614a804e80c7008c08d406180460242027c02b018d008e015804e801731fc024400580460012001c00300150036006812680030004006809c80bf000c79f405d8006067a02dc02303e9015e0068b4880a700345c34051801a2cca026c02303e1012e01182d68093008c169404180462452019c00d16bd00ae000802a804700cc01183df01c5007600e80851bfe37e201fc03b00fa03ba011cc010002008c015c041014209640968aa51299008e0278091008600ec063804b00020f7402c812d00561a3417d83ab0046007406b82dd0ca200fa011c03b009e008c0048271075100ae0018001009604b406380d5009e010c01d803303ba0124188807b05f2030c00f89370206099c0bf857f029e158c01d80c7009e00ac31280b9009a08d2024c0c700b2013c0488043007602a41c880488097003402180010066049c0a58b4f16be30540de87210f2a00340008c15024e106c06184571bed011e0018001181901160008c0e8087) (q (ReplayFast.packedGroup 3 0x7c749801c8003019c0008011000e0014010800d008a00dc2a7800908250036023800580ca000400280e31c7a1c943b380490b92012a005c0930005001e03f8003805a001401785830005001600c8000800700040158003000e017c12084570186017448e4003811600060278001004600ac005856316ba00e404b809900d6000c245826900b200b408180d90052007c0a880a9067e0012005cb5d009e00ac0308023007202641348035001e006a004cb8d00b500060158023002e00c400380010026002400a803b0016015c028803d02c6044c02e8040801700ac00a803b002e00341428025021202041278065001a) (ReplayFast.packedGroup 0 0x81490086000c005802300560044031800700760de405b803f019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19470 : (runProg 6 (evenMask 217) (s19470,get4 s19470 0) p19470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h52 h54 h72 h82 h85 h102 h103 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6641 u44 44) u54 54) u108 108) u118 118)
  have u89 := (R (R (R (R Z6642 u44 44) u54 54) u108 108) u118 118)
  have u59 := (R (R (R (R Z6643 u44 44) u54 54) u108 108) u118 118)
  have u123 := (R (R (R (R Z6644 u44 44) u54 54) u108 108) u118 118)
  have u18 := (R (R (R (R (R Z7549 u44 44) u54 54) u82 82) u108 108) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3988 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z809,Z5075,Z809,Z809⟩,⟨Z1646,(R (R (R (R Z7715 u44 44) u54 54) u108 108) u118 118),Z1646,Z1646⟩,(R Z2858 u103 103)⟩,⟨⟨(R Z192 u72 72),Z4416,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1095,Z5409,Z1095,Z1095⟩,(R u37 Z1972 37),(R Z3180 u54 54)⟩,⟨⟨(R u91 Z555 91),(R (R Z4736 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1356 u89 89),Z5870,(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2348,Z3310⟩,⟨⟨Z704,(R (R Z4840 u8 8) u72 72),Z704,Z704⟩,⟨Z1524,(R (R Z7195 u44 44) u108 108),Z1524,Z1524⟩,Z2541,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z894 18),Z5127,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z7779 u44 44) u54 54) u108 108) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z322 u8 8),Z4540,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1172 u21 21),Z5470,(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u121 Z2109 121),Z3219⟩,⟨⟨Z608,(R (R Z4766 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1398 27),(R (R Z6867 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2381 u102 102),Z3375⟩,⟨⟨Z720,(R (R Z4863 u8 8) u72 72),Z720,Z720⟩,⟨Z1544,Z7301,Z1544,Z1544⟩,(R (R Z2645 u116 116) u123 123),Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z971 91),Z5199,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1765,(R u121 Z2978 121)⟩,⟨⟨Z471,Z4604,Z471,Z471⟩,⟨Z1201,Z5719,Z1201,Z1201⟩,(R Z2167 u108 108),Z3269⟩,⟨⟨(R Z666 u69 69),(R (R Z4787 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1430 91),Z6935,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2429 u103 103),Z3437⟩,⟨⟨Z757,(R (R Z4887 u8 8) u72 72),Z757,Z757⟩,⟨(R u27 Z1566 27),(R (R Z7427 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2662 52),Z3754⟩⟩,⟨⟨⟨Z141,Z4264,Z141,Z141⟩,⟨(R (R Z1037 u82 82) u116 116),Z5364,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u104 Z1845 104),(R u57 Z3110 57)⟩,⟨⟨Z501,Z4676,Z501,Z501⟩,⟨Z1236,Z5804,Z1236,Z1236⟩,(R u37 Z2285 37),Z3292⟩,⟨⟨Z683,(R (R Z4804 u8 8) u72 72),Z683,Z683⟩,⟨Z1503,Z7022,Z1503,Z1503⟩,Z2465,Z3545⟩,⟨⟨Z781,Z4944,Z781,Z781⟩,⟨Z1621,Z7488,Z1621,Z1621⟩,Z2819,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4004 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z816,Z5080,Z816,Z816⟩,⟨Z1650,(R (R Z7730 u54 54) u118 118),Z1650,Z1650⟩,(R u52 Z2877 52)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4452,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u18 Z1112 18),Z5431,(R u18 Z1112 18),(R u18 Z1112 18)⟩,(R u104 (R (R Z2058 u102 102) u103 103) 104),Z3194⟩,⟨⟨Z565,(R (R Z4745 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1372 27),(R (R Z6761 u54 54) u118 118),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R Z2354 u38 38),Z3315⟩,⟨⟨Z708,(R (R Z4848 u8 8) u72 72),Z708,Z708⟩,⟨Z1531,(R (R Z7231 u44 44) u108 108),Z1531,Z1531⟩,(R (R (R Z2590 u82 82) u116 116) u118 118),Z3615⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4080,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z905 18),Z5154,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1726,(R (R Z7818 u44 44) u108 108),Z1726,Z1726⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4556,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1178 85),Z5500,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2136,Z3245⟩,⟨⟨(R Z615 u108 108),(R (R Z4773 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1402 27),Z6902,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2392,Z3382⟩,⟨⟨Z726,(R (R Z4867 u8 8) u72 72),Z726,Z726⟩,⟨Z1548,(R (R Z7346 u44 44) u108 108),Z1548,Z1548⟩,(R u52 Z2650 52),Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4168,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z5316,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1791,(R u121 Z2982 121)⟩,⟨⟨Z480,Z4620,Z480,Z480⟩,⟨Z1208,Z5737,Z1208,Z1208⟩,Z2188,Z3273⟩,⟨⟨Z671,(R (R Z4791 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1470 u25 25),Z6945,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R Z2434 u103 103),Z3449⟩,⟨⟨Z764,(R (R Z4892 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1580 91),(R (R Z7441 u54 54) u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2666 52),Z3760⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4288,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1069 85),Z5376,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R Z1868 u108 108) u116 116),(R u121 Z3136 121)⟩,⟨⟨Z508,Z4692,Z508,Z508⟩,⟨Z1245,Z5848,Z1245,Z1245⟩,(R u101 Z2310 101),Z3296⟩,⟨⟨Z687,(R (R Z4809 u8 8) u72 72),Z687,Z687⟩,⟨Z1507,(R (R Z7050 u54 54) u118 118),Z1507,Z1507⟩,(R u104 Z2475 104),Z3563⟩,⟨⟨Z789,Z4948,Z789,Z789⟩,⟨Z1628,(R (R Z7653 u44 44) u108 108),Z1628,Z1628⟩,Z2833,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4020 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z825 u72 72),Z5085,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1654,(R (R (R (R Z7751 u44 44) u54 54) u108 108) u118 118),Z1654,Z1654⟩,(R u104 Z2905 104)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4480,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1135,Z5443,Z1135,Z1135⟩,(R u104 (R (R Z2063 u72 72) u102 102) 104),Z3203⟩,⟨⟨(R Z589 u44 44),(R (R Z4754 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z6822 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2367,Z3341⟩,⟨⟨Z712,(R (R Z4853 u8 8) u72 72),Z712,Z712⟩,⟨Z1536,Z7259,Z1536,Z1536⟩,Z2594,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z909 18),Z5178,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1752,(R (R (R (R Z7824 u44 44) u54 54) u108 108) u118 118),Z1752,Z1752⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z411 1),Z4572,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1186 85),Z5507,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2152,(R Z3260 u123 123)⟩,⟨⟨Z621,(R (R Z4777 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1422 91),Z6911,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2409,Z3388⟩,⟨⟨Z739,(R (R Z4873 u8 8) u72 72),Z739,Z739⟩,⟨Z1552,(R (R Z7367 u54 54) u118 118),Z1552,Z1552⟩,(R u52 Z2654 52),Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,Z5347,Z995,Z995⟩,(R Z1813 u103 103),Z3091⟩,⟨⟨Z485,Z4640,Z485,Z485⟩,⟨Z1219,Z5750,Z1219,Z1219⟩,(R (R Z2219 u108 108) u123 123),Z3277⟩,⟨⟨Z675,(R (R Z4795 u8 8) u72 72),Z675,Z675⟩,⟨(R u85 Z1482 85),(R (R Z6998 u54 54) u118 118),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2445,Z3469⟩,⟨⟨Z771,(R (R Z4899 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1590 91),(R (R Z7458 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2712 37),Z3823⟩⟩,⟨⟨⟨Z176,Z4308,Z176,Z176⟩,⟨(R u85 Z1079 85),Z5391,(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3143 121)⟩,⟨⟨(R u27 Z518 27),Z4712,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1253 u72 72),Z5853,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u101 Z2317 101),Z3302⟩,⟨⟨Z691,(R (R Z4813 u8 8) u72 72),Z691,Z691⟩,⟨Z1511,(R (R Z7134 u54 54) u118 118),Z1511,Z1511⟩,(R Z2484 u108 108),Z3574⟩,⟨⟨(R Z798 u8 8),Z4964,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1632,(R (R Z7671 u44 44) u108 108),Z1632,Z1632⟩,Z2839,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4036 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,Z5091,Z830,Z830⟩,⟨Z1658,(R (R Z7766 u54 54) u118 118),Z1658,Z1658⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4520,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1158,Z5462,Z1158,Z1158⟩,(R u121 Z2096 121),(R Z3208 u118 118)⟩,⟨⟨Z596,(R (R Z4759 u8 8) u72 72),Z596,Z596⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6849 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2376 u102 102),Z3357⟩,⟨⟨Z716,(R (R Z4857 u8 8) u72 72),Z716,Z716⟩,⟨Z1540,(R (R Z7277 u44 44) u108 108),Z1540,Z1540⟩,Z2639,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4112,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),Z5187,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1760 u102 102),(R (R (R (R Z7831 u44 44) u54 54) u108 108) u118 118),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z441 65),Z4588,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1190 85),Z5675,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2163,Z3265⟩,⟨⟨Z647,(R (R Z4783 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1426 91),(R (R Z6925 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2415,Z3417⟩,⟨⟨Z752,(R (R Z4882 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1559 27),(R (R Z7381 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2658 52),Z3743⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4240,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u52 Z1008 52),Z5356,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u52 Z1821 52),(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨Z496,Z4660,Z496,Z496⟩,⟨(R Z1226 u8 8),Z5776,(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2276,Z3281⟩,⟨⟨Z679,(R (R Z4799 u8 8) u72 72),Z679,Z679⟩,⟨(R Z1496 u89 89),(R (R Z7016 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R (R Z2460 u40 40) u44 44),Z3491⟩,⟨⟨Z775,(R (R Z4903 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7471 u44 44) u54 54) u108 108) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3858⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4392,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5404,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z3155⟩,⟨⟨(R u91 Z546 91),Z4728,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1345,Z5857,Z1345,Z1345⟩,Z2329,Z3306⟩,⟨⟨Z700,(R (R Z4827 u8 8) u72 72),Z700,Z700⟩,⟨Z1516,Z7177,Z1516,Z1516⟩,(R u121 Z2523 121),Z3589⟩,⟨⟨(R Z803 u8 8),Z5043,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,(R (R Z7698 u44 44) u108 108),Z1640,Z1640⟩,(R Z2853 u103 103),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3992 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z810,Z5076,Z810,Z810⟩,⟨Z1647,(R (R Z7716 u44 44) u108 108),Z1647,Z1647⟩,Z2859⟩,⟨⟨(R Z193 u72 72),Z4432,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u18 Z1106 18),Z5410,(R u18 Z1106 18),(R u18 Z1106 18)⟩,(R u37 Z1973 37),Z3181⟩,⟨⟨(R u91 Z557 91),(R (R Z4738 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5871,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R Z2350 u38 38),Z3312⟩,⟨⟨Z705,(R (R Z4842 u8 8) u72 72),Z705,Z705⟩,⟨Z1527,Z7196,Z1527,Z1527⟩,(R u52 (R u18 Z2557 18) 52),Z3603⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4068,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 Z896 18),Z5135,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7780 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z323 u8 8),Z4544,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1175 85),Z5479,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2112,(R Z3233 u59 59)⟩,⟨⟨Z612,(R (R Z4767 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1399 27),(R (R Z6871 u54 54) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2382,Z3376⟩,⟨⟨Z722,(R (R Z4864 u8 8) u72 72),Z722,Z722⟩,⟨Z1545,(R (R Z7304 u54 54) u118 118),Z1545,Z1545⟩,(R Z2646 u123 123),Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z973 91),Z5242,(R u91 Z973 91),(R u91 Z973 91)⟩,Z1773,(R u121 Z2979 121)⟩,⟨⟨Z472,Z4608,Z472,Z472⟩,⟨Z1202,Z5734,Z1202,Z1202⟩,Z2168,Z3270⟩,⟨⟨(R Z668 u69 69),(R (R Z4788 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1446,(R (R Z6939 u44 44) u108 108),Z1446,Z1446⟩,(R Z2430 u103 103),Z3439⟩,⟨⟨Z758,(R (R Z4888 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1570 27),(R (R Z7431 u54 54) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2663 52),Z3756⟩⟩,⟨⟨⟨Z161,Z4272,Z161,Z161⟩,⟨(R (R Z1038 u82 82) u116 116),Z5365,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,Z1848,(R u57 Z3112 57)⟩,⟨⟨Z504,Z4680,Z504,Z504⟩,⟨Z1238,Z5805,Z1238,Z1238⟩,(R u37 Z2291 37),Z3293⟩,⟨⟨Z684,(R (R Z4805 u8 8) u72 72),Z684,Z684⟩,⟨Z1504,(R (R Z7024 u54 54) u118 118),Z1504,Z1504⟩,(R u104 Z2469 104),Z3546⟩,⟨⟨Z783,Z4945,Z783,Z783⟩,⟨Z1622,(R (R Z7636 u44 44) u108 108),Z1622,Z1622⟩,Z2821,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4008 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z819,Z5082,Z819,Z819⟩,⟨Z1651,(R (R Z7734 u44 44) u108 108),Z1651,Z1651⟩,(R u104 Z2893 104)⟩,⟨⟨Z247,Z4456,Z247,Z247⟩,⟨(R u85 Z1123 85),Z5432,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z3196⟩,⟨⟨Z576,(R (R Z4748 u8 8) u72 72),Z576,Z576⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6776 u54 54) u118 118),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2356,Z3326⟩,⟨⟨Z709,(R (R Z4849 u8 8) u72 72),Z709,Z709⟩,⟨Z1533,(R (R Z7241 u44 44) u108 108),Z1533,Z1533⟩,(R (R Z2591 u82 82) u116 116),Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z906 18),Z5175,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R Z1734 u38 38),(R (R (R (R Z7820 u44 44) u54 54) u108 108) u118 118),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4560,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1180,Z5504,Z1180,Z1180⟩,(R Z2140 u44 44),Z3257⟩,⟨⟨(R Z616 u108 108),(R (R Z4774 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1403 27),Z6906,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2401,Z3384⟩,⟨⟨Z728,(R (R Z4869 u8 8) u72 72),Z728,Z728⟩,⟨Z1549,Z7347,Z1549,Z1549⟩,(R u52 Z2651 52),Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4172,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z982 91),Z5321,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1799,Z2998⟩,⟨⟨Z481,Z4628,Z481,Z481⟩,⟨Z1210,Z5747,Z1210,Z1210⟩,(R (R Z2193 u44 44) u59 59),Z3274⟩,⟨⟨Z672,(R (R Z4792 u8 8) u72 72),Z672,Z672⟩,⟨(R u85 Z1475 85),(R (R Z6975 u44 44) u108 108),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2435,Z3456⟩,⟨⟨Z765,(R (R Z4894 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1584 91),(R (R Z7446 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2667 52),Z3762⟩⟩,⟨⟨⟨Z165,Z4292,Z165,Z165⟩,⟨(R u85 Z1070 85),Z5377,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u37 Z1879 37),(R u121 Z3137 121)⟩,⟨⟨Z510,Z4696,Z510,Z510⟩,⟨(R Z1250 u72 72),Z5849,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u101 Z2311 101),Z3299⟩,⟨⟨Z688,(R (R Z4810 u8 8) u72 72),Z688,Z688⟩,⟨Z1508,(R (R Z7061 u44 44) u108 108),Z1508,Z1508⟩,(R u104 Z2476 104),Z3564⟩,⟨⟨Z790,Z4951,Z790,Z790⟩,⟨Z1629,(R (R Z7667 u44 44) u108 108),Z1629,Z1629⟩,Z2834,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4024 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z827 u72 72),Z5086,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1655,(R (R Z7752 u44 44) u108 108),Z1655,Z1655⟩,(R (R Z2907 u116 116) u118 118)⟩,⟨⟨(R Z272 u38 38),Z4500,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1147 u82 82) u118 118),Z5451,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u57 Z2067 57),(R Z3205 u118 118)⟩,⟨⟨(R Z590 u44 44),(R (R Z4755 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1387 91),Z6823,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2368,Z3351⟩,⟨⟨Z713,(R (R Z4854 u8 8) u72 72),Z713,Z713⟩,⟨Z1537,(R (R Z7272 u44 44) u108 108),Z1537,Z1537⟩,(R u52 Z2600 52),Z3633⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4100,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z936,Z5179,Z936,Z936⟩,⟨Z1753,(R (R Z7825 u44 44) u108 108),Z1753,Z1753⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z415 1),Z4576,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1187 85),Z5508,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2160,(R Z3262 u123 123)⟩,⟨⟨Z640,(R (R Z4779 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1423 91),Z6916,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2411,Z3390⟩,⟨⟨Z747,(R (R Z4874 u8 8) u72 72),Z747,Z747⟩,⟨Z1553,(R (R Z7377 u44 44) u108 108),Z1553,Z1553⟩,(R u52 Z2655 52),Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4204,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1001 18),Z5350,(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R Z1814 u103 103),(R (R (R Z3099 u108 108) u116 116) u123 123)⟩,⟨⟨Z486,Z4648,Z486,Z486⟩,⟨(R Z1222 u8 8),Z5751,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R (R Z2220 u108 108) u123 123),Z3278⟩,⟨⟨Z676,(R (R Z4796 u8 8) u72 72),Z676,Z676⟩,⟨Z1483,Z7000,Z1483,Z1483⟩,Z2451,Z3470⟩,⟨⟨Z772,(R (R Z4900 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1591 91),Z7460,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2738 101),Z3824⟩⟩,⟨⟨⟨Z182,Z4320,Z182,Z182⟩,⟨(R u85 Z1081 85),Z5397,(R u85 Z1081 85),(R u85 Z1081 85)⟩,(R u101 Z1898 101),(R u121 Z3144 121)⟩,⟨⟨(R u27 Z522 27),Z4716,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1323,Z5854,Z1323,Z1323⟩,(R u101 Z2320 101),Z3303⟩,⟨⟨Z694,(R (R Z4815 u8 8) u72 72),Z694,Z694⟩,⟨Z1512,(R (R Z7153 u44 44) u108 108),Z1512,Z1512⟩,(R u57 Z2490 57),Z3575⟩,⟨⟨(R Z799 u8 8),Z4970,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1634,(R (R Z7672 u44 44) u108 108),Z1634,Z1634⟩,Z2841,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4040 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7767 u54 54) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4528,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1167,Z5463,Z1167,Z1167⟩,(R u121 Z2100 121),(R Z3209 u118 118)⟩,⟨⟨Z602,(R (R Z4761 u8 8) u72 72),Z602,Z602⟩,⟨Z1394,Z6854,Z1394,Z1394⟩,(R Z2377 u102 102),Z3359⟩,⟨⟨Z717,(R (R Z4858 u8 8) u72 72),Z717,Z717⟩,⟨Z1541,(R (R Z7280 u54 54) u118 118),Z1541,Z1541⟩,(R (R Z2641 u116 116) u123 123),Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4120,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z964 91),Z5190,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1761 u102 102),(R (R Z7832 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z450 65),Z4592,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1193,Z5677,Z1193,Z1193⟩,(R Z2164 u108 108),Z3266⟩,⟨⟨Z648,(R (R Z4784 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1427 91),Z6926,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2418,Z3432⟩,⟨⟨Z753,(R (R Z4883 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1560 27),Z7383,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2659 52),Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4244,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1021,Z5361,Z1021,Z1021⟩,Z1822,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z497,Z4664,Z497,Z497⟩,⟨(R Z1227 u8 8),Z5780,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u37 Z2278 37),Z3282⟩,⟨⟨Z680,(R (R Z4801 u8 8) u72 72),Z680,Z680⟩,⟨Z1500,(R (R Z7017 u44 44) u108 108),Z1500,Z1500⟩,(R (R Z2461 u40 40) u44 44),Z3495⟩,⟨⟨Z776,Z4937,Z776,Z776⟩,⟨(R u91 Z1598 91),(R (R Z7472 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3859⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4396,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5405,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u37 Z1969 37),Z3158⟩,⟨⟨(R u91 Z548 91),Z4732,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1352,Z5863,Z1352,Z1352⟩,Z2341,Z3307⟩,⟨⟨Z701,(R (R Z4829 u8 8) u72 72),Z701,Z701⟩,⟨Z1517,Z7179,Z1517,Z1517⟩,(R u121 Z2525 121),Z3591⟩,⟨⟨Z804,Z5047,Z804,Z804⟩,⟨Z1641,(R (R Z7702 u54 54) u118 118),Z1641,Z1641⟩,(R Z2855 u103 103),(R (R Z3976 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3996 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z813,Z5077,Z813,Z813⟩,⟨Z1648,(R (R Z7717 u44 44) u108 108),Z1648,Z1648⟩,(R u52 Z2864 52)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4436,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u18 Z1107 18),Z5411,(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R u37 Z1974 37),Z3187⟩,⟨⟨(R u91 Z558 91),(R (R Z4740 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z6745 u54 54) u118 118),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R Z2351 u38 38),Z3313⟩,⟨⟨Z706,(R (R Z4846 u8 8) u72 72),Z706,Z706⟩,⟨Z1528,(R (R Z7199 u54 54) u118 118),Z1528,Z1528⟩,(R (R Z2588 u116 116) u118 118),Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4072,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z898 18),Z5151,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7785,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z324 u8 8),Z4548,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1176 85),Z5494,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2117,(R Z3234 u59 59)⟩,⟨⟨(R Z613 u108 108),(R (R Z4768 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1400 27),(R (R Z6882 u54 54) u118 118),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2388,Z3378⟩,⟨⟨Z723,(R (R Z4865 u8 8) u72 72),Z723,Z723⟩,⟨Z1546,(R (R Z7336 u44 44) u108 108),Z1546,Z1546⟩,(R u52 Z2648 52),Z3649⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,⟨(R u91 Z977 91),Z5282,(R u91 Z977 91),(R u91 Z977 91)⟩,Z1787,(R u121 Z2980 121)⟩,⟨⟨Z475,Z4612,Z475,Z475⟩,⟨Z1205,Z5735,Z1205,Z1205⟩,(R Z2169 u108 108),Z3271⟩,⟨⟨(R Z669 u69 69),(R (R Z4789 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,Z6940,Z1447,Z1447⟩,(R Z2432 u103 103),Z3441⟩,⟨⟨Z759,(R (R Z4890 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1571 27),(R (R Z7437 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2664 52),Z3757⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4276,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5366,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u104 Z1851 104),(R u57 Z3118 57)⟩,⟨⟨Z506,Z4684,Z506,Z506⟩,⟨Z1240,Z5846,Z1240,Z1240⟩,(R u101 Z2304 101),Z3294⟩,⟨⟨Z685,(R (R Z4806 u8 8) u72 72),Z685,Z685⟩,⟨Z1505,Z7026,Z1505,Z1505⟩,(R u104 Z2470 104),Z3547⟩,⟨⟨Z784,Z4946,Z784,Z784⟩,⟨Z1626,(R (R Z7640 u54 54) u118 118),Z1626,Z1626⟩,Z2824,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4012 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z822,Z5083,Z822,Z822⟩,⟨Z1652,(R (R Z7748 u44 44) u108 108),Z1652,Z1652⟩,Z2894⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4460,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1124 85),Z5434,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z3197⟩,⟨⟨Z577,(R (R Z4752 u8 8) u72 72),Z577,Z577⟩,⟨(R u91 Z1379 91),(R (R Z6786 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2358,Z3337⟩,⟨⟨Z710,(R (R Z4850 u8 8) u72 72),Z710,Z710⟩,⟨Z1534,Z7242,Z1534,Z1534⟩,(R (R Z2592 u82 82) u118 118),Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4088,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z907 18),Z5176,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R Z1735 u38 38),(R (R Z7821 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4564,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1182,Z5505,Z1182,Z1182⟩,(R Z2141 u44 44),(R Z3258 u123 123)⟩,⟨⟨(R Z617 u108 108),(R (R Z4775 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1404 27),Z6908,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2404,Z3385⟩,⟨⟨Z729,(R (R Z4870 u8 8) u72 72),Z729,Z729⟩,⟨Z1550,(R (R Z7350 u54 54) u118 118),Z1550,Z1550⟩,(R u52 Z2652 52),Z3708⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4180,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z5322,Z985,Z985⟩,Z1811,Z3052⟩,⟨⟨Z482,Z4632,Z482,Z482⟩,⟨Z1214,Z5748,Z1214,Z1214⟩,(R (R Z2195 u44 44) u59 59),Z3275⟩,⟨⟨Z673,(R (R Z4793 u8 8) u72 72),Z673,Z673⟩,⟨Z1476,(R (R Z6979 u54 54) u118 118),Z1476,Z1476⟩,Z2438,Z3460⟩,⟨⟨Z768,(R (R Z4895 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1585 91),(R (R Z7450 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2670 52),Z3763⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4300,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1072 85),Z5379,(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u37 Z1881 37),(R u121 Z3138 121)⟩,⟨⟨Z511,Z4700,Z511,Z511⟩,⟨(R Z1251 u72 72),Z5850,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u101 Z2313 101),Z3300⟩,⟨⟨Z689,(R (R Z4811 u8 8) u72 72),Z689,Z689⟩,⟨Z1509,(R (R Z7075 u44 44) u108 108),Z1509,Z1509⟩,Z2477,Z3569⟩,⟨⟨Z793,Z4957,Z793,Z793⟩,⟨Z1630,(R (R Z7668 u44 44) u108 108),Z1630,Z1630⟩,Z2836,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4028 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z828 u72 72),Z5089,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1656,(R (R Z7753 u44 44) u108 108),Z1656,Z1656⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4504,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1148,Z5460,Z1148,Z1148⟩,(R u57 Z2076 57),(R Z3206 u118 118)⟩,⟨⟨Z592,(R (R Z4757 u8 8) u72 72),Z592,Z592⟩,⟨(R u91 Z1388 91),(R (R Z6836 u54 54) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2371,Z3352⟩,⟨⟨Z714,(R (R Z4855 u8 8) u72 72),Z714,Z714⟩,⟨Z1538,(R (R (R (R Z7275 u44 44) u54 54) u108 108) u118 118),Z1538,Z1538⟩,(R u52 Z2604 52),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z941 27),Z5180,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1754,(R (R Z7826 u44 44) u108 108),Z1754,Z1754⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z434 65),Z4580,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1188 85),Z5587,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2161,(R Z3263 u123 123)⟩,⟨⟨Z643,(R (R Z4781 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1424 91),Z6917,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2412,Z3412⟩,⟨⟨Z749,(R (R Z4875 u8 8) u72 72),Z749,Z749⟩,⟨(R u27 Z1554 27),(R (R Z7378 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2656 52),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4220,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u52 (R u18 Z1002 18) 52),Z5354,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,(R Z1817 u103 103),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z488,Z4652,Z488,Z488⟩,⟨(R Z1224 u8 8),Z5774,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2221 u108 108) u123 123),Z3279⟩,⟨⟨Z677,(R (R Z4797 u8 8) u72 72),Z677,Z677⟩,⟨(R u85 Z1487 85),(R (R Z7002 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2456 u40 40) u44 44),Z3472⟩,⟨⟨Z773,(R (R Z4901 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1592 91),(R (R Z7468 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2740 101),Z3835⟩⟩,⟨⟨⟨Z183,Z4348,Z183,Z183⟩,⟨(R u85 Z1083 85),Z5401,(R u85 Z1083 85),(R u85 Z1083 85)⟩,(R u101 Z1899 101),(R u121 Z3149 121)⟩,⟨⟨(R u27 Z531 27),Z4720,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u18 Z1324 18),Z5855,(R u18 Z1324 18),(R u18 Z1324 18)⟩,(R u101 Z2322 101),Z3304⟩,⟨⟨Z698,(R (R Z4824 u8 8) u72 72),Z698,Z698⟩,⟨Z1513,(R (R (R (R Z7155 u44 44) u54 54) u108 108) u118 118),Z1513,Z1513⟩,(R u121 Z2516 121),Z3578⟩,⟨⟨(R Z801 u8 8),Z5003,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1635,(R (R Z7675 u54 54) u118 118),Z1635,Z1635⟩,Z2847,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4044 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z872 65),Z5115,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7776 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4532,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1168,Z5467,Z1168,Z1168⟩,(R u121 Z2102 121),(R Z3210 u118 118)⟩,⟨⟨Z603,(R (R Z4762 u8 8) u72 72),Z603,Z603⟩,⟨(R u27 Z1395 27),(R (R Z6863 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2379 u102 102),Z3372⟩,⟨⟨Z718,(R (R Z4861 u8 8) u72 72),Z718,Z718⟩,⟨Z1542,Z7296,Z1542,Z1542⟩,(R (R Z2642 u116 116) u123 123),Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z967 91),Z5191,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,(R (R Z7834 u54 54) u118 118),Z1762,Z1762⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z455 u89 89),Z4596,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1194,Z5693,Z1194,Z1194⟩,(R Z2165 u108 108),Z3267⟩,⟨⟨Z660,(R (R Z4785 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1428 91),Z6927,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2421,Z3433⟩,⟨⟨Z754,(R (R Z4884 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1564 27),(R (R Z7385 u54 54) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2660 52),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4252,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1032,Z5362,Z1032,Z1032⟩,(R u52 Z1828 52),Z3105⟩,⟨⟨Z498,Z4668,Z498,Z498⟩,⟨Z1232,Z5783,Z1232,Z1232⟩,(R u37 Z2281 37),Z3283⟩,⟨⟨Z681,(R (R Z4802 u8 8) u72 72),Z681,Z681⟩,⟨Z1501,(R (R (R (R Z7019 u44 44) u54 54) u108 108) u118 118),Z1501,Z1501⟩,(R u104 Z2463 104),Z3536⟩,⟨⟨Z777,Z4940,Z777,Z777⟩,⟨Z1606,(R (R Z7473 u44 44) u108 108),Z1606,Z1606⟩,Z2806,Z3860⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4408,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5407,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u37 Z1970 37),Z3174⟩,⟨⟨(R u91 Z550 91),(R (R Z4733 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5865,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2342,Z3308⟩,⟨⟨Z702,(R (R Z4836 u8 8) u72 72),Z702,Z702⟩,⟨Z1519,(R (R Z7181 u44 44) u108 108),Z1519,Z1519⟩,(R u121 Z2529 121),Z3593⟩,⟨⟨Z806,Z5073,Z806,Z806⟩,⟨Z1642,(R (R Z7712 u44 44) u108 108),Z1642,Z1642⟩,(R Z2856 u103 103),(R (R Z3980 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4000 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z815,Z5078,Z815,Z815⟩,⟨Z1649,(R (R Z7720 u54 54) u118 118),Z1649,Z1649⟩,(R u52 Z2866 52)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4448,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1109,Z5412,Z1109,Z1109⟩,(R u104 Z2054 104),Z3188⟩,⟨⟨Z560,(R (R Z4742 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1363 27),Z6755,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2353 u38 38),Z3314⟩,⟨⟨Z707,(R (R Z4847 u8 8) u72 72),Z707,Z707⟩,⟨Z1530,Z7201,Z1530,Z1530⟩,(R (R (R Z2589 u82 82) u116 116) u118 118),Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z901 18),Z5152,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1712,Z7789,Z1712,Z1712⟩,Z2946⟩,⟨⟨Z343,Z4552,Z343,Z343⟩,⟨(R u85 Z1177 85),Z5496,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2135,Z3240⟩,⟨⟨(R Z614 u108 108),(R (R Z4769 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1401 27),Z6901,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2389,Z3380⟩,⟨⟨Z724,(R (R Z4866 u8 8) u72 72),Z724,Z724⟩,⟨Z1547,(R (R Z7340 u54 54) u118 118),Z1547,Z1547⟩,(R u52 Z2649 52),Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4164,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),Z5314,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1788,(R u121 Z2981 121)⟩,⟨⟨Z478,Z4616,Z478,Z478⟩,⟨Z1206,Z5736,Z1206,Z1206⟩,Z2170,Z3272⟩,⟨⟨(R Z670 u69 69),(R (R Z4790 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6943 u54 54) u118 118),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R Z2433 u103 103),Z3443⟩,⟨⟨Z761,(R (R Z4891 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1572 27),Z7438,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2665 52),Z3758⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4280,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5372,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u104 Z1857 104),(R u121 Z3132 121)⟩,⟨⟨Z507,Z4688,Z507,Z507⟩,⟨Z1242,Z5847,Z1242,Z1242⟩,(R u101 Z2307 101),Z3295⟩,⟨⟨Z686,(R (R Z4807 u8 8) u72 72),Z686,Z686⟩,⟨Z1506,Z7036,Z1506,Z1506⟩,Z2471,Z3550⟩,⟨⟨Z787,Z4947,Z787,Z787⟩,⟨Z1627,(R (R Z7645 u44 44) u108 108),Z1627,Z1627⟩,Z2827,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4016 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z824 u72 72),Z5084,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1653,(R (R Z7749 u44 44) u108 108),Z1653,Z1653⟩,(R u104 Z2895 104)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4476,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1129 85),Z5441,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z3200⟩,⟨⟨(R Z588 u44 44),(R (R Z4753 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1380 91),(R (R Z6790 u54 54) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2362,Z3339⟩,⟨⟨Z711,(R (R Z4852 u8 8) u72 72),Z711,Z711⟩,⟨Z1535,(R (R Z7258 u44 44) u108 108),Z1535,Z1535⟩,(R (R (R Z2593 u82 82) u116 116) u118 118),Z3620⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4092,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z908 18),Z5177,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R Z1737 u38 38),(R (R Z7822 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4568,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1184,Z5506,Z1184,Z1184⟩,Z2148,(R Z3259 u123 123)⟩,⟨⟨Z618,(R (R Z4776 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1421 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2406,Z3386⟩,⟨⟨Z733,(R (R Z4872 u8 8) u72 72),Z733,Z733⟩,⟨Z1551,(R (R Z7363 u44 44) u108 108),Z1551,Z1551⟩,(R u52 Z2653 52),Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4184,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5326,Z989,Z989⟩,(R Z1812 u103 103),(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z484,Z4636,Z484,Z484⟩,⟨Z1216,Z5749,Z1216,Z1216⟩,(R (R Z2217 u108 108) u123 123),Z3276⟩,⟨⟨Z674,(R (R Z4794 u8 8) u72 72),Z674,Z674⟩,⟨(R u85 Z1481 85),Z6986,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2439,Z3465⟩,⟨⟨Z770,(R (R Z4898 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1586 91),(R (R Z7454 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2700,Z3799⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4304,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1077 85),Z5384,(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u37 Z1885 37),(R u121 Z3142 121)⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R Z1252 u72 72),Z5851,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u101 Z2316 101),Z3301⟩,⟨⟨Z690,(R (R Z4812 u8 8) u72 72),Z690,Z690⟩,⟨Z1510,(R (R Z7130 u44 44) u108 108),Z1510,Z1510⟩,(R u104 Z2481 104),Z3572⟩,⟨⟨Z796,Z4959,Z796,Z796⟩,⟨Z1631,(R (R (R (R Z7670 u44 44) u54 54) u108 108) u118 118),Z1631,Z1631⟩,Z2837,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4032 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z829 u72 72),Z5090,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1657,(R (R Z7756 u54 54) u118 118),Z1657,Z1657⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4516,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1154,Z5461,Z1154,Z1154⟩,(R u121 Z2093 121),Z3207⟩,⟨⟨Z593,(R (R Z4758 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1390 91),(R (R Z6845 u54 54) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2374,Z3353⟩,⟨⟨Z715,(R (R Z4856 u8 8) u72 72),Z715,Z715⟩,⟨Z1539,(R (R Z7276 u44 44) u108 108),Z1539,Z1539⟩,Z2606,Z3637⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4108,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u27 Z945 27),Z5184,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1759 u102 102),(R (R (R (R Z7830 u44 44) u54 54) u108 108) u118 118),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z437 65),Z4584,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1189 85),Z5674,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2162,Z3264⟩,⟨⟨Z645,(R (R Z4782 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1425 91),Z6921,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2414,Z3415⟩,⟨⟨Z751,(R (R Z4876 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7380 u44 44) u54 54) u108 108) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2657 52),Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4232,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u52 (R u18 Z1005 18) 52),Z5355,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,Z1818,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z492,Z4656,Z492,Z492⟩,⟨(R Z1225 u8 8),Z5775,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R Z2222 u123 123),Z3280⟩,⟨⟨Z678,(R (R Z4798 u8 8) u72 72),Z678,Z678⟩,⟨(R u85 Z1493 85),Z7008,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2458 u44 44),Z3473⟩,⟨⟨Z774,(R (R Z4902 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1596 91),(R (R Z7469 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨Z187,Z4380,Z187,Z187⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5403,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z1901 101),(R u121 Z3150 121)⟩,⟨⟨(R u91 Z544 91),Z4724,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1330 u25 25),Z5856,(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2325,Z3305⟩,⟨⟨Z699,(R (R Z4826 u8 8) u72 72),Z699,Z699⟩,⟨Z1514,Z7173,Z1514,Z1514⟩,(R u121 Z2519 121),Z3579⟩,⟨⟨(R Z802 u8 8),Z5042,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1636,(R (R Z7686 u54 54) u118 118),Z1636,Z1636⟩,Z2850,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4048 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5116,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7777 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z300,Z4536,Z300,Z300⟩,⟨(R Z1169 u21 21),Z5469,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u121 Z2106 121),Z3211⟩,⟨⟨Z605,(R (R Z4765 u8 8) u72 72),Z605,Z605⟩,⟨(R u27 Z1397 27),(R (R (R (R Z6866 u44 44) u54 54) u108 108) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2380 u102 102),Z3373⟩,⟨⟨Z719,(R (R Z4862 u8 8) u72 72),Z719,Z719⟩,⟨Z1543,(R (R Z7300 u44 44) u108 108),Z1543,Z1543⟩,(R (R Z2644 u116 116) u123 123),Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z970 91),Z5192,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1763 u102 102),(R (R Z7841 u54 54) u118 118),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2977 121)⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨Z1199,Z5700,Z1199,Z1199⟩,(R Z2166 u108 108),Z3268⟩,⟨⟨(R Z665 u69 69),(R (R Z4786 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),(R (R Z6929 u54 54) u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2424,Z3434⟩,⟨⟨Z755,(R (R Z4886 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1565 27),(R (R Z7396 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2661 52),Z3750⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4256,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u82 82),Z5363,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u52 Z1834 52),(R u57 Z3106 57)⟩,⟨⟨Z499,Z4672,Z499,Z499⟩,⟨Z1234,Z5796,Z1234,Z1234⟩,(R u37 Z2284 37),Z3284⟩,⟨⟨Z682,(R (R Z4803 u8 8) u72 72),Z682,Z682⟩,⟨Z1502,(R (R Z7021 u44 44) u108 108),Z1502,Z1502⟩,Z2464,Z3539⟩,⟨⟨Z780,Z4943,Z780,Z780⟩,⟨Z1620,(R (R Z7476 u54 54) u118 118),Z1620,Z1620⟩,Z2815,Z3861⟩⟩,⟨⟨⟨Z191,Z4412,Z191,Z191⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5408,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u37 Z1971 37),(R Z3179 u54 54)⟩,⟨⟨(R u91 Z554 91),(R (R Z4735 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5869,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2345,Z3309⟩,⟨⟨Z703,(R (R Z4838 u8 8) u72 72),Z703,Z703⟩,⟨Z1520,Z7182,Z1520,Z1520⟩,Z2537,Z3595⟩,⟨⟨Z807,Z5074,Z807,Z807⟩,⟨Z1644,(R (R Z7713 u44 44) u108 108),Z1644,Z1644⟩,(R Z2857 u103 103),(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19470 ok19470)
