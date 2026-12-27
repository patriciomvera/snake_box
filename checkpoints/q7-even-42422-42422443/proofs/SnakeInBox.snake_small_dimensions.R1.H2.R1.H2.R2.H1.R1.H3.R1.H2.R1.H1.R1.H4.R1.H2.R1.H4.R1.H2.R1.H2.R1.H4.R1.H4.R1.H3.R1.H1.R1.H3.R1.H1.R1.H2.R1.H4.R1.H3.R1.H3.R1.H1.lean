import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s42872 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445881521099733975230) (lf 140747824168986) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1144021518340046878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 8265096193911231774748) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616135) (lf 9150666049822886068324) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 927837190347636870) (lf 3457297) (lf 13288128580) (lf 927837190347636870)) (node (lf 3288702989) (lf 963877534721294388) (lf 3288702989) (lf 3288702989)) (node (lf 1925259) (lf 8486285992607378423848) (lf 1925259) (lf 1925259)) (node (lf 68727060930661) (lf 129754385449028) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1269787) (lf 3490139) (lf 1269787) (lf 1269787)) (node (lf 4362477609) (lf 1080987065200279648) (lf 4362477609) (lf 4362477609)) (node (lf 696345) (lf 9371909854331165917228) (lf 696345) (lf 696345)) (node (lf 111225898279995991999184944) (lf 9445453618654073847820) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 88521357615247) (lf 878300893584719896) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543145) (lf 8855148809891132719132) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 8486457139288823463994) (lf 140202833862871) (lf 140202833862871)) (node (lf 2023655) (lf 120955809267726) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 70926889590849) (lf 10737975328) (lf 1597587)) (node (lf 1026919682631049378) (lf 1116999921246863400) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744801) (lf 8486529180390187106332) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454243941) (lf 1112510063635562508) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 3178785) (lf 120959567364166) (lf 1220629)) (node (lf 59926403915789) (lf 1008913531397734458) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 7822284270745919422504) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091597) (lf 15839158380) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 8043618172539944263818) (lf 3539301) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8855301943827497320616) (lf 1135032463510175844) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 7822230230848925761582) (lf 16846135515) (lf 16846135515)) (node (lf 1153054011731837104) (lf 1062926485121695756) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8191075032088930599054) (lf 878288799225069596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9150449853405299277976) (lf 6641602571436743295004) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051105) (lf 8855473085556978401338) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523833403) (lf 720657308803399700) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 141304358904001) (lf 8707908125872637149216) (lf 11208351879)) (node (lf 1384489) (lf 1080958477897957420) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 7084324430306089467934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098345) (lf 135800021352474) (lf 8121098345) (lf 8121098345))) (node (node (lf 117110136348821) (lf 3326251) (lf 140752387571806) (lf 117110136348821)) (node (lf 7449468967) (lf 1026926277485690944) (lf 7449468967) (lf 7449468967)) (node (lf 64327135043605) (lf 9372080988917983051816) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 8707502790911056789516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51129505521685) (lf 3441009) (lf 51129505521685) (lf 51129505521685)) (node (lf 3557072917) (lf 1144050657881211000) (lf 3557072917) (lf 3557072917)) (node (lf 12839366271999406669852) (lf 9298113871936450363438) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056371) (lf 5682263785514463297550) (lf 2056371) (lf 2056371))) (node (node (lf 4362346521) (lf 963877533110681628) (lf 4362346521) (lf 4362346521)) (node (lf 3959791645) (lf 8264925057125391384604) (lf 3959791645) (lf 3959791645)) (node (lf 140752589668512) (lf 9298185939426093072448) (lf 140752589668512) (lf 140752589668512)) (node (lf 8389501021) (lf 1071938082557165588) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 112711552966797) (lf 9482761497348356702400) (lf 891809487940780080) (lf 112711552966797)) (node (lf 12416524453) (lf 1008913530592428078) (lf 12416524453) (lf 12416524453)) (node (lf 876611) (lf 8855446048566051340318) (lf 876611) (lf 876611)) (node (lf 1080992019110461608) (lf 11006271524) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671546503) (lf 3350935) (lf 10671546503) (lf 10671546503)) (node (lf 1071961176664227982) (lf 1035944475614822484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 7084387488397454164012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762366017742) (lf 84671790792716) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121506572181645) (lf 3359103) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515671) (lf 7822284261949826400280) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 8855301945472603127860) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16712114405) (lf 6493992582353198022670) (lf 16712114405) (lf 16712114405))) (node (node (lf 1008894837821505688) (lf 878297595452440606) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11658900732827557789724) (lf 8264979100320919928860) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 107598382910851810972958756) (lf 9298276022413756923988) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023726687) (lf 8560009910810986151962) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 286739) (lf 70927023841401) (lf 8707908122574102265882) (lf 286739)) (node (lf 99517145063587) (lf 878304193193394216) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819226783) (lf 9298113862040845713436) (lf 12819226783) (lf 12819226783)) (node (lf 128108608643271) (lf 9372063014101892137072) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288457229) (lf 3277077) (lf 15838576708) (lf 3288457229)) (node (lf 7315234853) (lf 1035935128759353396) (lf 7315234853) (lf 7315234853)) (node (lf 15906480269) (lf 7084360464600666636328) (lf 15906480269) (lf 15906480269)) (node (lf 13429734148749317144620) (lf 16577511494) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10404368998033204142098) (lf 3277149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 91882494649641645491191848) (lf 1135030260728823904) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120967193) (lf 9371954890327439704108) (lf 8120967193) (lf 8120967193)) (node (lf 141303419363565) (lf 90169349013516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122606352326807) (lf 954870333587488792) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120639529) (lf 6420223628153316507676) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 9371900854828492554298) (lf 140202699612375) (lf 140202699612375)) (node (lf 113643749955258445950943288) (lf 130851414065166) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2483134469) (lf 70926621089889) (lf 8117459193125526880288) (lf 2483134469)) (node (lf 6912548903) (lf 810742500255236140) (lf 6912548903) (lf 6912548903)) (node (lf 869299194036617376) (lf 8855473069064303984668) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642343) (lf 9530433550) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801187861) (lf 3227941) (lf 130855172161606) (lf 46732801187861)) (node (lf 130304007577741) (lf 1080966174479351866) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 9298023796645367906344) (lf 6107603027) (lf 6107603027)) (node (lf 139104127590573) (lf 16577839214) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143888236565) (lf 3178861) (lf 18143888236565) (lf 18143888236565)) (node (lf 1080969475564863656) (lf 1117019164512288870) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967070875) (lf 8264979110216524578862) (lf 14967070875) (lf 14967070875)) (node (lf 958563) (lf 8707754992490189996044) (lf 958563) (lf 958563))) (node (node (lf 8191210140077751713934) (lf 878296495806578716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528610971) (lf 7895981168451274506268) (lf 138001528610971) (lf 138001528610971)) (node (lf 8657838173) (lf 9298239979323086733370) (lf 8657838173) (lf 8657838173)) (node (lf 16980599003) (lf 8560009907512451268628) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11342651527) (lf 141304224751809) (lf 8707655926492527198244) (lf 11342651527)) (node (lf 10920940892388331929636) (lf 1135014320024813612) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 127008023044231) (lf 8855220868584682405918) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404901) (lf 1112510064575086618) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 954862087519248530) (lf 3309873) (lf 130857722298476) (lf 954862087519248530)) (node (lf 97318524477583) (lf 1080971125838446656) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960574963860) (lf 7822203208151649861676) (lf 120960574963860) (lf 120960574963860)) (node (lf 110621361578709332567638062) (lf 6493920523659648335884) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51129237020685) (lf 3539315) (lf 51129237020685) (lf 51129237020685)) (node (lf 134702322458773) (lf 6641530511643681980440) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890978005) (lf 8855464071760653877294) (lf 123709890978005) (lf 123709890978005)) (node (lf 9224480056518695862450) (lf 8559955861018387841038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87046201075363972919820312) (lf 1026927927893983260) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362510365) (lf 9150368772665060474908) (lf 4362510365) (lf 4362510365)) (node (lf 15772475619) (lf 9372026958916594040896) (lf 15772475619) (lf 15772475619)) (node (lf 139105067180253) (lf 127553281785876) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 918828892453707914) (lf 3293443) (lf 1062946276330995760) (lf 918828892453707914)) (node (lf 15637815465) (lf 1080959577409585198) (lf 15637815465) (lf 15637815465)) (node (lf 1679555) (lf 8855473070163815612446) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 98418102403120) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 3288719405) (lf 1135023667417153620) (lf 3288719405) (lf 3288719405)) (node (lf 8120885333) (lf 9297996777246626889772) (lf 8120885333) (lf 8120885333)) (node (lf 1974385) (lf 8707556834106585333772) (lf 1974385) (lf 1974385))) (node (node (lf 990878240020267148) (lf 3473791) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466519) (lf 9150539907251877609496) (lf 1466519) (lf 1466519)) (node (lf 9298154428528259072156) (lf 9298113875234985246772) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980549845) (lf 8707601871202370748430) (lf 16980549845) (lf 16980549845))) (node (node (lf 1335331) (lf 864777999202385950) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 9297996768450533867548) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 9298167937122211463254) (lf 128108474425509) (lf 128108474425509)) (node (lf 115457138711701987074490430) (lf 792718201376342042) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1138823) (lf 70927023808625) (lf 90170691190816) (lf 1138823)) (node (lf 125906229436579) (lf 963877533915988008) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 9150548916650155622428) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 2023475) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3162395) (lf 1062970465587003460) (lf 1204243)) (node (lf 3288703013) (lf 1135014320561684532) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 7084387486198430908456) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873125) (lf 16577691740) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 87421711769747) (lf 3211615) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751783081) (lf 1035953267949748324) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 8855473077860397006892) (lf 6376104027) (lf 6376104027)) (node (lf 141303419363505) (lf 96766418878476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87421577519247) (lf 1026904287253135384) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622745) (lf 7822176177757792567324) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 8486511182484352008250) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153058410315284712) (lf 8781650056275731136526) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4630814725) (lf 116061638510497148122693696) (lf 122056528871456) (lf 4630814725)) (node (lf 11342766215) (lf 864785695783780396) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 9298239962830412316700) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500754985) (lf 792714901700608020) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371454885892) (lf 3424553) (lf 122060555403356) (lf 83418980840616371454885892)) (node (lf 1062946280693858444) (lf 1135009370007896122) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 8486529186987256873000) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167084) (lf 1112519964609069148) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 15944730714125) (lf 3309933) (lf 15944730714125) (lf 15944730714125)) (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 7822284274044454305838) (lf 1810525) (lf 1810525)) (node (lf 2007267) (lf 127552744914956) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749209) (lf 810733704162213916) (lf 35736342749209) (lf 35736342749209)) (node (lf 137451504287898) (lf 9150359765465805717532) (lf 137451504287898) (lf 137451504287898)) (node (lf 141302345490653) (lf 9298113881832055013440) (lf 141302345490653) (lf 141302345490653)) (node (lf 17114816699) (lf 96766955749396) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11275534470) (lf 141303956250849) (lf 8781541981979301953572) (lf 11275534470)) (node (lf 97318121824421) (lf 878304193596047406) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 7822257243650597011486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 1112485875721568288) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5838675991) (lf 3359031) (lf 8781713156148537688168) (lf 5838675991)) (node (lf 131403519221903) (lf 1135014321366990912) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 9150368781461153497132) (lf 1761367) (lf 1761367)) (node (lf 132507192090799) (lf 8117234002149041668108) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88521223397517) (lf 3424633) (lf 88521223397517) (lf 88521223397517)) (node (lf 9002839869819446395028) (lf 6641584554839210524696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733455517) (lf 9150666020136072118318) (lf 121510733455517) (lf 121510733455517)) (node (lf 8121131093) (lf 693632412504244238) (lf 8121131093) (lf 8121131093))) (node (node (lf 106113677910169) (lf 1116978478823964700) (lf 106113677910169) (lf 106113677910169)) (node (lf 8389140509) (lf 7084360458003596869660) (lf 8389140509) (lf 8389140509)) (node (lf 1876069) (lf 8265105231896812109908) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 8560280123490093989908) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 3154370575) (lf 3383707) (lf 120958090969136) (lf 3154370575)) (node (lf 1342104577880981538) (lf 1135002772938129454) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1695939) (lf 6420241649148895789096) (lf 1695939) (lf 1695939)) (node (lf 909419) (lf 16577331248) (lf 909419) (lf 909419))) (node (node (lf 88520954929301) (lf 3293509) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362477615) (lf 1026938375871692886) (lf 4362477615) (lf 4362477615)) (node (lf 6510272537) (lf 8855301941074556616748) (lf 6510272537) (lf 6510272537)) (node (lf 70926084202601) (lf 6493974566855176880140) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 52229017165851) (lf 702645114081869848) (lf 52229017165851) (lf 52229017165851)) (node (lf 1368215) (lf 6198817663272125448220) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 9371954894725486215220) (lf 69825498701911) (lf 69825498701911)) (node (lf 16443416757) (lf 8191147080333092323342) (lf 16443416757) (lf 16443416757))) (node (node (lf 15235063971) (lf 1008913529518686238) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 8265006121918684200988) (lf 4228341791) (lf 4228341791)) (node (lf 134705812644005) (lf 9298194964217533874272) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358887615) (lf 990876586591420442) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204363) (lf 70927023743041) (lf 8117360113933724549152) (lf 1204363)) (node (lf 125906229502117) (lf 1026927928699289640) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862469153) (lf 8855446047466539712540) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076843046387410583718) (lf 891811141905858572) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161191059) (lf 3293467) (lf 1062977062656868420) (lf 14161191059)) (node (lf 7315267629) (lf 954865384912748602) (lf 7315267629) (lf 7315267629)) (node (lf 7449731087) (lf 8486340035802906968104) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 15570108467) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 132503030833321) (lf 1080989267981631588) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 9372026947921477763116) (lf 6376087579) (lf 6376087579)) (node (lf 141303419314353) (lf 8781442889593360089100) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 122608365592731) (lf 1116999920173121560) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711688377) (lf 8855193845887406506012) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 9371954898024021098554) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1153058410315186360) (lf 693635711039127572) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1237127) (lf 141304359002337) (lf 140748226822176) (lf 1237127)) (node (lf 11745419399) (lf 1008913530458210348) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 9372080982320913285148) (lf 1630403) (lf 1630403)) (node (lf 62129454227497) (lf 990890334245060628) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516339626131) (lf 3195179) (lf 140752253354076) (lf 99516339626131)) (node (lf 1433647) (lf 954870336271843392) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 9150620980841263448104) (lf 6241820741) (lf 6241820741)) (node (lf 9298240007367613317292) (lf 6493893502061884063756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 51129237069837) (lf 3260783) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466531) (lf 1144046259834699888) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 9298023799943902789678) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023635) (lf 8191345237617185357836) (lf 2023635) (lf 2023635))) (node (node (lf 53330676293663) (lf 864776899690758172) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389140539) (lf 6862972507520915324956) (lf 8389140539) (lf 8389140539)) (node (lf 140752589668572) (lf 9150593972437638709312) (lf 140752589668572) (lf 140752589668572)) (node (lf 2072701) (lf 9932668948) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1269899) (lf 9482770506747171700960) (lf 129753378816036) (lf 1269899)) (node (lf 15637749927) (lf 954858784151855150) (lf 15637749927) (lf 15637749927)) (node (lf 860229) (lf 8855301933377975222302) (lf 860229) (lf 860229)) (node (lf 136904835899561) (lf 990890335050367008) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893319) (lf 3244349) (lf 10268893319) (lf 10268893319)) (node (lf 1071961176731410598) (lf 1008922871206674499) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976533143) (lf 7084360466799689891884) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735727) (lf 6051225687487578062860) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121506572230797) (lf 3187075) (lf 121506572230797) (lf 121506572230797)) (node (lf 93696104730989123072213014) (lf 8855220865286147522584) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218701) (lf 8264979113515059462196) (lf 139103322218701) (lf 139103322218701)) (node (lf 7852564565) (lf 9445426598155821203470) (lf 7852564565) (lf 7852564565))) (node (node (lf 123705863938201) (lf 1144021518205829148) (lf 123705863938201) (lf 123705863938201)) (node (lf 8388976669) (lf 9297969746852769595420) (lf 8388976669) (lf 8388976669)) (node (lf 57731139018789) (lf 9298167936022699835476) (lf 57731139018789) (lf 57731139018789)) (node (lf 1153060609606910172) (lf 7305631313796454940698) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 96217938911367) (lf 3293453) (lf 130853695766576) (lf 96217938911367)) (node (lf 1342130966965370914) (lf 878304193998700596) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794243) (lf 9150359772062875484200) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 2023492) (lf 16040943843) (lf 16040943843))) (node (node (lf 101715631349909) (lf 3260747) (lf 101715631349909) (lf 101715631349909)) (node (lf 3288703017) (lf 1144031966183538774) (lf 3288703017) (lf 3288703017)) (node (lf 794709) (lf 8265096202707324796972) (lf 794709) (lf 794709)) (node (lf 62129722695729) (lf 8117288045344570212364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 52228882915343) (lf 878294296514854936) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515577) (lf 7822131141761518780444) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 8855301948771138011194) (lf 69825364418591) (lf 69825364418591)) (node (lf 974951) (lf 1044913185855406094) (lf 974951) (lf 974951))) (node (node (lf 55528357437477) (lf 1080971123556745246) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 9150449837458353291292) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867797004452) (lf 9298276029010826690656) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 140204578693311) (lf 122056126218266) (lf 140204578693311) (lf 140204578693311)))))) (node (node (node (node (node (lf 286725) (lf 9445881518900173848766) (lf 8191345245313766752282) (lf 286725)) (node (lf 88255274414894044026257412) (lf 878296496611885096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 8412670146501176623132) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 9372026978707803340900) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837191354310794) (lf 3178773) (lf 14764703812) (lf 927837191354310794)) (node (lf 7315267629) (lf 1008913530995081268) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478226382986) (lf 8855220874082240544808) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129722662957) (lf 135805658841156) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 32437673631771) (lf 3178845) (lf 32437673631771) (lf 32437673631771)) (node (lf 62126769446953) (lf 1080987068958376032) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120868889) (lf 8855446056262632734764) (lf 8120868889) (lf 8120868889)) (node (lf 13577380161132323209264) (lf 6493992581253686394892) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 105014166282395) (lf 837753102903230488) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543129) (lf 9150296715071022415900) (lf 4362543129) (lf 4362543129)) (node (lf 123710025162911) (lf 8855392020763685584954) (lf 123710025162911) (lf 123710025162911)) (node (lf 2023639) (lf 122055320911886) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597603) (lf 70926889525345) (lf 1044923081460056096) (lf 1597603)) (node (lf 1026919682631073957) (lf 1135014319756378152) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 106115288670369) (lf 8855464061865049227292) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755045) (lf 1112516660705427468) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004497941) (lf 3211553) (lf 122059079008326) (lf 29139004497941)) (node (lf 7315234829) (lf 1026922978950807610) (lf 7315234829) (lf 7315234829)) (node (lf 14966972559) (lf 8265006128515753967656) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091565) (lf 16577822828) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 8043618171440365453450) (lf 3359079) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1080961229026328744) (lf 1144039659006836836) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832853147) (lf 8264952088618760306734) (lf 14832853147) (lf 14832853147)) (node (lf 1153054011731804336) (lf 1152998479011282956) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 8191210140627843104918) (lf 756690508633669660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 6862963500321660567580) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 9150620990736868098106) (lf 8657838175) (lf 8657838175)) (node (lf 8255135803) (lf 7305631310497920057364) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355835527) (lf 141304358772929) (lf 8781713116566119088160) (lf 13355835527)) (node (lf 57727649128485) (lf 1080971124496269356) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 7895981169550786134046) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 10335182874) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 810733705035423890) (lf 3440943) (lf 129757942218856) (lf 810733705035423890)) (node (lf 7449468943) (lf 1026927930309902400) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785941) (lf 6641611587432091074604) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826438291503) (lf 9445372553860781031436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214830093) (lf 3457393) (lf 2214830093) (lf 2214830093)) (node (lf 93091568007182266614972436) (lf 1144052853146370172) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441861148) (lf 8855446057362144362542) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1859795) (lf 666610814739972110) (lf 1859795) (lf 1859795))) (node (node (lf 6509830169) (lf 1008892087766876188) (lf 6509830169) (lf 6509830169)) (node (lf 8389091373) (lf 8412499009715336232988) (lf 8389091373) (lf 8389091373)) (node (lf 140752589652128) (lf 9298194946625347829824) (lf 140752589652128) (lf 140752589652128)) (node (lf 114852675792889672658419804) (lf 108861583835156) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 94568470126730) (lf 3162371) (lf 11811717168) (lf 94568470126730)) (node (lf 15637749925) (lf 1026916381881040942) (lf 15637749925) (lf 15637749925)) (node (lf 876635) (lf 9150593953745941037086) (lf 876635) (lf 876635)) (node (lf 1117020816129425576) (lf 12013830180) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14429708439) (lf 3375425) (lf 14429708439) (lf 14429708439)) (node (lf 1450033) (lf 1080980471888609364) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 8264979109117012951084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8855513644349823500462) (lf 8117261023746805940236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 720662262378037388) (lf 3383707) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2023609) (lf 7896161310237346398232) (lf 2023609) (lf 2023609)) (node (lf 8265136760400524181660) (lf 9298023803242437673012) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16712114389) (lf 738668408778031118) (lf 16712114389) (lf 16712114389))) (node (node (lf 1008911880453079196) (lf 878300893987373086) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11658900736126092673052) (lf 8412553052910864777244) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 107598678058756990325784612) (lf 9372081013107238862932) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 115457138711704186634747998) (lf 8707583863400931000346) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 548883) (lf 70927023841393) (lf 9445777885523826507802) (lf 548883)) (node (lf 125905424130211) (lf 878307491728326696) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325167) (lf 9371900838335818137628) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 9372081028500401651824) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604687) (lf 3293461) (lf 15972810820) (lf 3288604687)) (node (lf 368653) (lf 1080962875944468532) (lf 368653) (lf 368653)) (node (lf 129757137707148) (lf 8264952085320225423400) (lf 129757137707148) (lf 129757137707148)) (node (lf 13429788193594314407980) (lf 1044943972181000243) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10404369013426501156891) (lf 3293533) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 97318524526761) (lf 1135030264486920288) (lf 97318524526761) (lf 97318524526761)) (node (lf 991257) (lf 8486529189186280128556) (lf 991257) (lf 991257)) (node (lf 132507192107185) (lf 8707601870102859120652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014166282383) (lf 963877532842246168) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639513) (lf 6641584557038233780252) (lf 8120639513) (lf 8120639513)) (node (lf 122610245099679) (lf 8265105217603160948794) (lf 122610245099679) (lf 122610245099679)) (node (lf 141303956283625) (lf 140747018862606) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630618117) (lf 70926621089857) (lf 8191246169420499304480) (lf 4630618117)) (node (lf 6912598055) (lf 878300894926897196) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231119024) (lf 9150620974244193681436) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584161895) (lf 16577052686) (lf 7584161895) (lf 7584161895))) (node (node (lf 83417800140907063963435012) (lf 3309861) (lf 140750776959046) (lf 83417800140907063963435012)) (node (lf 130303739076749) (lf 1080971125435793466) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 9298113868637915480104) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 17181335680) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 18143888236557) (lf 3195245) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466419) (lf 1135033563021803622) (lf 1466419) (lf 1466419)) (node (lf 14698569883) (lf 8855274920576303972398) (lf 14698569883) (lf 14698569883)) (node (lf 111830139851395718072385586) (lf 8781541968785162420236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 783712106397941788) (lf 1318945) (lf 1318945)) (node (lf 104466155454618) (lf 8264916049926136627228) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321697) (lf 9298276008120105762874) (lf 6510321697) (lf 6510321697)) (node (lf 16980598971) (lf 738671707312914452) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11275534470) (lf 141304224686305) (lf 8781442902787499622436) (lf 11275534470)) (node (lf 10920940896786378440740) (lf 1144021519279570988) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 963883583311200390) (lf 7084360459103108497438) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835916005) (lf 1112511164086730778) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 954862087519273109) (lf 3473717) (lf 140753327095916) (lf 954862087519273109)) (node (lf 131403519221927) (lf 1116998270033264704) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154714497172) (lf 8264925065921484406828) (lf 134154714497172) (lf 134154714497172)) (node (lf 110621361574202983892762670) (lf 666609715228344332) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (node (lf 828761849185206420) (lf 7822122132363240767512) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103322218715) (lf 9150611976940543574062) (lf 139103322218715) (lf 139103322218715)) (node (lf 2007157) (lf 9445399576558056931342) (lf 2007157) (lf 2007157))) (node (node (lf 88521357631641) (lf 1035935127148740636) (lf 88521357631641) (lf 88521357631641)) (node (lf 8389140533) (lf 9297942725255005323292) (lf 8389140533) (lf 8389140533)) (node (lf 15504007331) (lf 9298276011418640646208) (lf 15504007331) (lf 15504007331)) (node (lf 141304224719085) (lf 129752305074196) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1171471) (lf 3318163) (lf 1071953475719954480) (lf 1171471)) (node (lf 15637881001) (lf 1080971124630487086) (lf 15637881001) (lf 15637881001)) (node (lf 1794253) (lf 9298239963929923944478) (lf 1794253) (lf 1794253)) (node (lf 7449976939) (lf 135801497747504) (lf 7449976939) (lf 7449976939))) (node (node (lf 1677910037) (lf 3178821) (lf 1677910037) (lf 1677910037)) (node (lf 35737416622121) (lf 1144030866671910996) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167513) (lf 7896071249239915102252) (lf 5839167513) (lf 5839167513)) (node (lf 62129856946281) (lf 8781343810401557757964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990879889489035404) (lf 3506559) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564839) (lf 8265105198911463276568) (lf 1564839) (lf 1564839)) (node (lf 9298167940976408625308) (lf 9371900851529957670964) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549813) (lf 792711604306575374) (lf 16980549813) (lf 16980549813))) (node (node (lf 303139) (lf 878307491057238046) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 9371783744745506291740) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 9371954913417183887446) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358985951) (lf 96767358402586) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1204359) (lf 70927023808609) (lf 8707601881097975398432) (lf 1204359)) (node (lf 99517413531813) (lf 1008898684836642856) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362477601) (lf 9298122869240100470812) (lf 4362477601) (lf 4362477601)) (node (lf 131407143297191) (lf 806229005090111500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3195163) (lf 1071977664975962180) (lf 1812111379)) (node (lf 26941055082509) (lf 1144021519816441908) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 7822257249148155150376) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091627) (lf 14898937907) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 102815008792731) (lf 3277151) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030849705) (lf 1035953271707844708) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869851) (lf 9150620983040286703660) (lf 6241869851) (lf 6241869851)) (node (lf 141303419347177) (lf 8117360102938608271372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 122606218076311) (lf 1026927927625547800) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622837) (lf 8264898035527627112476) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 8855446063959214129210) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445854497302812360888) (lf 8707908115977032499214) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1105927) (lf 116061638501487749844697152) (lf 127554087092256) (lf 1105927)) (node (lf 15503532199) (lf 878307491996762156) (lf 15503532199) (lf 15503532199)) (node (lf 1153027619828400288) (lf 9372026939125384740892) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7047274537) (lf 9932529684) (lf 7047274537) (lf 7047274537))) (node (node (lf 83418980840616371656237060) (lf 3457321) (lf 127558113624156) (lf 83418980840616371656237060)) (node (lf 129754184654988) (lf 1135014320964337722) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698569875) (lf 8855464068462118993960) (lf 14698569875) (lf 14698569875)) (node (lf 8855504637150434525356) (lf 5460875833932270125068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1946378261) (lf 3342701) (lf 1946378261) (lf 1946378261)) (node (lf 417811) (lf 1135039056821846128) (lf 417811) (lf 417811)) (node (lf 51133398294557) (lf 7896071250339426730030) (lf 51133398294557) (lf 51133398294557)) (node (lf 2007251) (lf 129751768203276) (lf 2007251) (lf 2007251))) (node (node (lf 53328528793625) (lf 878300893853155356) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362559541) (lf 9297933718055750565916) (lf 4362559541) (lf 4362559541)) (node (lf 123710025212065) (lf 9298122889031309770816) (lf 123710025212065) (lf 123710025212065)) (node (lf 16846250171) (lf 8117360107336654782484) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1376408) (lf 141303956250817) (lf 120957285662756) (lf 1376408)) (node (lf 11342766245) (lf 864786795295408174) (lf 11342766245) (lf 11342766245)) (node (lf 581701) (lf 8264979101420431556638) (lf 581701) (lf 581701)) (node (lf 136904835915945) (lf 10737836064) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838725143) (lf 3424567) (lf 9445795942803289505896) (lf 5838725143)) (node (lf 131403384938639) (lf 1144019867797536832) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376054855) (lf 9297942734051098345516) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735783) (lf 8559955859918876213260) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 121506840682651) (lf 3449251) (lf 121506840682651) (lf 121506840682651)) (node (lf 1098977826827436180) (lf 6862945483724127797272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103053766813) (lf 9298239972726016966702) (lf 139103053766813) (lf 139103053766813)) (node (lf 8121131061) (lf 84671925010446) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863954585) (lf 1116999920441557020) (lf 123705863954585) (lf 123705863954585)) (node (lf 3557138461) (lf 7822230220953321111580) (lf 3557138461) (lf 3557138461)) (node (lf 55531981545509) (lf 9150548947436481200212) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445872513900345131228) (lf 9445723839029763080212) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 5301854223) (lf 3178765) (lf 122057602613296) (lf 5301854223)) (node (lf 1342130966160048162) (lf 1135014320159031342) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794255) (lf 8412490009113151242280) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 999895880608145456) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893333) (lf 3342661) (lf 10268893333) (lf 10268893333)) (node (lf 62126769446959) (lf 1080981571400237142) (lf 62126769446959) (lf 62126769446959)) (node (lf 991319) (lf 9150449846254446313516) (lf 991319) (lf 991319)) (node (lf 62129856913457) (lf 720652910756888588) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 52229017165847) (lf 878287699444989976) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023591) (lf 6346391615862070296604) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 9298239976024551850036) (lf 53332690001951) (lf 53332690001951)) (node (lf 9298276040562678857908) (lf 8560081961807954444302) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1017911383462019235) (lf 1026907585788018718) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341883) (lf 8412580074508629049372) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 9150666047623862812768) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358756543) (lf 1044919782925172762) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1335435) (lf 70927023611969) (lf 8560081971703559094304) (lf 1335435)) (node (lf 810742502202319010) (lf 1035935127954047016) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 96718788228421268019740704) (lf 9150593952646429409308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 1112497969007476748) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403111059) (lf 3326235) (lf 1071984262045827140) (lf 10403111059)) (node (lf 59926672416781) (lf 954870335869190202) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 8855274917277769089064) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091621) (lf 15570722920) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (node (lf 132504104607917) (lf 1117018061242564708) (lf 132504104607917) (lf 132504104607917)) (node (lf 104576584825608357357961242) (lf 9298276000423524368428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153054011731837160) (lf 9395798028) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 122606218043535) (lf 1135014318682636312) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416524441) (lf 9150341751067296202780) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 8486529196882861523002) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 84672327663636) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1368199) (lf 141304359002305) (lf 8191345248612301635616) (lf 1368199)) (node (lf 15503581351) (lf 1026915282369413164) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 6420223629252828135454) (lf 1728707) (lf 1728707)) (node (lf 8121032805) (lf 806232304564568090) (lf 8121032805) (lf 8121032805))) (node (node (lf 99516339658901) (lf 3244331) (lf 127558247841886) (lf 99516339658901)) (node (lf 3288719375) (lf 963877535526600768) (lf 3288719375) (lf 3288719375)) (node (lf 6241820693) (lf 9298194933431208296488) (lf 6241820693) (lf 6241820693)) (node (lf 1957999) (lf 78074720927756) (lf 1957999) (lf 1957999))) (node (node (lf 6241361947) (lf 3285391) (lf 6241361947) (lf 6241361947)) (node (lf 1466515) (lf 1135043454868357240) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 8265096203806836424750) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023603) (lf 8560280119092047478796) (lf 2023603) (lf 2023603))) (node (node (lf 2214830105) (lf 878307490923020316) (lf 2214830105) (lf 2214830105)) (node (lf 3959857197) (lf 7084333436405832597532) (lf 3959857197) (lf 3959857197)) (node (lf 123709958095008) (lf 9298167925027583557696) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926889492573) (lf 990873288056537108) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1155085) (lf 9482770506747171700928) (lf 130852890460196) (lf 1155085)) (node (lf 101716705222821) (lf 954870335063883822) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 9298023791147809767454) (lf 745551) (lf 745551)) (node (lf 136905372803241) (lf 1112510064977739808) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14429659287) (lf 3277117) (lf 14429659287) (lf 14429659287)) (node (lf 1071953480082833550) (lf 1008922877850550356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108007568553951430) (lf 8264952087519248678956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773485231) (lf 6493947545257412608012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88521223348365) (lf 3219847) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515699) (lf 7084360455804573614104) (lf 1515699) (lf 1515699)) (node (lf 123709890863261) (lf 8855274923874838855732) (lf 123709890863261) (lf 123709890863261)) (node (lf 7852564533) (lf 87970459942926) (lf 7852564533) (lf 7852564533))) (node (node (lf 123708011454621) (lf 774706006654812190) (lf 123708011454621) (lf 123708011454621)) (node (lf 11658630516849915559964) (lf 9371756723147742019612) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 59930162274341) (lf 9298185950421209350228) (lf 59930162274341) (lf 59930162274341)) (node (lf 1139548161054703836) (lf 87971265249306) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 113811198697607) (lf 3326221) (lf 140749300564016) (lf 113811198697607)) (node (lf 1417261) (lf 864790093830291508) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 7084333443002902364200) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 135804450734148) (lf 16846282987) (lf 16846282987))) (node (node (lf 12416393365) (lf 3293515) (lf 12416393365) (lf 12416393365)) (node (lf 4362477613) (lf 1026943869671735392) (lf 4362477613) (lf 4362477613)) (node (lf 8120967253) (lf 8855392013067104190508) (lf 8120967253) (lf 8120967253)) (node (lf 70926084186161) (lf 8560009903114404757516) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86441664369572614550765582) (lf 878296495538143256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362543157) (lf 7895918118056491204636) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 9298023806540972556346) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 974935) (lf 1062927584633323534) (lf 974935) (lf 974935))) (node (node (lf 55528894308389) (lf 1116999920575774750) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 9298023790048298139676) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260004) (lf 9372063005305799114848) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 140203773386943) (lf 127553684439066) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 286727) (lf 9408965512754617893054) (lf 8560280126788628873242) (lf 286727)) (node (lf 88255274414894044227608580) (lf 878297596123529256) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325087) (lf 8855392004271011168284) (lf 12819325087) (lf 12819325087)) (node (lf 108203214755541699262988326) (lf 9150666050922397696102) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7600842271574514024582) (lf 3195157) (lf 14898937924) (lf 7600842271574514024582)) (node (lf 368677) (lf 1026919680415924276) (lf 368677) (lf 368677)) (node (lf 15906611405) (lf 9150368779262130241576) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930605) (lf 13288128563) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 50031738724379) (lf 3195229) (lf 50031738724379) (lf 50031738724379)) (node (lf 7583703081) (lf 1117015862219309152) (lf 7583703081) (lf 7583703081)) (node (lf 991329) (lf 9150593961442522431532) (lf 991329) (lf 991329)) (node (lf 13577380161132188991536) (lf 738667309266403340) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 122606352326811) (lf 864774700667502616) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120705081) (lf 9371657643955939688476) (lf 8120705081) (lf 8120705081)) (node (lf 123710025097375) (lf 9150539925943575281722) (lf 123710025097375) (lf 123710025097375)) (node (lf 2039929) (lf 127552879132686) (lf 2039929) (lf 2039929)))) (node (node (node (lf 873787397950750854) (lf 70926889525313) (lf 1062937480237973536) (lf 873787397950750854)) (node (lf 1368103) (lf 1144021519011135528) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 9150611967044938924060) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274597) (lf 9529876494) (lf 7047274597) (lf 7047274597))) (node (node (lf 46731190542357) (lf 3244321) (lf 127556637229126) (lf 46731190542357)) (node (lf 97318390243469) (lf 1026927929907249210) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714383) (lf 8855301938875533361192) (lf 16040714383) (lf 16040714383)) (node (lf 132507057627309) (lf 15972810803) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8043618172539877081226) (lf 3424615) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1080969475564880044) (lf 1144039662764933220) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967070931) (lf 8855247898978539700270) (lf 14967070931) (lf 14967070931)) (node (lf 1153054011597586608) (lf 108861046964236) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 8191210140627843104910) (lf 878294296783290396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341787) (lf 7084324429206577840156) (lf 4228341787) (lf 4228341787)) (node (lf 6510338081) (lf 9298194943326812946490) (lf 6510338081) (lf 6510338081)) (node (lf 17114833147) (lf 87970862596116) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355901063) (lf 141304224751857) (lf 792723698934480932) (lf 13355901063)) (node (lf 10920724719606218145828) (lf 1116987274916986924) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6912925767) (lf 8264916051025648255006) (lf 6912925767) (lf 6912925767)) (node (lf 7584161833) (lf 12013748250) (lf 7584161833) (lf 7584161833))) (node (node (lf 954848893111279762) (lf 3178801) (lf 130857453863016) (lf 954848893111279762)) (node (lf 61026049777679) (lf 1035935129564659776) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206549) (lf 6862972516317008347180) (lf 134705007206549) (lf 134705007206549)) (node (lf 110621361578709332567834702) (lf 5682263784414951669772) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6241394717) (lf 3482023) (lf 6241394717) (lf 6241394717)) (node (lf 101716973625493) (lf 1144052856904466556) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788973043740) (lf 9298167915131978907694) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1859763) (lf 81373390077966) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293657) (lf 1008913529384468508) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389091357) (lf 8486285986010308657180) (lf 8389091357) (lf 8389091357)) (node (lf 6913040483) (lf 9150666030031676768320) (lf 6913040483) (lf 6913040483)) (node (lf 141304224768237) (lf 120956211920916) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 112160656171146) (lf 3227907) (lf 990888681219326000) (lf 112160656171146)) (node (lf 12416589993) (lf 1026927929101942830) (lf 12416589993) (lf 12416589993)) (node (lf 1486246157188972610) (lf 9298167906335885885470) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1117024664621465768) (lf 16577232932) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14429642887) (lf 3440961) (lf 14429642887) (lf 14429642887)) (node (lf 26941189365801) (lf 1117009268907638868) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510272597) (lf 8855274919476792344620) (lf 6510272597) (lf 6510272597)) (node (lf 9372026984762365821102) (lf 8191048000041778364428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 990879889489084564) (lf 3408255) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564851) (lf 8265096191712208519192) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344028) (lf 8265096207105371308084) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16712114357) (lf 90169483231246) (lf 16712114357) (lf 16712114357))) (node (node (lf 1008911880453079192) (lf 837756401438113822) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564735) (lf 8855274910680699322396) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304034852) (lf 8855446079352376918102) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 115457138711704186634747966) (lf 8781370839695903424538) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548899) (lf 70927023841377) (lf 6493992592248802672672) (lf 548899)) (node (lf 99517413499043) (lf 954855489308098600) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325151) (lf 8265105201110486532124) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 9372081032898448162936) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604685) (lf 3326229) (lf 17180917828) (lf 3288604685)) (node (lf 892973) (lf 1080971125033140276) (lf 892973) (lf 892973)) (node (lf 1695823) (lf 9150395800859894513704) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 14764703795) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10404369013426366930962) (lf 3342685) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106114751783085) (lf 1144037459983581280) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691900407449786155032) (lf 8855464070661142249516) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 141303419363561) (lf 8781388846397831544844) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 122606352326799) (lf 1008889888743620632) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526453) (lf 6862945485923151052828) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 9150548933142830039098) (lf 140202699579551) (lf 140202699579551)) (node (lf 141303956283577) (lf 8560280120191559106574) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2483200005) (lf 70926620958785) (lf 8707755003485306273824) (lf 2483200005)) (node (lf 11342766243) (lf 837764098019508268) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231119008) (lf 9298194926834138529820) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454243881) (lf 1112516660839645198) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 83418980732527781374738436) (lf 3326245) (lf 8560289158177139441734) (lf 83418980732527781374738436)) (node (lf 96768634421388) (lf 1116994971498381370) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 8855446054063609479208) (lf 14698586323) (lf 14698586323)) (node (lf 139104127393965) (lf 17181892736) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2214830107) (lf 3244397) (lf 2214830107) (lf 2214830107)) (node (lf 434227) (lf 1144040762276560998) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 9150422825756193669166) (lf 16846119067) (lf 16846119067)) (node (lf 2023669) (lf 120955675049996) (lf 2023669) (lf 2023669))) (node (node (lf 2214846493) (lf 783712101566103580) (lf 2214846493) (lf 2214846493)) (node (lf 137451705688242) (lf 8412490002516081475612) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010313249) (lf 8265096213702441074752) (lf 70925010313249) (lf 70925010313249)) (node (lf 17114816747) (lf 90169885884436) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1245318) (lf 141304224686273) (lf 11006410788) (lf 1245318)) (node (lf 10920940896786848227366) (lf 878300895061114926) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1035941177349128326) (lf 8855247890182446678046) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608659625) (lf 1044919782925033498) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1237015) (lf 3506485) (lf 140753461313646) (lf 1237015)) (node (lf 105015240155279) (lf 1116999922857476160) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269653364884) (lf 8412499018511429255212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192090855) (lf 7305577262904345001996) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6241361933) (lf 3375481) (lf 6241361933) (lf 6241361933)) (node (lf 1098979476296319140) (lf 8855139800492854706200) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890977949) (lf 9298185929530488422446) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389599349) (lf 5903651735997144842254) (lf 8389599349) (lf 8389599349))) (node (node (lf 106113677910173) (lf 1080949681804935196) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362444829) (lf 9371729701549977747484) (lf 4362444829) (lf 4362444829)) (node (lf 15772442787) (lf 9372062987713613070400) (lf 15772442787) (lf 15772442787)) (node (lf 141304224719069) (lf 130851816718356) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2080497671) (lf 3514795) (lf 1153018270220582960) (lf 2080497671)) (node (lf 8560118009301034123428) (lf 1116988374428614702) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925325) (lf 9372026940224896368670) (lf 1925325) (lf 1925325)) (node (lf 893035) (lf 11811577904) (lf 893035) (lf 893035))) (node (node (lf 2214797333) (lf 3227973) (lf 2214797333) (lf 2214797333)) (node (lf 3288719401) (lf 1008923977362178134) (lf 3288719401) (lf 3288719401)) (node (lf 794711) (lf 8265006130714777223212) (lf 794711) (lf 794711)) (node (lf 70926084202605) (lf 9445426597056309575692) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (node (lf 1564823) (lf 9150548914451132366872) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 8855446060660679245876) (lf 1826911) (lf 1826911)) (node (lf 16443547861) (lf 96766553096206) (lf 16443547861) (lf 16443547861))) (node (node (lf 811043) (lf 954870333990141982) (lf 811043) (lf 811043)) (node (lf 8523358271) (lf 7822284264148849655836) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 9298185957018279116896) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358985919) (lf 8117360110635189665818) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1335431) (lf 70927023808577) (lf 792721499911225376) (lf 1335431)) (node (lf 125905692598437) (lf 1008913530189774888) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575985) (lf 9371909845535072895004) (lf 8657575985) (lf 8657575985)) (node (lf 9076870068535266394310) (lf 1112473779751305228) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10134659219) (lf 3244315) (lf 1153042459476590660) (lf 10134659219)) (node (lf 59926672416805) (lf 864793392365174842) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 8264979106917989695528) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 14899634270) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (node (lf 132504104607919) (lf 1080989264223535204) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087635) (lf 9150666019036560490540) (lf 6376087635) (lf 6376087635)) (node (lf 132507057856689) (lf 8560081960708442816524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014032031887) (lf 1035935126880305176) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526441) (lf 8412471988117571960860) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 9150593969139103825978) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153058410315284664) (lf 8781695092272004923406) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4764852231) (lf 141304359002361) (lf 129753110380576) (lf 4764852231)) (node (lf 11745419427) (lf 954870334929666092) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 12013699092) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 86321931657363) (lf 3522857) (lf 129757136912476) (lf 86321931657363)) (node (lf 129753983254668) (lf 1144016569262653498) (lf 129753983254668) (lf 129753983254668)) (node (lf 8043744303020015894674) (lf 9150611973642008690728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298240007368015970476) (lf 5682236762817187397644) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 51129237069845) (lf 3162479) (lf 51129237069845) (lf 51129237069845)) (node (lf 1482931) (lf 1135039060579942512) (lf 1482931) (lf 1482931)) (node (lf 68725718605853) (lf 8265006131814288850990) (lf 68725718605853) (lf 68725718605853)) (node (lf 2007219) (lf 130851279847436) (lf 2007219) (lf 2007219))) (node (node (lf 4362346527) (lf 837755301926486044) (lf 4362346527) (lf 4362346527)) (node (lf 4362559533) (lf 9371720694350722990108) (lf 4362559533) (lf 4362559533)) (node (lf 141302345490593) (lf 9371909865326282195008) (lf 141302345490593) (lf 141302345490593)) (node (lf 16846119099) (lf 8560081965106489327636) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1155211) (lf 141303956119745) (lf 122056797306916) (lf 1155211)) (node (lf 11879653543) (lf 878307492130979886) (lf 11879653543) (lf 11879653543)) (node (lf 7047012421) (lf 9371783745845017919518) (lf 7047012421) (lf 7047012421)) (node (lf 136905372803301) (lf 12013797408) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10268893331) (lf 3473719) (lf 10268893331) (lf 10268893331)) (node (lf 131404458745999) (lf 1144021520621748288) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631495) (lf 9371729710346070769708) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192058031) (lf 9445399575458545303564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86322065875085) (lf 3473785) (lf 86322065875085) (lf 86322065875085)) (node (lf 466983) (lf 6641602569237720039448) (lf 466983) (lf 466983)) (node (lf 139103322218709) (lf 9372026949020989390894) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389566565) (lf 8117261024846317568014) (lf 8389566565) (lf 8389566565))) (node (node (lf 123708011454623) (lf 1134992877333479452) (lf 123708011454623) (lf 123708011454623)) (node (lf 8389042221) (lf 8264952078723155656732) (lf 8389042221) (lf 8389042221)) (node (lf 59930430971973) (lf 8855446078252865290324) (lf 59930430971973) (lf 59930430971973)) (node (lf 1153060609606975724) (lf 6493974574551758274586) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 5301985295) (lf 3244301) (lf 127555160834096) (lf 5301985295)) (node (lf 1342130966965370924) (lf 1144021519413788718) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925327) (lf 8486276985408123666472) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 135802974158916) (lf 15906726115) (lf 15906726115))) (node (node (lf 10805780631) (lf 3162443) (lf 10805780631) (lf 10805780631)) (node (lf 7583703087) (lf 1117010368419266646) (lf 7583703087) (lf 7583703087)) (node (lf 712729) (lf 9298023798844391161900) (lf 712729) (lf 712729)) (node (lf 70926084202545) (lf 7305631306099873546252) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 52229017165839) (lf 711652313336627224) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023575) (lf 6420178592157042720796) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 9372026952319524274228) (lf 69825498701855) (lf 69825498701855)) (node (lf 991351) (lf 8781442890692871716878) (lf 991351) (lf 991351))) (node (node (lf 1351717) (lf 1026927928028200990) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8486367050803601473564) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611234) (lf 9298240000213807661152) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 140204578824415) (lf 108861986488346) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1597579) (lf 70926889590897) (lf 8707655924293503942688) (lf 1597579)) (node (lf 1026915284316102818) (lf 1080971124227833896) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691323553) (lf 9298167905236374257692) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 12013633548) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3440927) (lf 1153049056546455620) (lf 14161240211)) (node (lf 3020201997) (lf 963877535123947578) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 9150422822457658785832) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823949) (lf 15570231400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6862900449933387776138) (lf 3424613) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 132504104607913) (lf 1117018065000661092) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967087323) (lf 9372062976718496792620) (lf 14967087323) (lf 14967087323)) (node (lf 9445818464107210014896) (lf 990868890010025996) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 122608365592719) (lf 1144021517937393688) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622825) (lf 9297915703657241051164) (lf 16711622825) (lf 16711622825)) (node (lf 6510338141) (lf 9150611983537613340730) (lf 6510338141) (lf 6510338141)) (node (lf 8523849851) (lf 8117261028144852451348) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1630343) (lf 141304358969537) (lf 8560280130087163756576) (lf 1630343)) (node (lf 15503515783) (lf 1026927928967725100) (lf 15503515783) (lf 15503515783)) (node (lf 1859779) (lf 8855193846986918133790) (lf 1859779) (lf 1859779)) (node (lf 66527500738601) (lf 738675004706947098) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108525703317) (lf 3260715) (lf 129757271130206) (lf 117108525703317)) (node (lf 7449485359) (lf 1008911878976176192) (lf 7449485359) (lf 7449485359)) (node (lf 5704818709) (lf 9150666016837537234984) (lf 5704818709) (lf 5704818709)) (node (lf 69826572574823) (lf 8117206980551277395980) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143888187405) (lf 3309935) (lf 18143888187405) (lf 18143888187405)) (node (lf 1482805) (lf 1135043458626453624) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 8412670156396781273134) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056419) (lf 9445723834631716569100) (lf 2056419) (lf 2056419))) (node (node (lf 4362346525) (lf 954848892238331932) (lf 4362346525) (lf 4362346525)) (node (lf 3959857181) (lf 7822203199355556839452) (lf 3959857181) (lf 3959857181)) (node (lf 1153045214564941984) (lf 9371954901322555981888) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067565) (lf 999880487445495828) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 3020136461) (lf 9482770506746634698944) (lf 140748495257636) (lf 3020136461)) (node (lf 11879653541) (lf 963865987097739310) (lf 11879653541) (lf 11879653541)) (node (lf 876623) (lf 8265096195010743402526) (lf 876623) (lf 876623)) (node (lf 1117024664621465828) (lf 1112516662047604768) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10671546515) (lf 3309885) (lf 10671546515) (lf 10671546515)) (node (lf 1071961176731410574) (lf 1026937272601968724) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1108007568553951382) (lf 8855247897879028072492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773452463) (lf 693631312992616460) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506840682645) (lf 3391869) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564857) (lf 9150395792063801491480) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 9297996781644673400884) (lf 139103322218653) (lf 139103322218653)) (node (lf 7852433461) (lf 8117288046444081840142) (lf 7852433461) (lf 7852433461))) (node (node (lf 123708011454617) (lf 878296495940796446) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658900736126495391788) (lf 7084387479601361141788) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 64328208785445) (lf 9150666041026793046100) (lf 64328208785445) (lf 64328208785445)) (node (lf 1153060609204256988) (lf 8117288053041151606810) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 783713206178758790) (lf 3162383) (lf 8191345257408394657840) (lf 783713206178758790)) (node (lf 3288703013) (lf 878307492533633076) (lf 3288703013) (lf 3288703013)) (node (lf 1925339) (lf 8264925063722461151272) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 127555362160708) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 3342667) (lf 12416458905) (lf 12416458905)) (node (lf 62126769446957) (lf 1026943873429831776) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510256153) (lf 9298113870836938735660) (lf 6510256153) (lf 6510256153)) (node (lf 70926084153393) (lf 8707583855704349605900) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 86441664369572064459407374) (lf 783709907374686232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3825639449) (lf 8264852999531353325596) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664121374) (lf 8265096210403906191418) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2040055) (lf 1071934784022282254) (lf 2040055) (lf 2040055))) (node (node (lf 55528894341157) (lf 1135014319085289502) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 9371810766343270563868) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611172) (lf 8855473108646722584676) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9445881521099734106334) (lf 129752707727386) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 548871) (lf 2105473) (lf 8707854079378573721626) (lf 548871)) (node (lf 95119098552483) (lf 878300894658461736) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 9150539909450900865052) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 9298276037806919712880) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214715405) (lf 3227925) (lf 15570108484) (lf 2214715405)) (node (lf 3020201997) (lf 1026927929504596020) (lf 3020201997) (lf 3020201997)) (node (lf 14832738445) (lf 6862999535715749363752) (lf 14832738445) (lf 14832738445)) (node (lf 68726792429613) (lf 13289021510) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10404224882845128286226) (lf 3244381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 7583834161) (lf 1117015865977405536) (lf 7583834161) (lf 7583834161)) (node (lf 794649) (lf 9298167914032467279916) (lf 794649) (lf 794649)) (node (lf 132507192107241) (lf 7305649320498383061004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521357582479) (lf 878307490654584856) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825541145) (lf 6346436651858344083484) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 9298113878533520130106) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658034793) (lf 129751902421006) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 1409392645) (lf 70926889394241) (lf 108862389141536) (lf 1409392645)) (node (lf 3154452519) (lf 878297596391964716) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 9298185919634883772444) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273498665) (lf 12013649934) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801155093) (lf 3178789) (lf 129755660517446) (lf 46732801155093)) (node (lf 130304007577765) (lf 1035935129162006586) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998018190) (lf 9150449844055423057960) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127590605) (lf 15973376110) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (node (lf 1080969475564880040) (lf 1080990367493259366) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846151899) (lf 9297969756748374245422) (lf 16846151899) (lf 16846151899)) (node (lf 1007733) (lf 8191246158425383026700) (lf 1007733) (lf 1007733))) (node (node (lf 8191210140627843072142) (lf 774704907143184412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 483355) (lf 7822194192156302082076) (lf 483355) (lf 483355)) (node (lf 70925010329633) (lf 9150666026733141884986) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980599019) (lf 8117288049742616723476) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 141304224751841) (lf 96768029491236) (lf 13356032135)) (node (lf 89464347826477860678582308) (lf 1116999921515298860) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 56630687948871) (lf 9371720695450234617886) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032745) (lf 16577151002) (lf 8121032745) (lf 8121032745))) (node (node (lf 954862087250813074) (lf 3211569) (lf 140753058660456) (lf 954862087250813074)) (node (lf 91277957943850287122137102) (lf 1080969473014235200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134155184283858) (lf 7084333445201925619756) (lf 134155184283858) (lf 134155184283858)) (node (lf 110620845065368920025317422) (lf 5903624713299868942348) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1946329101) (lf 3506547) (lf 1946329101) (lf 1946329101)) (node (lf 134702591025317) (lf 6346382606463792283672) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441811996) (lf 8486529190285791756334) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1728691) (lf 8117234003248553295886) (lf 1728691) (lf 1728691))) (node (node (lf 6510092321) (lf 1026906486276390940) (lf 6510092321) (lf 6510092321)) (node (lf 4362510381) (lf 8855220867485170778140) (lf 4362510381) (lf 4362510381)) (node (lf 15504023779) (lf 9298239982621621616704) (lf 15504023779) (lf 15504023779)) (node (lf 141304224768221) (lf 122055723565076) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 112161729912970) (lf 3260675) (lf 1044931877553078320) (lf 112161729912970)) (node (lf 128105521225897) (lf 1035935128356700206) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695949) (lf 9371954882630858309662) (lf 1695949) (lf 1695949)) (node (lf 1117024664621449384) (lf 990882084149420068) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7895918115861830975622) (lf 3522881) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622125) (lf 1135023663659057236) (lf 35737416622125) (lf 35737416622125)) (node (lf 712789) (lf 9150422824656682041388) (lf 712789) (lf 712789)) (node (lf 9372022478413690945710) (lf 8559982881516640485388) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 990879889489084556) (lf 3441023) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1466535) (lf 8855392002071987912728) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811278492) (lf 8855392017465150701620) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980549861) (lf 8560027918612425900046) (lf 16980549861) (lf 16980549861))) (node (node (lf 1008911880453062808) (lf 878304192522305566) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592315) (lf 9150422815860589019164) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 9150593984532266614870) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711704186634616894) (lf 90170288537626) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023841345) (lf 738678304382681120) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 954870334661230632) (lf 125905692565667) (lf 125905692565667)) (node (lf 9371810785588751483038) (lf 8855401011470265925660) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608413863) (lf 135800692301860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 149536802865164) (lf 3490073) (lf 1044956066809086020) (lf 149536802865164)) (node (lf 7315234829) (lf 1116999922052169780) (lf 7315234829) (lf 7315234829)) (node (lf 6375989319) (lf 9297969753449839362088) (lf 6375989319) (lf 6375989319)) (node (lf 13429788193594314358828) (lf 14765416540) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10404369013426501148690) (lf 3162463) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132503030849709) (lf 1144037463741677664) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 9150611975841031946284) (lf 1794139) (lf 1794139)) (node (lf 132507192074417) (lf 792710504794947596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 122608365609119) (lf 1008913529116033048) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416622761) (lf 7084306414808068325404) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 8412724206189379584058) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141303956185273) (lf 9445723835731228196878) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630683653) (lf 70926084087873) (lf 120957017227296) (lf 4630683653)) (node (lf 11745435815) (lf 878304193461829676) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231053472) (lf 9150666010240467468316) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8121032807) (lf 806232304161914900) (lf 8121032807) (lf 8121032807))) (node (node (lf 83418980840616371656237074) (lf 3375401) (lf 9445777909713082318918) (lf 83418980840616371656237074)) (node (lf 129754184655012) (lf 1116999922454822970) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698602707) (lf 9298167911833444024360) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368016167116) (lf 1044956066809086003) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 51129505521691) (lf 3260781) (lf 51129505521691) (lf 51129505521691)) (node (lf 483379) (lf 1117024658312331376) (lf 483379) (lf 483379)) (node (lf 9224371956933029675162) (lf 9297996778346138517550) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056437) (lf 122055186694156) (lf 2056437) (lf 2056437))) (node (node (lf 2214846489) (lf 878297595318222876) (lf 2214846489) (lf 2214846489)) (node (lf 1126004372998078618) (lf 8855211860285916020764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838113) (lf 8855392024062220468288) (lf 8657838113) (lf 8657838113)) (node (lf 17114816731) (lf 792714902841458708) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1376390) (lf 141304224555201) (lf 108862657576996) (lf 1376390)) (node (lf 10920940896786848227364) (lf 837765197531136046) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1035945575395639430) (lf 7084387480700872769566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 738678303241830432) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2080579607) (lf 3522869) (lf 9445732885811436437596) (lf 2080579607)) (node (lf 131404458762415) (lf 1135012668542779456) (lf 131404458762415) (lf 131404458762415)) (node (lf 134155184283796) (lf 8855220876281263800364) (lf 134155184283796) (lf 134155184283796)) (node (lf 140203907735787) (lf 81373255860236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88521223397525) (lf 3408249) (lf 88521223397525) (lf 88521223397525)) (node (lf 1098979476296319124) (lf 6420178589958019465240) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766869) (lf 8855473078959908634670) (lf 139103053766869) (lf 139103053766869)) (node (lf 8121131109) (lf 6493947546356924235790) (lf 8121131109) (lf 8121131109))) (node (node (lf 123705863954589) (lf 1080971123422527516) (lf 123705863954589) (lf 123705863954589)) (node (lf 8389140525) (lf 6862999529118679597084) (lf 8389140525) (lf 8389140525)) (node (lf 8634112179769926238370) (lf 9372081002112122585152) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224653533) (lf 140747421515796) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 3154239495) (lf 3547567) (lf 108863462883376) (lf 3154239495)) (node (lf 3959808045) (lf 1116999921649516590) (lf 3959808045) (lf 3959808045)) (node (lf 1679499) (lf 9372080983420424912926) (lf 1679499) (lf 1679499)) (node (lf 8255299691) (lf 12013928496) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330428900450345598996) (lf 3260741) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62125695688745) (lf 1026938372113596502) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967255) (lf 8412580083304722071596) (lf 8120967255) (lf 8120967255)) (node (lf 62129856946225) (lf 6051252709085342334988) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18144022454287) (lf 3211649) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023615) (lf 9150593950447406153752) (lf 2023615) (lf 2023615)) (node (lf 53332690034719) (lf 9298167918430513791028) (lf 53332690034719) (lf 53332690034719)) (node (lf 16443547829) (lf 8117360104038119899150) (lf 16443547829) (lf 16443547829))) (node (node (lf 11208532131) (lf 1008893187278503966) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 7896071240443822080028) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132901) (lf 8855473106447699329120) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358887647) (lf 10335322138) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597575) (lf 70927023743073) (lf 96767761055776) (lf 1597575)) (node (lf 125906229469349) (lf 1026913083346157608) (lf 125906229469349) (lf 125906229469349)) (node (lf 8657575969) (lf 8412724189696705167388) (lf 8657575969) (lf 8657575969)) (node (lf 9076870068535266394278) (lf 1112477078286237708) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403094675) (lf 3277083) (lf 1044957166320730180) (lf 10403094675)) (node (lf 3288702989) (lf 878307492936286266) (lf 3288702989) (lf 3288702989)) (node (lf 6375989263) (lf 8412553059507934543912) (lf 6375989263) (lf 6375989263)) (node (lf 130307900350637) (lf 16577708126) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 102814874558611) (lf 3342687) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751766697) (lf 1080989262411497539) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255168603) (lf 9298239971626505338924) (lf 8255168603) (lf 8255168603)) (node (lf 141303419347121) (lf 8707655913298387664908) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 122606218076303) (lf 1080971123154092056) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526425) (lf 8486258964412544385052) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 9298167921729048674362) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1121531563521933496) (lf 8781713106670514438158) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1171591) (lf 141304359002353) (lf 130852622024736) (lf 1171591)) (node (lf 15503515811) (lf 963864887586111532) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 9372062967922403770396) (lf 581699) (lf 581699)) (node (lf 7584161893) (lf 16577101844) (lf 7584161893) (lf 7584161893))) (node (node (lf 99516071190675) (lf 3162411) (lf 130856648556636) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 1144021520219095098) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 8855473075661373751336) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 6051171644292049518604) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946378253) (lf 3211631) (lf 1946378253) (lf 1946378253)) (node (lf 1532083) (lf 1144046256076603504) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 8855301942174068244526) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 140746884644876) (lf 2056439) (lf 2056439))) (node (node (lf 6509830175) (lf 878304192388087836) (lf 6509830175) (lf 6509830175)) (node (lf 4362559517) (lf 6641611578635998052380) (lf 4362559517) (lf 4362559517)) (node (lf 141302345474209) (lf 8855446067257749012544) (lf 141302345474209) (lf 141302345474209)) (node (lf 9372081034554964132026) (lf 891794094777991188) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1171595) (lf 141303419248833) (lf 127554355527716) (lf 1171595)) (node (lf 128104984289447) (lf 954858787842981934) (lf 128104984289447) (lf 128104984289447)) (node (lf 860231) (lf 8265006123018195828766) (lf 860231) (lf 860231)) (node (lf 132506789388457) (lf 16577200160) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671562903) (lf 3178813) (lf 10671562903) (lf 10671562903)) (node (lf 855780697969049742) (lf 963886881576763476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118211661586583) (lf 6862999537914772619308) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735759) (lf 5903651734897633214476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 121506572230805) (lf 3539321) (lf 121506572230805) (lf 121506572230805)) (node (lf 319511) (lf 8412490000317058220056) (lf 319511) (lf 319511)) (node (lf 123709890928797) (lf 7084387492795500675124) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566549) (lf 8559982882616152113166) (lf 8389566549) (lf 8389566549))) (node (node (lf 106113677893785) (lf 1135014318951071772) (lf 106113677893785) (lf 106113677893785)) (node (lf 8389042205) (lf 8855247889082935050268) (lf 8389042205) (lf 8389042205)) (node (lf 59930430971941) (lf 9150593983432754987092) (lf 59930430971941) (lf 59930430971941)) (node (lf 1153060609606975708) (lf 720660607338283034) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9961593105864873598982) (lf 3260685) (lf 129754184122416) (lf 9961593105864873598982)) (node (lf 1342130966965354530) (lf 837768496066019380) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695883) (lf 8855211866882985787432) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 1466436) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805780629) (lf 3195211) (lf 10805780629) (lf 10805780629)) (node (lf 35737416605737) (lf 1135024766928781398) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885273) (lf 9371810775139363586092) (lf 8120885273) (lf 8120885273)) (node (lf 70926084186217) (lf 87970325725196) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 52228882915351) (lf 878288798956634136) (lf 52228882915351) (lf 52228882915351)) (node (lf 9076653869361316282518) (lf 6862900449926877265948) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 52232909938719) (lf 8265006138411358617658) (lf 52232909938719) (lf 52232909938719)) (node (lf 1040503) (lf 9530015758) (lf 1040503) (lf 1040503))) (node (node (lf 29140078370853) (lf 1035935127282958366) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 8855301932278463594524) (lf 8523341871) (lf 8523341871)) (node (lf 1062977070778040484) (lf 9372026976508780085344) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 140204578824383) (lf 120956614574106) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335443) (lf 70926889590881) (lf 8781442900588476366880) (lf 1335443)) (node (lf 1026919682362613922) (lf 1116985075893731368) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197744817) (lf 9371954881531346681884) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 16577036300) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3490079) (lf 1153051255569743940) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 1008908580441292858) (lf 7315234853) (lf 7315234853)) (node (lf 13893165199) (lf 9297996775047603634216) (lf 13893165199) (lf 13893165199)) (node (lf 132507057823917) (lf 16577790056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8043492070650799079562) (lf 3457381) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864788446912544936) (lf 1135032459752079460) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853203) (lf 9372080991117006307372) (lf 14832853203) (lf 14832853203)) (node (lf 1085498367919587504) (lf 1044912086343778316) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7010483411371519295630) (lf 711654512359882780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16711622809) (lf 9371702679952213475356) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 9298185936127558189114) (lf 70925010329693) (lf 70925010329693)) (node (lf 8389615675) (lf 9445426601454356086804) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 141304358904033) (lf 8707854082677108604960) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 1035935128222482476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6778691653) (lf 9297915704756752678942) (lf 6778691653) (lf 6778691653)) (node (lf 7047258153) (lf 792718200235491354) (lf 7047258153) (lf 7047258153))) (node (node (lf 117110136316053) (lf 3309867) (lf 130856782774366) (lf 117110136316053)) (node (lf 61026184060943) (lf 1008913531800387648) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995510293) (lf 9298275998224501112872) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856897071) (lf 8559928838321111941132) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214830101) (lf 3342703) (lf 2214830101) (lf 2214830101)) (node (lf 3825639445) (lf 1144050654123114616) (lf 3825639445) (lf 3825639445)) (node (lf 12839492374438441861204) (lf 8855392014166615818286) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056403) (lf 8707908114877520871436) (lf 2056403) (lf 2056403))) (node (node (lf 6509830173) (lf 954870333855924252) (lf 6509830173) (lf 6509830173)) (node (lf 8389091381) (lf 7895990175650529263644) (lf 8389091381) (lf 8389091381)) (node (lf 1153045214564941984) (lf 8855464081656258527296) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067549) (lf 1044916484390289428) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1206988891270258692) (lf 9482770504547611443392) (lf 9445777891021384646692) (lf 1206988891270258692)) (node (lf 128104984289445) (lf 963877534318641198) (lf 128104984289445) (lf 128104984289445)) (node (lf 745539) (lf 9298113863140357341214) (lf 745539) (lf 745539)) (node (lf 9150666052579048063144) (lf 891802890870874148) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429642899) (lf 3326269) (lf 14429642899) (lf 14429642899)) (node (lf 8781505959783715618958) (lf 1026937276360065108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 9297969755648862617644) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 131407143362735) (lf 7305604284502109274124) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 121506840682637) (lf 3416479) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515687) (lf 8855274908481676066840) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 8265006135112823734324) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980582645) (lf 8560009904213916385294) (lf 16980582645) (lf 16980582645))) (node (node (lf 864779649745649816) (lf 783713205909569566) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11658900736126495326236) (lf 7822257242551085383708) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 107598678076773038304280612) (lf 9298239993616737894484) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2089087) (lf 8191075029336124031002) (lf 2089087) (lf 2089087)))) (node (node (node (lf 927828394254614662) (lf 3211535) (lf 8781713125362212110384) (lf 927828394254614662)) (node (lf 401453) (lf 954870335466537012) (lf 401453) (lf 401453)) (node (lf 1794187) (lf 8412499016312405999656) (lf 1794187) (lf 1794187)) (node (lf 68726792478821) (lf 135805256138820) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 828750302635278484) (lf 3227993) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7583703085) (lf 1035951072684589152) (lf 7583703085) (lf 7583703085)) (node (lf 991317) (lf 8265105209906579554348) (lf 991317) (lf 991317)) (node (lf 13577380161132323242088) (lf 8781370831999322030092) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 88521357615255) (lf 878297595049787416) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639541) (lf 8412426952121298173980) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424395685918) (lf 8412670162993851039802) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2089207) (lf 108861181181966) (lf 2089207) (lf 2089207))) (node (node (lf 88253503491431971867082756) (lf 1144001176099864606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 7896161312436369653788) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 9150621013826612281444) (lf 1892455) (lf 1892455)) (node (lf 9445881521099734106302) (lf 130852219371546) (lf 9445881521099734106302) (lf 9445881521099734106302)))))))
set_option maxRecDepth 524288 in
private def p42872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ad409b813b1e252ad61d389b4945b28b44da83c3134d28b61e283d9145926ae4cf80711355279602c8fea930701640ed81d71fd646c423f847713ca0e9c54f8983155a20f42ca8ab50aea41ca4f2c3a713c9260e8d883a7153e14244c1521585ae08ec37051c9a416405a88ec011072e2af61ca804a93df276c13789e492c347244b049e992b624aa4c6c77d223926161cf911c838b016402b83ff01c6067a0dcc1b9157a27bc4c641b9838a06e44c241c5838a27a2909c65b240d4846200884108612dae00e801b002211dc06d8b6aa41f016402b920d86c20d740cf49ff87ce0fb44f288cf13fd258e4b18960a417015402b8f6d010e3c42904d1a11595481e3be839d0f25481628c81790211480e1b68430a403076c21751ff812604228fec10923f743f443951f981c647de25584dea3eb21ec47088f292eb015c8d941b9837225d24f7c1b1038a27ba8f9c40905ad47c609c8f98a3df19448f551ed80b2458a8f5c2330c3147961fe91e4a3d33e84765812b1f31479e2f38748a31b1df41ce918ca3cb08bc18882d6a3c71df432c8792a3c31bec37a90c8a3bf1df48c651dd965e2cfc40b8b04a3b71d9c34d87d2a3b3102c36c822f05c1475e3be839d0ebe196c3c951b98e7e1f5a580c40b0dc5223e4478b01165e20b4563488f911e46e44148abca37320ac4168b00a34b1d9c8d24b0d872a100418e842a8b132c342c44b37a37220a44098b36a36b02fc2b1510986b244244574b0da36a2c328e1c14b1dc529c64108a70919f101c8e1486f90de233a8eac77f0f4a1ff28e9c9b9105627328e8c05900aa076c0b151cf8aba076c8e551cd866a0e343b5834ea397016402a8166a393258c4a64b339666208440e8ac696672ccc4158acea38f46b412648b3928a22ca8e2c05900ae161c0d051c380b243ae19b90eaa3831a8c3ec4b0d95a620b458651bf91ca25464a98950a37b46f45868809161146f640f8813168546ee3b387d6a3732c044088b0ca36f087c15a49e9836627a21a9c33506a546d64098815157946ce36c82daa36301648cbc337232d46be3d287d4a35b22cc4a28954a3570cd41c6834ea3531a8c15951a78d3e087a8d2c69b0fa9468e1e983bb136946868d08b0910422af28d0c81f105a2b3a0d2c0d707fe067a0d0c1a106da06928c1c40d23053f7e1d38fdea33f1dac3eb519d874e2ab28cdc76b2309239e43788e6a333171c2fa519787f60eaa8c1c05900ae038c8c14927928a249a8cac77d0ec246441af8792a3271df43b283930f2546462e3861891a31ec4400487190e223441ac518f91ca22c64a988b09247258c491518d8ebe1e4a4a1c9451285462e3a08376a3131e943a4518785960dda8c2c7a50fad223e565882f160921b6436888ea30716340d45181866e1dfc3d88748945328a40fc81f7150928a651d81fb145145fe19a834c86a30cd41a8517b80aa45ec78bc28705123c5a8becb3b167e203c565517b80aa45e6824828f1e0545de4138b3aa2eb09344918963115d45ce147866d0d150b763d287fe85b70b6c1b582dca2e305740f3516f83de08fa8b6c8ef22d724ec44451698956132a8b3c523023d1f760c1817f02460cdc1d6873706ed0d2e19a834a8fb31f7439787d8a2cb2e3c64483bd1921458e19b87ab076145863c180db095613725b6c77d0ec22db2653c3370755287e3be916094271da43ed4a0d9426287c27d8a0c9943329c65084fb1945450e3be91428bfb1e0411b85cb0c2d17de2fb87310bf910ce25c84bd1e8d10be219835d085d45861ce87630f2d457e6de8df7105637ea703cdc51c0e203c704515d812e047a8adc76d0be945660ad915780aa01928aac055055612240335153925a23b64a588eca2a30dac215514f890e058403248c387321e62163c2c706b2230c4a988d2889b10e422646cf8efa0e743cc4589967e2c1440d8aca899f1e0c3678483095e16243d784dd06da2002264c4c90e66133a8a6c72f0e7e131a8a5c2a500cd452619d80dd21dd2dbe119861a96db0e743cb4b6b81ae03542c8847f00492da65b58b6916da13945b75147817e132a8a2c39f0f31450e1cf879696d72d8c5b584e916c92d8e27784fb16c5450602b8080a27f08ec2e38616a27b1d843c8513b81c6163420684dd0e7e200289cc05700fe0204027804d01c610241cd90eea26f1be4899513592b222da899c5d50d1144c61c6842ca25f21dc896c93b121121ae43588bea25719cc241512981ee030a893c8f11157245445551258fa21d22891c40906ed22e64ad88b8a1f343e445c51218a52120a88fc671057a09ca88ec75f0f29446e01882430bb2080288cc015222f09a40275115809e0134889c39b04d944461cb8430a21f0054027510d8dde1a22885c66d0d1144264b188d0a20f0ff4170510584ba013a881c8b712b221ca880c263009d43ce20687a521e521f64ac887ca1ff03d41bb50fd92b2224287dc89321f3256c43f50f79262245443c50f590ea22a64a588a8a1e71dfc2c38839100143c605a8024a1df1e041198376a1db101c875c7b1075d1fa636088190fd143a62528084a1cf082c01250e5872e075c07f50e38efe1b74870c23b0c39437e86f8e050c7232e286fc6210c4e32f286ec2330c2d177e31085c50bbd436e06d84dca1b3171430150d7890211ec86ac20700492d761bd838316b9) (q (ReplayFast.packedGroup 6 0x10a2953c45d005644cc87bd0f700bd4a9611782d8a3f31e0c8fc52978f06038c26f4f298162221e4a5888680e701cc3dc82e3091a3ca402a90a7251a0a643de8487252e428c24b8f7f247a409c209803724824a740328067081205640d18ca7055e3fd4951c36101ae03741d3842900962a5c86a52a192b2228294bd0ab090e123428e85b10ac2159c093816102b23f0c7fa9297253f490494e816d057249c444c8915117e3b3294bc5b10a3a3a242468f7f093242a492887ef252d4a7601b914093df14744f7529b806e013a94cd2510fde158494bd1f90b1d4a560b08569137613142619293a51e120a948c51d0b621fbc2b0858f23ef1e0c8fb528f8cf619e43a4528da14e1f04850528980ae020a930cecd074e22f444b810a9e5349e4930848d25123c948519081092e00ac7bf8037248645040c082b91fea3ca402f91031d994a2e91483770f1e2182944d279250e1234932c18d24853f6685484952145386636c82b319e101d604980aa80e74a247ec92651c3211748538f7f0d1601cc03a8497125224bc85189591276224445b8909247642849468ff50a524a2a946c45b027649c408485451f86024425b815b24bd4a2e02a845d1d9a09d47fa83a3030a054409052899c324a1e79280891efd48ee02a848724754a162da922ea5071fec2ca528181fa0984029527f8da2120a93ec7ef0dc949ee3af87daa4ef1eac1d65273887a1d227ecce19204e022c7bf4ef5874e0f7a70cce19091a3bd493a80571f47409c09f814524ed3bd670c92651f463f6477a8057091a01fc0098ff502a249cc032526f993e0ecc6474fa380ae12347d1803701013e8e7d18fd9204e104c9328079057205b422e90a71fea1a2c0cb892b2146256c45188c70612090402580e90b4a07227ecd2651fb23e8a8aec397085140ae1d38ecd07be40a645b895911ad3f66080816d24dd3e8e70c8f2b891a4902783c59f0a85386670c8f07249e06047928f29826e3fd2793c39508553c1e70c9261249e3bd60b6818124dd3b7e22d89291262256448a889110f20424000805e9d9b117492a4e1ba26a24a270cd26100ae12347948929125625644ad88b7118e00dc03f914105721024783915d1e4e125492b8edf03223bd4209808d027e0c2470c8e1b1e563b3412082d3205a012a77ac1270572015c22e8ef5029a051c8148fa30a46025c13a83a302453c1e246803722820ae49308f291262245443c892f1276236c495895b118e24a44ac88b705c611747ec8ef508260f8c18482b3067a090413981e903d6086c7834fd98572117402f800304e53c9e815808d1e4d3b7e7ec808d1dbd40b607d83769e531174345902d011a3ca293cd027011a3c9293ac05724ea06047fa813b026649de850914f1f8549d60938057247a01fc8508013027601947fa927388d6047a938c45b23fd49be22e845b214e3fd4936c68b12522564448926b874e042a934c0f70099499e813812d1fe9499614c90a6a4bb065c922515d80ae45740cb925d1fb204dc77a515d824e499477a925d027e14a48ae8ecca4cb049c0a1814d026e051c8148fd9248a3e8a931c93b11b5498614c82971e5121ee470887aa4bf03dc06252598fde147424381610b62158c92c858ea4bb050c0968edea4b7256c48252598986137a92bc45d057249561d38274a4a714742ca52518a3a1fbc2d88594a49f1234921524d8b66121c0af851d0b2a158c2b387f524971da43ea524180aa4902924c1450a85491e02c9245812e459a921c057248300dc03f523f812e14a408f523d890e015c91dc15f00c940b622e902d24730a6434552378f061dfc2cc523588d6119c919c7830efe163a918c3670e8a185a44bc93b112d48be3f78594a45b1a2c915c597121548a6210842506ed489e234846f244b0cec19c8024a44743dc34548c9922a2322910d2212172167486052218b4616a4858521f887243bc1bb844d089e08b423b849b004a12c426e521d84d6486607d8050a413013c026839b01fd46860c3818b06ed45f6013805f21ee1a222cbc9151261164e2cb84730b2545de23a847d0b213ae606f84dc91a31dfc20388d090031dfc40043ab8f561f521a6c337069e0d341d5820d012e00925a1c79d0eee202c36087e4967f0cd405d8391069d2cee02c89ab866e26aa569d17d16762b3c4048ad2967720544108b4296672ccc5658b3b104a2cba582d209234245dc5824a4f9de204e480c49ef8b66159a47ec8fd08c926ae20283aa8f2b1df43ca498393064724008911d167e076c0ee804b1356015402b8eb900b23d3c8d883a7026e26d24d5d21703aa07740ed8059236210ac1b28feb135600640998fb1018603143b8834d042627bc0388103149d27be4f789dea42f015c8f24b3fa23a260c8e4847f08de2cfc3be92170ace487407b8fb10f2a1d8c90c921aa43b0044026521b80aa3c4290cc0591fd641c48318131097e26f290bd1c9002246f60eb804c967f44744c1907b167e2ad48de4b3fa23a260c83d8b3b160a203459f8ab5880210aa3ccc77d0f31260e8d88983156228b602c89e5874e3faa4c1d1c9236201544c181cd03a228b415689e5145a004400c804b0426030c7d88133136a0efc4d84983a39246c4240846f00aa00444c18a2d055a0acc55a81dd10ae1abc10a804a956b47244c191b108fe11bc02a856713ca) (ReplayFast.packedGroup 6 0x13dc5f748c780aa231c093812d027e3d4c9228f44918f015494783de8d9b05641d38f52888f01cc2a7855b0a9a043c02a859b088e1b340cb92ce8d9b04fc09681270532104c28e8055091a117491b86cd0f7a1a2c495895b12de20c43ef85990db64b348b3809d0136137a366cfcf248a4002223c0730a9e156c2a682e3085e043c209851d090e0154248848d118e49040b681970b0636cc4dd8bf717de120c22386cd17e936ce24380550b3612340b0855d1c321ef46e38ad11b66120c22386cd1b8538667e792912001043e249848d08ba116c81a90391eb60a643de868b1252256444888b70da249040b681971fb6043c428c00904ed1b6e02a914e8da3147402a83a3074e3f6c0cb86da8a9b01cc2a7855b00aa123c2d890310a9a04fc8a78fc68a9b123c2d890310826124c7c18e97092242fc1718e1902da4a54368851f0a9a152426d8bf717da2fbc42884e917f14a562d8885710aa0ffc2148361072e068c2708159181e2d3427b8c2e8da316c474b8e950b3612343688161252a212c5fb46d1a062121c02a848d1f8e4a447fc815913762fdc24186d125394a56243805525294a4693880ed11224a840e44e19891e124c7958f828ab7124c95d92c50b624a4494c8491258a16c494884130a3a0b8c246845d053238642ad527f825a3b822adc057085e4a242ad8127028604b409f8ee1248a3b3a2adc057118e0acc6788a33174a1b442ad8482918f433439087bd17ee15746e3454f80e6124c24782e308ba49fc21792bf00aa121c2a78f831f0e3d6c7c5851d0532104c3de868b125e24ec46d88c7024e04b409f85670ac63d4c7a28769012e1f543d58122918f123c2498f830a3a12447c48e271c56121c02a848d07be0e8c1d388c71ea54a3e1d183a71ea61b6e0ac81208a9f4afc243805505c610bc247848d08ba1b6c86090bd20621ef420a82990d1624a449789591276224446d924102da153c093812d027e4b047fc8fc70a46025c2b181230ed20eaa2a7c48f092242fc246845b07be0f8c19e928f0a463fe493881091f8e02440b080c90a9e2fea947c3a31d2e3a542438055074e3fe4463c15917f626ec0918563090602743b4928e8db74afc171842f118e40d4209827f0922432428e8487091a116c36d816d032e3ff409692c30f720e9c968c3df02164b2e87e88d6a58704b4243848d0ace05847e592ada4e2495e44c8915117e495c94e46db80aa165496186d90db62b2424148c78a3a4afc02a848d08ba0a64956929f0d1624ac497895b1276228c46388db248205b40cb92cb259f453c96652cb882612341ef83a7200200dc94e82b90612090402580e90b5e0722963c4911ffe49c47e652c380aa020a94fc487091a1ee43de8567024e05840ac8fcf253e4002956c299257e0154248848d08ba40e481b87bd0d1624a44ac8891255a05b40cb8fdb229e4b1a956c51d090e01542ca808300fe1b6c95652bf89264b1495d851d2522316494cc08d1e65316622e829918b238660b681971c321ef4949c68b1252256444892be9c33023479b4c598532104c171842f0922123422e92890b2a1f7c70c87bd0d1624ac4ad896f10624ad40db86d918b138662178e1921994a4602b845d206a40e477b82990f7a1a2c498891510f24a440938137028e3f6c92e8fa4a523017c0159020a4ff01cc2488493091e123493f8ea3217a3e1c864903524a2104c0b6819703363ff4096808d1e66121c92c92911f961ee4938889112b2235c13f8ef4a4ff01cc2488493091e123422e829925321a2c494892f12b224ec44888db25860154243927f1c56389c7c18f891eb614743f792510826163c0b680e324b23d1409f927107be3d4c1d181590246159c010809d0f9a4a4a93fc05508ba0a64345892912b22244247927f1d2a40c496787c72596049c096813f1ff23f1c29180970246459c20283aca597121c02a848d25954b3e2479031090e015424692c12597453c7e3924102da019493881591ff149fe243805508ba0a64345892f1276236c495895b118e24a44ac88910922123428e92c908264b2c3f792510b1e06740cb819b0f06496496683df074e391401b929d05720b4c18483770482012c1cf839709be217c21d927ea59b04b409f8f9aa5970154246914f1f9a490409f816d032e49c47ff52c98922123472b903724a205b40cb819b1fb64964963cfa5026649c2961c07309264b1496192baa58b123c95b52c380e60a6422e92990d164ad4494895911221234928816d032e4af495fc45b011a3b84096926aa57b3bdc7ed81371dbd4ad624892bca547023479a529980e61244249848f091a1ee495a848725324ad424380550f7201cc24782e3091a4afc8188413006e490494e806500ce10240ac82af0346329c9518ff8a583049c09685670a463fe295fc48705321244246851d2522159c093816102b23f3494f8ffea53338ac7c18f890a3a4a6295ad2b500e54af69598f34a56b124c95a92bb9d764ae60468f5aa56b1ee424792b5256f3cbc0469030a56b1244171848d256a3cd478d92ab0e1a115479852b585321244171848d2566494495581970e1a02348108fdb206604dc95352b3811a40da955c7ef25554ac62d58540a55f035c90452ad802e120a955c85d10b20e64214819d05aa165423e86e4a52349440cd9290910b256c44252a986da))) (q (ReplayFast.packedGroup 6 0x65c0ce816d04fe499c02b902b090e1b4417a8c41006e4a7403382d3055e0ddc130804b072e0e7c42f46d188ba0bcc20986d125924a8613a929990d62262815c7b9060e4a4417a808d20563b8292bd2670922123481b90c924ae049c096854f1ffd495e248924f032e3ffc0b6829900ae123495a914f24ae4b1a933c5b100e61ba4171848d1fba494413f92ab02da065c3dc90eda4ce43b293dc85d24f6217a94ac7bf0f82432a949d0b50df642e2948c8511fb5224e4ad8892a51f24ec43b5271a06a1f04817526da4da04ec0a28fdaa4db40bc0968ff6a4d72e1c92ec3950851496633386650b8e1872926c78b10c1491613f92450df621447fe5245a00220cc223523f905220ca917d1e12199486679986fb1e6d451681a86fb207143b68138ff508262142801d0a70df642aa7eed0a70dde42a22a7c0570a52065c2a74f558876120a77acef50276052c7a04ef59e8e04cc7aa4ee5866e43b2771cabf15aa204c5664909921224ec477454f8a9e047a76fcedf1e7204ec7724edf826e05348014ed7830249126e1c7c10d1536ce063816898b300dc0254befa4ee159a1d7c337080a0eba33dc67b07592d1e0ac8064926324c40a1812d028a3b8a498c931029a04ec76b49319df204dc7ee48db8efa4512448c337075d0eb60098125021f0cdc1d64073821e01cc2488493091e12345a38e2b1f063e247c388db030a06247a98891024e04dc099813b1d763d147c09259090e16cc28e85630ace1da426187d509be1fd42c748918926123c7c181851ea605b414c845d08b6224462c8f809123124c2478f8309223e244988055030a3d4c0b6829908ba121c0af89ef0f721a2c4948959112249c45f74931830a3d4c0c4816d053238ac246845d1d763b7c34587b90f7a1f047c58f810b6a1fbc28e858f12623e149538f7692631c3442e84df039a12ac2b248db80e612442498b471f12123c7c1810f091a236c09389311d7601546d98f810276052c7a9923f1e8924c60938137028e05347a98f45248e3e0246dc07309262d1c7c3829909223e242478f83021e123422e845b12623aec6d98f810f821a2c497893b11b624242a185450b36370c7a9921908223bd290cc1e302b612ec7a24dc380aa05442948121250a0e8c7c5841507bd36ce928924c92630a64171845d08b636cc7c087c10d1624bc498893b122a236c48488790a86017c2cd80271e8a03dc0f081e5029e104477a8f529b67123422e85b30a3a49449418f8b0f7a1a2c498891510f2017c013896b02ba3d125a3c10f00e6123c5a38db3249e06340c08ff9247a04ec8584db3821e2d1c039848f08ba116c927816d031a060485e8ff9247a09fc8588c598f8249b2620d02b1c892fd63c184de924b254c4924b4780ae043c039848f091a116c13f924f02da06340c08f2f1ff204dc01b8081057249824b5c1e303c20e5c215492b874609d2463c4ab0e9122de1cb804a82fb098490c410f80e6123c22e845b021e05f485890bd20621f040a28299116d21461d3844788b64b420bec073088e124c7c3810f02fa21440cb8ffd02da09fc81a90b5028a1234450c45d08b60e9c0858899122a22fc94e82b904e921462498f2b1f0d111e0be810f00e6124c22e845b0532111c4288f810f82051445b489f81ae10240cf485190a2065c44f812d028a3fda44fc851032e05b4209829908ba116c46388a10d1624bc49d88db12120f7c44f87e29143104c14c82e3091a116c3dc87bd0f8242e47fb87e3021622444ac8929118a228449590b30e1a4aac2cd81c901d200dc94e804b05720904184492b88ba44cc84148c78532124422e845b118e42da428c29900aa124c22e845b10a23cac7c088c78f8222de345892f1276242444fc5ab0a852146093812d027e05147fb923f1f8920ce1d390008fc70e9c7fb455b802a08722a6c0150435111e14c810f00e6124c22e845b205e3d6c3e0868b125224bc4ac893b112222dc46d8909088e05b40cb8fdb027649aa223c07309263d6c087902f02fa0154246854d088e0f7c1d183a71fb614a4092854f802601fa2a6c1270276052c7ed923f1f49111e0398491206e105481c87ef021e40bc246845b0a86166c2ca85291fb6117422d83a703672144086417d80e6123c95b810f00e6124c223817d011a3aea0bec0730926043c223929900e6043c249844708ba0a640be816d032e06cc3e0929283670234796417d80e612440878493088e4a8c14c80570a9a104c24782e3091a4a2416a82b3036605f421787d919ea1ef43e090b882fb201c3f7817d174a215c5d7417d82ce05ac0808529012e48dc2cc8125066e0eb439f879b09be03341b08429188233dc1fc87770fc605f44b58919113d06ce17184910926111c951848d25120acc16a82990a9a104c0d981670a5248bc62c454d8286051479641b3974a2dcc5d5842903660e5c5a34447891a117481a902f1eb60a643e080570d1600dc03f816d032e4af2087c54f0a9a17042a680730a9e156c02a859b0926043c20984471f0e1b34093812d027e3ff492e8fca8d9b124c7c38055091a49040b68197229e3ff49488fca888f01cc2a7855b0a9a0b8c217810f0826147402a859b0926117414c84471f161ef4345892b125e256c49d88a312de236c41988c70b061b3409f8befa29e3d12366c8c702da166c1ef81c90d9a) (q (ReplayFast.packedGroup 6 0x1b5c2674953804e43b23f4c3ed0fd1252e250928492931284941494784fa3c5a4a2c771228d24d602a914a923f14245b1491d8ef24362302c7790c09180e3bc8602888310d422047898eea1e223f3c7770fcd1f963bb87e486870cb41a1491b829e3b3248cc33724ed23a62509250916b23a445a486792a6219a470c9531239237e47088de9183238446048ad91c222b244dc8e111352236470888c91eb256c47a451b9232146a48ac945123d22064a28880921f257c4ae490192be246a46ec91511b921964a5886491ff252c47f48d392b2234a431c95910c523ee4ac893491f32564487472b92921caa47bc9470e55146e480851a88cb23e423248f591ee119246ac8fb08c9234e47a846486b323541ac486791a60d62007c867001d21a6434800e90cb2194007486390c6003a8f1c05900ae06828ebc15122ae11ac08f49858efa26125a1c3f7168546563c091eaa3231e048f74eb989623ae216ec77f05b9459e1ce91e28c97192c8ca514f8f024642586c8411619451602c9166a2771dfc89d513d8efa44f2461c77d118544fe3c0913e96df1e045b7412180b2048208ec0590239048e02c8122824b016409244518872114203ec05700f943a602b90e8810b015c04247fd8efe1ff25aec38516b90ec619b83b0900b1dfc40247ff8efe1ffa08fc059023d12d621d84b480d30154034406380aa018a3cbc77d0f2d1e4e3be87928f231df43c848038efe200a04fc33b013d0d3e19a834e8c331e0430c50e18f02438230ec7810c3918563c08614a1bb1e0486e46178f02185a30dc7810c35113e21c844e889710e422545cf887a173a0f9c33903e501fe02b807e80cf015403350db8f06436a26dc78309b5138e3c184e289bb1e0c26e44e18f061382040c4a501011cee39d923096db21148eb49ff87d627fa49dc65916d924e6364857d1272244e49d8912a1db04c404991fd00bd400e309823e9fbb0ddc07c8fd9868a030a7d1c49d09050eb629083ac9e57060c0bf837691132224947805e9daf03f4132804a914303dc62c826504aa468445081de9d9b015c76b4e9788ce11cc2b14e4785920dda49ec915127938663f086c898830b4437148a1a342015c20e831106ee00fc03e44df81ee137a428c4230a9f00e42a746cd883a0b3c193454f80760dda26fc0c50026012a22dd1530d11020e134805280f31f042a1406180e6018403c9003091e42f437d90c080f301cc030827f091a01e404184df091e493c0b681811fea153c93a83a708b60bcc223454f80e6018403c808309be123c92781811fea12340b6827f1e4a04dc45044df84fe493c0b681811ff2137c91e90b102762144179845b88b6498226fcff904fe3cbc09b830710a1020e03c806100e60194374848d0f72153c2db808109be123c8538e871d121be404190a489bf02043748e951d2e42f437c90bb0107020c0c581872515020602b804105a60202041c057010601fc16982d5007e4a2a03cc07300c2019413f848d09be153c366848f206242c485e8413028a1be485d92c51e5605b4428929d032206542478e971d2a0b4c03c837704d6013a428c8511ff12d1e3b387da920b10a445fc38d072e030a3f1c38f01851b362a7806504fe123422d90a3204e429c7438e892142168420986f9028a150c852890512b6228c0468f25248205b40e480e9006e4a74025840905a609ac876867b83220dda2a7d28d091e42c43e090bc89bf493c0b6806104fe015c2a7848f20624b148a784871f8e137c5a38ff889bf04fc26f454fa49e05b413f805724f2453c2438fa31f86137c5a38ff489bf123495643ad8a3e1d22032cfd9091e124485f4061891a499402b8073091a01948a28061024e050c096813f028a153c90c8f9b229e4a4a030c07300ca400c248922f04fe451420982e3085e015c24683ad09be1f6467a8bfb15a20bd418282b31a7232a403082d305aa1b342948197090619ec03f46cd85c633d415782b3091a3104653924104c235ec0cd837710661bec75144dfa28a123426f854f02b222fa26fc48d0826023490c924102da49121d6c07300ca400c248922f228a015c24692952526147472386cd032e020c03f8599246e0b5401f84df0e7e0eb2366c48d252a4a4c13f841300ae023490c914f0fc6166c36686fb1c3205b492047e38a3a12342ca816d0fc5391e94a92930a3a09fc8a2848d248605b40cb85870fc622fe04692188fc71ee494f92c31ff9019624680650fc6049c2a7926c8fc712340398fdd04fe019492b816d033a065c0cd926b0b36499c20988bf0fc60bd4620929d05a6391a45fc45b24e20e9c0858899122a22fc17a8ecca4e33fdc3e08ffca4cf49c4933526ba4ae066c0cb819d02da123403986e91fba09fc03282e325561ee493384130fc60bd4620929d05a616ac723c037082609fc22d85431216241448a895b11ba228c1ef81c901d2012c1d38ffd1c8e1be41bb826b1ff51f8e7fb87e3088d499e22d92911fb60bcc93052579e5601cc13f806505c60acc927819d032e059c183830524d62e927eec06500e63f7424890b7206e43240a2841305321f0495a8f2b02da065c4288ffe8da309ac1bb406580ae123492b9251032e1b44093902b090e0192815d02b028649fa815cef7026e3f6a368c5b1091a147492b87ef0b1e1e0c17180730dd24aac3dc92510336) (ReplayFast.packedGroup 6 0x1074211932b0a9e025498054258912455a962d2c5023d508e33682768cff19fc2205421824645149f68566a83f013402780d712b95076185804ea5574aac94e539189124e42a0dc4a52539506601b922ea82f086c10e865523251ae639787948d631ac423686b8a82b14a40905413804a489411a8376a31f463c20d51238e821cdc11d91228f4f1e9c3d48482a8230fdc3f2540f8c462472a06c2d503164a22a05c2bd04e9502601e8b62a80f121c0af8562a80b0fec448540383b610b2982c043260950063ce87e4a7ff20dc20586d905b94ff63b58b3ea7f7044c1d753f98ce61ad29fbc7a510013c1e2888f06a7eb14742508482a7e7103440253dd82a24f729f8c15900d14fbe46989290d1545de23a91770b1e10343ff48cb9166232a9cad395246d4fb62028918a7d711f435953e982a6148c2b153e788fa158a9f2c5b125a14f8e0b08068a7c314a40aa9236a7bf057c9a053dd830a0782968c4a125a14f6e232912d0a7d4f660a78185246d4f5e3be865ea65b1ae435987a726594f5612f82a706514f4e14381eb00be219443a53d1a57a14449c653cf8f9e16dc2b3847d0d5d4f362138328915b22b449953cb8f9e15829e4c919024908060f58200a78f183c1bb53c5893611329e1c529034d4f0633986e4a75b1dbc9d65265a4ca2352973d2e702194efe98f857aa77b0a5433592a727154ede33688fd113623049db538385064e0a98ec49126394eee72393b9833601fa9dbd39f02114ed63368283254e1a229d9c4a300fd4ec601885db08814ebe0aa9156a75b08648bf53aba482102494e53a989460674920520989b248229d3c2bb274b19b413953a382ca455a9d0c263043d1b5e24f803d0dad4e7e0048272a73b121c0ac9156a7370dfc3c453998ace158c3b487a70e914d76049935ca72f1ec420387fea72b101409153938946065c92053918552019a9c7c2c321f14e368968464a60f224c98352afa55e0132958c4b925614e2e2ed910ca70f00dc723895d270d4e261bb938781f631629c2c0e309c14436335910c8da3096436853838cda44da9c0c51926ff125446946d788961b5c2264e4780fe391c8a0537d87220d3a9bdc0ad26f32234486537785a60b541bb537589864cba9b9c03724794dc60cd819d06ed391e2048e46a6df00dc882536d89622fd29b5c16d00fd4b862d092e0a6d3055c9b3c09702454d9624181230f66043a9b1c4d509694d861088024a6bf0d740d1535d82e24d6e28c8108a6b319c41395357894a01fa33dc1950cf54d5620387b1021d4d4e07d854ea6a3005410f48af90e222bc12646498dca1924373534388724d0a9a7c0f306ed4d360238376a697024c0565349890a1f442628568a24301648905347a6321d225b1c49d16c54d1624482ab00d14d0e3398fa2a68312241548068a67f45ac43b533d910e225299dc28700bd4c6e3b2931aa67305e44a9495992b2048a99bc0c30ee2031299ac18d0946490a999c4a50102468492153318b6e159a917c4a5245d4cbe33b932d8cea1d22995c0c3018a1dc48bf53298ede0d4a993c21b043a17cc1a75325850e4a1633881eb2509449624284830ace19dc8925323875a1d2433b8482a28f015c25287070ce617bc8a353218c762e6a98fc8f512214c7633888f4a6370e4c3ca5319813212d28a3d14726254c5e0c08084a62b14ac3a45313890a1abc7aac7d10f920eb47aa8748a6230604947530f880624628ffc13123fd4bae33982a725d54c36435888aa61705b4984c4a524814c1e488857aa60b127c8a05303806e072c0c581872603257402552ff8f961d2297ec48525f71f3c35751ef854e47ba97cc80510b94bde20387b11009479e2f691e6a5eb171c30b52f3906a1f5a978c46708ea1aca977c07f007e0dda976c4ab09b94bae38586b2a5d31c542fc52e7912e1192972c6730e0e1aca971c513021947be385825d06461b3419482cb21fe47ba970c5110a8143fe07e90fea5bf136407352bd8a224af296ec7871bad4b6e38a85ef0d654b663b487d6a5af0a9403152d5807a4b4e131804aa52b00bc94a52d18fde163a967c093026a0422964c377258f03740708024a58b060c091810f12321cfc39792c3899615a287cc07721f209ca33fc67f0a894b06009804ca57f07ac13952bd8b3a1502890c4a122414ade01e8024a3fb22e433682bb23fa23d295ac1e5255b03a405652ab88ce455a953c8d312514a4e9498272a53f153c02552958d12454c93a5293918223f2948c2b50651451e0f89146a51f053c91b528d8e7e2fd2945c269064d4a161618272a50707bc012527f8a26042a93cc4270e220c9a93bc149004e017a86cc14f21b1252e294894aa4eb12fc220527180120802935c7ef10b9499e07a895ca4cb24f43635257a1fa144c92b8108a4c3144446952578016234a928c0930219493e01e923ca48b0974194523d84ba012a91bc097023d214620e8850a46303dc025522f85a245028f5c95d23d5486628c8952a3fb003413951ef90a2012a07cc0f101f20dda8f5c37705960c9a8a5c49d0895451e2f486070b9d44e615e8cce8aef15dc46950ed893e010c04250d9812e0312306c60d047d3b3633682bb04e92fbe33582bf0d912d8e305844c92bf001403b495d84aa09941bb495b893e010c03f4959866e2fba3eec0590fb91b5e01b9138899f)))) (q (q (ReplayFast.packedGroup 6 0x15c7ac8ec302623d2a77ac05900ae16dc77a551b80aa0c6415882132a3554be02a830f056554aea95952f1d8154c602a82b304ba0ad2a97cac129f62a141d9952d954647b41e58b1eaa573b040089511064e012c56081d9138e549c1db8aa2aa4f0164a79551f80aa0ad2760c01b14765434a8f8ec1043a53f48bd81dd06513b0651d805500ae549c4f9952b03b6479476089c6aa5728eca86951f243654ac192521b80aa015ca27828f243554aea8f8ac1162a28eca8681ab00ae08bca978b232a622c44a9682e10d7654ac1bd838507062a1458d89910ca61d948a15531890211dc02b85ff0dc20b84a96c4032a5954be51d8ac1119e54b61da8aa2aa4f28ec0ea81cf2a4e2b02a95c05907da206420d88e312c61f943cd87a111222a8aa8fca3b2a1a015402b951f289e0a3c78855298816200aa8fd51d158228eca8f81d92a4d547e560951f13e6073ca93c3cd138d54961378aa2aa47203ca90c79d0fcd547e560816d03be5484a8f83cf0fb22c7aa8fc55d2a3d5486425951f879e2c7aa8ec31d1476543402a801b00ae0874a7e917b03ae074418a89c713e63b06531805d00e23b02a8dd51700aa006ca8cc2b30441545e02a917b056228eaa8ac05705c60bc416d8a62a42f0bd41838305242d544e20186e4aa230154159550f80364c6c367821eaa1b0ba417d82f9242f298c5609217142d2ac63af918494ef29dc54a49df82f2277a53bca7707962ac287ad13521fa09d4138846300120432538c96d11ce106a529d0f5040525d65998ad312ea294c5388a6ca3bb016402b81a108fe11dc0e2884f1076163a59bcb3723b94fe638593f8aa171e842ba87e6aa0b1d94a82550987fe10b20dcc1ab23c606e28c7c381231e091aa83c393069d54161c98796aa070e4c3b2917eaa03498c43b54ff890211bc15386b4a3a7474c4e854fd8022012aa7dc48108de01541c78213055a0ad48bf83190ede1dac35754f9994e0ec41ae872f22fd53de3b880c1235553d64588246a9e7100c65354e980b201540b181d929d153c60ec8560a9df21dca76c28b00bd53ae147805ea9d305a405d847f08de0e441a793fd0ee21582a73c76b069d2b9ea7385390a762b9aa73c9bd0a6e2752a72c66d2445538e21c843b129d53861cc883d1569537e0c0815123ae455c009846700fd510e204804d009e510c95780fb045e0ddaa6ec04f28861b42a6dc7f3031e1652a6cc8db0d9e014a87dc179240a43eca2554d78a260e9ca539299281553561b882d8a9a70e6c1bb54d191b6012a418c4150f7e20c2a67c1eb223d53360218024a99711ec37354ad882a52b2a05c671281553261c8834aa98f00f402754c5806e4aac0e5807ca987041c0d883daa98311ec0124f2185163c82947c097251e14ac8a294bfa66e131c06254bd802a17f422654bb8d8e24fe460893ea97300f422654b78b8e1852a5acdd703b2301aa59c86b264952c62338066a95f00dc1328255234201f2a56c7bf07bd117e22f800b08c2529c1d394ab913252a64358276a94f0e9c09d810ca94b026c0bf811ea9470e3c1a54b6380862d8aa50c25303de086aa4fc09501e6031aa4ec5f30bd61d2249cc07f228205b415c8938a937073c4ad53eb88d64faaa4cc7c10cd6488aa4bc387048918162e28604a5cb17bc24482ab25c95256336828d074e119446a889710d604340049422a92705142d0851100f15246242847d0d2615a2a47c3fd05b1523607184dca91717bc35854898302256aa43c52909aa027425a5485831a256aa41c25b06514f2e28e85b12795520624293caa69b01149a6547f92921872a3ec01f018d51ee2009474a8f3232c1a14fa388723e8a5a4c341169151de021849f08952fce5f6843f17e551d61cb842c929f036c5fa49019202253aa39c1f903f60f8aa38c123023e1014087546f818e51b600f821e9f274d440254f7b8aaa1da43e94f678b0e10344014f639ef63d8c7b385d51ed13dee7bd85d90bb63e4a7bdcf7b0bae3de29e2cbf5278a1372a35c7750716033c433546989ba247aa33c3cd07a60f046ab4ec1851a3b02670cce128ca2e841d98ba4a8cb33841db83bd19b14fe615393f8a49b024c01391fb821a47ec02f4ce19746335c1e48ce099d31f349264cdfa8ca33d466f83b319d15196a328ce1077e3362a32c3b90796335aa28c0bf28a10b1e11582c6a8c7036406a8024a8c3387c0448e2aa8bf5164737420584860d04102545d8e124fe2a2dd1f500bd516670e80891c4d515e43c805ea8ab179c1d6545381be0092a28c77106a1513e799944da0ee02247c35049852e0a74824544b806a124c03b544981123ddaa23d08502f23dda5eacbd517c20efc60e54458d022eca9cdc7532735379e4a88940997318c461446458c5619043228cb896d31e043bf86e0923f2da448f8de709e213ac6eb4de79ba613f46f3491f8a06247c27b8dd08ad715aca2286450c6e32d2a22c56b197a18fc700456b8c82191c31d8cb2821304e428981088acb1594235856aa887038406b804ca7f71eac9fd5113809a013c1179112a883048c9f6811ea87f1f842be5223a446017aa1ec153228950ee29481850b2150e68969436a59f144c967543789764af2a1ac9090a89237e46f890ca867226c4865431874e23f44608274a85f21cc02f542d81ee50ae01b804ca85305fc980542781ee) (q (ReplayFast.packedGroup 6 0xd4007534b810e394c2298e8525cf00f49345283858609e2939c2872525499e25b90d8a48f036c26b94bea47f00ac198832d0bb2486e14e8202a1b303dc86c4b0196021b8290bc183083a078a90ac5ed0e91483e2e3864d21b947b604b8123246e101407b94a5260145ae7948874801f0ccc198843523da45ac00751ed86660cb425f80b0a3c7055c92351d1824e455a8e7c2952715472e8e5804d24ce013a8e5c03b007243fc4ae8052a3931694269848f0af5471607b923ca36f12f49d8518388120b628bdc39f0f2944760c586d0a21300dc8ab92ab08ce510c9204f6988e601fa7acd11b1e9b22a445d4f3f892a499276cc4b925793b0e24285629d8302dc0124eb78a96120a5b5c5110a852cee2418b23887649ca58fc12926b92c6e15586b6962b04a49a54b11886e144424788d295f7161c4004aef8a524f6256ec51126fd2b060e8947495470e9c33892e6950b025c08e4a718872011c9414a6380b201544984a3b8ee202fc9be4a29817653a250bc22b0d7e24724ffc74f0c7a27ce1c48788938f102417048cf8d761f921a8c3f32a150ac6240847700ae485416d41a5890211bc02c81a50562233c58d89f315820d444e38aa3194e0ec48b1835d0e5e1abc3898796938f271c384951514590d464678b1b05620694240846f00aa006c98d83510d5e1acc4c682ad073a087a4f9c8cf16360694240846f0ef61abc4298350919f0694240846f13fe1abc58f82b1119e28ec5608a291546015c88e89f30e261c2442b82db15f6298c1768ec3142d27ce02c8057085610041ff83fd164627cc531880900e20e9c7ac4a3b94520ee45514a29a362549c56082f114c5233e58f848108de1abc02c805713062b04410907b0e261c2451682db1546298c4678b3b194e0ec459189f306d61cf403886171eea1b0c58849ff8562069402c9163154627fc3518a3b2a1a28b24ffc05922c62a8c4e3cb15242e28b21a8c351113f196c36743518022013a158c1a5090211bc15883510d6e006c10e8a3b00b2458c551889f158226441dd8a84913f01648b18aa3076a28ea1a8c1a5090211bc02c82a706a21abc58f831b15820ee41e58aa329f22a121a8c1a5054e1a8c8f68aa306a22b043bd8b1b13222a141de89c7239e227c3e78427239526461c687e8913f2c5402c923f15f51fa63b5917e8ef721241cc898c86a3069415391ed15460ecc542876b2a062c6c1d983b7150a271c1a993fd018226442818adc85630694240846f05621acc35b8a3b0626298c02c91632a490ac60d2848108de016418b831915821abca7d9163150a0ecc55141af8aba170a0d2c351034a1dec5608eb713fe0b8c1588351034a06bc542877b15820dec514830b0632227c5318b1513e60fa48f18aef0ada2c8c3bb881914e21fa2514c055003608845148eee913f0c2c5318071113e54b2514c01b1476088476049ff86a206943bd8ac123920bc45319217162a06bca97801b14760884a86917a856306943bd8ac100aa07d44ff82b12a2e0bec51d49ff834a09a40fa805513fe28a2577c05900ae478c8c1840d238a2bbc0cf8afb16d613c44c84eb7836a07040e381bd13e6264457d89c723c6483c06b858301fe2bbc05e84e715b928a615a8a3a93ff0a1c14480551e7e22c622c90888ef7015c8f28a6300aa46c4551877b062e0aca0d7c057035e2b048f291b114c62a8ca7d877b84de28ea122c0bb01fd06bea7d81af1475071605d8162835f0f3c1da8b1f23da2a8a0d2c351034a06bc560877b13e627fc51481a5035e2b040e28b1f036a285c1c0830100aa0ad40fa83b91546233ca938b2314c6203c113841b11ca22c412241c5a3da2a8ca7e93fd038928a61a88a288ef701541a881a5003606bc560877b236d28a602a81a5003646da3bdd20f16762a8ca7e80d701fe02ec0e2c3b7138d06be50b805900aa006c02b951f03ea087c8d882b315460b8c186832f14c6089c1f781af13e607141ff819f15de033406b877b13220e1c8849496835f46c45518071113e06bc0db81ad23a2264244fc05900ae0e9c7a641a5942e016400d8057043a53f444f8a29034a27ca514ca3b00b2015402b8a291ed23bbc75b816f1db128a651d8a29050e54740db81ad23a32bec4e380bb23a1227e51d950d003608748bd94fd15820c7c90d889f13e606d4143951d80aa546e1448efc913f016402b889ea43728ec00d821d2a563da602b8ec1010e0a3c7b44ec1851e404a1a8c05506a23b041594ec38a0a13e458d8a1f15b93b067608afb00360044761825d247a087c07e80f7069e1dc4a994ec3aa3e0d467608afb2436546c51d8ec315825474a7e80fd01ee54c4a2883512a672b743b284fb163554c6a988a3aaa3b2bec56082652a3a54c61e38a84aa57015478482891e655476008804d09f2514456e551b8036544612e821ca43728eca86921a9d87015402b911d1d8628eca88828d289d544651d8ec115f60164a8e8427162a46c455183c310662c7c414898d16353b0e0088ec313e60744a8d4ec380b2004402b9511061a0c5c531804b236201c40eb8aa31ea6040c4e34ec180223b0476181dd2a3754c40254f4b8aba1f6277ac75f0f213b0e7608ac12a5654bc53182f12a36004402581d303b203dc4f989c700e20f245428ef526362c6c761881510422c8c58f87a50ed61f52761c05900aa) (ReplayFast.packedGroup 6 0x386c95f554184fe04b41d3940b2532218aa9fc5970d1915ee0b885190af548b6a4987c1245954f60969494a5c30504970553b812e055406252e1897e4b82a9cc52302414efe28885a1277d2d8e5b18adca5df14a497755358bb60a543444b63893e010c226860f16c6460e4ad918326092b76a9a848d08ce127c25184a52a664a6c8848241086a2b7422a906f214e428c37c85d5276a14642888e6d9fea05648504add80ce09ec21a90752066430c85d90c50cda0af43778add118a104c1844adda18a2b747368159216554d636b9534aa6f11647985535aa6254ce79884551e4954c601b924128864a7289bc28903d619b489b88ad223554be36388fb12514da62919368a4c3019493090a2aa5b050c0a38fa4aa57015c01b9224aa4b088c8e68328aa47096c1a28222aa3f050c0a6902eaa3b05ac9778166aa2f00ac09c9515277344bc02f403f807e4ee2a8ac5130272150aa87c46b08fa1ad2a86c7810f06010c228550b83020482a48c4850d62524435b5501829a051c7d354fb8956131aa76c02b026e0e9ca76805ea9df0b340c5807ca9d34dfc02954db8846099c1944e39897212f471c54d781ee31629e9d37f260a0b34164895b093e10e401b805728a2316491280fb270e38649ddc78108a14dfe98282cd12b6127ca0c803704d20994226844b0e76038c8775359887200dc02b9323a44a1b5a8fdc1eb26b1445e24293229d1b1214357847d0ac10f7623383dc9cdb43147fd86712701398614390569ca714644694e438a2219c49bf4e338e2a522a712c5130a223fe2444c4a3006e4eea431c51902e2042a199c037222d0cc619d83370245043606e80d70185003e0078e250662043471994da821b0cc4086827b066600ac21a8e6d054e398443188891c8604dc02f93d310f200cc43591fa90c700ac72981432832017c752887910d601ba198c331011a53ec7294331821a09ec1998331005610d47368e8d029a017c43c887310d6218c01991fba45e01bc7524e93894639ce0cb807e821b003c71294d729d238cc0864e3f80be54041ed4e3386660cbc0158297266a3a4c4448e43026e14648fd488986660cb4015891b1c6612f40a38889016138c60a98181228a09e6009807e821b09e4a7494d706660cbc01593351ce638c471f81370a3253bc0864e31a66a39cc08081530a4606048a28e31294a04844ad9243013a051c25284e325ee0a2c5b98ba90af22ed2a6bd4e929f6535aa7ec261009553ee0158e8d029a0a5c99a805f1d2621dc8968ed8a9df225ca7754f98502017aa74d4d729b7023472954d784f239b298ac52d2629529e235847d0d6d38c671f93111c610636251818d25115196011821aa8af16e40f153d797ea16629b9c4a301094bbe04b8124a47f0fec48c50298ede45fa742c72f0e7a17e272fce1908a1391e8d092ee9c331e0c07183769c231e049eb4279801e3894015941904f21c547528e990516397c45d886b115221e491f805f1cc2051c0a1902926e50cae24a8e1884f3519413c849f1d3211547424279865609e47088e4684f300dc8a082b928320cbc198802b1d4a394c33882790516050c43594569c8f00dc03f8187228210244ae8e4708460ca2a4cc7670bf15196197832d04d20ca420894650516397c45e926307b6053409b814702863a347218e331236394aa33c77d123d5196a0c8ea4a8a303cc62c540d81ae03fa923c0df248d4a3e0a7928ea8070a8ca4c4205805a08129e9c02927a547f614191fca7c709fca6b53d5a8ce519299cc51926714936098924ca79f12149e74bef8dde2fba9c5c2a727154b7e28994a6a5b744f4a8752838b6a536a22fc00d08bd49d638a93d4a4370e34a014045808a4b7a8f6c2a725b53b361418ecca2cf00bc93a4ac187fe2b0250bc621142d3ae61f695229d5f1294a06494b830a252a745c48727c5399e42389849c9f0e44a284e4d81b647da71ec7831d71383e3b0916687bb11d435a406f865e0cc4036c67104ed003e00780891cd9003e90d806d005610d4199832b06620f7413d82a7001e399c726887910d2017c0198087024e051c7198e9900de48fc71e8e0f1c9e148c8f64e4d80da22ac4358e4d1d4a397e33892829c9b12143398e4d247e38f47578e5e9c9b39347458eaf80b2148c7d14e67a436115474c400f801e3abc733806f247d0f7690d802b086a0ccc19894e9090a021ca7c825d05160f747528671250622ec435886510f200cc02f923d028e40a671980f71ca50f761978331065a1c2c9fc832306521ee415c841104e240a41ee54f99d320a2c037923f1cc153b643c86712951486e90d8269298e3a129c5c2690e2a17bc10e86b10f9e00549c58050a43700ac21a8333066200d4431886510e622ec90d827b054e017c0438127028e38cc38a832b065e0cc47088e5304e2509c15c928aa43700ac21a8333066200d443288bb10c6229ca74848524354a0e1978331051609da90dc32f0662486c334867325063a9290dc71506620cb435992db0ba2486c73054e9801e3a32036c137005610d4036887329d901b6199832f066243f4431806d020d52fe29181530acd525e0e9943ca7b312f4058538b930a199a9aec3fd05bd4d2e399879480df00ac21a8333065e0cc4453913510c601bc138400fa696003c01e808908b239b488b8e98801f00ac7198e850292))) (q (ReplayFast.packedGroup 6 0xd1cb02c4591f0957ce12e804f007a122aad6c77d0efe217aad1c1471f914a4694881e6ab3342ec4a58ffaa30f1b348c3529181ae078a674c67d05691b7e9d884b9236e3f121a3c347084e1c64134867d00b64a422f4d135264914d647888eb11e6165c469887b0d1a14d402f43478e32109c015825f068e16dc674928b248a013c940911922e2531c15c827b00260d3c10f85d10bd21b7c1b7836508061024ad146df807600ac36f805f10ea23b422084532b310d1e12f8719084e00ac945924500a6013c88c94c7057209ec07b801300760d1c170836f06ca100c20492590f164df410f85e92b474424aa395e0a2134c54092448b88a63dfa1a3c05b0cfa1c64245825f009e00ec02980f701ea03a4213924504f64a2c88c928100560b3c1a387c1029a017c43c88750b2e221cad185d12212384471a83769d23119c2c846df824e051c0f38e351c6e43fa36ec91926aa21721a3ce8f1d2243fc025929f0022005c3c783a1068e086436e865f10b61b7c3d387daa2e303dc8b85403829a500a0cdc19b064d551e1d3813721ea50ba3bbc043089519fe2318877225a21d4476867e8d8b1ddc3bc86c49e7f055caa34add92b6061cad646d795ba39bc22986d720dd2b7679f8add285711648614add95ba581479f942b1d463a8499a960f21921294999924304d605b40c094d72be5583e56e8f3f2c0a50ac82c8293266a583c22990a712b605b40c095f2ac1f4cd485e849520b23a8c750843529ae03dc135825923424a3c7fe85192b795606ab784db0e6612acac0538182624e04a174f3f95ba0a6cb029335006e3cfcb0784a5248605b40c0845308b249a4b0894092c273f247fd9219217558467e195e12432428ab07d42b053600dc22992692bbe413c8548fc3221a454c8db542b88a61164a15560d828e3f3279fd605266a00dc21a85d50bb6114ca15904f2c12415424f930512b6113482d82b9030217fc33586ef1e7e3f9ab05c14700bd56b601b95a9266a10e4a86952b2b5950ae99a80372b5250acaf880f51d3e3a6cad690a4ac13415ca04904eac0f23b48db4c7d8b4a31f2b02cadd011a395422986d7204d580e22c903328125806229902696d716845b555ff874e43d2929c5b324a557f601b95a9266544ce33586eb226557ee7188feaabf3054ca9c55f782a6148ca8555f582921eec91151098ba210fc884821eabe742f47e590591ffa0a4c90c466f8cde4312af8c037220157be37786f9218957b621e81f1004957ae19a80c6abd3176c2ea9056abcf398c73286d08cdf115485445178cde145c4694c238c7a308aaf2c7670bf5578e4b087e4abb30e341bb532383de07c430e4add80ae00dc9918add292b114c8374add95ba5764a6f94952bc3114c7fa5495abc248ec21a84532929578675086d72ab13cfe28c8f3eabbf010caef5495a92a4282aefc49f089a5776982823b2305576e25b93b0abb3387422986d71e49575e25295d58302490aa4ac51302765252ae9c099098d57462d9851d129152560309494a8170e9ca0555cf806e01f2ae6c0092525572e9aa85948dbb1b6436e865ea64710e499152cfab8a50cc96755c9a4561a3aae3c16d12b5571628984bf026a1502ae1c7830efe164aae0c2990f821a3aadfc213019556f615e867103d64a4aaddc49f089a256c307818b030e56e636890ff00a523d647a8936ab6f473410f55b58f8204ec2a155b390760b72ad8c181287956be51d834f0ed61592ad6c0570872127c982895b03164684a09823b2b5738f422855a981fa53f2ad3c22f04d956961fe842aab4719b43464075868201d2ad0d1530d19567e3e0853eab3b105481c559b812604cc0565599897a3f0aacbc66b0922234a58ac4bd1629565642b842eab2743f496f559185321f049f7558f8802200aac6c8df07c5562e0aa8062ab1319b458855878f660ec2ac2c1710a3215f2ac1c61308a1218e09683a710c54d9e0f885cea47319b491c468b8cd61a2a98fc15526cd3f6607d8fd88af7146498f857aab0345fca4f54d586da5352abfc3ff08512a8e28c8aa2a5434a84083409b81360092abec4672aed46b68d68788aaf70cd419c821eaaf3084ca515577855e019a8e8c48723a155d60798095018955ce1b581a2aacf0984129837683370ae4ab6417d833605f4ab34c7d89a615ea173c2f705ce31f2ab8c0d706ed55be079809501cd55b63368289257d55aeaa988f0aad3144c09d9494aacf51440d153c7a43a4f1c226556388060b620cdc0370336558a0bec03702fa19eaaa2c2612a89559600f821aaac705f41bb556185aa43b2a86c49f2a192b7656e87810f0600dc22784531d11554e14a85970cda554caad555f8532370a13cc4a3032e09e4092555d9c7a0092aadc2832215556622990a6aaaf3a1c22a8e9aaaab114c792555390d622ac10082ef257d39b62898e6c95bb2b7402b8037244a10e4aa8c4531d0d553e33682012a9b22b434655438156221c46c53ef8cd61bbc9f75145801202c2736c12f0a812d8e06b809b22892b765b18add08a639b2739c4a3006e39caa98c2950cda550a9dec4352779498658891cf9206524a884c33d016539b621a906f1e4a429c94d91092a62098c24684a3094a413c85190a9239e19ac4948e5324c239b2aa5c09b0249550eaa19534aa930564aa3c5230ad155161a2821aaa87) (q (ReplayFast.packedGroup 6 0x417e33881eb24e50cce199937f210d04f609e803720be510c957413da6fe5a14782828502795a1e44d8916ad0b4dfc82682870279495e92b8902ad0748647fa567180960d7ca06413da6fe04f4826565d8bfe1132a5dc671297647ea09ed37f2ce23c6c8108fb9027a5a0c98282b92cb95a0e9bf833321024dfcb40c457210d59fe144828f1e0959f651581fb147945f62eb917ca98b43fc16494c4acf700b409f8341015559e606d84e0acef07ac03656758b8237dab39c51902660e9ca55c1eb0ce20a14a559250ace352c4765802d1e0952c601480271f55294e0a3834114a6017a100c289040152be12a8265006e53bc1b48375295e391c18594b0820f4a64083537f806e013c134937f2c2159be8618455214d5076251803ea55f00dc03f8467283a019a82fc037255e01f2794c0310512417a70acf291175384e70a8e1306ed526621e846908f61ad4a4c86b28afb224c488857c8af7134c2bd566d91da1102101c341040559ae25c8ed0acd353240295667825a3beaa28cd0b18e618c468751b98e6646e27cec137029a3e729c4d4512711599681487e90d61598e264891eacc303cc026565f8482014a8bec2a10cd61bac8be565d80be596e88191faacb316b4858518b8e6e462ab2bc3cb17650c7e15a831e97532eac5b98573175159562918162aca70d1c71a5651872e03fab27c12502d139867308455050e413a7aec14d02863d7204cc4c301320312b26c05f2a8e0e9c43c887300e221ac87e810b820e042c004964b88c609dab24c07124fd591e09b81431fc54f0e9e1812284a3096c1288376ac8b017cb21d103250959061b8835f01fd4afe15c9135257d58fe0438fa4aa4b0a9ca92563da82608e41bb55258e2a097c2f795251c6558e61af9638ac77021c819563986ba0b829a4c75f0fad1f763ee811ea68f12149a485690f924d1ab1bd57501920cec1bb563586e60b82b19c1eb29d958c601593b9829a4ee4b17c7bf1e0d58b60b88f52ac57064c1bb4deb8b461f846f5562988fa15a27e9c0f71fa6509ab13c7bf0a8d589604b9623829e030ab10c0f700a5583e079929eac1b0a1c80956078f8a1d2239cc739098d57ce38a92f0a87f126428c8179287d4d4e027935300a557ae1cf80feabb34c6c3ca8761043d568e1bb91f5064e53a620086e4a9b309a4a6351f5859647d2a2dc33b2bd550be3c0877d0cc94fb619a8339043547d61678376a30f048c04e8748a2e726343ca87630ad13cfe8f1936927da3cfa885c3352bb114ce0f594228983211c98d4005800a13042999610a157256c855505f8bb655b4686cf4d04012d5e0a681371fed23de297848291e7390c3d1c14d285d1c6eaa38e448d8b053c5ab4533806e53bca0c849f2a1a4c14a74844d05921cec87f451b900e343437b90c489830ccc00244a988a6428a22dc5db0baa417a1a3d27723ea459a075c49711a501be3dd8346800b01bc00296170e1e097ca0486cd08a63a1c74491ca80df03ac03795e903da116c22c90c688b7584401e9269051e00ac22d86f71f9223cc8db445bac2200f4934828f0056116c02f88790b2e442a22dc4592b4507b622c905680df001438794090106446413486cd01ea03f42298e871d120ddc2a791870c190016002806f2c2e586c082c453215101be0029617000a03ac38d86ed01d6001438d95f3093219ac147802b086a116c2e88689125224b4499913511f6234c476887b0d8a110402f84a90a660b0c03793a504ea0cac0f687a3020a146c47b84c12c1d1c6eb0d85e988a642aa22dc00504be57cc24c866b051e03ac16187bd22e624a489a88fb274a1b1c0f485ff0dbe198a002c00520b61164a2d90c4800b10d401580eb051e5364002867d00b6116c15a871a88b719ac14780eb08b617a434486ed250a19fc45d96071f9d17a62f4892888b719ac7c596210dda116a002c66b1eca417424c86ed05861a24494893310fa44d447d88d310f64e9413a832b00be00141d1810520aa049c03b8fe702da5052a2dc28f005619fc7e6960d28b646dab07c67f04d2114ca638fc2a9b319ac14780eb0056176caf4905d0cfe1bb429a8fac9a1b1bac37690c68e3719f42fb80eb0e360a3caf48d0d29b2343c320960f218d58868db867f1e89587e3b7937c88cb1194b0ed12d0a89586e12f94c6ac3300f4227560f8dda43127e9c851247923ce479887b2b46017a7e8c14d1fa13a7601e804a9d333d4c0988f4499df051c0a68fd296af025c7ee48678dda19ac29a46dfa636087a33fc0f7010514d63de814724450d1e376868a83371cfc26540eb868e03ac150845903350b1601e91048337584401e910520ad03ae1a3960f08b2066c3888427100e1ba407580f72c2200f488295e920ae43147e4866b08b646da075c1ab05c619f4029825d06320c4c2fb95e9199a33bc5ab83e90706106c4728e991d3a4314b0882c5007a219c93480eb1f91066e22c9617005610d433f80f72bd214d421396170cfe03dc07a802b2b5a415c74d8fc9236e23cc43d805f033625740938131242e3fea0cdd05701ee3f248db88f110d6109c0cd467fac22585caf4802b086a00f493496190a6b16d42db90571f9242ec85986df097a125c93b81490cfe14d2b0cc03d24d2109c01581e7024e017c43a88ed20ae46dc7e4561784ba013cb0ac03d2c23116422990a4ac1f) (ReplayFast.packedGroup 6 0x4944a1995c485ab0b5487450d3924a25026f3cde70e053c5e11382ed049935761c787e888b7434c22d909c9aaf355c1dd83d507a62fa26abcd57179e0f646ae4d5787860f045ec4d0187aa0f0c6ab4cff8ada4882622cf1722f1310e6218cff188a15e46844c439a02310c2b88c469a0315cc2ba8d009c170ed41e783c71ab9381eabf8e071c163722abfc7df2dd14cc62429330aadf0734abf531d886e4c725f7c49917dd50662d99418a99f09f4a6745cf8bd6173a9cac3992d954b4604b93948ebb1d749684131828604c2a58c02b29614e660c795d0a6db00e4ab74e33854e38ca06fc0df26d924e624a8938a6cb01649b2521fa69a487a988c47d273102fe04b9395017d3da601b81811ed24c42a0cc51d280d4edeb52818502a214a42339419282947f615d849702f247f49db887f000e01dab7fc05325824cac10980c2a78f00f49e35597886e565ab7ec03d220159868aa96a88c23179cb3045cf83e218442e7464985721922b7dc15b25ad5be633592a72219377623a86ae96cf2d9c2858ddca5034a04131910f2bb2199a84cc335071e4682836d06d2132427c37e9068a0db5be483386f720d95be637d86f921395bde0a68332acd712f425c8fb32cd602242194dd38db2102c3ff4dd19ba213b42828dd2adeb004c0275049854641226e8cdd109e6375ab79d6c905b15a1639c96852acd5b8eb719088acd712f4b3556f186264a92b77c3fd08120792b76ce0b1c0e38367058e0cadd35bb47038e0b2dd15bb640888191016372ab75c40905bd38364128e0c9c1720ac40a8e0aadd320444048dc69c17208470556e786d21d1c26e56e586220e54ad253d380564f4c02f56e385420a6c82256e1a1123c3c14a8f04adbf5b7c84485d71e095b7e2ea85d91e15342e685862f1a1d569e18995a6adbb1224b5253318f9e4cc2b6dce850d5d483e01e844d241e013ab6cce93032e09e402096d7aac64a22b6ac66b0dde557ab69c18528795b463b18796a4d716d493553cb890a4f2a9b9c03726e55b3e1d390f511ae0f6ab66c2370b961862adec27d2b795b2e42986550f2550e6321939aa7ab0e643b088550f294b461be80a7068512b614b829d208902fe26480971fb2016439c9685229a153c25680bf01e60ddcab381ef043e00943b68b22895b132404b914d266e131c25694388e731cb439c4f41828e3d02670cc33185e204c60c4bdd99c24f545ee8bcf076a2f425eec3c707762f726fdd2d12d9636e440c8dfaad97205c4178dcca5a320ac41488111b79036606b80d900fd173e33a85cea3f3147496891f911d15b268a0840900fd5b1e10e838f2ace153c04d4ca5890a1f3ca2e4c838962037c04f48c18ec61e5244dc89b060e0bd463d489b99060bc465241b3913623040d956c588da11ac20083fb0f6d5b0e01b836706ca54ac16c96c188e24502b5fc043093e1132b5dc6db02b65aeab5ec09303d6219444a92deac470cd419d80f72c45592687e964921e95aee39a8747066a0cec26380c8ad73128493e56b7854e097c2f78222ad6b132c2b056b389124562a66c05706720cec21c94ccab27054cac956b18ce612149fa56af8e6a1d1cb56c0f709954e8619c83350bde4e8266bc3a719ad5aae136804aad5300fc36b56a7866e0cec0a8811cad4b05448ab4e59900a216271dc049004938be08a816682630cdc098814d026e38bc72c93691c755a8e19b8335060e5a86546969f87662aaab4ec6a90bf55a6e1e48c86ad330f2c1dc8d5aad2f118c2a25695915207fab49c055256d5a4615293ecad1f07ac101c02d04055a3615393ed84ba4fb2098c127029204c472c95931c755a2e242934285a30b4425286730e161b8ab44c1592b254ade21c833906764ada13cc52904f15a1639a8747098d5a0e5fd83bf17b9564e2918330a9db00ac145805f29da21cc0049592acdb03141c880c891e70a2c479532d890a4cb43e886b0acc317b488b555d84be0a9c2f78e330446199c3e895068eef010c24f843900ae1ddca5e955ca0130514804565590c221743c787f306ed56be056800927494bb697685688b93172430b5581a172168486054c5866644bc2a354558bda5152a61cb6f296e17f410e54af88e615a2a1cc10f02454dfe0f5937ea83f0e44ad75419a6aa16629e9d66d10e93a363e78e8c8afb05c458f85190af94e1eb2a8564a6ff024c1d38865117659da981c28526054dbe1a08093074e59dc45d88bd110e225c93194c32cf54cee2698f2ea60f05b49d952ef832e4bba981c3a72ced47fe0a590098f82151a450ce4312062daa444c3a7201100fe9b7803f26fe39e2164d67b261a508a132c519260e47fa01fd41926fe00fc845413d829249dca1c8876807f00fc9bf8e76807f04f401f82c904c915ee09b833284cb04f49e9937f210100fe01f93d3006e53bca6b88a112ba09949819580807f128c01f888906ba4e1a199c02926750b2609e8037059245042518491066619c49bf908526fe10dc8108fef0b4a15ea199c037027a0b2403e8195283d0b2601b82c9059a4e24b30895c827b00dc09e94ef066652bca62804aa95f00dca7794af12b90cce199937f1f710cce199937f20990cce09e833326fe3c6c3388037266a00b40f58287028e017c43c886b04e60ae4982807d214605b40c09682a55f0d046b8433388ae0cca939c16d2431))))) (q (q (q (ReplayFast.packedGroup 6 0x45fc07c8cb7285e397401f92d71c5a021c7114cb787220cd420f9353069d32661d38c7982de2dda63ac28b1745298e0a2812d200903e630f950501f1191653186450c5e191c65b4c2b8c2619cc24e8c9b0dc930a66148c2b172e18a45cc4c2b8c8632e2614cb9b185e18b46154a4587fe3b1207cc52d185231e418d8a451b3603e463a423d8c5e191c5cb40f99a1e03e430f85c7220a08f401e861898eb18bc3238c8118ea09bc64c4d138ad2170a25ac4b50f6e1d22688c69b0be9343e07c8c790636366c5064c9b8efe10048854c799b3603e46148323043215aa63bc0b72bda3b0421c8618985329146cd852d061a0c5465e8cb10ede2cfc63b86430c62368468883c1185131de63b8629172e31d41e08c9898ef2e6464d83c118ed29166cd8a45062a32f4658876f167e31e265ec3fd0f0208ec8854c79948a0c541868d9b0c3e14b41c88335197a343c6898c790c5a3452687cd0f1b3a18b461583c11b45367661783c11b4d343e5cd83c1193932f63c091f5227d298e3228e050c6632f2522cd9b14c6187c29683911b3a0c8c687876f069e29145568aaf193a18cc6ff8da2948b0e4429680f914c63674687876f069e02dc6cd8da5148a31e45238dfd26c13b169e1819e9c030ffc20e8a85126137fe2e3823725ea1c2c2fa4dfd8c3e00ec01e914f0c66344a6d2cc9704de0f045e44d9f973618cc6154d9d9b3603e410c831b0ad509160eb82449a1f36746a5826f1a1d366e12e80f894c703e412e8a629967174486f8cb299cf0e4407f4cbb810e408264bc0bb21c931ce774812d1df9298e2e880f90ad60c6c506c55b220911de23b8a0d1d8a04ec7684a0d8266470a23bc1471f3908b61a78733013d03e651d8391066a5324814917f2a06264405d872d045a004400d846f08fe06942b48477141a31cc6588a63062a107411f80f8941b11dc116839120520694a81831d19cd11de51d8991045a11bca6480bb08fe15a41c89029034a120423b917f0e62540c30f8335141a0c7418890ef29d24372506c0bb147631cc53181dd0c7e2832639c9d10c7a268a116c39122fe1cc439694c901762644a8190290c3e14b4116910b07fa31cc13d8cbb192e185c2b5870b00c60a2cb6f8d9e992f369464b8d9b0782308264bcdfd0c62325c1378c7e9bfb36741378d4a99770e448bf87312992540c814861f063a32ec685cce71a1637f43208dfe9a1718bc3158e0099cf189431b863b1c0931ce1c8917f0e62540c81494c90c3e31cc18b8cbb1a16189431d8d129977012430c843919cd31cea6480bb07fe10741fe839122fe1cc44c895032052187c65d86190c2e43b4639856a99cf172c7604c7381760c6c385806319ce343c3238c7299cf187cb6f9013010e3d8a65dccb1063632eca28422da99202ec1c890292a0602dc19a852d132245fc396972d045a08dc658831b2e62369465dcce70c4618f465d4ce79a362ec41e28ce6ae6730ac3138b9a97d72f845f3881317d536966d283c307b22e3431e8be69b4b36941e08b9d0c7a30d26d2cda50c4e327ab98ccb1063651446cfd23707b20f046cf53c3a786047291bcc2717c60f0c5d64237846e48dab96c36b12ba5cae00b804ea1bf18f431a8a1c996728845988639163914b61c883fb0a5a5cac8bf4cb19962437c7008cb31bfd48de11e8ec099772e5c63a83d9197514b61fd810f0a5a1cbc39b8391069e0cd4214825126a5396e15187c1176530366068e17028a3882606c14d0286396a296c1d103ae5cb41fd852d246e329a296c47308f211ac2964b7b87f6043a2b9cb7b0ae630342bc8c1e8ae715d42b98c1496f72df45bd857117095cbe3d59404ae5b0e441fd834f2e571cbc0875729a0c65126a248f1aae4f418cb92c6ef211501f6020807cadff1f040a584bf181108c69b09028845b08c4116528f81ee4a3a3f1c05325821f8cb7f57238d321f62b90cb0127ed5c7e3c8913d0ebe1abaa69c4a5006e0204026804f2d920364a69571d84ba5882b8dc2131ab908b61168024ad2b1d3c31a878891b307ac1d396cf07b60bb4b4a88d8ae33300c27f8c248f5b1eb43fe42a18bb60a82721c4351c85179e38985e6a26708bc16f50f7805643dc899512b80ae129489553e788da4f9ab03c39922e5179e2f3932f0f9617b435845e78d661ad42f685e72c0d4e3e338938eae2f0e9c7f94c5b98b636ec0da8c6498b7071c0db8c5aae2b35bc1d98dbaae1f160c9c24e1b8e861cf42974cb587321e5a13bc66d03d61a3470d827698d7587449748f78e5e5c3a2e6cd5300e231aa0f9c02303e61d0c39e85cd11ed32ce3168cb4996332c4b8a8cb30c4632dab8ac63d0c6237f2b88c6351bcf379c3c44cb18c8618a431a8cb0a0275c4480985d920495c4e310970aae2317542eb900eae1f1cf42fd570d8ca64652b85c6bd2e015c26b8097078d764382270ce3d004a112407284e0a8731b043218de728715c163d097038d825c063f28703128625a24a0c6bf0e06250449289510c061ca43c4555ba25a22f2805c3a72015172e11b85cb03e52cee31f88ad83f6415a296cca7021e025c296936484030804456955a921b06cc48646938f921a4c3e88b3aadd306240c79566a42b485435751cf8a22565c8e756cb836623f28e4c16d239157461ff842a84cb05e4132543385124a128bcc48722ad0a8615093d2a1d3) (q (ReplayFast.packedGroup 6 0x3e14045903291130e4412288889877312461e82f51875312617683051891222622d873107fe0dbc03d80f90a5a28ec1c88335150a047409094c9069e473400984730a461dbc0428c7322ae5ca4880804f04261adc392944f245222242ea923699c30774aca4c179836305c31e8b9298e714b439883ff02420e44542834f0ede1d9451d8523239a116c64d80f90d5e03fc0ee842119c2455c15992371c4610fc6cd4889a89e5ca464c8f492dfe3e3222dc73107fe14b41c8812718e6077422d8a8501fd116e51d8c7301f20774217884f024e22242368391193601ec42b915708b522261c88a3b01f2326c03d8c7303ba10bc42b884f08b6049c4448ce7275a3bac8bc8f129dd712243574889872228ec07c8c9b00f631cc0ee842f10ae213c22d888919cf049c0314889872228ec07c8c9b00f631cc0ee842f10ae213c22d91d119ce0e449d680f918e60774217885710aa084c4444ce78cfa0aba22dc1271262369467386e508b64bf49d684850d69339e23394ae98e7049c39883ff00f6326c07c852d147631cc2178ce7150a3bf4498856527ce3a5c3e7884d0dca116e159845b051a3bfc7758f231db6050c7ea4eeb9dd6050c7f24eff851a04b409b8ef11dfe3c8e37791389e273c4c0a2813b1fc53c4e81f812d200d12d61a480b7066a3b04af6847908f6538c25a4efd8a5a1cc41ff812719ce2a1463986db24d922262b586671111339e6398ce69cf739ec7964ec9824e507ca6494151c4208b423b8069041a009423884790b2931ce39883ff00f603e4296842101ee049ca0f8c7322ae11ac0908ebd9c963f140998ff69d673ecc0998fec9c97052c09d8f9a98e7049ca0f8a3b18e604740909415002611cc98b8ebd029a392c764814b1d653b260a58ecb1daa12e42d48ec89d7b39ec7688f391e263cf478e8ebd097a168c764c2bb1a7539ee73d8089028e3eca73dc1471e8d392e0a58ec89c833ecc0a38f129c43119c23585948e630e4407c842922161cb4531407b993603e42968a3b07220ff465e95a50852442c0ee81d103ae1e0c396877d2b860d3c5428efd05ae0b6403d8f230e6215cc7108e4a8e631cc4a1286d71cf604ec7204f238aca4f9c42686e09dfb0e4407c83fd0852074477dc2d726ae0b62774c28b2a8d3b9e0e88ebf87fe068a72ec3fd0472442a116c391016e08b2700ce0113a1368e5f38da31869396e5f08c1d07862eaa724c809183d38b6023849d2b0536766ce881d101230ca710c3a71c272f7c5f384fb17c138064de84fb1385368e1e18bb08c0724943014cb9890e24d264cd63b1e6131ce093941f08ed29160a181371fad28360f7821c8e631cc40a681371c911cc61b9836f1c4204ec709466588d211e42b1445bac8e31ca07cc3910e620d3c05b852d08b645fc59f80f91476283418d92d7063a00fc8828a450ab62a149ca8c990e2a32e48158665051a3cca65cc28b2056199264ccda318ea19941458ebf19323b9a506c39114c61cc622d831b01f214b451d83350e5a1dac3b2876f0e62283405d834900c638b47008cb90cca31e438a828b1e3d283618e831b14191cc63b7845b063a0c6c3988a0d941a5322398c76f14761d943b5873108b60c7418d80f90a5a02ec1a493690db652442b281dd10ae51d41b58e5b1b461c3c33194c70c39396e3328cb918f136962369628997348dc21f8e2298f359fc8444665974e13fc5d8445b81f214b451d83350cca1cb43b587650ede31e4a6480b70176116c9b486db1972369461784ff1809369636d8da5062e1ac491b8e23087e413478d9089053a5112711cba717be0f0c6044da58db615940ee86671c46421a65cc56503ba368c13486668a37146c1ec83c519c9146e68b83c11b51116e3328c79299202ec3968335284e396c63c94c9017602dc332876f0eca1dac39680f90a5a28ec1c8833508b6107c716445b958251d4542836b080232e418b86671b4a455c154846d1112119cad18ce10a36116c5f14da5a8ea10047008ce11c46427265cc3fd08020f9417186b100c638046d28cb9246d396e63c94c90cca1cb419a81dd1c5a107c2e14e23807e29145428da31c5a0ff47114e2d92ba4d4a711c2e307ca100465c971898f344141c886650e5a0d2407f841d0076442a332c6650722298e07b834e8ccb0e441a78a630a5a4da405b8b3f22fe03e451d803f25ae29143328da3220a00f4b088ff320463de4b8b8c789c0b5864225849d0bf919961c88e2304ba38143328cbd0645388e3ca877b10aa1592702c25d285e0cd410c93530cce107c3ca4da39b46599c7734da3826e050c7f04d0f9fe604dc78f4cb78efa1dfc42c4a63872245fc65b947507fa343c5318da29bff10e4b084dfd8bde199a6d1c52d167e51d41c8834f22fe4b5c700931b1a1e100407c8dfd1b46369484e82190ccd368e3ec8da29bfb1f642968b3f28ea0e441a7917f25ae380498d8d0f07fa100407c8dfd0b8633826fed31b064608648828667007a114c8574da58fb2366c6d1cd9d1b431efc3de90909b3b30c461a88111871366e3ec9095213e396c7914ce199c2366c411880b183d366e61a88291839298e15383228893112425a488994c63f8409d903c8a37402c670851b111131d67f08efb074e31d2687c39104ba45fa65cc43f180e2ef46028c0b17be2044b824cb7872245fc12e8391167e) (ReplayFast.packedGroup 6 0x32f41228bca838b0e441b5842903ae077451d81c50cc609160eb81dd239a380411b823d937e271427d89d2838b0e441b584290856201c0eb822502ee30d45ce8c2d07120bb44a0418d872203e4024836b085205ce3b28a6280fb0dac00882b122dd01ee30f950500f60e4407c804906d610a40eb81d103ba28ec3808cbd00fa05cc0bbc0f7239905ce60b85650eb21d0c0c6407b872203e4024836b08521dbc531404982e6187ca828391147614b464d873106de116c122822d16e207140b9807b01f201240bb846f08d211ac236861f066a31cc11e876f0462453c2e384488093187c1c8826d0092085c10487c30c76274c4e880248f8727240d2802482ef05cc1228b71038a116c0bb8c728e8718f46138bc316fe300c29b80710e851d666038c351792339c5cd85370e870bb47b747018e025ccc61247018e022e543118b968e0318c431e8c2085df11c4a65417787221dbc1a793ad01f201ec0b9861f048a2dc40e2845b047a466497a945d05dd01ee51d80f908b609145b881c502e60e443f491cd096a05dc03d876b0e021d0c30f82090092342c7008c768e8701ec22d824516e207140b9876b07221fa40bb856b0e03187c10b8c29229e171c30b8c2b233105de07c91cd109a0bba0b9c39102e61dac0bb88490f2905de07c8173096a09145b881c508b61cc41ff836f00f6326c296833502ee1c04914884d100e0e443f4876b14762594ae783e51892098ca6387c30eb240c4710859317ea1cfc3a184af1292158c30e87db0bde197a4b2c57321da5bf4624490f8d8250423e1cbe11822307a3acc1b709f62de2380c0f902e60bbc8e644b583ba213c217417788b609145b881c502e6473407c8c1b02ee201c177c0f7085d05de22d8731048a2dc40e28c9b186e14b45f387a100f62f240b983e501f205dc83d884d2e0630ba0bbc17704fe2ec20bbcbc914765c6c17741738e0205dc1228b71038a116c64d8a3b02e6198c5bb8e4918350bbe1768b9b031b13ec5c841738e0228ec2968c9b00f61cc41f283ff08b609145b881c50722325c9d6817705de03e40c684b501ee45fc15b842f0e962164389826d0aca384c33187c30eb22de46058c0702e62e423e1cb7d18362e4c0b98c1e8eb314dc8594663970630220c6c701048a2dc40e28a3b02ee159422d873107fe01ec64d839101fe10840c644b594760dbc10681c51c0212d407b803d085e216410981c507224eb41ff85730cc6164c3ac871305651d668568453212d198e1ff894f2cf21d0c2579373129218743318c488ae715b4b3c85728e0305dc1c88c97275a09145b881c508b61cc41ff836f193603e42968a3b066a1d94a81834f041a084c3ca922910a65414a6387592cf215cc380475987fe164c4a78743095e51fc33047018aca1c0481d8f39011a41f2380c701096a00dc25497288e032b9c4e142ef977a2dd45dc8bcd17962f0c5e087590f3e15d440685372a4213ec4b28bc9121e1f0c3408bc710a64c6a0bbc391192e4eb41228b71038a116c39883ff07ca01ec64d80f90a5a28ec0ee8ce1085e201c42a8d9f02ee2ef45ba8bcd17922f0c5e3875916862e244f9894d12c65484a00856d0af21aec35e8bbf178a436c3a186670c2d05de1c88a3b275a5c6451d83e51b3e1d541778c2f17ca2e04619817316862e620b9c32f0eea089c1c489f3129a258c4389521280205cc0bb82bd1fa90bbe51d8d9f0eaa1c0461b8b43173e089c1c489f305de471a5a1c21305591c0634086c1168625a44a182f50e01325e1228b71038a116c398852d1476388c64b81dd0842396c98d84fb1b45325e2968a3b08b609145b881c51c4603e42178c9710aa13e472d4c97947614b422d824516e2071471184ff1b451d5e3a88757186907160eb81c496e3325c5b84efd8712089c1254b71a2f22dc2608c7a11dfd2dc622d873107fe0f9403d8c9b0a5a28ec1c88b710ed64ff43f481f5268a1f643ed8807109e2124426879b1dfa3bfc7098c1116f22ef46058c07180a2e441a8822707120bbc32194f512cd3bfe60f8bc11802306c60c8b930ea21b04af18d9a9dfb4ff4b8d80629b37190c4f94c1196e24ff41c887e9268a1f64424884f0e62116c1ff8c9b07221fa43b593fd268a1f6c39f91571c4213ec27290db18212dc622d873107fe01ec64d80f914762dc421781dd03ae4c6c0c6cd9b031a2e0e61a84fb1839063698d818d09fe306a0c6c4fb0a6e2e0c61b8ce7101a15d47c7818d219d366e98d8c010a0a301a5bbc81f101a30da5b8c24508b61cc41ff836f066a48a44448b7114762de427f84f9170621545be4b71848a0cd4398836f2452222403d92ab1476116c07c942516e22ef45e58d9b16ee3bf40b78fea9dfb40bc25c901496ef022c81784b920412dc622d8245066a1cc41b792291112509429680f900f60ffc5bb92ab1476018c5b882132a0601c46cd8d9f986a13fc6044d9b9f0e1f047c04b7187224eb444492ab14762dc403882ed17c70e9c7a74b77a5562ddc5dc942500c628ec5ef8391275a0abc5f18213171a10fc03882ed1ed5304e61a8c1309d2302211ec23d1b3d339e5c18071179131ce639863f264131ce612864717292dc65c88b9517122dc421f80711eed222605d8164848b1cc41ff852d0722222423e824491131cc41ff852d072222242358245848a0482624d075187b))) (q (ReplayFast.packedGroup 6 0x21c4747833912ca0b7c713879f1ced2596747836506b6015c3ab94d7006e1c4c72a8431244a3aac20c85ad0b862afa19cc71f06723a6a3cfc71b1d4e0afc71a833512ca55ec731879f0bb607ec7508cc30e261a8c75587bf1a4d1e7e71a89650e363a9c15f8ccd0f3e1a8c3898d4d0f7e3aaa4b2c71b1d4e0afc3a083650ba219543cf87130d3e1a6c3ff8eab19a233544048cd28f3f126421a8ea10cd6443449488d30a263914b11879e90e31b6c70e945f011a535c72a4853866a0cec89443519cde1c6c3748ea710e23a84335835110a625944e18337066a27fc1db969a93ff0cdc19a8b8b07662e324e1cea10e821cd409389c30fb605740af8e1d1c6a009c911496586a2104c72a485392ca0d423a1ce1d011a39521a8c74313fe0d44429884519510d463a188710e361c7c4ff861f0e821cd419b833506a24594654884b0fb6157c6504351900e0d941ad8337066a210442688570852330464f8c8f197e32bc1de939b173a25340e6896306a230fa4ffc36506b627fc429885708520cdc19a8a0d190e322c64683c5171614240eb8b50941b0efc1eb8c95193a2e340eb850916a527fe19b833519120efc64848718e363a9c3a1871310e23a6a4e1c337066a49bc4b2c337066a0ee41e58c8690e31c6c389873b0e6a0d9c1b2835b057a0b646388c810d3e31fc311879719091d0e38d836706ca0d6c7538e6f1d560b6415e842b082a31ea19cc339066a09041218e63234e086a38dc71b0e861d6675088710eb2517c7138e1d1283021c72a80051ced1d6601f875890e31d5ca2c471b8e861c2ca2f8e1d1cde129401b808d228239dc72a82b90056575438d48018c5e2c723cfce5501161d5c71347438e865a4caab8e768eb31b5c73447438e0e1c3438794090e86098cabd86550eb257c4a2f475984c61d0439a87d525361d6472a8e6f0116389a3acce7700a60d6c1b2842b0e8e0da419a923b2d765abc5fa8e391ba2074c0ec96a71d7a304c5f683cb17a51d5eb548e768e871c1c38786e91d4239bc7318e770dae54c4398c2bb1c4d1c162c6840d01c6200439f84e28e0316b481044498892387a331cecf2c7e3d122e3c7b7164515ce97485fa8a7b11a435a85fa8a770ff418a84308a6f3b7478e81351d9511262248e568a5b0ffc1fe95ce82ef09740bb44818dae513a22dcf031ec2021c80640f99e5a03e48174449811a39c21fcc48129810e26a8d8eee85630a0c6224245ac22421a11ec281188908de1298a0c838b05e4967418d831a02240468f5e831b406c0438f7282ef156c027417388de120435b40f9811a41c203ec46908f61ada020c04100fd01ee730953280930e4407c804906d610a403d80f704a6532203dc39101f201241b5842902ee0e4407c804906d610a40b9839101f201241b5842903ae077451d85650a5a01f40e2807b1b2e13ec6d5407b80f60e4407c804906d610ac21481d703a20774296853d046e36545578aad193a063418282ed1b4e34b44208239046a3b041a784e50e66363476490da846f01ec1c880f900920dac21481dd0a5a08dc27d8c94846f14f41c880f900920dac21588070852075c0e881dd044a14b411b84fb15422a7c0c682f9060a0bb46718d931a524eb44208cbd047208d46c78d991b223b0431e89ff07f20d3c4a687331246258c76486052a42110c2bc84e31b1506360c6810101ee3aca11bc4fb18a5071603d83c5065e01f41c880f900920dac2158807085207440ee8225038a37e46578b0b18ca2c243ba875107120fc411e82371be218c44f9894d12aa248c43888b301a637a4122917f03ea092a122c7330ede2fd46f684430c0908f61c4839129920d3c0fa876f1bda18f44ff89551166092a0e2c07b00fa03e41c8804906d610a407b852d01f20e44024836b085207440eb81dd1476159475e8539023a0484009847308d601fc8ab8e7a831b3fb454281211c8211ac8ab407d80f60e4407c804906d610ac403842903ae07440ee82250a5a28ec03e8dd91bc2361c62f8cab02060e241e08cfd275a376c31e89ff129a25544b188b306a2378c4208ddf060a091c0fa94c9150a3faa03ec39101f201241b5842903ae077451d856500f614b403e83c51af901f603d852d147601f41e28d8480fb01ec1c880f900920dac21584290a5a28ec03e818d0c7a18c41e28a3b07222a6c54c8d7f1b021dbc11b834e831b1d3440381d113e625344b183c518a206344208d890aea0fe4a90418d8a760f1411e8d8280fb0f14649407b872203e4024836b0856201c21481d703a207742968a3b00f6063403e87b9038a2f7c5bc8c01180e2e443a689f3129a25544b1894306a2302c4208c05060a1c147118681275a300a0e2c39101f201241b5842903ae077451d807d0f7215940c6807b0856201c0e8852d0eae07144208245044a306c60c8b931b360c141c491c6848b14dc27d8c2f173608f61829070838b201c51d8e130f721d5c3cf84f916fa306c60f8b9307e20e244f9894d12aa258c45987e728021aec2b9895b05b63c5c5e0407d831a0e4407c804906d610a40eb81dd085628ec03e8663109a301461784fb183101f60c6807b072203e4024836b0852075c0ee842b06e628ec37481c5048a0ac43f491cd107607bc03e823d1d8239745de8bc109f62f22158ca3b0cc509161c880f900920dac21481d71476) (q (ReplayFast.packedGroup 6 0x5272690c35f069e52820bfc17f2a95347e0a391f11f7532a66548143028a04fc7684d1d94ae453c3704d1ba86a459a682c849153133d625e8fc499e733cc67a8d091022341268ac087204534368358d0b85763df267ac81710523472679cd151a32204c6814ce986d618645804ce78bfa4bd410f4ce3aa06031a66bc5f9054e17d2597c1a50c6e18ec5974cd3a41a5422668c6a3108a1f6261bc39b186d33363d2875f106a1f52661c3f705ea5c0a660c55f25b132fe1bf9694997b0e5418e9210995f21341c683152b4932a6a808ec702963be2650c7ab0fb52336147903490db29cc4108a6e86fb551400f8fd885bb20dc16e4357a35a093a04dc0590072026a125c0d7081a161c0d188d126d216fa077c37d0eb607ec31f8343049623341ab886d01dd327e1ff83fd251132761fe83110861326e7d8815d20e1325e0db8c9580e23d6a649c0ff06da10b25a3c6a9168d32462af8a12991f0bc41f4841a991b0e5418b842a9917075c8ae4c89872a0c5c2144c8787fa0c342144c85842645fa640c385083646fcb4a47038d7e285c869870298ff14742b34c7ba69a114263bc0a9014a2602536d1e9028e3bcc0948edc94bb0e3421540f181e2012252bc6e104761b924bec97d14ae297427b8a1f14d931ceb668619087a0092638c3e9044e0e0445747298ce61c1c37045e581ae3b9a2f0c5e10e52179262fc0311a1a533a4a3c2b1047b08f44a38f0a98a701c47b14c51877e2e82622c51923f9300e66a82f119ed30066018c0097df24a447d8bee8a87144c09d829f2b92150a61fc611225530de1178a62985b37cc6fa88211b6d30ae998871328aa4f3a614c1872239308649b832a98270d841ae81a6835f07640d74c1181ae10348774c0b8d2a1a9c2414c03980633d44048cf2980720544078d1a9803347c67b88211a39184628f847f08e618425f3c42922ba2af25f0c38d072a087a5efc66d05121a225e6c3cb15192f26a209162978b11a40334bc38ed2131a5dfd17b00a12e7e3e287cb16452e5e1fd913096eb09f45ba4b8f89124eba5c6c7a724952dce5b989ab17452e2e2d3943e8b17162ca46491d84561b0c48e4b89817653225c1c511092a4f6a59fc529023d05de12e8177221e014c10d876f167d2e0638782690d9a1e7a5a1c83d0ffd0e265a1838896ff0e5429d4b79ad92068a023c0470c2611325bbc60116eb0af4a5d4b7185563a2a5a9d46301fd2d46336828d1b852d3ea21807e96870a3cb064b0989421c2493e4ae795ce0c141808bf695cf2e641838b8e953f0fec427842c8ab3156475b4a9987321e4a42ac39910aa2302542c4092591298e2049570941b0874a8149ff8ec645ea4f9c7652a0d270e08989aa81cb0394a294965a8c601224a0c317085d24ce3b1916884971d6c0fd9479049523f625593c4915b1eb48ea86b490f70a14b3b479f8f3e00ec01c95b88f3f0134027825921fd1d5e35782a70bf11d162aa84c68e7719c424888fc8e370cdc19a82850682335a1a8c66b093223f2170ce6f05c25a34750879f007e389c38d83511c390b8673782e104d21e7c3ab803f1cee389c70e8e6300564c94143886b010e014c43c8e5501ee017c0a38e3485c30d943ab86bb06ce39bc01f82e11cee000c3a287350bf21cec7138e631d360b0c2ec8d490c56351a3cfce770eae1aec73787450e6a0d9cb4893912d2617ec30e9557000609a433047579cee3a9c3ab84591d351d5ea0495508e3739bc73b80051c3915ce70e96931d0d0d460438e5484eb55fcb768dce833f075403f40038006067c14082751cdd067e0cf83510f3e38721a8c275000609f47374275800609d41428e6284eb000c13d93ec833f3a841468003833e00fc00141318c4e22b2001c757033e1ba43a08735066e0cd4713849900063874b49969127223a1c7318ea102620c3c18d82c32976180474d87191d561f543de89648263067c0018e1d27223a84b488e631c4e1d5c38d87450e6a0d9c1b285731cee176c17082c31999000e713800312823a82001c0030eae389c161819f06ca1c6c1b382e10e6a0d6c38a87171d361e4c755878719a1000e71387570dd2067c16180031cc61264a5d83650e360d9c170873506b604c475087150e2e3a6c3c983508263016c67440038ce25a3412e8ea12af617443448929126644d443d827304ea000c1d3940300be39147479593026125064a0819e92cb34e469383b31a5d21c63448929226a4a123cfd1551cc51d5e38d8ea68e8f1d3477e8809116a255c4f943518c4a18bc668869f1a95067e38d873506ce0d943a38335033e3a9c737835105be389ca2f82bf0116395491d8e8f0eae098c7318e772d7638d426684bf068234823abc36706b61c7c8aa826c86a31c6cb6143398d462024568419f8e360d447378339033e389c1b28ea70f3e0d9c16c82bd12ca1d5a0cfc71b1cde3a9c3cf836706ca01ac16f88711d1e0afc03580a106ca0d6c1b489c324765a2472a80ff1c8a067c076816f169d270e035945e92cb1c6c75393a11cee398c0f5911f117622a425e81eb01421cd43a38335040607ec2658d2090e30d9c1b2871b00d60b7c7538e6f057e0d4419c879f01421ba439a8747066a14c443893a11cee133473184bf1992348434f81fb1a7921c6750866b1cee4a542e885db2af6398a3cfce6f06a21c6c1b383651c6a) (ReplayFast.packedGroup 6 0x10f400e801700421acc98992eb0d5e09ec154908f0fd2415c3dc8f1f0e023b44199887910ee23748968f631e0e0d0484b8fbf074218641b589191ede0f7cb8b8e93024a061468a8f788743236423d847116021b8c3708919061a2efc7b7882915990c2e1388c410ad639f4238847b0e162da446c8469087a007421c835f0c321b8c37087571d563d847aa876b0d664bac186830b20ae0e8438087f9068203ec7df4eab88f611a435a830d1b111d5e23d8469087a2c8c3d287570d69310623d870b08d25c7a3c9c47b08d2477c3c987610d5d191e1ad87350f2515ae238847b0e1615ac2ff86e318821b849aa86470c5a18a45108aaf0616479452383b51599191e238870b0ad617fc23d86e126aa31043718b31155618c450e830b23ca290c1da8ac88ad710e413882e305c2191c238847b0e162da47c6856b1ec234722b5c469087a11ec38584390d663aac8ca856a9f1b236413882e305c2191c385847b08d210f423884390d6a1abc6c48eab1a3a1864200835f1b47368c21646478e1610f421c8b31164e46543238a1c9ec311ec234843d003a11c47aa87a523753c2e7858b2a9ebf11a40338439087a1854843904d1ebe291c3178a3e9ebf0a1c78d4f5d948e28fc3188a029e73282c4108a209e172ca44108ac484e339e41388eefa7223c6a649c017062e013a5dfc47900421e949aa92d91ede031c0648abf03b23c2a3fcc8d91ec229f2380c8d916321c0456487f91662205459c87a526aa467c7b78a8c8ff3540c3af8a8d16461eac7b74701862e264450e81fb151919261428f0484e311ec23491ed209a0b8c170847b08d210f400e847104e219247aa803f0e0221e41998cbb1eb91c0646c827108e211a417182e1087a11ec00e86491eaa1c0414e871523da23743fc95030ebe2c8c3d58eef1ec63dbc2e1877b157d1fe613488d904e211c423482e305c210f423d801d0c923d5438087b9053a1c543fc86a91da2170c5838b0315fa285441594728ff311ec234843b0d663c743d291e68e031c04841464984e20b8c170871508f611a421d86af0bda479c32488d9002e09a43fc8bbf1b111fe6134801700960e5c649464991b211e421d801708e210e4134864907c217046c4804b129e51d456087f90b31362677e8b3516622084564487b802e11c418691408c9348743ca43e18c922c1c585881d160509c602d82e305c21c5423d846911b211e421d801700420f8435785ed23ce09c476b826900961e5407b84cb10f62f240918d1f1a5f275c4e7881d13a52f2623c80210396593a43dc47908d253c469746498c922cd44148b3c8c93208c40f8b3084e309c4093814d028e19246c48fba8c933624697427184e2237443c833284e3236438a847b08d24d5478983a30d5e0a74014801708e20f7c1ed87bf068209c43248d2f02a6329c02f94ef080621e47a193c110d64a147e0464991b24d54789847908d205742b38bc92c0e3b9c4e74271853a00a423d847100be07ac43c886b10f609c4324909287c30a74014847108d20b8c170843d08f600747aa8ed100be21e446e886b0f721c548f6847900423ce41d187ab26aa24641d883e110f6100ca20814f06824f047e04f39853a00a4768805f10f2237417182e11e721ee47af8f631ede0f7c7bec3a71fdd3dbe46c83b3155620644158ab715622aba7b1c7b911b20f8c5468f61903220ac5498ab1151d3d7e3dc88d9067a467c4c8950307c61e947a3ceff167220545984f3988f2005c0109441024a05fc0c181cb26013c8e541881b15253c765258a431022291a2d6c5ad157d3bfe77f881910562d0278bc81114e93c4e7898819104a2d12789cb39101e2cd2785d0f32a393bfe56a881115993bf677e8ad1103a2b3277ec82b104a2cf277cc82b160d3bbe23c8021024e048c5224ee79dce207441289d303b62b32773c9d7167a076c4158ad09da311e40108127029a04dca208ff09d9352643d2949c9d8f11e423894e30b313ade4e58445138139ee30f843d1d6e286c31c8643162639ec5944eb7887a18a43168621144239ec50c4eb38c5218b45104eab8dd211ec23886e316520c2c3218a1a9cf71d8466b4e63809601c456089f89cc308cc30e4e5d8ed6087a72dcb4f228139269c8842e9c832a5c4dd8d87077a5c6c53e4bc988f200844dd83d717922b42711c77106a5384e53e8e01877e2a5a6f8c557017a13226f6cb191432190c58e4de99bd20ed41dc8a489bd328cc1e18ad09bc7378451983bb14f937861da83b31455376e4c383b512f537466e88a2f07aa2aca6e8c3bb077e29226e7c47b08e20dce3c0836f06e61dfc16b86e69b8700240ff4dab92f626a40518a2a9b4711c423d870b16d210f400b8439009e47bc8ca86e306165262697c4790e5e34ba46cc4391b3d229e1d381eb11b20c0417881ff21ea229a6cfc5e9211936660448f8a9b2b0ecc5594d9195b62b946c7c43b087214242778989129e2b5a6c6c7670be9362e27485031315362600b8ed7004203dc8e2932a9b0f26ec54b83c515a13616144954e9b0308340124d7f807a00e45fa4d7d86c2480a6a6c03d0895352e6db82f11a852fa6b4183b307962fa25d0cba12cae2e926a4c1470665351e02c85232d1534f66938e849a7316cc8b84d2f890a1cfc3e492c29a5b0ceca3840cb8196574c0614d278bde3cc219dc33b013a)))) (q (q (ReplayFast.packedGroup 6 0x46f48ab4f1f88f611a423887070dc61934357407d88f611a435a865700f926463c983951a1609c44c8842a956b11ec234865b0cb21aca4c8c26306ca0dbc46c8271080210bc1fe801707fe11c40428ab5132210f421c847b08d200747aa836d08760ab48ab91590ef62fd490081d72cc531061a08a82932311ec23486b30bde19644c88f1c956b10f421c87070d46464455a8a3f1496289c3618d0c956b098c4c8c46918811e4e6858271087a008c21c8f1f1e722ad438386a30d36280c50c821d1322281c0fe904508560dac30e8792956b2ad45128f1f11b23d8650e88111ebf1dec5104ab59e7209c455a4f39802e22da78fcd0b04e223645118f1f0e0e3ce45108809103e289450a8401100616045088ab5072e13dc4bc4f399a1623641388f1f0e0e193c1cc8a1b08565694a708793140a2894361906a9e3f288c23d8469143a1abc40e882314424f5450a4ed1903e2afa759c821104e2c1a73ec4e9157539ae00b96c09a170e848434caf88164a923c9ca1b002e11c41fe840107fe281451282ef010a1b0c68543a184e2187c1d087931cd639f4351869b195e10f4011843916522c745238615232a1b54510821d14de07e41729044995f1e4c73e869b0d46000c1d0861f04e211ec234843d0046007423884391d6618f4657877f0f4a3d548cf82211da23c3e36986149da311a46208a3e995f1a6c35188d91da220547648f0f143632bc1778722995f0e540118caf0442569a787c43d08721864782c35f22a13b4621e8439165a46545124ec9887a10e4562919514153ace34d88d9087a10e458986150c321b4c1af836b164a10ac40a8ac29cfb39f4755c2412e5539f673587930742187c46c8e7d16523c2c5958a1b10122c345964e7d887a10e473e86149cff10f421c8b13232a286273ec43d087246543698a21144620245124e6b8c3e10f421c8e6b0c320d7c3cc4e7b9446203c5124e6b8c3e464c3c983a1151239ac351875f147e34141e38ac49cd7187c1d088d9165639ac596880f11862b12735c3a11656187c1388e6b29c22b12735d19307962a226d1c58109b53476594863516251e4e13888d91b461e4a674c47b087a11c421c8ce88f27187c1d08271087a10e459391950c320d7c1b58793196634742158ac88743236413883a11b471bf48314d3d842a09b21d0c8d9074234f46d1878716611d5e75987571661368e30f87931b460e64564862d141534f61d0861f08f611a4b8f8d3c8c4f18843138a1c9a7b0e8468e86230c422cc268ec41104e2236468e8d3c9b470e743c94d3d8c3e10ec5988d89163a1bf477f86a91cd239ac7644d1d8f0e236268ac77f10031e9459147f9959a188c56143a187421fe44004cd7adca2c341774c9d88f611c465e83950a761b9a400c62510011fe644f87f896ff189456f47f9874218cc30f80171432188ca688a208743187c13888d908d2005c238869f0d360e8438080670c66288c5108809144a1c8cb9486d9228115ae0538faa87431fe41d08e0f0d361a7c138801708e245542b586d920c6236400b8471193a2cf45238b4128920bec406807f159a2c1c0ea8b7e993b236400b847104c2335c5248b4528920bec409807f15a22c2c0ea8c9c99af236400b84711012208440f8b0f15aa51240cf8c9c8ff309c41d08e0f0d361a7c2ff88d908f611a423887f90dce5b946008c4180ce12b62568f0f05223c123fcc469002e11c436c80670ad74504b9443a18c3e09c4391430b90da2952138c27106160e842b5869f0ff2383c12e8f5e8ff30e842b5869f04e20c2c38087f8977f3ce451147f98d3e10e421e8615210e3d741458eee8e0310f401194170c931d842fc456b874210e4138843d06161854843856b1626192418c863f143519261388439087a0c2c30a90870ad64e44589807d0c92463431d8b288c9328fc5898023143608740fc828b1e0915ae1d0847b08d215ac35b83190c4a18cc50c456b87424e44351856b004654422b5c625147a0a2c32443a185c609c418582e1087210f430a88d908f611a400e84710ff20e8435993130d5e0a9c154856b0e022efc58c86230c4e2cc48c68a1c977f188473d8629231a2c72380c27b11b21fe417182e12136415c8478f1f0e02053435f965b066515ae23d846905c609c418582e107421acc357843d087218545938b13210e39ec31a918d16510e8623d846911b209c418583a10d6a52643fc843b293a3d842b547f9887210f430a8e751cfe3a0c30086f1164d15ae13888d906160e84a4c87f908f611a435a87c90ad51fe601191930c63383c10d456b88f611a446c827106160e8435a87ab087210f430a847900423c742b58eff0ff218c45a08ab7105218a4587909b07820eecb8b86bf13b22a4c0928a750812486a318c8110c622abc188826f14dd1fe65948811165918c640886bd144218b484d456b91b209c418583a11e3a11ec23486b50f56526421c843d0c2a2cc45938b39155620544098ac9160609bc53583fd0622519450e8067243618c469e8ed1139d0e8621c843d0c2a335c35487611b123aac18b887b074215ac73d8b31164e1d5e3188a1c8ad7426c1618f78874329ac537881d14e50c2e13888d908f611c421c870b16d231042b58e7d06160e8468e8f611b1210046d143a1861609c4620856b1cfa10e4238847b0e162da446c847908d2) (q (ReplayFast.packedGroup 6 0x324c2174e5d80461d9c72e426791b20b740bd8f5d1f5610bc313842d28ea099c7e0c01700953eae23d84711ed70ff4a744f5da1121bb48454f219d8e1702787c681147939ae23491569423291c40e8a4285bb0b74508842e98831b643904a11863a5caa3fac46900ce18f618d842e85bb189c0bd82dd0732193c31e831b29c2569417787208c7b0b743be80030c7a10748e5463d82f6189c16e865b178a008ca0b864f073218f4a7095a51cd6289c1778c4085bb1fd45e2817b11b22844735819f062a0ff4b7295a5071a519431e8a471472204c16e86d9149528463fa8bc50c4e05ec46c80171e1e0c74387841d1bda291c16e8a1114710b76409881f14960b745244f0f8fea2f14b9447f582f60c6c3fa87d924760aca3fac31b0006189c0bd88d908d2008c21d87211e1e39ec3bf8401161a10ac52e8361072e0acc8ac923b055e087c2f88b23099a1fd4a344f0f88d2076c0cf91572e513bf62c388d090f7067cb94463dadc65b82313c17b11b211a431390891dfa0c6c0338ded0c7a0e648ef87bd149118f63138efd08d20c6c033817b1bda421c43d8a471eba18f45258d0f887a10e4787463d82f6189c43d8efd063611a40338ded1406236423c843d004220244098a4914723d2ca2089a91a1e18f46c68a3c9dfb05ec392862690f710f421c919519ae0c7438e462782f6236477e8f211ed60c3418b817b11b221ec3138b351cc71ef4844462788f610f423884390c4e2c9c30a86e50f4a33343ea8767196521ee7908f6b061a29ac43d8317002e398c7bc4f6b82f611a47a3c0671bda290a790c17b20da10bc79080172e5239acb72804e9e4305ec46c923b0fb2368459a46278c4e1d5c58c876115313bf684486f7210d37b61468f209677288c5908b3b1521347e58c8687166932ce6598dec8a6f347c29b417b9d5605ea759c1d7009539ee73d8eb3161e20245854eb39026207c5a24e7b967a2d044068b06833f005c238819e9ceb22dc2154d0d8ed213321aacae515c62044575424f85f228ca124c24f06aa09220fcd67d03ee07e45434d0b95560efc5464a1183ba012a504c8d910420ee473488e1a6aa2aba44ec89d168a206c585489d904e203c5874801904e20b459e47e99d662cf44168b0a8f27105483344ad89d22bb219cca15105e206c50e93ff144905ee19c817b1002263498d835b073a281c7b783b3141105ee4008339095a342c46c847b08d210f421d84391a1a05ec9ff90e308161acc32f93f7261e5c6c1d0882d10562c0c2c08af309d217863a28ae287432abc138c3b3151d05ee46c867d0742342c4008d0d0f263bfc73d83390d4610f425684390e0e438477e8b2904e239d4508844515ea291c58e843b02f6227447085e1078e2fd40fa8a8f06c21fa273ac4390f0639d42228af482f7236468588011a1a1e4c77f8e7b06721a8c21e84ad08721c1c8708efd1682206c5838a2107da08bc594800304e211e4234843b003a11c434985c30b7228440d5856d088a2bd45fa8583019a0db44fd82df00d605ea77ec43b102a292c1e3850b1526267427f894515d539ee23d84690d663dac5984d0d90020ce43c988d90d363d1c19c8d0b08761dfc3d28e7723cd20063c98d0b1416200455a8caf959a10ec21c850b130e253c73d48018f26282c19c88d90d462b244008f8d1dfd20063c9833914161a8c56484ad11b2102c9fb88011f1a2b32400c43b10522afc2c08abb09d22ae43a2c7690e890ce625687931a162364400807d1a1a36243838caf159a0ce45689529103e2afc2c08e7b89e62aea657c8d90f26342c4008d0d1dfa01f46578f6b1cd32d044078b3c995f09c425688011a1623643c98d0d1b121c1c6574a11887210548304801895a1e4c68588d91416288c5df8e7b104a209c50e8a150e0e374ca94872f0b0245ec50884f512f112b63c98d0b04e2236400b8471095a282c5028801144639ec4128827143a28543838f671f55200646c82711a161e4c2568a0b1f821df4502875f1faa287440c82f3144a39a44004fd591b209c46858793095a282c7e080230d461a6c5018a0d078e281a7e0ca051416005c2388bbf144220b440a882b142a289450e90f30e0e3eae0428c409edf1df423d8469087a007423887ab1eaa4d2219ccacd1dfe2b5419c8ac89ed7208440a8b450d462ce27b1c8d915a22b34404881f15aa3d9c55f44ad8f26342c13888d9095a3c7c686830b1cd63102686c47b08d2196c32c86ae9883343416182bd1ed512b646c82711a161e4c7b184ad08d210f400b84710872310419b935512321eac8b1836f080a2c8c04296a50ebe3bfc4c88ac914aa2b5438391911a1a1b0c5624c419ec623641388d0b0f2612b42348f6f00ce357413888d90d463eac4c88415208a310441796a0988311a48ab9159039e31047d74fab959229f452a8a971c820bd482283a706823fa40aa8fae9f1b0e744c64f6f9aba3dbc3518f8c9f3b29541838a6a9f1b005c2388085004211e4092847b1f3a10547c68fe90ca60e9c3718aa714a22aac35f8d0c9f3b005c2388085159229544f582f51f1f01c47b54f8d882a3fa41d38aaf10562aaa7b7cf6f1bc62a5c1e38a78895b0ab42568ab500fa28cc5238d5d102a292c9aa8f6f9bc628ba7b1c2631a15264620a841720291e4e68582710f26264403e842f04c611a400b82ad1e73) (ReplayFast.packedGroup 6 0x7ec2e8843d1e262cd4330830321c60c9c822494f9002236421e843b113e3c4c4a78d9490df20945e640a79002092c16e819f02f6236421e8021087221bc7558da31bda2c845438a19104a209c4078b1915fa2c948c8865b0aae0d0c58988db15be2bc44c980c7014d368e6c48bbf1b462c844108b1c9b47195c2fb486f887a157443795e519272bf44168b1c90df37b457e881b199a2c9242ac7bd167920060cf817b11b220047318ad09003092c16e819f0aba157c55f84f9157116f60bd8e6311b1092e0cf817b049621543ec8ad08ad70d0c55d424b82f623646d0824a868710ec21c8da2849705ec3ec856b05ba067c46c84790042200459e8b0b102a2d142de8de9068621bc4c882a51926059c0b593551336092c092486f90022c2c0ec8c9313350d0e0fa8b3d070a362421e8439042608548c8831915222c8478587530c4617142f1892110de0d0c20a80a120ca132425d8ae89bd305ec844828d149131066f48ab28b7b05ec23485bd10f721ec524486d8ede17ea2dec8d9167a20545a288011616067c6c4801708e2310418c85bd08161b641178f6700fe0b7a2dec8d9033e36246208319167a20545a288011616005c238886d0b7a073c8a089fd05e23e3a2decf5106aa27f42c385bc9883236459e8815168a2004585819f1b1205ec649899b03b23d44620886d06aa27f42068f5d81ae161c0d34c41861e31027a8c01708e201fc8a086d91ecd324e0748fc08f2b36245c48fc108d255e418c82b722b226422b5c2dd192a324c7a395031e8e15ac1ce894f0f29029e05384451f6d253e3b18ae91eba1d8c574843b0872253a2b5ca9102f637b4590843b0872288c0fd856b13fe2ba44a7c94f09ce2bda2b5c43b0ad6338e3b184c68ad7266c0108ae919c615aa6f6c43d1bd93d1e0bd88d9087a10ec7a382190ec22a442fa86551e2636568c08d949e8f008c98d821f073a3d1c58588c115d23d447aec50113353d4646c81d911b6097c4c84f4791b220bc44f8b34992732540bd80231492324c7a38b21044208748c9865b04be2cd417e868320d13d1e0118e0f2636086a6f6c7610bf5324e64a8a4902f6324a64ac17b0fb1324e234887b80ce31e2313c43d0bea17ec32c946485bb0b74313485582f6368446c4355836a325216ec19f1376236423c802104ce0b744e9882d102a20ac4e289d9139e1dfc87987a50006047c5918ee50ed626dc1d989b285bb067c4dd826702f6236416e89c5103633344ec42dd833e26ec1338e6712e615544df847908d210ec21c917306c22fd427589c084cf236423c8469087600844eb85691042274c4ff931b0ec6095e06184ca833f236423c846905ba099c12b81db06aa10040cf88550b66581c9fb8d2e90ab067c133825703b6189e0bd88d90fb236844eb419f85ba099c12b81d503b6067c0108479023e0d547728627080211a48ab81dd11b22154215838d018621ec29b85b327ed2156133825703b6008423c81d5023e0d54772846922ae067c0ee817b10aa37b400b8c93062e012a649ca2f13ba289c08180711ea12156133825703ba005c42a4627804211e408f846922ae273c4fc8aab02063b747a883c1011201c45218fe9061a29aa1aac26704ae076c23481dd05ba05ec46c8479087610e431387d90b661554b0384db06aa324c7ae899709d62bca649c47b002e11c43728855adca012a313c26704ae076c010847903aa047c234915703ba0b740bd88d90c4e368459a89d7168a11dc40880c510aa2cf2313c1db08d2455c0cf847b08f211c42b4885505963d743729729061a37b478e42cb96622ce44048b3484af0b7446c82571926189c7f182cb1e8e2c0c59c855f101a2cd27f1cc930c4e0b740bd88d90fb2368459a8b0b102e2d127a3c26704ae073423c84711926189c2ca81d705ba05744f982cb160627e44cb8ae3151a2ce405385751f790b2e649826704ae05744f9815f0c4e05ec46c82cb1eb9324e16e826704ae075c0bd88d907c21f640ae855f239a3d1c6498b07131e140c56d4c9390522a3c4cc8c9315c93d1e5818b3109f62b8a313c26702f633341cc846904ae075c46c84790042189ca8188c10ac2031c6d08a9113362ba4649c0a71f71189ea70862704be3f5212bc26705ba05ec46c847b08e2008412b8fe31eba2da46498335071a03c4062933716463d1c3d288c107c13d1e31382dd11b205ec23484711fc63d747d58c93071a10ac010825704ce03c4995825f22b211ec01184390dc21b947a3864b061a0872649c8d902f611a416e8fe31eba095c13391590042030c0648c93072e27fc3b487d50f4a3d1a7f1c25704ce0b740bd88d900422c0c7f280c30192324c4ff87690faa1e947f14fe584ae099c313801700420e3407892d326553f8e59c8fe190262cc27a3c2dd02f623647d58f470855095e23c825702f611a43ec85631faf1da421d84ca9e8f11c423d86e5061a37b467942cb88e20b7423d86e52dca1b847d5817b11b2008c21c83990c9610ac10f830d18f228e440b8a4a84af099c16e862702f6236423c84690046005c1f0877d073227cc8ab8fd71e8e3d7419894a51f560ddc2158257059618327ebc9cf166a0f5c546487b90f63d1e23c84690ace14dc4eb88231389324e46c8021018603240ee89ff07c1099e13382dd02f611a46498f469fab008c1cc95d89927))) (q (ReplayFast.packedGroup 6 0x1874785822b04520c2c5df840b2de114de2068afa8757029c46c83af15b6195421f8afc85bb029c707865b033f2c6421f8ae282f71dc426640a398ee29fc0518988814f23640bd80a7024e0b742f183ab0d0e1f4c3f49089033e2d143dd8fbb099218c20cfc8d90fa6067c05383ab101e14da0cfc0a7024e0b743e986870fd20eac0cf817b11b22b4453e90890f763eec05180a9130e27fc55c486f913a2b54568880d157d208631f8ad5102e2b223e9cc9505ba1d7c343877d014e049c23c8469004245cc8ab835b16461eac09187d3028e04cc76e47d39f3204dc765468787560b74053812700421a1a2f1c3ab05ba029c09380210bc61a1e06489ff0185178e0cf86870bc62b4416e80a7024e05ec46c87e91b411a1e16e80a7024e05ec23c84690ebe1e9468a87d306b645ca2f1c6870bc51fa623c8469087615a43b184ca8d0f0f4405345e3814e0eac29bc3c915210ebe1d78b35105e2c2a1d7c825104e2c0a1d5d31b05bb029c2f18537075614dc16e87e9075e1a1c19a876b1a291fa629b88d9104214dc05385e31cc514de05381270bc6067c6c3819f159a0b740bd88d910de34543b58990875f29144c842dd8042029c09384790bc6048c0cf88d90fd22b3456a880915a221ec16e83af192614da1d7c19f0fd20b7453e8acd11b22b544048ad10eb6029c09380210aaa03241d742dd91b2067c3f4887b159a2b544048ad1148a0b7243dca6d014d1fa646c80a70bc6362c05383ab0bc7029c093819f02f6236401087e90eb621ec6d187ab04963dec06486870bc521ee46c819f0fd21d6c053812702f600845668ad510122b443d5824b1ef629f4064887a8eb71d6c77147e9833e236421e843b230239a474087e9159a3b445684e81814e049c0bd847908d21da42b187d89cd3029c0938ded1dc9398e1db8ab29bdb11e401081231dfa047a6d1ce69104220545a24a6d824e39aa16ec19f11b20cd43b58d1515aa204c55f8021014e049c23c817b0496048c21d84390a6e29b416e85550b66261c55c84db09d62aea522c17b0496029c0cf88d90fb20cd43b58d150042049c23c81231b462b544098abf0aaa0314093846922ae29126f4c66d254e48e2522c0f7148a3bcc0968edc9b470cd43b58d151b1720541db8ab69323029c093819f11b2008421c89910192030c3b48e4d192615546c5882d10561d6c5818d958efe1e940018b229b172aec2778abe9927029c093802101922cee3b4843b098d26460cf817b0d0e29f443dc3af0fb12006274898729c62aea1d7c8d902f6067c053886f024e11a44008ad510262afc2aa8ab901520ef454b930f0f560ebc43d8fa10286455c765487b804211e408f843b0872074ca528bf51b150ebe00b84711f320ebc09689eb010a3e847a185b302f23ef2437c0031d022b2442ac6fb05c120063d2877f024e11e4234802116461da42b190f3023e0ef47728a968d0f236421d88150d0e1e4e3b484ca8d0f05ec3ec80a7024e236423c84690ac61a1c20b83c9076e3e845498a790b662342343c12708f2008431890f3023e3b941db8a7901522a6a318caeb01522a4a2f1c3c9151d0eae1db8aae85bb1dac9be424b8ed60eaa053c17b11b211e401182dd0496200405385e30c621a1c3c9855d0abe1d6c3bf87a510aa2c1c49080031646469472e822104be21ea42ac8d902f60b7412588010bc61e4c2ae855f105a13fc56d47938fd242242ab879310a91a1e31885e3100205ec21e86870bea1d9c4378a8f07962cf2470c26f11c121be0bd88d90d0e10f42fa87671002456c3c9c82109fe2ba2343c6310bc6029c400824b05ba067c0bd88d90046087c110886f0d0e20ac416843d087246542ae8c9316062bfc18c86230f2521be31880a70046088410f85e31002092c16e817b11b211e4437855d0abe2c1c490831910f72644a0382b290df029c3188023043e178c110819f02f62364343cd8906321c92318d72b02f623642f182dd049620043a09089014e085c1098de910422c743438a468bc7029c0bd80230bc618c436fc6df0f2b10f43b086550be918c6400824b05ba05ec46c86310aba333431fc63f105e20645874631814e200416e88d9263618c22f1d31b11b2227c40082410bc6029c16e8631848e21bc7a34247804618c411040a7814e540c053880104960b740cf817b11b211a412388210e821e5443d47418e822362123c0a71002092c16e817b11b2091c3a0c55d0ed646bc3ad424791b205ec42a9088814f05ec46c82470e82422442a8247014e17443a082dd0496236440087e90aae1dcc21e843b104220545488d9516891d06123880104960b7446c855d0e82253e4908ef916052486417882d16611d0646c8801048e0b74125855d0abe029c0bd87d5105a2a3c49081fb03fa1d045238319056e057c4c849218eb611a420b83b3201e2abc9f48ee48fab2b6c583850309d2263ca718aec8eb71d6c5878815160d1d6e416881b16811d0650a882d1441198650a881b1449178e16e824b0aba200446c8f8d0bc518fe59c881b1605178e50e882f1429091e123875f05ba092c2ae880102f623642f187410fa9178e3af877d164633343d58f2307662a842dec81b156d091e05385d11002067c46c85bd15220dec3ad894f14462cec0fd863f0cc2193c59582290b8a178c49088b5082a091a330c4391446) (q (ReplayFast.packedGroup 6 0x11e4010950305964d5413381d7039a0494460847908d20084181426781a20334a8182cb26aa0b1a0e7c0cd0732034423c846900460084380831b063a2f1450681cf04ce07341659355024a2304181c0c70ac205a2165ca4b07aa2a4a133c2c726aa292c1ec89d8839f0c6c20e81d103ae11e4010832e819f11dc4d440cd8606033446c881d019e0f8416581db1bda3b9469783c51555033e46c8303103e099c06680cf083a11e4010831b039e076c197c11f194e0b1e16389a9078a28ba163c3d9078626da0e7ce7b14724d541e18aa0819f07540e683e1138a0c6c1ec8a38819b099c46c8303103e1dd40688085087a005c6c48ad5157e0ebc4c3838b0ad62a5c19780cf1ec6073c20685870a6e1aec36c86d30e1e1c2c9178ded03521cbc1858f0b0bea03341f7822b15860d64493940e819f021418188d9103e2afc1d789870ad62a5c197838b01a22b5413382e30eea27ac06783f1058e178c1f880cf065e0e2c6c482e30eea0d64459863314160c641898687146518ce1c5878704990b1e6c486bb0db21b4c1858f0b00e20b1a2b5c0d1010a2b54468858109ee2aea1d7c8d90606207c0428abf01a22b540ec8ded1dca0eba133c8d90606207c068808504ce2b5455f856b080e1ec44688581157613dc4c381d91bda22422b5c08504ce2364181881f157e034456a83af03b2261c27b856a875f02146c3426791b20c0c40f8479002e11c4010863304ce0ebc73d83e1138a07344f8807f024a46cc5508a6100e22f8c1768b0d1429099e068847900421c140ea81db023e099c4ec470591b24d5473d463391b20c0c40f86330caa1c141eb8a828e0b0754327465587f62972327c127004211e408f91968c6703441e28ab7080229741eb8a78875f07741d7462d845e012a29dc10300e23d0475a430381a202145668b4108020c0c1c6842b010a2b34181838d066a03445a084010efe236429d81db03ae0f8418e929e8a77021456680d1168223644e9853b07c237b477283c5155d14ee18d8315148e23845374303810a2b3446c8a8f0606193c0ed862d07c10c0e5478085159a03445a0840111b2005c32a83e1161a39d2133c40121d5034604288d90fbe034473d83030596099c4048acd0a762a3c319865583b6193e1eb89d28c6723644048a8f085e18b618d83d5148d181652385c784de2aba29dc0d1010a23641338809159a1f7c18182cb1cf60e342e3853b172e23644048aaf14de10bc18d826f148d171e46c880908f200840ea81db023e274c1e29197155d13fe062847689eb11ec23c836f07f6171a1d7c01700990eae21d894484cf0eac57480d104ce2cf21d5c0d109fe2cf2181c81110162cf2068c0a711b20c0c1d583af05ba13d430293d501a1181646c83ab075e0b744058303014e4f540cf44f595d2202c57143af875e202c4068b02875f2cd440b8b0a87571c041d58b2106060e64053843f11822ba21d5c7010606236440683ab15fa0b7456f83af29c6139c57843af802e230c32d805087572364406830307320eac1d788c115b50ebe18183990fbe008c21c82dd263629fc1d781dd11b614ec44f94e32bb2193c1778a5b141e2b5c57086c303f6111482843af802e227c02843ab887e029a181c7df010a029c46c8ad110de202c16e8ac915720bae3808229887e2b0a042c0a711b2104404287df101e21bc6d18f1305ba1c0457480d1887e2c82042c08501a208a45908b3d014e10fc57482678872142c4cd84f31c9a2bda114c41101a202145a2972b167a23646c484ff15d2195c21e843b0eda456c8c0869f188103460428b4511b210f421d843904ce383c3b0864b0e02288c8c08b2b075e2cd41c0830304522acc3bc862d068645ec19783e715ee266c06888ae85bb10ec01089ff0ec623044c8839304ad099e0428b451642029c21e843b087e2ba43b1918115660ecc98d8a9082631d8c133408591b2209c0428131113a0ebc6e987b107722a82133c39301820d3a098c08507a22824053826702621f4c11383431ba61cbc8bd82dd131213d456b42dd887e264c2758af082632364412843d08761d843808a451e2502161e88a0911b2209405380850262099c16e82eb1e261c0411342eb91b22094053847b08e210e41a18efd1ece14dc397917b05d6192c38086e285d7067c3698605087e299450c8b1313262bc455282eb0ef218cc1d5460594b6283c570898916fe2b5c54d82eb0ef20eae0688a6c85bb029c70782270a6e1cbc16e9206844f2c9421f8aea826323644138439113a0ebc530870515da227c46c83af113a28540988381044e0bac30f864f0caa2bfc57e844522ea1812042ca0911b2209c042889d075e29844f8889f142a0eac098c13115fa1c064fa870087570bac46c83af113a10f421d861f0c9e2bfc3bc83ab13fe1d8c4c79181019e2a84536c32f18e104c62e88a150046464c687821f150604c457f408594da0f3c042426788761d8c4c88267098d1c0670786550e0129b63e98a08948b46041dc8aaa8fa72364412931b179902161e88a09014e008c21d80170042021413389a913ea1f0c21f8ce3137d021650487d3010927d634f8794932310ec2ab8ce2810b005c027801708e202140538e0f073a23043f4835510f7299421f8a5a8fd327d421f89ec8fa7005c0ec804c8d0f09bc18545e3844a23646c4843d0872) (ReplayFast.packedGroup 6 0x28f451f8a4b144e176c361905a8fcf0f448f2843d08724644001862508f611c43868dcf0dce3274200879e8e9b005c23891412d924a9438686d7014d13ceb7982da87a302143868625002e11c41e884e7a2825b2495243d187a2281c13180850e1a196c312843b08720bc4279837b070a0e0c5478a6f1332393c11791d905be20fc7638ae506da138c2738af489e70f4450382f1010a1c3432d862513fe0f4450382f1010a1c3440386570c3e18942798b2114e61d3c11791d905be100c41f8789168a0f9455989fd129a280c3d0896315ee15e43f344f38c4a281c1e882f1010a1c343a68a09107e13cc52f483f845e5baa3a6c61f010a201c131865b0e2622cc3c4894d12c6189450383d105e21c343a6891d23b220fc2828a60923b0b6c53a474d87a2281c17880850e1a189475c82db13c215e45018a5e888b418c2ed907687a3189421c906f140e098c042870d0e26201c32d861f087a10e48c886251eda11145958b2911660e143c4895711ce0f4416d8a6687a32ca41c28b2b010a201c0388c8f13ee0f441e581c114123adc5448b89132911163128f6d088a021440386570cb6187c50883e9123a01c450489fb12ee0e1420d88e512a21e243a6874f164125de0da81c129c625da48ec3e9100e2bd457b8af10e9a0e143c4894d12ae248c473891d08362be40e3883f15d92846042870d0c4a280c57b8a5f045e0b7c20183b9153928368df841a941310ec21c9296940f196c6574a03802e538c02649ff85b629ba312d72b0c4a0c74042871911c2249a042c085019a2b424fac0cd01a22d1203dc07b18f1238621c96110c93115c840464196422b0c1e58a868c5711ec234843d0c921d8410a89f48c4b10e421e972b11c2187c8ca847b08d209743158b35164e18945988623163217dc2fc86b50ede0c5c31bca8d07962b22312c439087a5cac470861f232a18ac593825d0c92189458c462bae56238421c843d0c3e465412e82410c3e18ac32086371652192473f49f58d6a17d24f5d09b04ba57a24c9c99314923c3c52149939a3e1a143418b2093230f54546494599323e12470c8e1124f10e412248e184d25caa459c43d0e961d543a685fb163922be4f383bf13c52276254908491231afc596486f8efa2b923c5c78b0e91219e1e583b914f1214e34090c8904f527c0d34649887a192228bc02d0a2d208623e9176903f214c7e9450b8546142a27ac40109e9203e2cd8820901b20fc7a846278ec2189a405c4fb1b1d1f4e1cd8c108ef309fca05473b886e1cea3bac48916351d9601e8e048ec70f3c680438b90320e2a382c48f18f91b6600196a28617009c18542eb81da0baa116c0d504591ae64278f4a8d0f1d7c682458b895e162a023c49d008d192e20095b2819b1ee40664633866a5b1a0bed4d702f9178ead696548b0f0a149bf458182524dba2b5c027270114de24a8aa28a6b1c54aae4517853a294a285c0270a690fd601395f487e3098caf343ef88da4c421d7d42f24b10e2e3748e0c86b35a34b61432f8b6247e2196c13729d90c36145963286170a8c4334303892a145a175c02f16290816148820484535a348f7417b887a10e4b8640d3954205ec51c40cd861608a417580cd1662034c05388d908f611a421c8eab14420c5c50886b50d0a09a4b3740cd85d6034c06688d901a208a41818401103a10b41cb850b132d0c2e06980cd085d0c0e5a0881d16710bae11480d3019a034423c843b08e210e4b958395063a32f46be843116820ffc9eb84e309e62be2133c315085d08a60698399019a0344216840107f64c6c54983bf156d07e60fc8a19140e07f4501417b84de2982069c0d1010a029c46c843d08762b540bd8a7d01a608a455f882315921c04561843f15721d8c8c08e008453034c0428228848f0b7455c82eb014d034e46c8085019a2b3440f8abf01a617020e7c1791fb5034e04288d9159a207c55f817b14fa0dfc19680d115aa16042c38abb13d638040698085159a1dd446c8d8901a22b5421e843b0f6246049cb8dd30d761b4c1858f0b07ea08ac1ac8927281e13a4561876d157105ee068808515aa236421e843b26362b3440f8abf02f6073c8c08d86839f0214066931b159a236440f8abf02f611e423487711a2505ee04280d115aa03bc55c8acd02630d0c73e40ef887603042ab817a819b021446c847908d206ac06681cf048e2afc4118ac9059604c42b3931b01dd04c604281cf019a23641238abf10462b243808ac3014e099c09882c684cf021406681cf11b2091c55f882315920b2c0d58a7d04ce03ba165c7011586029c4ff82c7887e2ae2077ca7d11b2208c564898701de13f455c40ef8e022b0c21d8763099a484c05080ef1415099e04281cf01a22b540a98ee51c01091e0e78085019a08a616e8ab901a22b541a18abb014e091c8bd87610451091e55c84eb130d073e06680d108f211a40e782dd03b615a40ed802103ba0314234915708f2075408f847713e627644d98ee5077e26da0e7c0cd01a2073c1b2840107f613d455b8765077e2a4a0e7c1cf019a0e6421541cf802e073c5e28e6b062e3aca0e7c8d901a2073c163841d019a0e6412386b91685091e0e780cd08f611a42388439048e0c34371864b0d5e033412383171faa0ad2123c24704cd0b1e59c8823161d091e066931b048d099e066839901a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5cb93906887ef2cd431286ef05631b5c844426d88e2005c3128085087a10e48708b2b00fa2cd411586bd168a102c899807f0efe08bc15886f505fe0c1c46c8a4915a208541ca956f108609b44eb8b0b037e537402683e583a23952158c471002e1894042843d08724384595807d166a08ac35e8b45081644cc03f877f07c22cf43148e6f002e537483a422b8c4a41e403e8b35010a08bc3128479002e11c4010830715a2558c1ca935d00fe55bc02681230bca3aa47539370810b01f423d8471010a1b944c589f5100e0f941f083f708f601f423483e507c21abc23880850dca262c31284f5124e08ac59c8b2d14ea18ac592422b80fa0214238847b0dca262c1f283e109ea249c23486af13ea201c312879d0bda193c5938b1904561b0c15885c520d641fc4b385d50c05193e312807d08e211ec04286e513160f941f084690d5e13d449385ed0d8241e22f6ca6b14ce299435e864e89eb11ec23486af08e21b9400b91410c4a13d42f68a6b14ce299435e88528bdb11c400b91410c4a27fc59386c313f913d6238847b0dca2ce44cd8a7487cb02144fa807d08e211ec372898b0c4a11a442d885907ca1abc27a85ed16722cb453a8b2505ea18ae35f864e8bdb201c2388017228217b45358a6714ca18ac35e86811f2e41fc04590428bdb1e742f68b2716260bd4360864f8d0241fa2f6c22b0d860ac44b389250bda2cc4a078b188bdb0ac44b38925142e2c743148cc289eb27d440383f7966a29cc5958b2105ea188438143e580fa11c423d80850dca262c31283e5166a29cc2f68b2a87cb021403e8859100e11c423d86e51316005c8a0862507ee0d941f284f507f60ffc3b7864f107a2ce42f68b2c907b262c41e8b2713ee0bd4360891d80e23dd241ec5ed1a15193e5358a7514de299c52686bd280218a44b0939a87ef201c1ca83f714ea10a4315c47908d210ec01084390b6a16dc0ed81d509b6455c4d7811f13c2297c2bc8ede87ef11c423d86e51316005c8a0862b164e2cc459c822b0f3a1b0c1fb82b11d4a259c92e81dd03aa265ca3589f88c333dd430c901e8c570e544c585ed05ea2cb43608f7500e227dc0ea84288c33021c78c45ed85ea193a1f0c6590c5502161f08401010a1fcc3f88407004211e4206812500fa18944938471002e4504282cfeb20f23db48398179140627821f0c07d0c4a11ec21e847108720f840668977108620f42f686e3046618643268f1f123a281c17a8a610a0a29ba503d0770d022bf42828b1c923b2cc42828b028bdb0f840668977107a1dfc2f6880525ee1cbc4c5807d08e2005c8a08625140e01f45358a6f14ce2944314891d072a0bfc5048a269447022c0448ef694130efc6428a4c8bdb262c312807d07c203344bb883d0efe11c400b91410fd628245358a6f14ce18a42f690791f120bfc0458089144e40dc5118f348bdb01f45358471002e4504312847b08d210f421d8a451c4e3db47c287490dde17b47c34a4580fa29ac1ca8471002e4504312891d0dde0bfc0448a27148a288c2144a4588f611a421e843b28be3cc490a944e8bdb17b43574a2388d2455c8ac81512af2501452683bf14a124761ca862520ea10a4312891c94233c440439016941301f4238801722821894503c9ff13fa189423880172282280e16182bd1ed927f623490791f12022c0448071206e3cd44fe89f893ff11c400b91410c4a266a4fec1cd22ad266e17a907905863db24c5c43d087239824bbc07d11c2249e7ce82f105ea2b22470c62511c12476737879e91c310e4218d06f08a6418a1f0c471002e450403e862514e60f84218808514e62cd417a847b08e23db403889fd123a2384430491d887241bc2da970f123a41ca218cad100fa2cd417a862506aa27f42189016923b134c57b44318382071c4cd8f5d16150f86539807d166a0bd42388017228218941ca83e110863db403889fd0852189423c8469039a275c8ab85671e22053483843e1872a29cc03e8b3505ea11c400b91410c4a11ec21883e1167a23860bd86e31656193e35f907887c323645398b3505ea1e141f081db03aa3b9c6f689fd0c9e01c455981031e9d22ce55f8a6106aa27c2405cd911016140c27e8b069017263c405899889d722cc4c584eb131122ce45984eb09e22b6a459caed09fa2b5a3f3c8b30fce2bb42848af49167263c4cc84ef131522be23c843b08e210e426d8bf501c6165242bc22f291d21066e88a2a907f11e401081252ade048a3f3c4f709e22c1a275c4eb09ca263a03ec07d124e01f4470474d81163dda32dc1d1089230da1e8d6112e510f162348c8b22ad0ac6361941081a303440e081c3157d03464c381c7131d01f61e880d1019a2104386871300fa0fec1ca8657087a10e48c88625078a44cc15880cd0e26005c32d9101056d196e1fd842908d2005c79c43c581a2033438986250e9903461e8865b167a034442b83c480fb0f4432d80d110ae01f459e83c58a0a2c2a03ec65b07a201f406888570e2618943f383c5155e141455043c5802e0f141df91bd08d2455c4d98213056d1f9e1e888570e2601f41ca8625002e11c421483ff07fa5b241578213115e1f9c1df8a4d192e2a0a3f3caa1192e2942068c3d1019a03445868b4480fb0f44312807d0e9a479432b843d087246443f3872110820ac62348067002e5ca4a2791010562) (q (ReplayFast.packedGroup 6 0x262c03e864b072a005c23895a5085645041ff877b16622ca45a08a6f13f61af417a891c846706bc0bd8807014e01f418e8b6d06b208cc28283c5887e2c721acc1af087a10e48c8817b100e335c03e817b035e0f1418e8807096e0d64282c6570d361c721acc00300fa34541ac44e7802e49a21e2c07d096e1d9c5868359804211e418e8807072a10ac1ff83fb024a005c21780a7009a077407b81d7044e19944098ebd1389099e21f8a3c846710f421c919119ad06be0bd807d087a10ec0d78a250efe1e941198a1504ce000c3a4875f06b1099e50a807d143a20a47af4233835e2894200817b100e005c02581dd28e906be0bd807d1ec205ec40383c5142a08cc51087df035e07742818978835f01f400b802104ce012c1cb81af153e3c841ff80d71d89099e00b847104ce4502119c233014d0f1640380a71026205c5108a1d04671c0421f8a1882f701f446c884f109205ec1198a1506b313ec510423380fa2364426884f107611ec238839504d20d643c0823313163eac3728429072a12dc00b847105ae01fc72381d1039a516c73b86651c710d661ac807d11b2212442784b7002e11c41e2807f03a2202a1e2c26311b20d64210807d107611c423d884d0dc209a41ca861f109e11a489983c500ce246441f84e7128e290c5258a27145e1e8466144e7a8be44cc23c8469087611c42f38375246651840d48504878b01f4131842104d2212442784b7055a0f14405435980fa236441d847108f621343708269072a0d64131825926ba139c644836f06ca18965cf82ae89cf01f4427846900ce1124a2f8b9f128e10a451c8a2707fe325c4ee4359802e11c4273417b80fa23644268849107611a421e801708e210e4066861502f6109c20f835919120c440339141128a09741fb94991b190d6621c843d019a185450e8a250456286c35e90c482f701f446c884d109e212441d80170c4a10840278439087a033430a88d902f60fdc1ac8641160613ec5984641a0ea57bc861435980fa3a7c74d8b9e82f701f421e87670bea05ec2fc8359173e18ac31bd4611ce118ae00b8471254a45021acc35928bd189621c843d00fa213441d80cd0c2a212421d862504560fdc1ca87670bea05ec2fc87c5089252741b284288c4b005c2388c492d9210a48ae8621872a3f022f8c301038e406203ec07d2e55177e2778aba8b8b13a455c453d89d22bca27ac2190c4113ce55c81bd137d0f864c481c115710f5e240906886ab077488842b1860a0bd4502426d94de2b341aa89fa84571d5c50d8b270c862ca20bdc43d0bf245542fa40cd88f6007400b8471004210e452b8c730dc102160428a1d06022b22042c305060e282a03ec62500fa0214117822b02f609b415884f307fa033410a801709ea1a0454683d7077e273c1f08aaa89eb005c54383d7077e18ac55283e193863bea067d19507c9033604284f307fa0e54158826d02f608ac066807d0c4a11a4033899307c214f442c80cd08f2008427a84290d0a076c0ee81d50b6e030c08f80ce8a7b264c1fe80cd08d210f421d843921c6210c3e0842909ea1a1451f8a47108218a48c08ee50be21db49f490b289eb264452144f384da05ec115807d09e6177c34283cf159113ce158817b045601f410a84f488b7005c23884f285630ac4136817b0cfa08ac042822f00fa189423d843d002e11c42e282b7132614f41f085f70e5a09ac0268c3700fe116c1fe90ff0851116e21e847b0cfa0adc4c9853d0e5a033442d845b081643fa22dc67d056e177c14c829f08b517160bd867d0c4a11a4abb42b184da05ec33e822b00fa189421e83370e6a17ec4c982b70b8a0d9400b82b08bdb022470e426d82f601f413685ec8c57008c00b80210f861a044e74621887a21b22f6c47b087a264c10b876f0a7909b60bd867d0c4a11a400b82132af20adc8ac86db275e455c444804c82f701f423d846902f61abc35a826d071e4eb2136c46900fa11ec0bd822b019a09b435783e110b64d542e245df94660f2c515417b82f6189415786208b8b219c709426d82f60214312801707fa09b430182b1878a0132136c0850c4a0ff403e847b08d2005c35a804d078a0ab20bdc46900fa11ec0bd82150d6a019c312860282f701f411585ed0bbe11ec23486af03ea0214117862508e218ac310821304da05ec58082b105ad09b6066843d0872216c871863704da1712315c2b105b5188623480670c070ac4a2745ed88f601f423486af010a189415891e48bbf11ec03e84690d5e0214312801708e2177c1fe83c50bda01fca2745ed87fa0f14750865a8bbf098c238801708f601f423486af1d4202142ef877d186e01fc117862505ae33a416d45df88f601f423486af1d4208ac0668085045e189400b885b0efe102c61b8efa8b8b19043aa80cd100e17145628acd14fa177c4808cbe8b8b2d742e283cb151d17163aa80cd100e1e241e58955151224542ef44f59326084c31b86810c810fde1368b3107cb09b45938623163109b668e86210c522c72115c08500fa2cd4470830715a20ff4238847b04562da4117862504da005c238804d078a0fdca2f8e1d00fe02341f243f7802e013421c94d321fe288c245426d88e20ff423d8b691cee005c02694d3078a5ca2115c07d166a0214312847b08d210f421c90e1165608ac35e8b45081644cc13686af07ee) (ReplayFast.packedGroup 6 0x3dca718477138a13b44e0405d80fa11a4011826722ae034c051836d07fe040c21080a700ba0ab415986a902f60784024821f04c637fa0bdc01d087a11ec051836f06ca11c4234807d04ce455c1fd80d300ba0acc7aa802108f2048c0bd84b50375017600b80d300fa017425a804c83772cec01084ff137d0176051810307f60ffc00b84712d920db4069846904ce455c0bd807d08760784024805d0ed25ab2081c267004211e405183fb024610041ff847106ca0dbc1b680d308d2455c03e843b087210bc427865b173e165430184e3051a28bc4d48c43147206fc7ef405d804211e409189bf13da032454d8a350a76040c02e8a5b1db6479417c8a0e8147034c03e80170146213c1aa8abd0855028e069801717ce034c234826722ae05ec03e801708e206ec56d89bf0cca08cc57583150856213405181d11d8e01fc30240a3804203148e680a31f8a05347674315884a0e6446c881315c908ce13381bb0cca05ec4df80d300fa20ec9fb842b12d606141198ebc8377139c0dd4233804222fa0ddcfd700f906b623c80210f561f1c091893081a7034c20f8427002e06b4644804e835b0b8c03e80d3109e0b84213883b08d2099c8ab817b08f211c401084390466271456d8a390ed2017418d81bb035a263c18a89f0863710f421d8e1707821d243d58aa084670b8c03e80d3109e0b8420f842708d2099c8ab8233135215d40bd8267137e034c03e884f107611e423880210872070c0db897313420c56726858f28821792119c47908d200840df8ef720562564a8f40d385c601f4170831d0ed234541ac831b062a48fc0698a4b14ea09bc55b40d381a601f446c88130ef601f41ac831b062a48fc28240d380fa0d6418d8315247e08cc06943598466236426383590bc2205c4088b068bc33f8458144c784660b8c170807d063a1da468a88d9161e2ce4414877b16810c7611982e305c223640bd807d15b60c74571881710522bac57283178ebe3452119c26702f601f426383170b8e2bac4df84011bda08cc53f972f077a2a6a2e3c07d099b10ec3a244c780fa10ec3a2831d80fa0c6c18a923f02f62a6c51a826f14b50c5e46c8317102201f418e84c70fb10c760bd807d0aaa0c72263c2e305c205ec03e847b08d210f400e8471098e15544378f54898f0b8c170846904ce455c0bd807d08f200841f28ae5137e399c7b780c5024611da1f2cb3b00f90c5e0bd807d056310ec2f0426780fa10ec01085c707ca0b8c18b82e10562157435c82671c92193c90d94751786031a158c3e505c60c5c17082b10b8e01f40bd801715b6157c30c87d91c92193c55e842c862f0ac403e817b08760c5a1f2c2b10b8e01f40bd843b085e0c5e42784c715b50ac62e3807d02f60ac418b83e50c4210bc426883b099a267452581c305fe405a310c2e305c218f431083e5062e171c03e883b173e26740e18e568c4301f42e3864105c60b8431e864f062e1884216464f88f611e4234843d003a11c41b783fb07fe3d54a8e463d87ca01f40bd864f0c7a107c20087d90abe2baa327c3170c4118f61f285c700fa05ec21d842d1076131c57543e580fa10ec263807d02f618f41f288d88c7b05ec18b898903860ac451a86410b8e01f472a85759cae3bdc5cf88cc862f166c2e3807d02f6186418b865915d6166c23c847100422b04a3a859513da0fec0db8575024a3f7c54d4317907651ea158c6410b8e01f40bd863d062e1a041cb93fd190e193c403883b1092186457182b10d0a2baa30cc0bd0c311a165078a7f14b650e4572464f8d0201f42e3864102f611e4560947507f61004a8e855f0c9e2baa340c07d0b8e19047e0831792820c5c644865b86de0d94325cb9f056518f6426863c8c8301f421d864b0db62f0c32044cd967220ec26646418b36171c03e817b0c81193e3ef859b08f211c4327464b8b36171c0bd807d0c32190632586410cb321246c8464f93da16540db8575206119060bd88d90fea1902325c5c700fa05ec575883b11b21fd472484cd1052333457245c78b8e01f2320c81715c518663b483108c0b2b8c4f688170aea23647978f83084e022483945c783ae076c21d877b1016131e3b4855f098d13365718b390f4a33021f2c813063b1dec57243118876157c26641f981e601220fbc2410046086c21e81f90ece17ec34d8a8d03ee290a133c07d109e076c2ae86b91c9205aa124c75d11960922119d1cd109e008490d913103ba03120bdceab02f508ae21e843b045632cc3c080cd0ece46220e6c1fb06ad033621e8439019a18520d7c43d08721e6c3d58cc3155e29bc1f9970882f711ec21e8471087205ec40381af0466073413383110dc609a48ca42679f563c9a0e6c80700fa192c4c582670b8e215c18e8641096e201c13385c70f0a11a40e69157240210bc0eb880a839b11c400b82b922821e144c5807d0c96073478e82b30d520f941568263218907361748f751e32186491f807100ba09bc4f381cd136d171e3c2807d0c960c5c1888f1d247e0c741378aab10222ada18ecf1714d5099e03e8469063a0c5c0338267247e0c444c5864b0b8e29ac5378a7514ce463435e825f0c09171e4c5864b0b8e190632088911671190636086c3164d099e0538a47231a196413345c78c0a097c2e3460585160a1478645c78d0e171a282c60514dd0d663bd807c863b))) (q (ReplayFast.packedGroup 6 0xe940f280f726aa2f221d2c07d05c60b8468a876b00ba11e4010816b2a3a031ca4f80fb080e47ac97b43a1862e01f405182e305c234543b5876704de236402e81d10f4a284c41a8479004203240f1811f19523b947ed89cf13a627244db83a519010cfe03e80a305c60b8468a876b0ece1d2c13788d900ba56b40e887a5142620d400b8021081a0e8440286bb245e0f5c06485391952198c4e789d3139226cc19f97108a73005c03e87a5081a2014917805d08f20084948944103510f5e17182e1002e00841eb81cb018e50a40b443d7904e05aa1d0c31700fa028c17182e11a2a1dac13788d903a21e945098835004216341eb93fb0a7205ac06380a5074114e601081cb030a36ca1ebc02101920f5c654818508ed0f5e4e984e913810c5e03e80a305c60b8413788d900ba07443d28a13106a2afc56684fb157109be02e807d06aa0c5c12741d180ba01f4ad68b9e8147017403e843903a2236413795ad01462e7caa88e76814709bc05182b307ad141602e807d124e0c1c9878aaa814701740e888d904de56b403e80a3173e107e36c8e6e847b01f43b3875f0ed62a1c5478a8d060e32020d6ca8d27fa0c744cb84fd15c5028e159805d03a2236413795ad035a028c03e84ff1cde2e7c11e876b1a2a328442f89f3029e0ce44f28a2e86730a2c788423d84de13fc02e81d111b256b403e8e6f173e06b40d580a30046378419c875f0c4e3284110823d145d0ce627f805d11b256b403e8e6f1bc22e7c011885f1a2a1d9c1108315047a290c51e833907d6320211ec3c7047a2a343418a86867328bc9fd89dc84df074446c81ad014601f421e8439108a20dc13783392e56464420f831509e22cec40544f18c320292256c75114fd107e0d5805d00fa1dac9fe8d5d063a079410b93fb09ce12b420f8aaf154a2a9c276c385141a099a20fc3b51bb6107c52344e787da0f9c55b44ad85f612b452343e5887a1a6c2fd4339a35201f218ec0c1062109be03e91a903a2236403e843d002e0c74137869b0bea195c027426f8006074446c807d002e09bc5cf870906de18dc315804e84df074446c831d00ba28cc0d680a300fa008c65087db152e1cdc4a3821d044209bc9fe8a5503ca5bbc117909905ad0c7602e8a3300fa008c3b3876b0f962b0c53e8221047a41240fe82991e05074602e807d0046201c0e8875b0f4a467c12791c127fe476c1108301158628cc53e8a5503fa0ba41458f0286030c044168315951e0f1c523430194720f1c541424f929e2afc566882915910746403805d00fa1d7c0e88b6d230a0d520e8c07d100e01740e880850602470412741d180fa1d7c7378d1503a1093e02e824f1415074603e875f00ba05ec4038017062a2afc0e8804a862b1d7c21e843b1cde1d243d588070c7e139c8e095031e460f1c6f08a2e835b017403e81ad062a201c18e80031a2a1d6c19c898501a10ce603e8807063a01740018d150eb6139c5b683e50cc21c0419c85a90be10ce603e8afd06020ce2273cb6d00464704a0b4339a01a07eca818a8286030bc4180833914090f9603e8b6d00ba005c165c2cb00950c7602e807d063a34541aac80f0c7e2afa18ece6f1caa3a3c20c85ac862b236418e807d07ca000c422831506aa46a452343e5814606b418e88d907ca017403e95ad09da2e7c27383d709e213fe17d8307148513c60e3901687af01745648a3305fe0a341eb44ed8e8639ba273c05d11b256b4325807c898f1aec35e84b5a1c22b121f2c05d00fa10f421d8017157e2c1c3be884516060c1c73787490f562a841d983b5150628e49fe971b00950d6601594e4863b028c0d6823311b20c7472a805d0f0a01f468a885f06b210f421d835507ca12d451787ab08921d2225ac16b00fa37849fe80c1095b25ec20fc50314690f960d6823311b20c7472a805d0f0a01f468a91a910bd0d6603e88d900ba0d548d48a3286ab0d547288ef1173e0a8c80e43558502385c5cf82f9853240d2119c78500ba01f43ad82f91a2a20a44168232863b01f4051805d01a218643c280a486370ecc550431580ba2b340e38b068377202c052cd9129c602920d6c07d0ed61d7c3b480a3004205ac0638d9129c60294054cb0709ca2bd2052c4fb0959028e03e80a3014a1da43af880a814b06b402e80a301a2079c72a807d1a2a02944b988af09e22702052c0a500ba028c06881e71caa01f4224843d087602a20d6c0a500ba028c06881e71caa01f421e843b138a3034054c1ad0e91029602e80a301a2079c72a807d08f210f421d802111b205ec0528abf138a02a417c8d150e9218fc3d58b6d024628547ed8301149d02a64e2805d03ce008499b8ca8814b236402e80a303ce034403e8021014a0f9406281bb0ebe1dac054875a8377206c72a807d037634544f989d915d618c418a40a580ba028c0f380d100fa2cec4c389bb0042031455c8539014a3e9a18ac5391f4d02a601080c9124220b49ff8ae513a62a3c537853901520bc47d942f980ba2afc03e875b160e345441580031605099e3a786230f11074602e807d11b207443ad8acd1a2a20a4119c003159107464c2807c8377017403e89211b2a1d6a0bdc77d0efe1d6a051c0a3004201f423c944082071b5c78d40d3957615c456a40a380ba005c23880a3126226ec4e28449038e395480b82f1144626bc5a78f5a8147) (q (ReplayFast.packedGroup 6 0x1d243c183630efa539c3f3847908d24ff48da408f80fa11a40519157011e0cd43b593fd1a2a0e82047c07d08d2028c033805d011e034456a877f01a607440fe93910d46093c46c8b9f0fde0d9c737845b124d07f602e808f00fa11a4051915701a22b540698acd0f4a0bba0e8c43b0872136c02e808f08d2028c03e915701a22b543d281d103fa2afa0e8c05d011e29f403e84690146019c0688ad501a62b341bf87a5168e2b0c33e86a31592093c46c86352d2a07444aa83651286201435d86fe81a71e943af92f281a301740478abf08d2028c033807d08f211c43ef823d0d460d5446c87cb115e163c06980d0847b1f7c02e808f157e11a4051915708f211c4457858f01a607f439780d180ba01f423480a322ae08f4188861922b20344818423d80ba0c7455f41fd80fa0174648831c811f01f423480a300ce455c0478a83047a23640fe826d19a22c1c13882ef992206ea138c08f00fa0cfc541426d863608f446c81fd00fa01743d5826d24f508f603e84690146019c40391c10fb209bc5819391060e39ba047c07d08d2028c033808f100e206c416882f23822ce45588b30811f071c03e84690146455c46c81fd011e1e9441b87db047a09b41d9807d08d2028c8ab88d903fa1e94648883503762aba136c07d106e017420386dc847b01f411e83eb07ce278c9fd8a78811f01f404783a0845f13d45464225845e116a0d6c3b3155d023e46c81fd011e06b20fec07d08d2028c03393910d46107c0e8408f80fa028c0e3805b087a10e43cd87ab09ce07f4047837b076614145558ab70836238c4b1890f0fca294435d86bd21c22a9a047c1c7151a2a4c18383d712d2220404741fd80fa11a4051806722ae33440fe84f104e107f603e87ab044906b603e84690146455c02e801708e21f6c3af81ad151e0ecc55793fb261e01fc136815122c506b603e875f08d2028c278915681473aac0d680a3002e07f4027807b800601f468a805d087a10e418c831316da46443ad82ef11b21c5c38c85f504ba01ec51e8a47144e28fc52586230d8627ac868407b887201ea0fec1ad0146017403e843d004610e43b3875f0ed60c3c5618a0b14fa0c648c88a3304422b140fe87f920ae1c6438a87d8861f01f43b5875f0ed20c3c1c18a7f09f62a3a1c1c01707060e2402581ad0146005c03e876b0ed20084063872d000601740b581691dae095479581e4871301f43b480210ed60e0c063830f038e1d7c3b381ad01460174011801708e20e940f38319062608848a08315105a236438b8663071236aa1d2c3c913490e0e187807d0ebe1da40d680a30706288427d8a0e870701f43b5875f0ed20c640528314862f0f1c517430f80ba01f455f830f062e03440de89c527f64ff45508a8300ba0ecc55f4317835a028c03e83171506099c3b4875f0fa9099e02e8abf000601f421e843b1a2a2c3c1f682670e920cfe3d5831a862f06b400180a300ba01f43b58d15062e1c5c38a88d923261d6a18bc1ad00fa1dac02e8abf01461f640018d15161e0fb4171843d0872201c3888719108a17d430a8b0715fa13b457f4267957e0b8c21e87810efa05ec57f8b0711b20e1438b8719083617d44728afd12a2099a187c05d035a028c03e801708e201fc18b830f261e22ca187c07d0f56017455f89f108e2005c03f802303c607949fe8a83078e28e418c830f23821a8c5a3821f14c21c646298afc862f008423c8125062e24c4a8e89c4862f2a8402e8abf00fa078c19f81e4835b028c171805d00fa11e4170826f11b2074418b927b0f5606b41c18abf15420ecc54183b7138a54749fe81e4870701f405182e305c209bc46c805d03a20c5c93d87ab00ba01f44578b3b09d6089418e83b707660e0c2728a7f27fa26fa1c1c9c127fa2a0218ecabb09ca2ae20d6c07d01460b8c170826f11b201740e8843d062e49ec3d5879b10be1d7c21c81ad15922b5454b83f3063a187c66197012e16295435d84b4863b2b54564843d019a17d45629713158506b6051831705c60b8413788d900ba074403e927b0f560c740d68225915e2cec54e84e5153506b6051831705c60b8413788d900ba074403e927b0f560c7442f875f076e0ecc1da8225035a273a112c0a3062e0b8c170826f11b201740e8807d24f61e6c3d5831d038e139c11289b3074a26041c1841b11c6258c27aca9307af10f421c890f0fca293435d86bd21c22a221d2c43903960e4eb009020844b028c18b82e305c209bc46c805d03a201f4ad6927b0f560c740e384e710be0e4ca8181f5074a4ff44d4971b09ea269419389c914c618e4112918e874b0c5c03e83a1915e2cec275431d80fa0b8c170826f11b2017442f875f157e2a841d98a83076e27149fe831d115e13aa19fd3fd07662a0a18bc0a305c60b8413788d900ba01f400b8471106a34543b3876b062e0cfc5838b0315062bf41c28cbf129a255c49188e707662a849879141064e29846478a170356034457f87d311650cfe18b807d01460b8c1708d150ece09bc46c81d10f4a284c41a81c707420cfc5728ae315be32041f483e714b64c3c54d43a1862e071c03e80a305c60b8468a876b04de23640e887a5142611e4238802107420e942c883d702d6538c06343d788f211c42c8805d29c607921d2c317038e0e8405182e305c209bc46c807d00ba56b40e887a51426) (ReplayFast.packedGroup 6 0x23c03d807d108e028c54781ad011e01ec03e88470046212c59883070bfe201c21e843b066e1eac9878a6f01521d243b383f70e062c72051c07b00fa20e44238b410046212c59886bd011e0c1c403843d08760cd43b580a3155e1eac3a480a986de043a051c3ed0f421f944b688e701520e04510971b076a291a011c08f00f601f441c88471096201c0118b3116822ca418380cd0c3e06bc05140a988360edc0e089d327fa2662051c07b00fa211c0118b290f0210f421d80a3151e0cd43b58748814701ec03e884700462ca43c0808f087a10ec1d98aaf066e1d24987802300f601f44238767163a023c4258b31060e2ca441c8b4100ba11ec23886e514de262c3608e5d064e28840fd904a8047023c03d807d1072212c403843d0872028c5938b39019a0fb430f80a9151a4e6c4a6896301a2008c19b8367155618743d088ce804701f403d884b151a20e43c0808f08f610f421d84710e921d9c1e38a4307662aac282930f0dca262c01140d1811e01ec03e884b0f565a7a054c07d00f6212c41c80cd0c3e023c59c83ed0f020e14403805d087a10ec21c83350ed61d243cd87ab0f8e2aac054894d12ae258c47387e5014a1aec870892681531e243a8914d15c5029620d83b70382273c9fe89968147028c05480a501a25caa011c023043e1e0403d807d109601741938e6f0c49034606881bb1316193435d808f070a201c0e68a870e9e379a0e6c3850ea6379a0ddc307011d0346047807d00f6212c02e80d102f70214b8d84fe81a301ec03e8839011e1e043b5843d08760cd43a487ab09ce0e1440380d1129a255c4b188e708361e043b5843d08760cd43a487ab09ce1e6c21c81bd038206d40bd93fd133a243c3f2970712fd05ee3cd89d912e62684487839101ae448c4d740ef81de0eac4b940d380ba01f427993fd07c1034603e87810ed610f421d83350e921f1c0478385100e005cb4a87890ea2453456f864d009d0296051808f070a01ec03e8839100e2cb418383ed014a2a24068841b11ca25443c48751099a2b82054c0a3011e0e1403d807d1072212c40380cd165a0c1c1f680a515121dac054895711ce106c068c1bd0382272c9fe89948153201c21e96950f122c4c3a885f515c21f3c59d40a5870a4e6c4ab83c90766239c4e58aa708364fec0da89f68147023c03d807d1072212c21e861f0c6a190c0668e7f14361d9c2fa85f90d52085c51f83c71511023e02e880700fa01ec4258ac910722b540478847159a02a421e843b014a1d243e380a30a062002052c05d00f601f441c8ad5108e2b344258ac9100e1d9c3b58ac314fa32fc4a6892312c6029454b80d1158a285c9878a5481a3201c02e807b00fa211c566884b15921dac53e876715860dfc31a874b01a202140e68a0a81a301f403d884b107201744038ac915aa211c566876b14fa1d9c5618cbf129a258c0528a9708f611c44c5930f0dc902a619a833714fa2a5c1bf8753014a259c4a88d9b0f12187c3148ec8814b1e841f9843d0872243c3f284c714a9023e02e807b00fa20e456a884b159211ec238878116d22b1435e8e83011e3ac402e807d0972028e59d8ab8811f017403d807d0f062aec4238acd0aaa171203dc05d00fa01ec05288d9011e21140548acc811f01f404780a511b21f1c3e680a300ba10f421d95ad0e9239dc17082e30eb21b5c91d8e2701163952054c05d00f6029446c807d011e1f1c3e68abf087a10ec00187490f06177a052c05d00f601f40548003014a1d6c5668d150ed206ea052c07d0ebe0292054c0a300f60174564826f10aa3a82052c05d00f608cc5668807014601f400b8ccd06aa2db416540a380f6023c02e807d08f611a421e801d08e21f3c3e887c911b2029c119817b159a3d54323833700060b840428e0f156a2b0c7208cc1058d01ee047805d00fa11ec23c8469087a10ec00e84710146201c0bd841505c23d5403d91570ac61da468a87490eb61eac98d8bdd01520aca03dc01d087a11ec047805d014605ec238846900fa10541708f5500f648ec0ac84171fb6458c1d38aa1103620b455b8ccd155d01ee00e843d08f6023c02e80a302f611c4234807d082a0b847aa826f100e008c03d80a501a21d043ad87a5234a5462068c07d0046005c5b68795043e4ff402640a580f6007421e847b011e0174051817b08e211a403e841505c23d54403843b056e02941808de30ebe33343a48f230f560c5a03dc01d087a11ec047805d014605ec238846900fa10541708f5504de201c03d80a501521d6c0688319062a378c9aa882d1541034603e93ff00ba0c7a054c01d087a11ec047805d014605ec238846900fa105c20a82e11eaa09bc21d875f199a1d2479187ab076616f413340a5aa061d0203dc01d087a11ec047805d014605ec238846900fa10541708f5504de201c011807b1cba345436f875a80f7007421e847b011e0174051817b08e211a403e841505c23d54137880700460c645b6807b0e821d9c11040a3811e01f421e843b11b21f343e380a301a61d24052855f0efa1e0c05480d107922a042778a8e81a3274c27789c081532a0c1e489c4814b2364068877d0f0602940548d9081a303440e8878328cd074603e808f0f8e1f3421e843b0e92034e36c82e081a3028c047807d0f9a10ec010855f04ad028e03e808f0f8e1f3421e843b066a)))) (q (q (ReplayFast.packedGroup 6 0x1549d484a30db600dc94e82d9254a0d7c11a83810095116e7b994cf1f2910f6920929d275653540d1443b86be0e1221cc51d09460b7220fc52d1911106e0168586880f24fc19543f781360dda1f9c38d06950fb635c832887d71b449c440cd805a0a4406642038012080a1f4c7c124910c4e9688312819b04fc06643e5868212ec1f243e7868200021f2c0ed00010f8601b911328350f5e0a2958d16d50f1614883410f7e0f8a00bc0171b01026e00b809a876f005c60543ab802e2e321d2c0170ab10e8600b92c68713005c5424385802e58f21c1c01712c9039600b80e48703005c5a9437f802e38ea1bdc01728c50d8e00b8ec08463005c1184355802e44aa1a6c01709c10d0e00b8632867f005cb584337802e4d8218fc0172a550c7600b91168637005c9124319802e1e9a18bc01727e90c5600b94128627005c9b24311802e4492187c01722410c0600b84ce85df005c87342dd802e120a168c01721e10b2e00b90d4804b005c01242c78fee1eda158c7ef0b7509c62a7860c84df0ae4774426d9dd23f6a133d3eb288107e612e82a70bde5adca9181f9253d095e12e803f054e1c542f79275064608dc883424f850a4a12124d4a32cd1091e00b8707090a44ac30882ad27d507363368285039908feab3929e847b0aeca984233897e1502117c51308be5732083c107284508ae04992a0833f005c9ce84a5275600dc984808100aa4554b5881a306c20dd406c819f2d55089e00b9309091244ac08a9156844b1ed41d841fd88be55a20fdc02d0682229a0fbc133114d074638992fc839b5534b4741c1920e06f64438000833f005c339848922561c1c25280552d62067c30886071dd64bf4b9087288083065c13c84a300825b5a0ddc6710a260e9c0dac1b30e7506be3398715094a0b445b48607033d06b6142968e834f14749f24079829a01e20cfc0170ce6129402b8485187e4c4a0bdc7330a5d04c63e292fe81df4ebc7ed40e186823c22069c887228903463b688c6819f1f042a140cd8682451410140b3802e025c98f811f25a2069c60980d701c24cdc1a680c2815f02bc83284bd1f6502be25c84bb1f5d00060598001015d02a626c93c6814f121479f40a58a463b0a051c38f042e40a2047cf0526b90216042808f0112408436b8f5a811f405c042c087011a3db4b54906280fb009cb05407b807608fa02ec3612551008e1b1836f085500863688666803b4ec48a99534802f01ec05280a300ba008c05388d9002e007411388150199007603d801d101a01f49ff90f30146008c0538085002f007403e80170ece0f948808020810b10e43f4808500e2122a042c0a3004621ec053405d80ba0074011807b048e2b3403e8017009a538c55d84e9099a2ae2010c01d00fa10f4688401d80ba0344564807d011e02a40688b31019e187c01188d900ba007400b80210872205459c8d1506b60d9c1708c7305c6021427f8d3d07ed033e30f843d08721cd43b380cf04550346054808f0c3e008c46c805d00fa10f421c86fd1dfe0b8468a822b0ece46541fb40a980f6029603e80171cce0132047c023014e01ec02e80a501522b0c04782dd058d023e02e80a9011e008c46c807b1dfe2b340518131157102a6052808f0046029c46c807d10560c1c17080a91a2a028c3af80cd878a2b92054c02311b22064053807b00ba3bfc16e8226814b023c01188d900f6017403e80170ece02941708d151dfe399c707804a814b01f43b3805d087a021418382ff14660854b4e408f80ba2b2403d802311b2023c59888151672028c57183430a79028e2e3807a811f008c053807b05ba067c03e807b1cce265c01182dd15c61d7c3be808f151a017421e843b1c1e021450e82e104921d240fa81f70d5223da047c02311b201ec02e807d066a1dac68a808f15922ce440a84c11661023e03e876b066a345401188d900f601742608efe804701f403d884b108e008c054876b035e034404780a3070a201c06683ed02f6106c0de81c101de034c3a880a50d7a379a052c41b014a06b20d7c5ff087a187c3ab83f7042e17e20bdc8e312c623944a8808f07da028c1c2802300fa01ec42588070f121c9c3a887e50d7a0ac2068c0a9011e01f403d884b00ba05ea066c0a9011e028c1c2807b00fa20e4425880716720c1c06680d112ae239c20d81bd038227649fe899c81a3028c011807b00fa20e44258b390c52023c1c288070f121d442668aea819b01f4047807b10720fa4273930f14e902a60518023011e01ec03e88391096201c0548b39152618a418383b3156e03341f58a0127f60f244ec40cda736255c47383b3156e0e1420d83c9036a27649fd8a00815301f403d884b0152017404282e308e211ec41c80230bfe1b8411289268153023c1f680a901a203320d6c1ad1555034604783ed01460e14011807b00fa212c40380d1155606b420d88e512a218bc9cd41ad837a06d44e793fb13f103460518753011e0e1401188070d7a18a46f340cd811e028c1c2802300f601f441c884b100e2a3453c8629019a08bc393878912ae239c20d81bd036a26cc9fd89e2819b0e144b3896d12a2239c3c4841b0ea206f40e08a7f136637c44c040a9811e0fb4051802300f601f442588070f420ecc54683d7070a259c4b6895111ce0ecc20d8a8d076e070431489b313021e246f884ac8147) (q (ReplayFast.packedGroup 6 0xe2432d86bf88b2022483a465b8c9a00f4a049729035f0e24145865b08b2415c85981eb029a0ccc934887910ee3f24435912d0d7a06bcacc465ba09a420c0a6833310ee44b432d86b912963ee4a1b908487133cc422c8f1a83131c2c24e803d0ce60cfc9cc8019071203d40c4804487132da44ae804e84ab1274339870b16d200f407b815d24623b5c12a932b0032007c04a83888d7b052c76c46b981ee3b5c303464d819a193434246118682051c308464d8c9a0334343d0a508b24202342d28720dd112601b84491cb51a0e819845520411a0619d84428ccb3b8429cc3a70c9d08ee2da823a847f057407b8523012e52949688fd9047d08ee25086730e125ae43f7853904765bbc16b464f84fe04eca5695ff11ad19067f7908524323ee22fad0631e2215647f543c5882a0f122f2caef1ea515660158ee8871303dc385881f03be0e24123930081a70d046a4851701a621d2221c48509cd0336066844308ae0912273c15309cd0f5e2ec837883f7414c8388fc503f63fda1bcc1eb0a2d0d5e35893eb279107de1488341005a07da1aac815186507ee13e81fa819b1c1c06685ef04c64e847088355054e549493a8323059e07e21aac0cd04c61c1c2f78e11274245540fa86410c3e0d541f884a50102451c01b914125a601fcb648a6302fa0de41cf839707221324654816b15ce02bc6038bd317da30145c8875310560d5a1aac0cd04c6190422193a10e0e17bc70895fd22aa15620d7c3a72c964932066c0cd007e0f5a066c6410e0e06bc1aa8489273a4ebc033827b0ce6122418796dd044e016c7b28f5b1eee3db47c185e51f02104c97084bf068203321aac1af00b217d404087070ce612945b480372d9201fc0c883eb06aa39ccaeb864f202e411c8318f1120e23ec4839828724ee44bc970464f835e17d4aeb845304d50fae01b83ea86ab121429183548c4f12fc1a086119b8602c22fac4430c821566245972884d740840468f1a835f1c1c33981af00aa12241eb84a5033e49040b28081006e4eac5b4831b271209ac9b8862487af190431341af87ae190438381af07e2129401b91412d920ae4156893102ce15648238feb20c63c440188ee88ab309fc5d78307060a2e945c3826b08510fc695d8f6c835f0f5c1f88057094a06bc01b836906ca01fc19f81a287e319047b692b90c9d0f5e1f8864100b612248ac923b02ca0f5c7bb85f51f010fc632087070ce60fc43138057094a00dc9218b69063630a4a6b43f18c82184423b83f10cca3dda1f8c47702d21c1c339867d094a3abc9218b69055a061c1f8868105161562340c4c9175e2e1c5d38305015d0fc636883f11c8a1c6c71a46659d763d947a98f451f0252c41998341012612fc8b546118c82114c3088f768c9f38740d78eba8c83193c2f7870704c64e847088641054e549493a832307fa07e2320c64f22aa1902270c01100364b4c9be821e899b00b40f583a7050a133404984e08cb30224784464f8c9e4e4432c84532042198e04590628cc3411c04590108cb3193c01a843708a612248ac96a524763ee4826802d0cb1196e1459083209a3fbc7be814d066659244394659a10641347dc96bd1fdd193e32784530caf32ec78d464f8c82193617182e10e0e09c6134911901061b34a1780f501fa43fc8fa82708c97288c5084647829610543df8f0711be0f12320c06b0c7f114cb94463d9d9e02247d84633a1fe020a318c48b1eed18be14e93388c5704ec770462988a63c6a1f5c31b07d5189e2298f768c4b1c1c33982dd03e61ea43d786af0c9a1b82311c48506a61dc43e88568833f48ec02a80370636067a034c159090a01a2102d1270409073e0ba81ce8c43051c09b8f9a8c333d4c8ce86159f0a1e1c7c546119cee06ba306caef1fd5181e04b814f265518162f7904c8bf711ac35745f98b3e3cda2fac489097e00bc8ab812702ca3d947a98341012617c6058933d25bd0596244816506a90f5e3398f451d9e015c252848902ca0b72066c3d71216241c3dc88ab110e3bac2e880cc8bcb3d141138ece8bc33b840bc8f2e8bbf3a142ef41f38a5e07cc25980248bbf386c29787330bf1171e0b385c580b2025c01245bd8dc62c0416b417b863205ec3eb45ad88e2567480b458797322e5431a8b9a82cb129402b8037283649048ab82d3022a059499a818703e60094259809e8aeb09fc838457184fe418a2b1c27f1ed9156613d827f20ee3c442a1c48900cd15060a38fd089db03dc276453d898a4dd229cc6730e121b82293c2a70e1619cc114825d0e5a1cdc5b493cd0fae0f7223dc4850e1211ea282c4c302ba497a27fc5132b6912d633b84b489f719d49b344c78b6e1c4c0e884c708ea072c92144f58e26522a279c093026602c2278c15d103e34e2277c341028e0002276c1a711d2057404c818917e9062e0c595ce89d727a492d87c12abe052cb4b44e98ce62c22273c523258913960a892d689c321a423194a889b712249d144cf8e324f32266c133012607ac1d38865112a4942263c7cf196e30aa260c0f72b7e137a0c7c46b08ce1fec0c78598896b149c16e41bb827606ea172c2e51a6912b69aa9108848f10349e041e980aa055404b931f1fb24b441d1854f284607a401241af894a19cc38381af16d2091a241c8931172042a23dc67325f511e615e96ce88e3104c20b907a88d3) (ReplayFast.packedGroup 6 0xbc467845fb860e0bd46634587955218d45564527857625f21c5d4cd2bf90b560b2803d00f612743398b6902ce016404b85c5256e29c4394838b05a90ee61dc97151b2d0ee61dc83cb077e35da1dccd590772357a204cd291a8a0efc69142d582ce016495b8097093a19cc5b485cf229a189416a438b80f6059c02c92b7093a19cc5b48165012e29c401e85c50e5202f4060804b0693098433d83f0866b0d5c5b491090752189216ad1092a3a1da42fd411f9e62193484340b7ad3235cc1d98da880f70b5403d80b7012b00f4026407b82ca0b5419a849d0ce62da401e807b06ae55841a485cf023e05f49188931012905f61048213004a11bc3594095aa0a0e2a03dc2d5066a059424e867316d20d1404a807b269a48c204ac345066a4d341a482092ace084c07995750d6611bc04a83a10ead01ee16a8165066a01eca828345093a19cc5b4960f06ee25143098cb080f7059416a8335068a12743398b6902fa007c04a837726ee559c309807a82fb015c0b282d5068a0cd424e867316d24d340128a710e8608240be42d5893a19cc060852706ba0d5c20485270ce612741ab80c1007a0b541f8452782ca12743398b69021b149c12982612c6e5a1401e810c8a4f55ec10f801f03de030c7ec934e881303dc0ef83d58842569420093c08717161c4a24357881a1024372433797d22f445ec83b9179d043604a924701e604340734247848e3cb40a58ece848f05340a38fc484632d5c3158f2c81830594293849d0ce61c2c5b482e305c2059415385cf0e5a091c0b3816b00b2025c5388337018202ec1a48345262a4d3411886b106ae0e2c70c93190e921f148c985bf123d0cde0b2824702ce01640b5809714e21cb424e86730e162da417182e1054e0cdc1ea87368bf33cb42fc8f2e848f1cb4123871a8e5b127438e4247848e0594153870b0e821cb43584741a9ce4734a41471b848e1274339870b16d20b8c1708165054e0cdc2f9825d1a42086c1da871b06ee1d0406d8764823f4c5408f4741a49e059238dc16504ba00f445b43b582ca0974153870b06510cde0b282a704ba088a123c49d0e3a059424e86730e162da417182e1054e173c3a282470eb61c6c1a2902b194e4d3419b94ff136a269c1da89b9226220ec8ee8a570e811d6e0b282a705c60b8424e86730e162da43a280c306fa52849a7424782ca0a9c17182e1093a19cc3858b690e8a4baca91846f0e8629c41234757a9f6039a3aac01b04351d4e6ab8bb318a22e8a3a8c7ef0b6a217a3a7cdfb22be37cc40a8db68c731c2c16793c10fe2466a2c3c6390b0d1d2e60c8c1b1022307a31cc6390c86308a31ccc2f0c7230920d8c97113a227344cf89a31372190c0d88c748e8b004c00f809504a2086c1a2837723ea400a3a1ca710e811c760b282a70e391d061bb924726d91cee6778ed502963cf239bc21b002a1cd639480bd009510462088cdf0ec6358c1dd8d7a8717025c15395232c560d5a13ad57f04ea381c1c5881d1b990f5612d934d05dd0f1e39a83d51ade0f1c6dd43d587aa0f3c6af473599b6341c1e58cec8e5b0a9c2f9821723560ca2133c2670d611ca6a3e949f205910462088e0b19bd1c9e04b80bf01911c7638582cf278210041924247893a19cc3858b690e3a0b3c123471d9c324d348a5471b812e01641a48345262a4b44a20934d066e1ac238ccfb102663faa102c5d904091c0e09d8fea8dff1ed408746c182961b02312d3552a26043a2c6d08f02963efa1f5d3152685067e8978332831316342284165819a062401f819f00b615cc0b243e1912a221c17542d3807e418a0cfc19f26b20622137d075044f1164831419f819a413c0c4803f20de3c94014819f011a409a0cfc037094a575c8a0826f1fe905961f0941b05a600fc0cf8165094a4eac1138489006e015c339870716d24e241f5941d0c491b8e5bc807e83e73cc43c38f36831307cc37f9391281206243718c488e033e040438f2c87e3192c1f846ff831207cca0489450dc7116437186ff27221d3483146ff8312195e32b8f76840b08148b346dd807a1b72371c189204207cca0486df88b240ca36ec0472229172e2e585c48db3172c228464f982654222f8c341027e2f422efc0e92cbd07ce0f98189019a3dfc837808b204d07ce9c88189019a3dfc7928087204d06260c4848900ce09ec8ab812722b248ecb6e939100aa17c4a0481f309d207b429784591f923fec8638341082a5b3c15d8f848a5f116483a44e99eee3df4831908d21063fbc15d864e83e7502401e81f3222613a20f9c7090ce63e8c24e85df0d5e1f140f9852f095e38b22f8c1890912455c093915924765b74066904f1fea42847e18341012600b425d85f08d8702247b2462fa08e3db478890731f6218bc7f546c1a2ce242411943479f020d1c7a246b9a0f641c4b1890728c9b42cc86396312175095625f8d1a83131934a0481892e5254dc22c9075035f02247c241898c9a06bc6a3940905c60b8412a81890d7254dc14584591f0a1afe85d8ffb02f2584a35ccf1b1fde3ee4842828b288e48620d7c64d281206bc32dcf8508b23dda0d7c64d281206bc32d83890d7e5ca232dd409007a0e2432d845920ae42cc863814d097216a43df94c48cb74134841908d029a16a43df833310ee44b42a3951509763fbc35c8fb8835f1934a04803d035e))) (q (ReplayFast.packedGroup 6 0x1642e28097256e082c19a87348197085410792310b8d032601e8165008a17cc06080c90d3e0df4065811581020fc2065c0f7019503260b28045093a00f42f98115019603dc08c811b0d4e46ec18c914d0032032208dc1650ce6543c39380dc823319cc10786a90b8a18d44988336822b059402285f30b9e127433980cb228603dc08a86a90d4e01ec06e411590c20ac442d407b893a00f40868059256e01ea089d343044a1042073c4d701cd037631a8bdc81ab0ff416b4095901237da03dc05907d50116060849d02ca19cc03d8095007a043408c80dd02d605a4ad4805901aa13243cc804529ce0d3c35b8733298e0824012809b0686045c08882d50226075c9008e2128d1044e24e840f0daa52e2022c09502ca00f403d80dd02d656a43cc84c9018205a406a8059023219cc11080450d424d0c187852b022a16e413381e508560db4a34404582ca088400f8223007a56a4001849d021a173c33986b7294e1dcc256811b008a10acb628b7a808b044c02281d9078e388491040458006127401e810d03ca16e40d780450e920ea4ab3411b824a05fc0c1956681bb04640b280c1007a025403d811b03121ceca73834f010205cc39983f1009e0824012820d045a027c1b680dd0856077a106c209007a1cec1a7877129ce529c0b989f3093a043410683430306048432a872918020f341e7418982ca046c11b8119018200f404a807b04460884130801f00361b3c04083f106f611dc1cd86a122c60c045ee96e503122f740268ce117d60ecc1dd8bb705d20ce21d9cbb51762204c5d5439b8ea64d5465383fb0e360f3c600437b803e1f7429585290b720dcc133d0db0ec9046e01e816506f601ec06a847702321a8c3528165007a0254a63811b136227541e591b1077e26d208dd343059612cc112809f066e0db46464081893a01fcb64808081ab046435186a50006127401e810d02ca025403d85cf00b203549a193150236132444f87728237127401e810d0096132446d858c8233127401e810d02ca025403d80c10ce6046c0b58169071656a402c81190d624fac1cd8744823302540b2803d00f6046c0b595a90f3203041bd816502d6132424e803d021a0e2ca2f816900b256a42e78673298e094c10382cb0c7616f404d8119022e02743b990ef058e1d2208dc03d00f6059408d86b104ce1ceca734267823605940608095093a19cca63822104c2007c133863517ba1d0c217411b807a059408d837b8426013a08dc165007a025403d80c1093a19cca6382610e6e11bc356811b08ee18d41bd89b1136a0ecc4dc437b8d5a0594103849d05964d0c259817b013e507406e837b03be0fc208dc165040e127401e810d0ce60164187809b256e0b2c9a1956702361934a2b83f088df0594103849d007a043433986af08d6489c3ae838384c2026cab3846f06ae048216ac49d0da61fecad5420d85aa4d5409040d582ca00f439d86730d4a084c10680172686012c1c1822d01aa046c396830f28ae03fa256c003093a00f408685cf05aa12b2180c03d093a1b4c18084508e7709841c8804a8e6f10bc1ea8c8c88df18943d883a914ae462a1cdc67306ae06140c093f714ae47cc3724095818212740b286730e122da404a803d298e094c8a5935901b61d7c1cd945f24510e6e04a849d018201ec3848165298e0e6c01e914b0ebe036ca5c867308de1f2c3e294e722861d443128e3d09ba5b9c25790ef06ae1fc420782b92c9e19cc384849d0f8a059431284c926b2173c39b84772e522fcc39d83070be911be38486730d5e1ac4935846f1c7a0b2a3afd35907e11d7623b8635066d1d6e02e9650816f02dc3abcd791ac20efc6e3474786ae45223a2d4e70442007c33d463b80b219cc356863b05951d0e1ea842a8a831504769814b1e751d063158f108e772fdc5f283b317ad1cde24e8059256e19cc5b487cb0f8a4c5431291868e5b016433986a5002e18ee08c8fa28b1b016400185cf0ce6088c3b986a5262a3e8a1eccc8300490f361ec83cd1b82372c6d8863b087e16321e7c72d079e30d440a8c388e5b2ff45fd880917f11ca605c873b175a2e9c5d8843f0c76427238dc0b907960b2c5d043cb93aa26c41e589b88cf71274538812526aa189437283a905ad193624e83572ac118d69aa9513194d161e61685871bf220ac6dd462b8d72418a2c3c825104620746dc437383c257440f342d5807a0b521a4cb93183a306c60f8c170e8e2f0216ac49d0da644ec22841af893a135429284510da616620c4c83301722e8a05ed221077102e613f907a80f74b9c03d40b5893a1b4c0c4407b817201ec05a80c1017a06964ad83f0821b1e0c9dd40bd82ca0d1401e808107e102d605a80b9818200f424e96c907e102d633980c102ca02d401e807b000604340b38059012e17145388729017a02e474e82cb2ace1d5c8a68769021e529ca8e40b980f6000c0b28673018202d4086816700b2025c5388e2f1f461a941a48222816b1274a8683728103000c24e930501021b5472f407b817201ec05a816482fb06942c38a2d02fa0c1c31a8aca82fb2b1c1d98a8a817741d40d78f30816b1274339836506ae00f42e79269009a013c0b380b500b20cd4165872f27d61894a8e40b9807a059403d867305aa02e405d817d00950b5697382d48bf717ec17f82fb05d234da2fdc5fb199e) (q (ReplayFast.packedGroup 6 0xa9c1f840b58ce6127400b803d021a011400d87c90fa205942e7874909aa1474242833f00324d8c2aa80b501ba164471690ff2dd2012a00dc045002e0cfc02b848502ca4fe402a83f1008a12140b293f9002e0cfc02b803d13de56a400d823b039623a200dd3990b6612140b293f9067e015402b92db08562c140dc4017808a351c073801706d20d941b382e1063e4adc74a8e451c4e1cc40d482d713bd005e073849d007a04340b28045090a173c339801701921f443e787c91eaa1d242178019003656a421583d50d361a8c11091ab01e2057405c40c9802e039c01e849d02ca19cc08a842f0e123dac0644115802e127401e810d02ca01142e7811508f632942f98215075a3acc998411582ca127401e810d0716011400b80e71a8e121408a968b130646c4ad488c3085656941b683d502fa3384900804b0ad24bb425b85270c3105f601e91bd0acd04560b28045002e127401e851f01ce56a4215836d09ba112a040c6210bc23aea00bc0e7002e015c02a83f1093a00f40868045022a1f440b285cf0f921d2400b801b0032020434d86a3044208741c7850529cd02e626180c4810300f4022811502ca005c6a391630f9e039c24286732b524b6c04086b3017215742aa84c129ce2cbc0c18189218d02e68b8888f29ce05f48634081808a1f3c0b292db1a8e458c00d803d0d52020410b80b902fe223a05cd07b017229041838a308313474c20a8a7b077a2a520c1c05520f63ed478a814723a5045600b805500ae039c1f8804503061c240b2847b0be616dc08a4183802e015402b80e702ca011424286730312060c35b81a5042606bc0dcd07b0363366479b41af82ca4b6c0738ad312ea4d5453b8a2d05e229ec1df8ace834b05940228485002e015c02a847f0312060c00d803d043e012c5148a3b0ad1062607383f0830705942f98017008a351c24e86730f22060c10c869f0c6a2ccc4198a76830705942f987910036039c01e80451a8e020410b84111dca0ec44d59527194e2b4c39f836d20f602e426e8c0313b643042bc8a36810356a49189326802f039c24e803d021a05940228d47090a173c3398f551f46148428f949d0d5e005c0c186e306c202020c1c521007a043428f949d0eea0fc200bc045090a19cc24e803d021a05942e78f551f46148428f949d0d6e11ec1d68d472b521e640c18213002e08b40254183808a351c0b28673044a1dd423d87730aa2152426283370772026e0c1809b026e04cc76a41838c42168c79740f38b4641ca073c49d007a04340b280451a8e12142e786730e160a9c9c8803f04ba5a3411492eb27f2060c38e8635194a0c840d085f30f923d549fb85c12e3e1d2400c801b0b1206248fa932701e6039a0c4c01b043655141c88163037206c47ed81371e01060e242849d0ce61c2c15392eb16d23dac65285f3085a096c2e7835b071a0eb43aa968a82ff15745ee4173a3261b3c11140af85d202ba0b3c2810bf1032e24b8264818f032c06396592061046e0e7962d1eb504666338c651012318a08bc0f50092528487f40959be602546fa4115822e2182089cdb71a060bdc65640dd86ae1fec2cc40b5893a135429285911f46163c00880b48197560481c40c78b4e167c81740c1a106167c842409b9dda051c7cf407ba0e2167c839404582ca45540b285cf018201142f9803d018e045c04d87090d3e1a7434d807b02d211dc06595a9069e037421583fb0ea503760b285f3007a032cad4834f0b9e1a7403d847702d21a6c34f87090226452c641839a819705942e785f30d3a01ec34d869f0e1200f421780dd2c3e032c089c1650436006c08940dd807a012c065c2610229026e24e804502ca17cc08b80c7007a04342e880c1019a19cc06e8f6b0192026c07a94c70196559a04dc165007a032424e810d071617cc8d585d1019a012c10a820b0196559c04d816908ee04648d889a7234626c208cc4c901ca5ca4b358b4b180e13dc5ff40dd808a05942f98117018e030406e817e822f450c01e893b0095037624e803d021a05942f985cf0ce60e2cad4834f022e03d406e81690396076402c807b256e11ac355811b05de559c0b3914a81bb045c07a8165007a174406680dd042a082c065811922960dfc2588173013d037608b81650be600f4ad4834f093a04342e885cf019a19cc0c194a10196559487f833501b9060e2f985cf093a19cc35586a900f61d7208bc165007a56a424e810d0be617442e780cd0ce6012c12982150416032c0c1816900b201ec04d931505de1a9c1bb833b022e0b1a0c1c1df02320d5c1d0956682ff031c0b28045018232a40b5817f0306098410a820b02320e020c1c4c915ce02bc6028c071722190c83a417f82d600f40b285d1093a0334339804b04c20854065811905de05cc64184510e8e06920b9c20b093a00f408685f30b9e19cc98a838282cf252471e411b80b2559433d41198992016423b89a7137226f44e682fd015d032e17085731cee3a3c13f9652818f031c01e81650182032c3849269085d032e24e803d0ce63dac97380c988524574a7e40c7807a059402280c1018e085c108804b24620d8c02b83f0818f00f40b280450be6173c06480cb02321a7434d807b02ce03dc0898019018e45341d884108233059401e80c90ce6173c02285f30196528408c926902cd046624e803d021a) (ReplayFast.packedGroup 6 0x360c2818b5e81372d3461785031809009600b91d50192473405d923f090a2cdc0408cf30d3202bc1038c8d07fe57e404d85530abe075c16e84a7007a0094641891e815f4d44a36804b09ce075c04dc21301360462040c02304fe03ca024c015008a01c424280c9012a005c8ea820f0a9602ec02494e70e760e3c008820a8093083c2ae80490aaa5ca4040841507923ec425e8d66810336fc21f8dae8047364c1dd8d6c802b011403887c90192025400b82db23aa17bc3548183017602bc8e6802302421a0421583ff002a02042ae80dd175e33741de8ce481bb03741e983c11ab503765f283bb17ad02063e886a91a4217bc00b85eb0c2e1a5459b81f9094e00f41778c832c31005610d80150096075c0ee8213023203cc0408c3a815f1aa43e4801705b6083c31b85fb0aba1a0438c804880e301140648095002e0b6c8ea80af01ba098c13092210b7203948dc842b06da0ffc26e811d1bee350c6308de500e215e47c882bd1ee1047608e80a321663f2485d813d1e61047617f80a320e90376064801723aa037432f94c701ca4734991821e81bb032400b91d5244216e407291cd26a2087c02585fd03ae32c42a0874a815f01140648095002e0b6c8ea85ef0d5202ec91085b90992350c67980af1ba9036602280dd0193047406c8263131a4c6c06440d9a31a036208ec5ef0d52383c8ef91930239085669086b30cea1872109cc191b260ef46b6420f9bf61d3c107882d10363822107c74f1bf637244098dc48417005c01e855b094e1a6416e40bb814602ea0f2c6f52189037600b91d501c902561538017012a107412e80dd2c6a0c8a0c1c7c922c624640a9852306de34b206ec41d0846037208ccc2f102630ca08bd0870de2422a072d2210b721d3a024cc2f06aa2fda022c045291638cc155804901a318fc34240498bde033402440bdac6242fa024c03d1a9a098c0288dfd01fa4d2c86d4045808a01240af9344809302f402483d0813f121423e85210a3e52743574049813e02f400b804501a23c14242803d2b5210ac1b680e50096075c0ee80490aca159c673916108e61142072c215040e033435783f90b9256aa068cf05002e12141ee86b12a1e1ad42f592f50cee0394068803d08a103962b081db0ad102f604f8423054e097405e409f812a06e40228485002e02e413a8b330efe200c97b87ad081a1ff4456836d0d5e57e439f872f0e7a0854107831d094e00f40129231013d02561539244808b4554022809501ca0464782801726ba186c34281b9030609ec08b41839e0a005c9ae958f0d62048421583fb07fe060c0518d27023e0a5c83a41838a36060c67981db175d060e2b185750f7e17320b2c183185d04861ca838d023b1534ad441199e0a005c9ae861b153217cc358827b0d0a06e408bc741023e1bf408a8a030c02353a08acf35022702247c440e5808a025415386b10be62a641228017054e1ac4a5b825d0c89037612e80e4812b4554022809501720a9c00b827b094e06e413a8b3310064bdc3d687fd06d61ebc30d82dd0d5603741098cb1023d037608f87410dfa02d205cd13d0171028e37886fd20f1025600b86b1012a200c97b835d017a028c20840bd809e0054b109326812b49140b9827520f6005c16d85fa808b455400b80452b1e230c01e80bd054e0b6c06e95a9244216e4215836d07f60ffc08982130812025450190cc812b025408c82f500e23db2089c1f5009648c40eb8049069251b408e8ebc81bb011405e82a7007a17ac2f98215043248842dc95a9009648c421581d715820dbc1fd8bd51d7a4c5409040bd802e0f7490786b0808b01143be877f04ea3ab2022c045007a045c06680dd040e084c13082530b7202f4089840503c6079407b81692972112c02c834c81bb005c06e82a705b6045208bc017008a037415382db042a045691085b90b0e41ec6a583051135044e1fb8ca681cf1bfc653805905b9037689e80cd0d9e464c01e821f0bfa1e443cc84510e660d8426e40cd88ce3772022c0170d6217cc06680dd0146011206ec791244216e42c3907b02260b6c06e8ced05e6332a066c6b10bd60f7400b94ff0652028c066841108060c92072c117253d0336105825b21ba09440728c7a802f04540738707094a19cc00b80cd1d0e2da4a694115802e033408a867301ce059424291ed25ca1a1208ac0e702ca4b940668017022a1a120d7c27d035d05ce89e817281a31e0c0684211806e4b4a106c31f2bf908262f584fa83f312147aa41cf80061a4a0d7c6f316ed06a61418c44834b0a142c04189851209da0c1c7851b3905fe24c938e82fb0e1c1264115822a059407385ef054e38ccb5b95f30c72039c0b296b70bde1c1c12f8e111c66473406680171d0e07e20b3c13d1f850456073816525ca033400b83b50d0903c60ec805281cf033400b868681bb0b9c1728ca280f7059c03d40d9a326477c9a8839f009503269a895a880ff00dc03f96c900ae0d841ba80d90742081c94f40b9a3261b3c46d8f92816b10543ab401b8962006a022c5b924420f1a00dc0e509c5005ea04801680330dc426e8e2c802f03340228d47002e0cfc02b801905c215cc73b8e450e62156200cc045002e0cfc0b2801b0f9e12746a391630f921f4402a801900ae147401e810d0b9e1d2426a93630abe15542618591016a483466994e717ba))))) (q (q (q (ReplayFast.packedGroup 6 0x12484294890951012600d8017210a42fc8588ff91c4a1efc09d80491e5e5acc8aa8fc720aa12fc981955b0a8901268588017065a42fa00dc04900361bd43f08807002e105408e40b5a3aa0d7405a93ad0d5d047617182bd023a54a40da41e5a09a075615e80ba836b372478282e3057a523c6aa418b8dea125433882bd03c9011602290810dea19c415e931d1841011624f80430dea1f840da401b808a023c0ea808f002e201c01280490fc20114831818b005610d400d41f19c4a14647fb41e591ea0caa0dac6711271006e837849500ae19c414581b502a656c40c0891b2bee007c00d8fb1272e051c02f8c15170a15dc43941b5851619c47f589e50a3204dc0da41d5a4763c420c5c49f090a10d424a80570ce20a2c0c5887311a6394c2878feb05ba57dc33b810f08064c120c5c02b00be04dcafd4045831610d4024802503aa00fc788907129be5acc7f58fb11c9601120eece43120507560c58025100e00fc14586b883a7571c967418b85a600920bdc8ad1a310376401952903150126012801701ba422c20a817b20b60a440248f3529be5acc7ff8fcd0a3204cc1a083a724a2067e96583da80930a4420a80170092067ca168fcc833f00c40a38d49068221d471f8887074657dc7ff809327b105ee00b908b004a005c0bd4183829249dc897823282f757c49ac866e81e714b421540dd804a005c01f9078811f00fc012c025011e3e0c83980891e5e48ec2449073002e42fc7c190b1057e14e4b528ff8811f009407980dd0dea1f845018807002e105408e9529011e372208ecd552b1e34da06ec0f301ba0094831923b100e0b8400a9047086a3db403d907081e703740128807002e3a9c83c801520b648ec00b8489216e191c8ac8fcc81bb009406e87e1092a03cc37a811d0243280c05dc6710176533a08fc6f50fc2201c0448f2d0bf2144432387bf10623b3c4b7925b2c5e14fc9338230823b201c08e8e27002a3d9208ec6590bda0052079c0dd0fc2009440382e11e22005482380f3090a0a1c00b82ad05b6280c4568cd481e7009440382e1002a411c7889063086a037424a90710a22280c82f40dd804a005c08a9078812b19c41618407049d01d66fb958f1b6d00969c88024808b024c29b4025900e0b8c1708015002e009424280451e123cd47978f1b1c3e1f8404a807503e63cc404085d90de2380c89e8e08812b011479780171e6a1f8478d880705c60b8400a8f09004a1214767834101e6025425e85a3100e020c12480fd01ba35c46b588c103ba09d2079cf091d9e0d0479780171e6a1f8478d88071e6202042ec86f11c064ca46ba40dd8b4612f46b885551ad502467678f1b006210d400b8f3503d60a1426692851dc222ec221809110c903661a59503071a37ea03ac26901ee057440f92312516077c11c89c6808b005c0128485100e0b8c170801501b200ac02280f304d20254041867f04925bd407480fd023a0484310833310ea221c06e8ff900ea3f1a06ec6210fc2047c7a285a306820372090c80702a6148ca1e91731582074c107411f8fc21884199887311f2168ca1f80dd06823e6a08ecfcd022f12f46a4933f09dd03ce82a8f6504d219fcb7a8fad05164ce42218fe6808b036402280c988b242ea022c80705c60b8400a8025002e036402280f3090a02043f080c91f0a17643788e031d0a07ac18685171ea63d140a9852326d24b4408740c9900e0b8c1708015004a005c06c804501e61f8424280810192045c07b96150099045e14e86bf1f92054c2918341028e188c5ed40c9892a1f8406440f3802e039622c90c4808b005c40382e305c2005401284850102416c82a90570fc21bc402240d9802e201c17182e1002a42147bb908b0fc203642d1809504d24134041867f29923ee41a0814701bb35c40788bda81b3421400b908b0fc212648268117017902063d687fd23aa5b6a022c7871c12230c3cc86cf2c720c9a012c0251e3610d479780171e6a3cb42888ebb100e0b8c170801500e23c22012c80705c60b8400a8025210a42c482a92210f7e053425c94c4804b201c17182e1002a020402287e1092a02bc7c09053004a48842dc867f04923f142648341097a3592012d053100e0094064c6f1017b19c41619325017724fc36440af851658c2022c081100e0b8c1708015002e42dc022905a8103201c17182e1002a420c040904c814705340cf4095ab1e54a4945408180520a749dc407b8a2201c624c81eb0ce20b0c1429292809302f485b4045853a58c2012c11f20ae0a7479840238146079483a4015a2aa02540dc8095008a005407b80230f921f440ae80990c6e1d24a4e81f1265a13042aa917117c20dca011c01501ee0114064809501b248fc02491b900460d142dc842b06da0dcca7b9468804703dc0649625004a16e4011402584c64d449694023802e475459b80bb004633ccb9186ad004a4b9c253402380f6008a024c015008a005c0248217233e48c43d48011007a129c1db40498b72005c04a85ef0176011435480d9247e03248ea808119e500960bd82dc802b0114064801723aa01c424287d1002a0094131865f1c22531c25382150d3201241d29313041e07c4adb404984c61382012c015008a01c40648095002e0b6c024923f017600948e685550aba07540ee9539013602bc6928c4d0a76356a057c3bd1b4e) (q (ReplayFast.packedGroup 6 0x1be408e9056846757a4111422d80d21b5c24582298a2210d433680eb120612e40b24223892e144421a93b48443052c12a421f8df21bbc8599409216d0876288905b1f9a176c2ce86c0843712e49d8890902c904762ed8031086a047210cc8610802216210bc3e9042748acae0420b8cda4f6a05ac20b016a084a10ac0890915084e36b820f88a61a12105c0b500d23c6c841908105361444b9480850416413401495890f45082e840829b1cf20834845959710e649dc091d42d1f71042625784b1024502d6034803d016a023c08486d707e2081c7848ebb1e5a00c42ed84970a224ef479a94091e621be41218200840f02247b285db24d20d1a084c759007a3c6c8418e792e524134042849f12b600a4aea96c902da061c7f781392432017c7dc887910e6535c9e388ab21fa090484381090bae49c205ac03d040e1b5c1f880b51d763cb424b820b2dfa3cc2105c511086a1be42ea93b4816b0a6c04492690169081e78d972915ba0212101c4372ad107e614182b31a0506ce33692a716a1068e82983411f89068685081fd1fe9059e7928167214105f6859813d1f9105ee2968c8a82cb14442ce959e82af04fc5a4411d8cda554c46a411b8cba398433341199826503206cc66d03d60aec94940d3828e034a063c03b007248a205ec0891f0102d67a2813d1f0102be3f6885e811f0a5414d8f088103080cb3d4069a0e6012484286d71f0601a485e90b1210a41cc04090bf0dde19ac44e803d220212e400e905481034214a0484a880ff13fc27c854480db02c49bc854480d301b491d806880db1b5c7c1806d20e501d6252930900ce4eac9ce807f034501b60448f2e80d3022c8184049a17611648424025855a1ac2007c807002e006c007802500d242fc81890730dea1064024842f00da05645fb86db027e3f1a036c017217e3fe415e83a700d9012681880c70b7e0122036cd7929e634da034c025001e006c8188f2f011a41ca012d391001e00947978087007e3e0a012c01b2062003e00d8807002e00940578485001e01b4217847100ea148c0ac934500d21b6c31180810fc2023c82385f11f61020682d85f11f9901d64038471090a169c00b807504f60aac04087e1092a023c7f589e5025a05c4ac284831221020683c8fff20b607dc36d8fcc80eb1214033406d801e02bc24280250b4e006c403801700da1f84217847100ea023c78880870101023e40386f51b92200c97b87ad016902064038471085e3db410380171b7a200ca94840d2b9d01d62428807002e22b467b8dc90dea0ce2036c01703f1003e9c8803f001d00ce43192992605003e00b8025015e02f400d80d90fc2105c24285a7100e003c30f86f100ea00cc03682a70102023c0b6817523c63aec7b283d71e8901b62428017115a05ec047817505163aea007c8070b82003a019c01701b21f84403902b02360684019827b054e01b475d8ee10a320e9c5c586710366245a036c0871ea60c347b24033890a22b46238b850aba1ad4637958707863152007c01701b212543f084170b4e201c08e827b054e04640078ebb1e1205d40f58671049e0b0c87c88bd117200cc01a8913126e3c942bf86cb09a217fc227400f892a10d4171800f0056050c043805f1c523d9443c887310ea07ac33888ab10d60c0c443827300da234c16083a30a2a4da47a28517068217742e9843f03fe000439588b502f9046608d81a10232563c62b411d802e03643f08417090a169c40388ad02ca36f408c8157023a3aea0abc5a70286021c14e8c1f1f0a3d940ab85348233046c0d08c66817b02bc24280250b4e005c84587e1092a02f41548e8b1f7215f49f88fee817b006c05e40af804a169c00d8807002e16fc20b8119015e0124217820f028a1efc105962f1b76122448191d521fa36f43f0907901163e24b30905b10c6191c7ff93af1f99083e85b86f520e1082e20b85a7100e1efc6dd91d51b7a1f840fcd2a320f102be9c880ae823b05d43278c66815f046401280af007e1c02057c0af086a05143df88a0815f005c85b80af1e690466012801b100e16fc2d38017211604643f080bd09120aa40b28935050a413208cc5a7100e418c84586f508321f8403a40d99e6a021c01f8f88817b00fc32b40258036201c00b90370fc2009480b86f50b5a0472012c01b204204642428017206e1f8440380d9004a0aa40bd828522aa4042012c807002e40dc3f0811901b212542d18ef7002e40dc01282a7202202f401f8f5a804b121401240d9823207e42d18807002e40dc24282a9115a1f8406c8207900e170206cc2a91d16121449a8fa501b240420fcc8070232170400b90370de200fc0fc40d981b24aba0fccef72066121421a8017206e3d6c134938b2dea4044038824f061a143c4358fdb10f20ccc093942082cb22b46844119886a005c81b902f0a2204640c5901682334e4400b9037205e10d477b809b805623ca047cc6d0c9e3722024c42f08e236da012c017115a59d200dc807002e009400d8049210a42fc04790730dea07e40a994df123657dc7978fc7272e10540a38bf707f610ac1cc83970232059404d8555183107e68398ff903f23cbcb5991551f8e07dc82a41f99ff2005c85f9073005606d614b813700be21e44358778821704dc14583a71dd2017c15c887910e6573c43590fd02da042a024c01b004a) (ReplayFast.packedGroup 6 0x2c20b3c01702ce3cba0c0c09b2aa9059e7968f1b0a223cd424a843508a63c94b7e95bd1e11044e15f822c8217091c1488341180a33ec6b3957901e103ae024838881a71324116409b806e5434add4049801a026c024907b20c641cc01580d320e212142db87cf297e042c7f540d38b3a5254a16849f1f6257540e98fea8093026c006804901d650b406990c11d2a42140b3811281a7003404d804901d650b40c08e77211a16dc3e781671f72009c73c8e77090a413401285d128aa158425b80d283030034a1681811f9e061c8008281243205b422990aa830f38c424f85e88303044c18f81678bde131c10841138b6e12143e794bf196e00942e882970c424f4c25b84bd0ac238d4a2a40eb8092026c0759085216250b47e384a9093e256cb7e95d502da41547fc8e250526254a075c0490136003407590830b3a044c7f78139285a3ee4264813d09760bfc17d8c051baa076c6d7411383024a3caea8fb9027a09ec149860525e103ae024809b285a57c401b845301d6543424f895b2d7e51dcb6481870c1e5b9cadc40eb82ce0a4c82740498092003404d80170226083c84687cf210e115c840930515ba03aa107c00d02fb005caef96108227003404d811302fa421c84186f3285a16747dc84c9029212ec60284571baa526c840417d813650b41078add02f9083e107829303d905f614b817d08ae059a107c45902f9044e00b80e52115026e00681b9013639bc73890631eda41cc08990710b6e12143e794bf1fd6116483a8c2b02ba326c99c862f04f6522a089d06308a641bc01e845920ea5bf493490471f620a1c09e409b802e047404d85b7090a1f3c65b94bf01123ddc7138f891f063d4c21a8c2b024e05747a284bd052e4f4c2b585d10cd24bf204dc11301123e047bb8f83086a026a089c01702250476044865a815f09643689229015e479c107874881d75afc89f802480d3086472c400d801a41dc114811d001a01a4075901720c641c436d939d1f623fac1f08b1e81d70034218935900d20034218851120c63db421a84b9007a116483a940920f24404335904701d623ac9d8422980d2003408e9063043748ec838821b08a6411c83796fd0a5d0476006811d20c5082e3759402823b1b5c1f8800d1e225254297803d00565bf493490471f62111425e80d2801b0474006908880eb413478d829b1efa14ca030c1530a460604aea950b2b9e119c98794be801b04740068069211a39dc1058f7700c2408411c8229090e4e7403a8fef2a82422a11cc11d00d20034846820b1eee0184810904d0452121c9ce86db22ae3fbc7dc8127005a2c7c04988950682221c07680aa84530474034800d211a082c7bb8061010a3c6a030c0371cf248ec2db8f1b053608a456e820d210201848459725086e19ac11c826325a6535cb3c8fb909a6051c2b58c0f02a63fba11ccadd210210dc73c820d211600dcad48e77210e013c300825316de46846f795cf18d20ae42b79264845316dc0d4d23b1e36413401481a902163fba0d4d04d24763c6c0a9891b030206a4ad8420b823a08a4035811d001a48ecb9441a984163ee208ec6d703523e1c08e81a9001a48ec240420b85260adc0a38e3d175106a6105800d00d21b5c21a81a91eb60fc436d939d1e8a3d4c58f85191132165ca9e95412706123c7c48c4928123dfa0d4c6d701160fc49ce8fdb090e455c09381a8844719ac00e420f8c121972105c00d24761b5c105822304c6531c10742378b6e45c40639230844748ec11b8ebb1e12114c342803d28123cd493486ef0cd6088c31e423781123d9410a803d28123e2493486ef0cd6088c7a2420b8dae5814006923b011254da06ccf53047e3d12006c00d2112003485a86d7001a3e1c06c811d811640d206cc069001a0364aac96fd2855036682c9559097200f4026926901d23f2c35e814b0682070205ad6fd0915003605a8069023a420c28880d9001a40841148f772926240c10588f90df25c9c843940926124724840420b853219b4916400d8a2239e40068f7715ba08348408061211610dcac8400d8f82144424b800d0df25c9c8439409210208cc21b859d1f7212ec105400d853206cc00684612abe24a489a93a681b3413406c9021046e42049ac874c846f420c8108511086e123c1148f7709a619b4ade93bf2616422a114c08b2041036684180d9007a08a4a04935924d2422cb928f771f72132415f84bb045b0b6c69f4229a09a0a5428890870bee1be42eb8b170452117424a84970d12422c7bb8929257e506a06cd04d052a420c2889081086e123c2ce822d01b23dda119c0f702b61f8c031422da9be3fbcac4890309fd08a682690870df2175c9da411d8dae04747c0808b205e08a410996fd042d08a68298213007a087c10b940924d242dc7e2866b044712f400e421788b242ca109c4532141047636b80690426047411496fd0a2230f437c85d504463d6c2d08216844730f42ea86f9044508a610986d700d208a47bf8f5b0cda4982114c08b2c01047610980690a221b5c21a8229023a3d9414a85db226e3124a048f89092a5be2114c21300d21b5c245811d8a22125c08e866084271b5c034822d04665bf41148f8509721be42ea821302c908ce36b82331eca00c42ed84b92ad64ec2119c03d092e08cca049269043b144421a9591043908ce24b85110466))) (q (ReplayFast.packedGroup 6 0x3ec483181e11fd6144c11084450baa411c10cd075041f5bf4a4a41e18b6a48ec0a896a5030a38840f1883b03c102be0108049015e12248ab812722aa4564b6e801724764cd40fb8205841e42da0fbc4c904fe0b6c12c81dd0406081404993e303ed0816017827f1ea63ffc7f382bf23f634fc45d8305110e22a431340eb81d600f424d8166840708148454167889652f41ec40eb84fe03ac22b816683bb3e6c7a28fcd0932061a057c021009202bc84681dd1f9e48ec85c90cb0fb21f040a582032002144c12a85d10bb6175482e9281218d080e7e7923b217242340a881e189925bfa0eed23b2172432c577815b20021f643e0813b18620bd4183830517962fecb728b9c815f0124010923b016e13240578fc5216a420c25e816903ba087cb7e94c70346528c6b341dda476084a0b4c217210502be05b85b5266a02bcb49803d093604340b481dd298e1e7ca5c87f30842194c42f41dd9c9609640d990891eee3fbc3e085130a8a242c435823a836706cc017942b0f82077428980930a8a241c02688872559077622c8ffa836711647e441698b6a0544b528185282a4d5471040af816e096491d84c90b6a4cd409880af02d242247bb8fef2102124c10141698b6a04c472581690f72114c8538e871d123fd47e1851304aa17442ed879f209e0d74131910129ce4d420b4ce4b0b6a114c8538ff51f861f042898093005e37642a2850726f502beb0880ae82630544b528529030a08fc59f40b78b6a456407b815b2d76119c235923503ce07840319283084a4a7cb7482ae815f42247bb8fef210e420437c84930a2610dc0d940218092008405780b720f5034650185f4816f418c2da8e711cde114c837849b0a5e353409894b8815f008402480d11e6e02bc093824d0a3a4cc2057c04901a23cdc01080af090a16d43e794bf1dc21474998815d1d9e024c9e584b7002e3cd499a8ebb057e3c6c01784531e4a126c94182db194e09fc1d38d2b198a57fc37982ad11063cc405680e925a902be02480d11e6e008479680171e6a4cd475d82bf1e3612e40ee80af099202dc0b482db177902de24d85b51c3e387499a8529030a521ca1d92830b2a13643f580b71e621b448f394b90cce18243c540b7802e3cd475d82bf0de608b2057c49b007a16d470f8e1d266a03dc57780b71a9a3a7490e94b909b2135490f8653015e1f2c10c40b79dc2144c25c80171e6a3aec24c80b70f7219c412940b7802e3cd479886f301ee00f475d82bf016e108491891331a7e2d646a18a1f0a12354205bc85d10c23b94a8280b684b7141c05640d180924cd46cc8049004216d499a80d1007a126c08680891c4e3ddc22c94b908963e14098c4d909aa182430792290262178a12cc4bb09723ee208ed33501a102a624c84911efd0086024811d1e22008409b8147015108de0a48139015318347d840218092047483d8f1120ee08dc010851d20f241ec147843109364a0c0548fb120c601f443a88ed1ce239bc87b84bd276241d482394b90c1e43fc96a40a9893639c4737906321ee02a483a4021a0e210c424d907720f219ac7388e6f051e1f0412c8fb1004e12ec03e820b10f221dc83a8597225a35343468545297213642e8850f0c1e4a0c1bb878f0041096683b87c1266a3db483c84990cd62bbc7f5851320c6094e21a84b908c901fe3e084370a26234c481807e846f094c11b907112963fac7889077266a3db42768fb1051e009cb264237846e094ea04826e846f4cd47b6906f092610dc4a58feb2ad241da08ec049023a3cdc2da823703ba093428e849b007a049c9348ecf02663b840c295cb2a7109462648d3e849b08c45778246846f4cd475d822f1e6a126415f8f330cd61bbc0ee849b007a16d414c82371e5a1474941824d1d9e3c6c25e8459003a3cc48808f08849b03dc0ae8c19175e2d345e384fd056e142416f8c0525aa30bc1af84c50f2d08de33586ef007a5b5449488fb2cba1b1a117c1dd28120e220eec6291e49047602493351b32012499a944f023a012499a822f049a02247c08f89266a077437793351c4e00f424d810d053608dc7a28f7721ee12f41508f852dfa3d9211bc5b501ee057411b81e1175e5ba415b40a981523532126d33501123e24377940300563dda0eec137028e0772124c5b5030a5b4c0a9824901be078c41d8592849314740c296d3297e08fe06f8e9083bb17947a2405f829a0a6c015805f03ba041208ec049045e502499a811c84773df4766422f81124cd431841dd90f2165cb6a944e839700f416d895b2306072c31641878ce20af411793e280930034024848922ae049c91d915922aa5b7400b823b03e2083c7128229040a07740c38ff883bb077476c42299f8e3ee47d68495045107c685f908b216e3f347ff81f10b3a0e9c874423ba0f241cc8238feb1f6227940f894aa8473061c7fd41f79f9a074e7ff81f720b506060328181041e38940e99081209e08a621a95bc841f420c7fb8fc520a6068c01784bd299e024c70a41d383a6114c102c1871fdd074e2298fb8830f024c9f14181820a422a0b3d0811f864284102904e81d7429486290b303763fea070c0290526017a024c0491e2203ac024800d002e387479b8f2f1e363cd470f81671856049c0ae81531d9e3b8401784bd01c2060475d40e181260afc87d92051e4a225444396fd01c2) (q (ReplayFast.packedGroup 6 0x6c38f86dd2c210116148829920b10086010807521063c6c05b933501824214288808f002e0114845408f803650b47dc86e921120a6c04740b780ea5122047c259016d01d600d8021100e017c21a80750dae4cd400b808f1e5a3cbc79a85110315023ea169335002e000c04d86e92be2019404784a88217440c93b408f811e42dc82980bd8fc20752047c2810b3e14440c182291f9901d600d8021100e017c03a808f01475bf4aaa408f80ea3aec796801b00421ba4784808f0b5212e400b8f35057e00c4796841505221efc051824d023a242c48388c911ba23b418494730881028e00b8f35023e3cba047c01b100e017c39094092aa901d600d8021100e017c03a8089016901d605e802101123d942d484b90526028c08e96311f05017e39280170e45008600d8021211a420c78d805f0e26422414d9449266a01d4842405f80423c6c841908700be023c56e8648811f4cd4842904d052601d609e812280bf5124010c01b0006042c01086d701361c4c2f440218216008479b801b0e263ccc386955500361ba479684b91e6a19ac00e96fd1e110086085801b011e02f400d810b004201d4a2796fd00bd01d600d810b00ea1c4c6cc407580ea0852085c10b02fb05f436b41d785063cca085d53701a70224b0240d184b6571203ac03d00e9023e38981b080eb513cb54808f040d00863868d988037042c03a80170042201c00d933501a648ec83c80dd01a1034e03a802100364cd4085801701a603c6b6e915520c641e47b690711fd6411c21a851300e1034e06980750042042c00b8f1101e2008c0eb96fd208d075e08590631e2200ac03a8021003641c411b93351eda005c83c8113850e5912078c0750042006c0859071046e418c06984b90b52126c137803d297203c493484c881e330146ea80f103b2194c5b3410b81a600f403a80210036126c0869335002e201c0fb86f5021648ec24285b30a3a0b6c501841514d234dc25a82dd0cea208426a8113256e0c44a4e815302ba075c9968c8321ae012a089c2ad04fe333a085c02103ee1bd403a801b266a005c403810b09125b748ac84e905b6280c26481f91a7d042e01081f70dea034c03a801b266a005c403810b140607ec04496fd0172185408941fb80ea008400d933503ee042c50186f501a6005c40396fd03e602e4089410b804207dc37a80d300ea006c99a803d03f63ddc7c08f650b5212e493484c91e8a042c6ea41fb81a6008403a801b03ee126ca5c85ff0dea12640448b751e1107de03a8021003607dc03a801722aa07ea0fbc075002e008400d9335041e48ec24496dd22ae456485b812703ed083e00b81fba66a045208ec24d2c4d034e069843082270b6c6a840d380ea034c91d8021023a006a06ec5b302a60614afc81e312d60ea45bd40d380ea008400d9335002e03748aa9729022a1bd4069811308660b6c501825082274cd47c0807522aa3aec00b811515de0cb47a940d3804201d400b801b266a03748aa81150dea5ca404482bf1e5a044c31e84bf01a5044e03a91550042006c577866481bb01d4010801b266a0374b9481fb099207e42458017022a1bd408941fba66a01d400b811501522bbc2458075002e045421a80891e123cb477085132b79037603a802100364cd400b880709125b748ab915909d209fc16d812701ba07ec0ee87bf097e074c15f86f51aa634fc8dc8d0c81bb3e247c08f530152061a057c77f041a037203ac07520ee008405786ed0dee41e483a9409086102be057923b0042201c3ec807520ee41c43dd9063043612e4839821f0992056c5778703186102be03a906320ee0084116807520c602bc137823f041e411a11fcfb120c641dc22291b711e2165c5ef40b782921eec93b83f510ee118cb0e40af80ea418c788907700420a3c3de80af02ba02dc116c4590dda41d483c80c5a812525205bc0f720c6116483a80c5208e4b54a4a40afa0c6201c838862b0b522bbca8b8fea80eb01d491d80b7216a42240578fcb097e008440387d9082a052c3df84c90b5230246ec81db1b6102be01080af23c21bf48618103a8125562057d15908d603dc91d802102b642d440387d9082a1efc6188dc7027602bc7fe40b780ea48ec01086fb0206420c05b84c904b2087a05bc0752476040c84180210f761bec8ac80f708d602da081c0210df601d491d8103099207e410fc8070fb21ef46ef41f984b233d2062c5db0d1e24b496088ed2bb60312081c23300e902de0ad9083100e1f6420a8c311b8e04ec7f780afac4a195498f40758c0602bc10f80b70536008437d81031eee3ee473c830b00fa422c43c820d2bae21ac03a41038f7a5aa47a2814706b102be10f80b70536008437d88070f7a02bc7bb93351ed242147f785a3026e0acc0fc8baf1a2e15742dc40af80421ef407b80b72d5202bc0818f53026e0d62057cf81015e16a4a8b8f52843f008437d82990f7a022478d84591e62087c79786291e4a00f4a04849b089a3cd42ff8499057e19aca97868a843f3c6c37d84591e6218a479294091e6a1a2c3f08bee8207201c57793692c4a234498d824b0caa09d205bc1031d7502be5778f691f063ddcb188f8080930a3c03e40218092008491d80af20f641c405b801709125b748aa907922b23fac725904713ca4c0c7d8809325324b8a05bc0b703c341dc91d90710f82) (ReplayFast.packedGroup 6 0x31eb1c8384800f19ac161828903d64a4c00390f8818b043c3d980e6818314a418940bf837a22ea054c0a907d102ee0a081c1201102d6289867126060a14435845f11a902be0a8870f094206142948b3f282a4d548ab859908da1b8430580de81530e9c486409b851a07f2047c4c902aa02fa03bc037083e05ec025404d8f82176c9d8804d11e2118ca9f404da86a4ec2022c49b297200f42e54021852e075a00ecf891eca17641218c5e8037128c01b805709124e4c9d4929d22ae136c16c92a518b208d41684003803a418c010801b0006023c00e94948043008400e9062804301dc91d8021003a011400e90771ce2006c001821b20e6026c39085b503c203dc0ad804d018e079a04dc01d018901f60bc8093287e5a1c9ad4077803a0084788802b292a00f4b7e9269208e3ec414384bd00fa21e443a88ab110e18442ef84ee80c3051c1504021803a00848314045802e03c2010c52f003b008491d80451e36011400e80771cf20834845867115ba420499a9085006e026c2698281086e0844b3c95a900420184057908d01e610543f08db480c350b47dc9335210a16dc030856b1fdd026e00e807715ba011404cd681210101de03b8045804248ec02280990146007204cc045004248eca9b4045808a0074af8817d0089024601e94b92c3223f474b404580560074010801b008a02247c48a03016a017c38f85b70f9e1214a5f8ee91ea50116022940901a5011600b801d004248ec00d80030dd202247bf8f87050211543368f850e1a06c47c38e2b0f7a142c1ac813701b10076010923b003a3c6c00e8045004248ec0489335093e256caea816d055a0a2c7be8fef0c8204dc0ae8b72812301dc00ec045004248ec00d8099003a1ba47848ebb03d609f411e8f33002e3cd424c928516ea22ec2ff88a922363cc438994b90936024204cc03d0036000c99a86d7260a026c24f895b002e1214a6a805f2bba16dc3e7845109ba162c2558560803b011400d8003003a023e04d817c803b011401e80212476006c047801d01321c4c0d886c32476006c3748115140619c404494cf10d622e443c893701c20cac7c1926901ba3a6204cc2810d8607ac08a8089299e3d647c2408f80361ba400b86c301825132022c0212476011478d801b004248ec0229449266a02643749081210a123c04780170e26422c84687e103c9023e00d802124760114a24942d1f724cd48428281011e1c8425295d7248649cc7f740458132008491d801b0dd202a402293350dae005c389806501233c247978f35017a3cda022c0a90132008491d801b0dd23aec7848f25057600d411e8f33002e1c4c0d88091082a0112054c09901521b5c00b801b0e261ba405d80c388a6413a05dd33500ca114c85190a9057a02ec3f085e8818300aca9885db05da0802054c099004248ec00d86e90182045436180a9003a1c4c0d8808902420c343f08f5301ba3e0a060c02b0dd2005c38681b90112513c7b295310f7a176c1768d8481335844010923b28924cd400d805f2102421c047904d210a123c0d780172115023e01085b72d524cd40d4908480ef008491d944880e70d040a380aa808f014cb7a9496808b48ec07b815d01320134009803b1afe030c995835d071a0b7c69c933b1a65007691d801b0dd20454a2680890cd63d9400e848b097a00f49348f4480430084022942d29be00dc00d8003009a03f40238e7921063ee49998202808f0084022942d29be4cd436b9661002e12248ab81270302072c98240458042006c022801709125b748aa915722b2019c09386a300e6011c38984c903f2081413f82db03ba023c3df80771a81023e8669001030e12647c540779406074a039d08304063ee2023c055040a09fc0ee80eb03e2116411c40458042006c02290831eee011c1198fb904b2420c84486e905321f04275887f011e4134b7e908100e610dc01a866d16a20aecab48de900ee24a47f7851102da44d40a8908512565052047c14b0f821ba40168341011e557cb6a846321161514386890b211a23741e2408f925a24bc443912d01620004a1b8547012603a4842859b27ba3fba023c0451eee006c38f805f2106422401086e904663ee40a58b51125224bc89a912d047650dc4a59084808b011c022808f0036201c39094090425023e023801b008a201c390940900421f6420a87bf011e098c06081f9099236c46558f0505da03546a040c18036000c8ac80f702b648c426f8013007600e439c91f71fb23f741b9818f0b71023e02287bf082a201c3ec8047004208cc0fc84c91b62023c82c8fcb06820fcc6b4408f8f7e006c4038721281201d4b7f92010b52376203ac4531f85011602380452dfa367c02280472dfa084c02396fd2ab2006c02386e900425bf40398299011e16d40988074816f165c5a8408fadfa1f043748435095214446f4407588a60682022c01b0dd201147c590cb047a4172022c0470042006c374870d046607e403a801b0042011c022803d298e1944abe844c808b008400d86e9008e1c341198073008a556421a87c1011e16d409895e10a264fbc082408f843a12a203ad0b5216e088c82940478042006c02f871f00ea023c10b81f92c2200f40608003093a00f408680472296013402780b721fd03060938151036502de02a915700c611ac16592831c79023e119802080eb)))) (q (q (ReplayFast.packedGroup 6 0xa405880d5ac2e000a068d71d000502c600190832e3a3ee404c849b058602ac06e818526aa494a055c0271dd23fba051c66b097210d424c8513026a024c1a888d3111a240c0684083814600a2039d1d50ffa1ebc2b04009801205b421385b5256901c65a8814b051a24a44969135110e56ba014c02907e200a40ea80b1206500a600180ab00e200a403996f6805300a484184532142536410b407182fe02ac04184991e3610d403880b50a223b845778f2e8157020c0148f0901ee414c24c86bb029a0b0c33880d51fce053c86c8aef0c0e12dc82a9639257a14444d6938c8107020c77b8029205e3e9408590108107000c041802901563eb403981308157020ca5880ab0052041408580290156020ca58810501e2420a082d053029209a4b7a828b027a49dc16186712c9a415443c8fe70a520614435892b0249020e0558029037205fc76784bb1e1209a40828f33048e13241a0818d04f64a1445d8887022603a4041418d8e2a133ca6d83292cca3cdc5e985a9035104160ec8ece815700a4055815702d204140858fc8820b041408581688263091c199410b850e042c9924113848e0f9a055cecf1e123cc40d38f1a805302ac01483f10163408422994d9204d00a600180ab0cfe00a2055c18b00520256934803d0123584404c4073a96621e2030c147068201cc28080b0805300a40d88003144500a6030853101560b8c170809500523e9471b8fb908a63f0c048830d1f3503c6134805301d2045a014c0950a6202ac0148147022502567d680610a6202ac01382e305c209a47329011209a12f42298053209e03a40488fe72b36222c435813080e700a403940618a6202ac0308003031a14c4055808908b24052030c0f102ae14c40558061012a062e0ea9032812b0a7404a8fc92c863522082c4591f7102560a985232662121422c908d0de2041404a908480c314c405581a50316408c7d49041097a01820c5c459204a062c7d041a582b211647dc90890317051c8be407da10a423403e8fee819742147f7908109a6032a078c1570a6202ac01480f11ff6421c7e48d49097a0d0443a888709e503c622c80f11fdd056684380052185055e82b8459209904c614582c30ce2495201ac159035600d4098813f0682104c0c58bd08263056401a8156803b03f400e817e806b121c1a9876b0ee2552200ec01d006a198c045813083172d8cb284131a08e1b6c0c58fb080eb46dc8b682ea806b536436d939d006a01d407684bd017e030a01ad04d1f7206947f7401d803a196c24389350356312424389350261007601a81db0d76007482b8f79273a1b6c7ab8f4905d6222c435845a803b1aec7b68f651eee0a4400e41db806a06ac62481318116089a01ad391006a4e7436d8f851f0e3d4c7a28f650bae04c2079c0ed01e5048e62783bf189500d636d939d006a00f4161812308b2013c82b90c304823ca2091d0871f7241340919088806b00d47fa8fc3034a413a01ac437006a115c82b8fc908363fea0bfc17f1e59062e07681da82ff03f40d583f102fe028e1c480a31e3505fe07e83891d763c240ee94d91d76062c792803503d60a140bf418b82da05bc0c541dd9e123b3c0768f1b03b712f405fc13f068202fc12741d99e36072e8db81b391e221aca19418ba3c63b8207ec1b3015603f4a6c81ca81fb42842299082815706cc07e8ef707261b6c7ad8fa5037a5bf481890110156062a0dec03d093648246a640fda47606cc70e8e1f000619fc0418ecf01d23c6c229802f097a3c94b7e80911e123b8407e959a836706cc0de816883af126c28e82dc83a700f48e241bd8db60e220d9c1b305c6074c0dc81bd2476075622c9020836706cc0b441cf80b2148c0e794be83670e24243923b202e3e947ad9033126a40440ea9035034e06ca0eac487126a4044091c5d70245074e17181cb800640ba0e0c2e3000506f6171923b189106e60018ef683674f7c81041b18006405a0d7d3910005037e1c282d101be4d1a0d6c717279906a60ed8d64834f176409141a1a2da13ca0cbc0050005064624f8448831f00fc001808482bb1fc44ae40f582ba3f62048c08301ea09a40a980470122485c307863283174e747ed4187853e12fc0a5804c8307000c1f8408181da02020c0c185276e037c8eb4177854a05dc96b417d897647fa0bdc3410a26024c03641798e1e09c205dc4bb068203b405d41398f9e16dc2b0413784925b4c0c280dd272e037c2c94133806e4ecc251819d22824a94b3882d88247048c1274131a606048e7a681ac824309fc0c3411584fe19c408a40b7816e242a08fc5290946065c13c941d26aa4a244ad8599059a4a34087411da90e179a052c95f27490276b69809d0b66054c5778485014a1e4ca5f40b380aa05549d7806308d602ca088c48702be27bca0c85b30a3a015425092330756044419741158a3250c2054c66d0151038e021849f12b61b8c07186d9074104462438055062e19e424e815f283216cc4f783ef075613540d3410582a616cc0c2941513de48fc0f140f181e215ea055c093005a0d040999205112a221c0588501015503f6986930281e70d045aa40f1a2064c0a075c3712ae5039e3e8856081bb0614afc40d98086127c4ad930523065b240c88111087502a60978513051a02a206ac1390a2619c414583a708be5b2a069c09b1fb5) (q (ReplayFast.packedGroup 6 0x22c03f84b90b56002400f801500fa122435d800900d60b6c737807f00da14c426484b90b56001c7d88a031ce203b469d85c30b7602fc823845908a60aac83a811d20dd01b600a800900fa028c036808b20e101b602d806b00d9028e004807f097216ac051808b003f126400f8fea814700545c7807c80f316ac0aa86db091205145e085bb27c2161403c408f886a4e34958401f8ce2007a00ac08b001241dc00a800900fe023c22c8218811f00247d8807f0396411a00ac07d0db601f4051807f0cd600249058e6f093239c483885ab0972007c7f593e10a5206640c9808f002a411a047c09702aa023c7ec87272a760ddc2a781ef06c5028e03f866b0012001c24c806b0db602cc05181bf20e23fac25c801e81471b6c03f866b0012126421a907320e212e49e8407f8012198a03ec009000e192a03dc35d01fd01e60aa8097018101b65b8801c805300240039016801300240438028809f55648444045a1863fec03a8fc880530114004805b00d600a400390212066114cb0d9026808b001c0ea401189763ee2004c00902ee0042004c011008a0024b0d8f248013114c0044045aa6e0022008c0110012001c022804f097201b48089391206a19ac3e0800a80db16ac25c939129b2030caac8055a76223bc8969008809f0044004806b003a536410940458012013c784806b02fe12e401484350932051433880b527a23b8479780452aa9013e784806b02fe12e42988029000e3b3c26480ed028205ac1a08b4b29922f4a00ac1b32761004600480072a6e4e4400886db042e1b7c0a2942b097201340f64011aa6e4e44008845901c50046035801d042d0026004801109323c6c15280152722562c0519088803f04bc0b792571cd90026004801105c60b84003849900d61aec78d90211cf201549c885ab211219ac0a287c1003e536484091cf00fe42147f7852927c2055404b81990326510406382c31795007e9c890890f82413414f81450cd6421c2fb85d70dd6033c9168fef210a055404b85292882309a008c011003e14c4003825d1e3613247dc9021054a4e4496b85ab2112012625d87c1051a011c67e8cf90dd20fb2023c0b702f9007e035817f002b32e484140118012001c78d8fb9204241349c885ab01764222004c06b003a420a003c003000e06ac035801500b6034401440078d76001c00a81ab00d6016c014800904ae585a004c0110d76002400381ab00d6005402d80290a62132400f859d09320a9c7dc825d0ce212ec0a481ad27a216e456c401f854e14c47e3825d04ae12ec0d690bb017216e491092dd2181005600180110a62001c00481ab00d61aec00a84b9272200a479782a70b3a097412b81ad03e602e42dc8dd701a2132200aceef000d004600f81ab00d603f402d8029000e002435d80b100060344153825d035a02e40238011216633fc2dc90b903f2132496e4011800606ac03580fd00b600a435d801f0162001c00482c5090a000cb4682a704ba06b400a86bb094e013c12294c30022156c10485f30d22115c16e8e890759011e0d5806b01fa016c01486bb003e02c400480c8803f01240d5806b01fa016c014800700121aec8418e7700065c74153825d1f7206b484680150b46011c01e95a90006097415381ad1f7212149938147003e139c03e40479cf201ac25380cb008e02aa024c0092109001e003806b0356012402d80fd0012000c03692d709ca5bec0938e2500f242f47fe8fcb0b3a071203cc4990cd61f04129406d809201ac0d5805b01fa001c21a800900da42f403d905880db12e421a866b0f82002c82a859d1705002e2ed93b1053e5682003c06b0356012402d80fd001212640019085211219ac003904d25ae1394b7d81271fde3ee4a1b944724ad001e001806b0356016c07e87c10cd6002484285111cf2002c7dc80f702b6207c0ef816d000d002e2ce85110976052c01683411706002c03640498382012421a81ab00d600a400486bb00f23cbc07e8f330b3a12e433587c1170501e600180b1000a50aa024d063035601ac844866b1e36002484280290092420c2ce8511054601e409e89031f722c440e99080809306ac03580291e360024842971d21120a8c24c8fb926720c2c0248fef211a21e44398153084e16dc435887d03c605b416180a482175b543e08c6a8147026c7f7400980d606ac00480a301bb05dc00140a381ba01ac0d58009046611640d5806b0012000c9c8805b01fa038ca6c81811c96556425c804d1f5a3f9c01780a281c73f2482b81872185037603581ab0012016c07e849900064e44844866b01ba53640c090811fde04ec03f40dd835601ac004800327224224826829f0cd6421c2eb86eb10e1035602b80e2815712140e740078932001a00dd391003502660a583e4809b0a7c0264083890a04e2037c56d001d002604180290d76026405580b10a62126435d80032c36095c84090890cd600245778fef046201fa004c0030d76095c844961b21023ee401384bb02920b0c14794eb10f221cc43a859710d621f4443806f274a512c004908c81571aec05580b180060014b0d82572ab102ae35d80031cf2420cb0d84f10b6604dc7dc82c3015502660148083016203542988003210e034412e8fb9099212ec0a48099007a48f406e9089054e06b405c908d020b16a43c394b481bb009c10540b18106) (ReplayFast.packedGroup 6 0x42dc244801b275e42c4aa08ff6800f000c0034021811a3c22008c16d27663cba003c0110dae418c00886d7007a001c01085ab2112013c7dc922b02f9008677b9037206a01347d2892f0976052c896810b02ca144c81893931fb5001e008803d006616ac00386d721125c942b8908b0cd602a49168fef27264212003c1451e663cd401096d50cd61bbc497922d24c644b4797800709fe0e8c9778ee080671b5c8104011807a015c00890791cde3c4480b8e7109120514019801b22ae136c06c907300ca1444338808f20c500ce01e80111e22122480b9079003645549d79073208e00cc7f54011807a01542d5841300b2016c24480670036455c03b85bb099236b40fc801080b7104c0a2816b1d9e12ec07684c916961d6c5f6401f803e026202cc05500b2122400d9155275e10f406a848d00b642fc7ff90a90e0a5a1c431405b89124ebc0a2805b00c34214aa08fee80b73894338808e80b300f478d803d1e6a01540a28435097219c413f93591e4a12440dd93d11dc239cc7974055807a015c77b8e571caa122402a84db22ae03641c9401f803e222a02ac03d1dee122481b801b275e40c47ed84950241013e84496d52115013681b96d5206900f601e9359086100f601e808d204100f602d8453011a39540c8902680771b5c841403981c221e400fc86b299d006644288b9273e02b2009c017211100267f787c11efa111c04d400788261f041ef4005800e001400480131f9a000c33f80948027001c00280130012000c9c88f350142422c25e80190a620524264801f20b6116400193911e6a03c4862401fa116000c12b82a704ba4314b0881ad007a43340b981052479006600280070026002400193911e6a009c85b80191ffe024c00f905b1a924cfc030401fa116000c12b80e48033004c004809d000a001c00985230012054c99890cd2116000c007871501c9004e00280072116004c00180088027001400390c9003200241198019002600140038177216e3f340c3905a8027004c00cc0050012001c864908b032e3cd2002c017000a422400480031d423a8c22c8b812185002eac3822505b9001600481c1001200140018019094200e4005915908da02543878b6900060b845c0400b80060b84088800b015e007c3e08e4b007601347dc8fef005a12ec0bd404d83f2013201dc00305c239945c0401fa1063f140d190531fee07e401881a1236d002e0b487c102ae19b400f81f90015007e7dc9087003e073201cc0dd0011003637486fb0019007eaf485d72099006600c800900aa000a00cc019003e0014004800302ee05a43e08e25001200e4af4822108b202547e44039a10a3fbc24b809a80330014004803908d600640a8833102f2000a00cc019012100e6b52800880330024002801f093a054400196a52d2600f4235846d021a3b5ca5291f5007216e490b83770c2638b400c86e711a2042201cc71124f20574372401f800a004e91d8008800b0024001822f0012007c00290891cf203dc17182e1009e0564a6c82690e1e420491886cd0926004c428803b00724a7c19482b51cf21b1407a8fef0136420a027c61f012900160028459009e53640ac401f803e00240ac800900ab1c3c17182e104e1007e004845911623ee400f904d1162175c1bc401f9cf20b8c170866d2396097416786cd24f21ba4285908c8013001c004801f206d011e02c852305b9007e0049603204100762f786a926522f72004c009003e4e44023808b00390126291805905ba14f4053401f803e011e00b800981160022022c523012e4b4448240158b4a16ac85840098012005400ec00720f10056004801520c50026004801d008a121c0038cb90db64e74033827b2192416c7e68fff074e07ac07680930591011600e801f810e001c79a401d8012007400f8cb90db64e7402381030089011e022940908a657847e18075209d011622c804520ad007e023801d8012007436d8009003a121c65c9157273a019c093827b1f7242248268fef1efa07ac0b78093020d0026003800920f2007c004801588a6116400a4009803e001c02490b708a611640044049803e012402a800708a6116485494d92189015602a845308b2429ca6c90c280ab12e42d5845308b205dc02a96088093021c0038f35003e011e043845308b23c94a048f30803f418c84190890b5601ac00e801f210a05d402380b300d9011e2dd85ab1f72132407684bb16ca046462e401f8b56001c845801f008e0124152958b00db02a47f74049a10e41342eb87c1015206247f783a30a524c7a023c4a10e1e02a47f780970a524ebc0aa93e1263e11b4968819326aa189452b914d2cda462a00fc5ab1f721324023825d003d011e2d580bb2099007e152804925ad00760438f1a802b41bca049074801342cca0490a0800f001c004801500d6007400f80fc803b1aec004806b05b601f4023801d0a6200540038499202e280c26490212c023e9425d806d055609fc664406d9f4a12ec52c90112b7a14440de9030808f0024035801d002a001c7d29017140640d425d86ef204200bc0388507008d00a606d95ea803f022480b401d80fa007400a80070932007c244812101dd007e72b8e55093240d417c86ef204210d411e901101a65b54ac889290a1e44d40f4401d80520056045801f002a0024035808702fe41c48aa801c803f))) (q (q (ReplayFast.packedGroup 6 0x2fc40b8805d1d7e2df2015c1ab2aaa0012014c0570871006e0068009098a130c0d58005000e00dc02b831b011a004a00cc485006e015c18d849f2a1a52e40eb831d0c121dda009c0072d5200fc02b8e7108b2114c83a906f093e52e4304831c801307d40068e23000e00fc14281ab055a004c0a180190012005c002805b1f6200e47e6400983563f2c00490768033001c0d5867d00035aa40004013850a06ac7678f1100130d0407984130eb63362002c009009e000482680131e3600248459021000a121c49a806520c5004e0029021007e023483140098002413400480591e350026002803f002e0212000c00505a600047dc826b00121b6c8414009852209ac00c85312042104c002800900264224845801b00c100267f78145001206dc054401980023ee413582e303ea05540319425055d0006810800d096e03b41a0813f0522104c000888b10d623741ed83e3011a3c6c00c87c121064e747be40198026533c8454005800a3dda006c007007e004400b96a920c6003400c401f805653e200cc00304d50046003803f0022418c22995df20dd0046003803f0006004495980290022001c01f800300aa0044046804f000e00fc00190212d52121415e8019005200dc00f9031001e017c96996fd0b8259e401980731bd5007e003803f00064084008802b006e3a4c1364019805200440068007007e000c01b8019206e404400f9039006240c4749902a80530044003803f00060214027803500220a04003803f000600dc053952d005a02348108fa5097a4f4c22c84530ba240cc81382630e26127c22592d50052199a01ac011009e00d49e58007007e000c00c9021206e3f6c8188435057a125408a4035831e001a016c08d003f40dc01c901080330234008c00d1e3654dc003803f001a007c7848f35057a19c478d96a900063bdc02780370bde00443e793cb0e2613d40e88da51e5e033413d81270b4a104caa08ee1014e3b3c01780ed097a0064451936b03910046003803f001a007c7848f35057a3c6cb5480031dee013c016827f0022029c767842f01da12f45b08d312c82535403d82d8802300347708007007e000c77b8f370b5e1bd401682bd0ce23c6c01b804b1d9e00d417580ed1116221c49e88a5065600440e4404b801a3b84003803f00063bdc0168f1b2d5217bc1318e1f006e015c81584792a820cf4797949f28de51b425191412d9203ec18a401f809e001c0068f1b2d52121479a82bd1c3e00fc0018ef71c3a00dc02b81eb04fa533c45d9135110e22a4462911b1e62007c79784a30a3a4f2c16e802d1e6e19d437a830904823a4ca0e91412d923b8416c82eb06be08d476793c701be316200fc00d04fa07ac78d94cf117622a488d8f31110e001cb54803f00063bdc24a801f1e6e1f3c389804b2a823b82025c1f5000e003478d96a9007e000c77b80a71d9e00942e880808063125400fc6f5017900360028007007e003400f806b001a00c482d8007007e411c0019011273a01d47f3954120a900c6003800d007e000c018907900da1b6c9ce80751f623facb39907280630014003803f001a007c00380712d5200fc001800d006240dc209848922ae049c2a1827b0db64e7403a8fcd1ffe42fc1a083a7033e218a018c00700e2003401f800303d6533c45d8887115201b436d939d00ea00c47d28f9b2a823f1a018c031000e5aa42449157024e150c13d8037068207fc120804b01d212f40004075807e11a2038c00d00d6001c01f80032042418c826908b00e201b48bc86db273a049c7dc8fef0682104c23c4071800e00fc831827b052a150c844406d800a001c01f801f001b01ac003803f0006005c984941b2d5205b415c90212112418c826827d2ada44d449482af0826019c0318487024e420c5a8800927260032035c007007e5984831800320420164845804f00cb1b6c9ce813300c10166003803f2cc2418c8aa9089050619b4a0d82b9261205b4001902100b2420c9ce86db1fde4b347be822b1f710166003803f2cc2418c00190210826455484482830cda4c240b6814500124e4c842800d24590086010904680ab023481c40238046005c02a90c30df641d202ac6fd0dee41da01ac0351dc204a47674035828e04ac7cd4033a04e134c818402d9e22106479b40078066000c1f880050066000c0038f8100aa00b47a980051eca3d6c7b686db1e8a03b401a402d800a00cc0018f5b000e3e0402a8005025a3db47b28291082604041d380591e8a03b401683410126550c1ed4059800a058474582af002e3e2416d8a031776465c5dc4055800a0154002865a800f001432d80050a6201640034033800a00cc7bb405b81da045a02cd4090c610156b7e8630809f0014003403d800a00f2026c403251100f600b8006807719d42e490dd2c820142003c0071eee007c019c459091653647c2401f8066001c7b68f811f123ddc25c803b0992000c7ad85ab009a3d147b68f89003e3d941558a0305b6158c664403b800e3e047bb84b900663db47c480031eb616ac01d8f53007a01367c3900924565b5201eca0305b601e201dc0071eee000c7c08f5b0b5612e4736890b10d63db43bc8f888067001c0c140159f9a06ec7e14007807e000c003803301f240bc838908309921b5c0fc84890036019c8ab85bb002a01dc2098dac806703e4838803b205e) (ReplayFast.packedGroup 5 0x86000805e801b008400680030071003602c8003007e0014026801b090a005c0218021006a0104025800d01d6162c014858309aa14f4073932e8037000c00d40398002409a010c003004100c602280308043114c0024013a9021f3c9c340078042001a006c00d0026001a017c02f000d006600c8006806b00d400340298052001a015c0390056001a018c00d0062001a005c0390015017e00681b0804b00340124023801a008a02ec00d0b59016e64f800680b300e495b4057ad7e001a02ad477000d013e00695df000d0136b548006809700348c18006809300342144047801a10ba01bc037000d011625180068087127c0034041890a012201fc95b000d00ee01d8041000d00f673980068077047c003403980ae001a019c35f072a0eba018c0172db100be0628195009900b600080032071009e01381b480331ffc0ce80188007003400140158022005c36d804e802345540168017000200540d78005206e3f6c808802f26060d0445d888709e612dc0084015800200b400b8fa51f9a3e6c7d68285002a3f0c91d81bb1f89005614280171f9a00b47cd9303117a225c00a8fb1000e127ca42801312b63f1c2c58031009e3f3c0af9330802b00b47cd83a7000e005c9a093df024e3f1400a95c724fd00b69ce803c8057128c25a4021a7e6201400cc40b2511004e02195dd08a1003601f8006800300040d58007005600b40108013000e00dc0d5800d000a00648808485002e001c02b80372a66127c0b396bf0076011a00cc021011a00ca004c007007e0022006c1ab001a0014003831f08a600d429e8018806b54347444019800e005c00681ab000a130c262803700324404b0840338026001c01f831f035600cc2518448806706ac0028007007e0034229845920de41d4a3b916125a900b6b5480048043001c01b803f208e09fc01086db273a121c7d68fe7259a019c1d38093055e005c82d82bd0ce25504950930720a90086003803f004100ae0d5801b800e001401e96a88027001c0d5966100090026145827f1e2100060d58009009e001c00b8000801307d40d58007001a00fc00486db273a45e424385570abe019c03b801308d2005c157401383ea003471180070356004c1dc81c70386006c015834116b6503406b935e805716947e3401b877206dc0e3812318b5004e4d594f32b9d00260038057006e00fc00681f503560a1400484c50986001418d96a9090a004c209801b1c3e4cbc0148f2f0056049c815804723c6127c9c28f2509a601141568cea8057001c0d5800d000a5aa401f84850986131401b80570636387c99780291e5e1694015849f05ba011c2a885491dc2)) (q (ReplayFast.packedGroup 4 0x142db802c800b1e1400680110042001477b8037007e007c25e887508a623fc813805500ae1344329850d01d200d2005c02d0b6e062a004c009000e01bc001800d0022001481c80131266114c02a9026801301bc2b68017001200b400580190e5e17cc0348e8d0f1a5b4200cc017001a121400c801d196a01a200ec73f0a425ad200cccb7002e0034242886110ba1e5c1ad835d013e20140cd8560801700340088017004a3a1403487610f2e0d741cc92f880131f3c0048003008d00263e780090016001c4c6839d130a014a005cef5005a008420a80231b6e37142d78787000640ca004c7cf005a003c2ae87cf090a000c014804700ba003400886990012010401f8ba4800f003400b800b0f9e006400385b700d21cfc39785210996020a003c01900161f3c0068011002e121400386b50d5e09ec2e88005000200cc01b803f097a4f4a003c4750cee19d402780070236216c2f793290d2e00bc02d80428033002c3e7800d0022005c24280030b6231fc01d81628017121402480290cea000c023802b008a00340088017007a0064027800b02c600b413a801d02350126007802c8073013401c40438092043c2084041800600ce0008ef6805f0e64019400b805e002a00cc045003100fe006952c8073000c0024037801a3e9201ac03700a1) (ReplayFast.packedGroup 2 0x3600e40018017009e001400380090e2600043419026801300c400b80470042000481b805d005a170481882bd0fc2168c69a95291b79001e00a8041002e008400090371fb6009c01b40058002005c002800d004200440018ef7006e40c481b8027007a3f6a002c0090b3615b4007800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42872 : (runProg 6 (evenMask 217) (s42872,get4 s42872 0) p42872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h40 h44 h66 h68 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42872 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3260,(R (R Z7376 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z906,Z4252,Z906,Z906⟩,⟨(R u91 Z1586 91),Z5158,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2600,Z5857,Z2600,Z2600⟩⟩,⟨⟨(R Z349 u72 72),Z3395,(R (R (R Z7733 u40 40) u98 98) u104 104),(R Z349 u72 72)⟩,⟨(R u21 Z1098 21),Z4440,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1903 101),Z5335,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2764,(R Z6558 u98 98),Z2764,Z2764⟩⟩,⟨⟨Z618,Z3739,Z618,Z618⟩,⟨(R u8 Z1218 8),Z4658,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5487,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2881,Z6945,Z2881,Z2881⟩⟩,⟨⟨Z752,Z4072,Z752,Z752⟩,⟨(R u27 Z1399 27),Z5069,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,Z5675,Z2414,Z2414⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7146 u40 40) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3277,(R (R (R Z7445 u40 40) u98 98) u104 104),(R u65 Z32 65)⟩,⟨(R Z934 u66 66),Z4304,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1642,Z5178,Z1642,Z1642⟩,⟨Z2648,Z6080,Z2648,Z2648⟩⟩,⟨⟨Z459,Z3469,(R (R Z7770 u40 40) u104 104),Z459⟩,⟨Z1114,Z4488,Z1114,Z1114⟩,⟨(R u101 Z1998 101),Z5364,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2793,(R (R Z6618 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨Z668,Z3783,Z668,Z668⟩,⟨Z1249,Z4688,Z1249,Z1249⟩,⟨(R u101 Z2310 101),Z5512,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2909 u104 104),(R Z6998 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z772,Z4124,Z772,Z772⟩,⟨Z1446,Z5089,Z1446,Z1446⟩,⟨Z2439,Z5698,Z2439,Z2439⟩,⟨(R u57 Z3118 57),(R Z7192 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3299,Z7483,(R u65 Z126 65)⟩,⟨Z989,Z4354,Z989,Z989⟩,⟨(R Z1737 u38 38),Z5211,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2664 36),(R Z6256 u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z504,Z3525,(R (R Z7811 u40 40) u104 104),Z504⟩,⟨(R u21 Z1161 21),Z4530,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2137,Z5417,Z2137,Z2137⟩,⟨Z2815,Z6898,Z2815,Z2815⟩⟩,⟨⟨Z684,Z3828,Z684,Z684⟩,⟨(R u30 Z1324 30),Z4728,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2351 u38 38),Z5557,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2941 121),Z7037,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4160,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1508 30),Z5108,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z5741,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u30 Z3178 30),(R Z7255 u98 98),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨Z293,Z3316,(R Z7643 u98 98),Z293⟩,⟨(R u68 Z1029 68),Z4396,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1883 37),Z5294,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2696 u100 100),(R (R Z6369 u40 40) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u91 Z555 91),Z3613,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1200 u85 85),Z4604,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2221 u108 108),Z5443,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2853,(R (R Z6924 u40 40) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z715,Z3880,Z715,Z715⟩,⟨(R u91 Z1381 91),Z5003,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,Z5604,Z2376,Z2376⟩,⟨(R u121 Z2974 121),Z7083,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4200,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1525 30),Z5131,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2564,Z5814,Z2564,Z2564⟩,⟨Z3219,Z7303,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3265,Z7392,(R u1 Z15 1)⟩,⟨Z911,Z4268,Z911,Z911⟩,⟨(R u91 Z1596 91),Z5163,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,Z5870,Z2623,Z2623⟩⟩,⟨⟨(R u8 Z356 8),Z3417,(R (R (R Z7745 u40 40) u98 98) u104 104),(R u8 Z356 8)⟩,⟨(R u21 Z1102 21),Z4452,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1941 101),Z5341,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2776 u38 38),(R (R Z6572 u40 40) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z640 u5 5),Z3746,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1223,Z4666,Z1223,Z1223⟩,⟨(R u44 Z2242 44),Z5493,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2887,(R (R Z6951 u40 40) u104 104),Z2887,Z2887⟩⟩,⟨⟨Z757,Z4088,Z757,Z757⟩,⟨(R u27 Z1403 27),Z5074,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,Z5679,Z2420,Z2420⟩,⟨Z3074,(R (R Z7150 u40 40) u104 104),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3281,Z7455,(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4318,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1653 u94 94),Z5183,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2652,(R (R Z6139 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z478,Z3491,(R (R Z7774 u40 40) u104 104),Z478⟩,⟨Z1137,Z4498,Z1137,Z1137⟩,⟨(R u57 Z2070 57),Z5371,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2797,(R (R Z6624 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z672,Z3810,Z672,Z672⟩,⟨(R Z1253 u72 72),Z4700,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2317 101),Z5525,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2916 57),Z7006,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,⟨Z1489,Z5094,Z1489,Z1489⟩,⟨(R u44 Z2447 44),Z5703,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 Z3137 121),Z7198,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3303,Z7509,(R u68 Z175 68)⟩,⟨(R Z1012 u4 4),Z4364,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1811,Z5231,Z1811,Z1811⟩,⟨Z2674,Z6272,Z2674,Z2674⟩⟩,⟨⟨(R Z510 u66 66),Z3550,(R (R Z7815 u40 40) u104 104),(R Z510 u66 66)⟩,⟨Z1180,Z4540,Z1180,Z1180⟩,⟨(R (R Z2165 u98 98) u108 108),Z5422,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2830,Z6905,Z2830,Z2830⟩⟩,⟨⟨Z689,Z3841,Z689,Z689⟩,⟨Z1353,Z4908,Z1353,Z1353⟩,⟨Z2356,Z5573,Z2356,Z2356⟩,⟨(R u121 Z2945 121),Z7049,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z800,Z4168,Z800,Z800⟩,⟨(R u30 Z1512 30),Z5112,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2525 121),Z5749,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3192,(R (R Z7268 u40 40) u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3325,(R Z7649 u98 98),(R Z298 u66 66)⟩,⟨(R u68 Z1034 68),Z4406,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1890 101),Z5303,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,(R Z6454 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z565,Z3620,Z565,Z565⟩,⟨(R u8 Z1204 8),Z4616,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2226 44),Z5452,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2859,Z6929,Z2859,Z2859⟩⟩,⟨⟨(R Z722 u94 94),Z3884,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1385 91),Z5026,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2380,Z5623,Z2380,Z2380⟩,⟨(R u121 Z2978 121),Z7092,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z830,Z4210,Z830,Z830⟩,⟨(R u27 Z1558 27),Z5136,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,Z5821,Z2571,Z2571⟩,⟨Z3236,(R Z7333 u98 98),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3269,(R (R Z7403 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z918,Z4284,Z918,Z918⟩,⟨Z1606,Z5169,Z1606,Z1606⟩,⟨Z2632,(R (R Z5922 u40 40) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z406,Z3441,(R Z7756 u98 98),Z406⟩,⟨(R u30 Z1106 30),Z4464,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1970 37),Z5352,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2780,(R (R Z6608 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z645,Z3752,Z645,Z645⟩,⟨Z1232,Z4674,Z1232,Z1232⟩,⟨(R u37 Z2278 37),Z5499,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2894,(R (R Z6974 u40 40) u104 104),Z2894,Z2894⟩⟩,⟨⟨Z761,Z4098,Z761,Z761⟩,⟨(R u91 Z1423 91),Z5079,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z5688,Z2430,Z2430⟩,⟨(R Z3099 u108 108),Z7165,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3288,(R (R Z7463 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u91 Z970 91),Z4326,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,Z5188,Z1657,Z1657⟩,⟨Z2656,Z6185,Z2656,Z2656⟩⟩,⟨⟨Z484,Z3510,(R (R Z7803 u40 40) u104 104),Z484⟩,⟨(R Z1144 u85 85),Z4506,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2106 121),Z5403,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2801,Z6668,Z2801,Z2801⟩⟩,⟨⟨Z676,Z3816,Z676,Z676⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4712,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,Z5533,Z2329,Z2329⟩,⟨(R u121 Z2932 121),(R (R Z7012 u40 40) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z783,Z4138,Z783,Z783⟩,⟨(R (R Z1498 u85 85) u94 94),Z5099,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2464,Z5723,Z2464,Z2464⟩,⟨(R u121 Z3144 121),(R (R Z7230 u40 40) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z3307,Z7537,(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨Z1016,Z4376,Z1016,Z1016⟩,⟨Z1817,Z5249,Z1817,Z1817⟩,⟨Z2680,Z6304,Z2680,Z2680⟩⟩,⟨⟨(R u27 Z522 27),Z3572,Z7849,(R u27 Z522 27)⟩,⟨Z1184,Z4548,Z1184,Z1184⟩,⟨Z2170,Z5428,Z2170,Z2170⟩,⟨Z2836,Z6911,Z2836,Z2836⟩⟩,⟨⟨Z699,Z3860,Z699,Z699⟩,⟨Z1357,Z4939,Z1357,Z1357⟩,⟨Z2362,Z5581,Z2362,Z2362⟩,⟨(R u57 Z2949 57),(R Z7058 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z809,Z4178,Z809,Z809⟩,⟨(R u30 Z1516 30),Z5116,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2541,Z5789,Z2541,Z2541⟩,⟨Z3201,Z7279,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3341,(R (R Z7661 u40 40) u104 104),(R u8 Z308 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4414,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z5313,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6464 u40 40) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z592,Z3639,Z592,Z592⟩,⟨(R u8 Z1209 8),Z4628,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2230 44),Z5460,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2864,Z6934,Z2864,Z2864⟩⟩,⟨⟨Z728,Z4050,Z728,Z728⟩,⟨(R u91 Z1390 91),Z5057,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,Z5637,Z2388,Z2388⟩,⟨(R u121 Z2982 121),Z7113,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4228,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5141,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2582,Z5845,Z2582,Z2582⟩,⟨Z3246,(R Z7356 u98 98),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3273,Z7428,(R u65 Z28 65)⟩,⟨Z927,Z4292,Z927,Z927⟩,⟨Z1626,Z5174,Z1626,Z1626⟩,⟨Z2644,Z6066,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z441 65),Z3447,(R Z7763 u98 98),(R u65 Z441 65)⟩,⟨(R u30 Z1110 30),Z4478,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1974 37),Z5358,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2788,(R (R Z6613 u40 40) u104 104),Z2788,Z2788⟩⟩,⟨⟨Z651,Z3763,Z651,Z651⟩,⟨Z1240,Z4680,Z1240,Z1240⟩,⟨(R u37 Z2291 37),Z5505,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2903,Z6980,Z2903,Z2903⟩⟩,⟨⟨Z766,Z4112,Z766,Z766⟩,⟨(R u91 Z1427 91),Z5084,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,Z5692,Z2434,Z2434⟩,⟨(R Z3103 u108 108),(R Z7178 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3293,(R (R Z7467 u40 40) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z979 91),Z4344,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5192,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2660,Z6210,Z2660,Z2660⟩⟩,⟨⟨Z491,Z3519,(R (R Z7807 u40 40) u104 104),Z491⟩,⟨Z1148,Z4520,Z1148,Z1148⟩,⟨(R u44 Z2128 44),Z5409,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2805,Z6889,Z2805,Z2805⟩⟩,⟨⟨Z680,Z3822,Z680,Z680⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4720,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,Z5540,Z2342,Z2342⟩,⟨(R u121 Z2937 121),Z7022,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,⟨(R u30 Z1504 30),Z5103,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5735,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3158,(R (R (R Z7249 u40 40) u98 98) u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3311,(R (R Z7543 u40 40) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u68 Z1025 68),Z4387,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5264,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2688,Z6326,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z546 91),Z3601,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1196 u85 85),Z4595,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2214,Z5432,Z2214,Z2214⟩,⟨Z2841,Z6918,Z2841,Z2841⟩⟩,⟨⟨Z706,Z3866,Z706,Z706⟩,⟨(R u27 Z1377 27),Z4975,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2369,Z5591,Z2369,Z2369⟩,⟨(R u57 Z2954 57),Z7067,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z816,Z4188,Z816,Z816⟩,⟨(R u30 Z1520 30),Z5125,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2557,Z5800,Z2557,Z2557⟩,⟨(R Z3208 u94 94),Z7298,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z343,Z3378,(R (R Z7665 u40 40) u104 104),Z343⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4424,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z5324,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),(R (R (R Z6540 u40 40) u98 98) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z603,Z3666,Z603,Z603⟩,⟨(R u8 Z1213 8),Z4648,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5474,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2872,Z6940,Z2872,Z2872⟩⟩,⟨⟨Z739,Z4060,Z739,Z739⟩,⟨Z1394,Z5064,Z1394,Z1394⟩,⟨Z2401,Z5659,Z2401,Z2401⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7133 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z896,Z4240,Z896,Z896⟩,⟨(R u27 Z1572 27),Z5145,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u98 98),Z5850,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3253,(R (R Z7372 u40 40) u104 104),Z3253,Z3253⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3262,Z7383,(R u1 Z6 1)⟩,⟨Z908,Z4256,Z908,Z908⟩,⟨(R u91 Z1590 91),Z5159,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2616,Z5859,Z2616,Z2616⟩⟩,⟨⟨(R Z350 u72 72),Z3412,(R (R (R Z7742 u40 40) u98 98) u104 104),(R Z350 u72 72)⟩,⟨(R u21 Z1099 21),Z4444,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1904 101),Z5336,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2766,(R Z6564 u98 98),Z2766,Z2766⟩⟩,⟨⟨Z621,Z3742,Z621,Z621⟩,⟨Z1219,Z4660,Z1219,Z1219⟩,⟨(R u44 Z2239 44),Z5490,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2884 u40 40),Z6947,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z753,Z4074,Z753,Z753⟩,⟨(R u27 Z1400 27),Z5070,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2415,Z5676,Z2415,Z2415⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7147 u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3278,(R Z7449 u98 98),(R u65 Z33 65)⟩,⟨(R Z935 u66 66),Z4308,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1649,Z5179,Z1649,Z1649⟩,⟨Z2649,Z6088,Z2649,Z2649⟩⟩,⟨⟨Z471,Z3470,(R (R Z7771 u40 40) u104 104),Z471⟩,⟨(R u30 Z1115 30),Z4490,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z1999 101),Z5366,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2794,(R (R Z6620 u40 40) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z669,Z3784,Z669,Z669⟩,⟨(R Z1250 u72 72),Z4690,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2311 101),Z5514,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z2910 u104 104),(R Z7000 u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z773,Z4126,Z773,Z773⟩,⟨Z1447,Z5090,Z1447,Z1447⟩,⟨(R u44 Z2441 44),Z5699,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u57 Z3124 57),Z7193,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3300,Z7486,(R u65 Z127 65)⟩,⟨Z1002,Z4356,Z1002,Z1002⟩,⟨Z1765,Z5214,Z1765,Z1765⟩,⟨Z2665,(R (R Z6261 u40 40) u104 104),Z2665,Z2665⟩⟩,⟨⟨(R Z506 u66 66),Z3539,(R (R Z7812 u40 40) u104 104),(R Z506 u66 66)⟩,⟨(R u21 Z1164 21),Z4532,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2150,Z5418,Z2150,Z2150⟩,⟨Z2824,Z6900,Z2824,Z2824⟩⟩,⟨⟨(R u30 Z685 30),Z3829,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1331,Z4730,Z1331,Z1331⟩,⟨(R Z2353 u38 38),Z5568,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2942 121),(R Z7043 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4162,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1509 30),Z5109,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z5745,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3179,(R (R Z7257 u40 40) u104 104),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3317,(R (R (R Z7644 u40 40) u98 98) u104 104),(R (R Z294 u66 66) u72 72)⟩,⟨(R u68 Z1031 68),Z4398,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1885 37),Z5295,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2697 u100 100),(R (R Z6370 u40 40) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u91 Z557 91),Z3614,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1201,Z4608,Z1201,Z1201⟩,⟨Z2222,Z5447,Z2222,Z2222⟩,⟨Z2855,Z6926,Z2855,Z2855⟩⟩,⟨⟨(R Z718 u94 94),Z3881,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1382 91),Z5021,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2377,Z5606,Z2377,Z2377⟩,⟨(R u121 Z2975 121),(R Z7085 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4204,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u30 Z1526 30),Z5132,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2565,Z5816,Z2565,Z2565⟩,⟨Z3232,Z7304,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3266,Z7394,(R u1 Z16 1)⟩,⟨Z913,Z4272,Z913,Z913⟩,⟨(R u91 Z1597 91),Z5164,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,Z5871,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z361 8),Z3418,(R (R (R Z7746 u40 40) u98 98) u104 104),(R u8 Z361 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4454,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5345,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2777 u38 38),Z6585,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z642 u5 5),Z3747,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1228,Z4668,Z1228,Z1228⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5494,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z2889,Z6956,Z2889,Z2889⟩⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,⟨(R u27 Z1404 27),Z5075,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2421,Z5680,Z2421,Z2421⟩,⟨Z3089,(R (R Z7151 u40 40) u104 104),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3282,Z7456,(R u1 Z42 1)⟩,⟨(R u27 Z954 27),Z4320,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1654 u94 94),Z5184,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u36 Z2653 36),(R (R Z6140 u40 40) u104 104),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z480,Z3495,(R (R Z7775 u40 40) u104 104),Z480⟩,⟨Z1140,Z4500,Z1140,Z1140⟩,⟨(R u121 Z2093 121),Z5388,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2798,(R (R Z6626 u40 40) u104 104),Z2798,Z2798⟩⟩,⟨⟨Z673,Z3811,Z673,Z673⟩,⟨Z1254,Z4704,Z1254,Z1254⟩,⟨(R u101 Z2320 101),Z5528,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2929 57),Z7007,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,⟨(R (R Z1494 u85 85) u94 94),Z5095,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u44 Z2448 44),Z5705,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 Z3138 121),(R Z7205 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3304,Z7510,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1013 u4 4),Z4368,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R Z1813 u100 100),Z5236,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2675,Z6276,Z2675,Z2675⟩⟩,⟨⟨(R Z511 u66 66),Z3568,(R (R Z7816 u40 40) u104 104),(R Z511 u66 66)⟩,⟨Z1181,Z4542,Z1181,Z1181⟩,⟨(R (R Z2167 u98 98) u108 108),Z5424,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2832,(R Z6907 u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u30 Z690 30),Z3854,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1354 u94 94),Z4912,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2358,Z5574,Z2358,Z2358⟩,⟨Z2946,Z7052,Z2946,Z2946⟩⟩,⟨⟨Z804,Z4172,Z804,Z804⟩,⟨(R u30 Z1513 30),Z5113,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u121 Z2529 121),Z5750,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3195,(R (R Z7269 u40 40) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z300,Z3326,(R Z7650 u98 98),Z300⟩,⟨(R u68 Z1035 68),Z4408,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1891 101),Z5308,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2703 37),(R Z6456 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u44 Z569 44),Z3632,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1206,Z4620,Z1206,Z1206⟩,⟨(R u44 Z2227 44),Z5456,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2860,Z6930,Z2860,Z2860⟩⟩,⟨⟨(R Z723 u94 94),Z3885,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1387 91),Z5029,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2381,Z5624,Z2381,Z2381⟩,⟨(R u121 Z2979 121),(R Z7108 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4212,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1559 27),Z5137,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,Z5822,Z2574,Z2574⟩,⟨Z3240,(R (R Z7335 u40 40) u104 104),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3270,Z7408,(R u65 Z25 65)⟩,⟨Z920,Z4286,Z920,Z920⟩,⟨(R u30 Z1620 30),Z5170,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2639,Z6038,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z411 1),Z3443,(R Z7757 u98 98),(R u1 Z411 1)⟩,⟨Z1107,Z4468,Z1107,Z1107⟩,⟨(R u37 Z1971 37),Z5354,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2781,(R (R Z6609 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨Z647,Z3754,Z647,Z647⟩,⟨Z1234,Z4676,Z1234,Z1234⟩,⟨(R u37 Z2285 37),Z5500,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2896,Z6976,Z2896,Z2896⟩⟩,⟨⟨Z763,Z4100,Z763,Z763⟩,⟨(R u91 Z1424 91),Z5081,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,Z5689,Z2431,Z2431⟩,⟨Z3100,Z7167,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z88,Z3290,(R (R Z7464 u40 40) u104 104),Z88⟩,⟨(R u91 Z971 91),Z4328,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1658 u94 94),Z5189,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u36 Z2657 36),(R (R Z6201 u40 40) u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z485,Z3512,(R (R Z7804 u40 40) u104 104),Z485⟩,⟨(R (R Z1145 u85 85) u94 94),Z4508,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u121 Z2109 121),Z5404,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2802,Z6884,Z2802,Z2802⟩⟩,⟨⟨(R u30 Z677 30),Z3817,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4714,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2336,Z5534,Z2336,Z2336⟩,⟨(R u121 Z2933 121),(R (R Z7013 u40 40) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z784,Z4140,Z784,Z784⟩,⟨(R u30 Z1501 30),Z5100,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2465,Z5730,Z2465,Z2465⟩,⟨(R u121 Z3149 121),Z7232,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),Z3308,(R (R Z7540 u40 40) u104 104),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100)⟩,⟨(R u68 Z1018 68),Z4378,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5251,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2682,(R (R Z6317 u40 40) u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u27 Z531 27),Z3575,Z7850,(R u27 Z531 27)⟩,⟨Z1193,Z4550,Z1193,Z1193⟩,⟨(R u44 Z2175 44),Z5429,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2837,Z6913,Z2837,Z2837⟩⟩,⟨⟨Z701,Z3861,Z701,Z701⟩,⟨(R Z1358 u94 94),Z4940,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2365,Z5582,Z2365,Z2365⟩,⟨(R u57 Z2950 57),(R (R Z7060 u40 40) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z810,Z4180,Z810,Z810⟩,⟨(R u30 Z1517 30),Z5118,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2551,Z5793,Z2551,Z2551⟩,⟨Z3205,Z7282,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3372,(R (R Z7662 u40 40) u104 104),(R u8 Z309 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4416,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5321,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z6473,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u68 Z593 68),Z3641,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1210,Z4636,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5461,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2866,(R Z6936 u98 98),Z2866,Z2866⟩⟩,⟨⟨Z731,Z4052,Z731,Z731⟩,⟨(R u91 Z1391 91),Z5058,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,Z5648,Z2389,Z2389⟩,⟨Z2998,Z7114,Z2998,Z2998⟩⟩,⟨⟨(R Z878 u85 85),Z4230,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1566 27),Z5142,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z5847,Z2585,Z2585⟩,⟨Z3247,(R Z7358 u98 98),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3274,Z7430,(R u65 Z29 65)⟩,⟨(R Z930 u66 66),Z4296,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1631,Z5175,Z1631,Z1631⟩,⟨Z2645,Z6068,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z443 65),Z3449,(R Z7764 u98 98),(R u65 Z443 65)⟩,⟨Z1111,Z4480,Z1111,Z1111⟩,⟨(R u101 Z1995 101),Z5359,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2790,(R (R Z6614 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z657,Z3776,Z657,Z657⟩,⟨Z1242,Z4682,Z1242,Z1242⟩,⟨Z2299,Z5506,Z2299,Z2299⟩,⟨(R Z2906 u104 104),(R (R (R Z6993 u40 40) u98 98) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z768,Z4116,Z768,Z768⟩,⟨(R u91 Z1428 91),Z5085,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,Z5693,Z2435,Z2435⟩,⟨Z3105,(R (R Z7180 u40 40) u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3294,Z7474,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z980 91),Z4346,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5194,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2661 36),Z6234,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z497,Z3521,(R (R Z7808 u40 40) u104 104),Z497⟩,⟨(R u21 Z1151 21),Z4524,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2130 44),Z5410,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2806,(R (R Z6893 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u30 Z681 30),Z3823,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4722,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,Z5552,Z2345,Z2345⟩,⟨(R u121 Z2938 121),Z7023,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4148,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1505 30),Z5104,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z5736,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3172,(R Z7251 u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z247,Z3312,(R (R Z7544 u40 40) u104 104),Z247⟩,⟨Z1026,Z4388,Z1026,Z1026⟩,⟨(R u37 Z1879 37),Z5266,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2691,Z6328,Z2691,Z2691⟩⟩,⟨⟨(R u91 Z548 91),Z3602,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1197 u85 85),Z4596,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2217 u108 108),Z5436,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2847,Z6920,Z2847,Z2847⟩⟩,⟨⟨Z708,Z3868,Z708,Z708⟩,⟨(R u91 Z1378 91),Z4980,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2370,Z5594,Z2370,Z2370⟩,⟨(R u57 Z2955 57),(R (R Z7074 u40 40) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z819,Z4194,Z819,Z819⟩,⟨(R u30 Z1521 30),Z5126,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2560,Z5805,Z2560,Z2560⟩,⟨(R Z3209 u94 94),(R (R Z7299 u40 40) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z345,Z3380,(R (R Z7666 u40 40) u104 104),Z345⟩,⟨Z1095,Z4426,Z1095,Z1095⟩,⟨(R u101 Z1899 101),Z5329,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R Z6548 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u68 Z605 68),Z3668,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u8 Z1215 8),Z4650,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2235 44),Z5477,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2874,Z6942,Z2874,Z2874⟩⟩,⟨⟨Z749,Z4064,Z749,Z749⟩,⟨(R u27 Z1395 27),Z5065,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,Z5661,Z2404,Z2404⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7134 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z898,Z4244,Z898,Z898⟩,⟨(R u91 Z1580 91),Z5146,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2592 u98 98),Z5851,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3257,(R (R Z7373 u40 40) u104 104),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3263,Z7384,(R u1 Z10 1)⟩,⟨Z909,Z4260,Z909,Z909⟩,⟨(R u91 Z1591 91),Z5161,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2618,Z5863,Z2618,Z2618⟩⟩,⟨⟨Z352,Z3413,(R (R (R Z7743 u40 40) u98 98) u104 104),Z352⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4446,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z1939 101),Z5337,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2768,(R (R Z6569 u40 40) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z628,Z3743,Z628,Z628⟩,⟨(R u8 Z1220 8),Z4662,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5491,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R Z2885 u40 40),(R Z6949 u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z754,Z4078,Z754,Z754⟩,⟨(R u27 Z1401 27),Z5072,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2417,Z5677,Z2417,Z2417⟩,⟨Z3052,(R (R Z7148 u40 40) u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3279,(R Z7450 u98 98),(R (R u65 Z34 65) u66 66)⟩,⟨Z936,Z4312,Z936,Z936⟩,⟨Z1651,Z5180,Z1651,Z1651⟩,⟨(R u36 Z2650 36),(R (R Z6137 u40 40) u104 104),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z472,Z3471,(R (R Z7772 u40 40) u104 104),Z472⟩,⟨Z1133,Z4492,Z1133,Z1133⟩,⟨(R u101 Z2000 101),Z5369,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2795,(R (R Z6621 u40 40) u104 104),Z2795,Z2795⟩⟩,⟨⟨Z670,Z3787,Z670,Z670⟩,⟨(R Z1251 u72 72),Z4692,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2313 101),Z5517,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z2911 u104 104),(R (R Z7001 u40 40) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z774,Z4128,Z774,Z774⟩,⟨(R u30 Z1450 30),Z5091,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u44 Z2442 44),Z5700,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 Z3132 121),(R (R Z7194 u40 40) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3301,(R Z7502 u98 98),(R u65 Z129 65)⟩,⟨(R Z1010 u4 4),Z4358,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u36 Z1773 36),Z5215,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2666 36),(R (R Z6262 u40 40) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z507 u66 66),Z3545,(R (R Z7813 u40 40) u104 104),(R Z507 u66 66)⟩,⟨Z1167,Z4536,Z1167,Z1167⟩,⟨Z2162,Z5419,Z2162,Z2162⟩,⟨Z2827,Z6901,Z2827,Z2827⟩⟩,⟨⟨(R u30 Z687 30),Z3830,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1347,Z4732,Z1347,Z1347⟩,⟨(R Z2354 u38 38),Z5570,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2943 121),(R (R Z7045 u40 40) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z796,Z4164,Z796,Z796⟩,⟨(R u30 Z1510 30),Z5110,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u57 Z2490 57),Z5747,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3186,(R (R Z7266 u40 40) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3321,(R Z7646 u98 98),(R (R Z295 u66 66) u72 72)⟩,⟨(R u68 Z1032 68),Z4400,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5296,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2698 u100 100),(R (R Z6372 u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u91 Z558 91),Z3616,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1202,Z4612,Z1202,Z1202⟩,⟨(R u44 Z2224 44),Z5450,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2856,Z6927,Z2856,Z2856⟩⟩,⟨⟨(R Z720 u94 94),Z3882,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1383 91),Z5022,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2378,Z5618,Z2378,Z2378⟩,⟨(R u121 Z2976 121),(R (R Z7087 u40 40) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4206,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1553,Z5134,Z1553,Z1553⟩,⟨Z2567,Z5819,Z2567,Z2567⟩,⟨Z3233,Z7305,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3267,Z7399,(R u1 Z17 1)⟩,⟨Z914,Z4278,Z914,Z914⟩,⟨(R u91 Z1598 91),Z5165,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,Z5872,Z2627,Z2627⟩⟩,⟨⟨(R u8 Z367 8),Z3420,(R (R (R Z7747 u40 40) u98 98) u104 104),(R u8 Z367 8)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4456,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z1958,Z5349,Z1958,Z1958⟩,⟨(R Z2778 u38 38),(R (R Z6605 u40 40) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z643 u5 5),Z3749,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1229,Z4670,Z1229,Z1229⟩,⟨(R u44 Z2246 44),Z5495,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2890,Z6957,Z2890,Z2890⟩⟩,⟨⟨Z759,Z4094,Z759,Z759⟩,⟨(R u91 Z1421 91),Z5076,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z5684,Z2427,Z2427⟩,⟨Z3091,Z7159,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3283,Z7458,(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z4322,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1655 u94 94),Z5185,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2654,Z6156,Z2654,Z2654⟩⟩,⟨⟨Z481,Z3496,Z7787,Z481⟩,⟨(R (R Z1142 u85 85) u94 94),Z4502,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u121 Z2096 121),Z5399,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2799,(R (R Z6628 u40 40) u104 104),Z2799,Z2799⟩⟩,⟨⟨(R u30 Z674 30),Z3813,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4708,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),Z5529,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2930 121),(R (R Z7010 u40 40) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4135,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5096,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2451,Z5718,Z2451,Z2451⟩,⟨(R u121 Z3142 121),(R (R Z7207 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),Z3305,(R (R (R Z7523 u40 40) u98 98) u104 104),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100)⟩,⟨(R Z1014 u4 4),Z4372,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1814 u100 100),Z5243,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2677,Z6277,Z2677,Z2677⟩⟩,⟨⟨Z512,Z3569,(R (R Z7817 u40 40) u104 104),Z512⟩,⟨Z1182,Z4544,Z1182,Z1182⟩,⟨(R Z2168 u98 98),Z5425,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2833,Z6908,Z2833,Z2833⟩⟩,⟨⟨(R u30 Z691 30),Z3858,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1355 u94 94),Z4917,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2359,Z5575,Z2359,Z2359⟩,⟨(R u57 Z2947 57),Z7053,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z806,Z4174,Z806,Z806⟩,⟨(R u30 Z1514 30),Z5114,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u121 Z2532 121),Z5751,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3196,(R (R Z7270 u40 40) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3337,(R Z7651 u98 98),(R u8 Z305 8)⟩,⟨Z1037,Z4410,Z1037,Z1037⟩,⟨(R u101 Z1892 101),Z5309,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6461 u40 40) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u44 Z578 44),Z3635,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u8 Z1207 8),Z4624,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5457,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2861,Z6931,Z2861,Z2861⟩⟩,⟨⟨Z724,Z3886,Z724,Z724⟩,⟨(R u91 Z1388 91),Z5033,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z5634,Z2382,Z2382⟩,⟨(R u121 Z2980 121),(R (R Z7110 u40 40) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4220,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1560 27),Z5139,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z5841,Z2578,Z2578⟩,⟨Z3241,Z7337,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3271,(R Z7424 u98 98),(R u65 Z26 65)⟩,⟨Z922,Z4288,Z922,Z922⟩,⟨(R u30 Z1621 30),Z5171,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2641,Z6040,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z434 65),Z3445,(R Z7758 u98 98),(R u65 Z434 65)⟩,⟨Z1108,Z4470,Z1108,Z1108⟩,⟨(R u37 Z1972 37),Z5356,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,(R (R Z6610 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z648,Z3756,Z648,Z648⟩,⟨Z1236,Z4678,Z1236,Z1236⟩,⟨(R u37 Z2287 37),Z5503,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2898,Z6978,Z2898,Z2898⟩⟩,⟨⟨Z764,Z4104,Z764,Z764⟩,⟨(R u91 Z1425 91),Z5082,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,Z5690,Z2432,Z2432⟩,⟨(R Z3101 u108 108),Z7168,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3291,(R (R Z7465 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),Z4336,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5190,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2658,(R (R Z6202 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨Z486,Z3515,(R (R Z7805 u40 40) u104 104),Z486⟩,⟨(R (R Z1146 u85 85) u94 94),Z4510,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2112,Z5405,Z2112,Z2112⟩,⟨Z2803,Z6885,Z2803,Z2803⟩⟩,⟨⟨Z678,Z3818,Z678,Z678⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4716,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2339,Z5535,Z2339,Z2339⟩,⟨(R u121 Z2934 121),(R (R Z7014 u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4142,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1502 30),Z5101,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2471,Z5731,Z2471,Z2471⟩,⟨(R u121 Z3150 121),Z7234,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3309,(R (R Z7541 u40 40) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u68 Z1021 68),Z4380,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u36 Z1821 36),Z5257,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2684,(R (R Z6318 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u91 Z541 91),Z3577,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1194,Z4552,Z1194,Z1194⟩,⟨Z2207,Z5430,Z2207,Z2207⟩,⟨Z2839,Z6916,Z2839,Z2839⟩⟩,⟨⟨Z702,Z3862,Z702,Z702⟩,⟨(R u27 Z1364 27),Z4953,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2367,Z5583,Z2367,Z2367⟩,⟨(R u57 Z2951 57),Z7062,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z813,Z4182,Z813,Z813⟩,⟨(R u30 Z1518 30),Z5120,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2553,Z5798,Z2553,Z2553⟩,⟨(R Z3206 u94 94),Z7295,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3375,(R (R Z7663 u40 40) u104 104),(R u8 Z310 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4420,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1896 101),Z5322,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R Z6536 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u68 Z596 68),Z3661,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u8 Z1211 8),Z4640,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5462,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2868,Z6937,Z2868,Z2868⟩⟩,⟨⟨Z733,Z4054,Z733,Z733⟩,⟨(R u91 Z1392 91),Z5059,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,Z5649,Z2392,Z2392⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7116,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z883,Z4232,Z883,Z883⟩,⟨(R u27 Z1570 27),Z5143,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u98 98),Z5848,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3251,(R (R Z7362 u40 40) u104 104),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3275,Z7431,(R u65 Z30 65)⟩,⟨(R Z932 u66 66),Z4300,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1640,Z5176,Z1640,Z1640⟩,⟨Z2646,(R (R Z6070 u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z450 65),Z3463,(R Z7765 u98 98),(R u65 Z450 65)⟩,⟨(R u30 Z1112 30),Z4484,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z1996 101),Z5360,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2791,(R (R Z6615 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z665,Z3778,Z665,Z665⟩,⟨Z1245,Z4684,Z1245,Z1245⟩,⟨(R u101 Z2304 101),Z5507,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2907,(R Z6995 u98 98),Z2907,Z2907⟩⟩,⟨⟨Z770,Z4120,Z770,Z770⟩,⟨(R u91 Z1429 91),Z5086,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2436 44),Z5695,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u57 Z3106 57),Z7182,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3297,Z7475,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z982 91),Z4348,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5204,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2662,Z6237,Z2662,Z2662⟩⟩,⟨⟨Z498,Z3522,(R (R Z7809 u40 40) u104 104),Z498⟩,⟨(R u21 Z1152 21),Z4526,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2132 44),Z5412,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2811,Z6895,Z2811,Z2811⟩⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,⟨Z1307,Z4724,Z1307,Z1307⟩,⟨Z2348,Z5553,Z2348,Z2348⟩,⟨(R u121 Z2939 121),Z7026,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4154,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1506 30),Z5106,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2484 u108 108),Z5737,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u30 Z3173 30),(R Z7252 u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3314,(R (R Z7545 u40 40) u104 104),(R u8 Z261 8)⟩,⟨(R u68 Z1027 68),Z4390,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1880 37),Z5278,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2694 u100 100),Z6336,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u91 Z550 91),Z3603,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1198 u85 85),Z4598,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2219 u108 108),Z5439,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2850,(R Z6922 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z710,Z3874,Z710,Z710⟩,⟨(R u91 Z1379 91),Z4988,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z5596,Z2371,Z2371⟩,⟨(R u57 Z2956 57),Z7076,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z822,Z4196,Z822,Z822⟩,⟨(R u30 Z1522 30),Z5127,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2561,Z5811,Z2561,Z2561⟩,⟨(R Z3210 u94 94),Z7301,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3382,Z7673,(R Z347 u72 72)⟩,⟨(R u21 Z1096 21),Z4428,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1901 101),Z5333,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,(R Z6554 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z608 68),Z3670,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1216,Z4652,Z1216,Z1216⟩,⟨(R u44 Z2236 44),Z5479,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2877,Z6943,Z2877,Z2877⟩⟩,⟨⟨Z750,Z4066,Z750,Z750⟩,⟨(R u27 Z1397 27),Z5066,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2406,Z5673,Z2406,Z2406⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7135 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z901,Z4248,Z901,Z901⟩,⟨(R u91 Z1584 91),Z5147,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2593 u98 98),Z5853,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3258,(R (R Z7374 u40 40) u104 104),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3264,Z7385,(R u1 Z11 1)⟩,⟨Z910,Z4264,Z910,Z910⟩,⟨(R u91 Z1592 91),Z5162,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,Z5869,Z2621,Z2621⟩⟩,⟨⟨(R u8 Z355 8),Z3415,(R (R (R Z7744 u40 40) u98 98) u104 104),(R u8 Z355 8)⟩,⟨(R u21 Z1101 21),Z4448,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1940 101),Z5340,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2771,(R (R Z6570 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z639 u5 5),Z3745,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u8 Z1221 8),Z4664,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5492,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z2886,Z6950,Z2886,Z2886⟩⟩,⟨⟨Z755,Z4080,Z755,Z755⟩,⟨(R u27 Z1402 27),Z5073,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,Z5678,Z2418,Z2418⟩,⟨(R u44 Z3069 44),(R (R Z7149 u40 40) u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3280,(R (R Z7453 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z4316,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z5181,Z1652,Z1652⟩,⟨Z2651,(R (R Z6138 u40 40) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z475,Z3488,(R (R Z7773 u40 40) u104 104),Z475⟩,⟨Z1134,Z4496,Z1134,Z1134⟩,⟨(R Z2009 u104 104),Z5370,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2796,(R (R Z6622 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z671,Z3789,Z671,Z671⟩,⟨(R Z1252 u72 72),Z4696,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2316 101),Z5519,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2915 57),Z7004,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z775,Z4130,Z775,Z775⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5093,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2445,Z5702,Z2445,Z2445⟩,⟨(R u121 Z3136 121),Z7196,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3302,(R (R Z7504 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1011,Z4360,Z1011,Z1011⟩,⟨Z1782,Z5221,Z1782,Z1782⟩,⟨(R u36 Z2667 36),(R (R Z6264 u40 40) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z509 u66 66),Z3546,(R (R Z7814 u40 40) u104 104),(R Z509 u66 66)⟩,⟨Z1173,Z4538,Z1173,Z1173⟩,⟨(R (R Z2164 u98 98) u108 108),Z5420,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2829,Z6902,Z2829,Z2829⟩⟩,⟨⟨(R u30 Z688 30),Z3840,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1348,Z4906,Z1348,Z1348⟩,⟨(R Z2355 u38 38),Z5572,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2944 121),Z7047,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4166,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1511 30),Z5111,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u121 Z2516 121),Z5748,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3187,(R (R Z7267 u40 40) u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3323,(R Z7648 u98 98),(R (R Z296 u66 66) u72 72)⟩,⟨Z1033,Z4404,Z1033,Z1033⟩,⟨(R u101 Z1889 101),Z5297,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2699 u100 100),Z6377,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z560,Z3619,Z560,Z560⟩,⟨Z1203,Z4614,Z1203,Z1203⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5451,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2858,Z6928,Z2858,Z2858⟩⟩,⟨⟨(R Z721 u94 94),Z3883,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1384 91),Z5025,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2379,Z5621,Z2379,Z2379⟩,⟨(R u121 Z2977 121),Z7091,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4208,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1554 27),Z5135,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,Z5820,Z2568,Z2568⟩,⟨Z3234,(R (R Z7312 u40 40) u104 104),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3268,(R Z7401 u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4280,Z916,Z916⟩,⟨Z1603,Z5168,Z1603,Z1603⟩,⟨Z2630,Z5898,Z2630,Z2630⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),Z3437,(R Z7755 u98 98),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨(R u21 Z1105 21),Z4460,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1969 37),Z5350,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2779 u38 38),(R (R Z6606 u40 40) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z644 u5 5),Z3750,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1231,Z4672,Z1231,Z1231⟩,⟨Z2276,Z5496,Z2276,Z2276⟩,⟨Z2892,(R Z6972 u98 98),Z2892,Z2892⟩⟩,⟨⟨Z760,Z4096,Z760,Z760⟩,⟨(R u91 Z1422 91),Z5077,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z5687,Z2429,Z2429⟩,⟨Z3096,Z7162,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3284,(R (R Z7462 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z4324,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1656 u94 94),Z5187,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u36 Z2655 36),Z6174,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z482,Z3508,Z7793,Z482⟩,⟨(R (R Z1143 u85 85) u94 94),Z4504,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u121 Z2102 121),Z5401,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2800,Z6657,Z2800,Z2800⟩⟩,⟨⟨Z675,Z3814,Z675,Z675⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4710,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2325,Z5530,Z2325,Z2325⟩,⟨(R u121 Z2931 121),(R (R Z7011 u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4136,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1496 u94 94),Z5098,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u44 Z2454 44),Z5721,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u121 Z3143 121),(R Z7228 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),Z3306,(R (R Z7531 u40 40) u104 104),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100)⟩,⟨(R Z1015 u4 4),Z4374,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1815 u100 100),Z5247,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z6293,Z2678,Z2678⟩⟩,⟨⟨(R u27 Z518 27),Z3570,Z7836,(R u27 Z518 27)⟩,⟨Z1183,Z4546,Z1183,Z1183⟩,⟨(R (R Z2169 u98 98) u108 108),Z5427,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2834,(R (R Z6909 u40 40) u104 104),Z2834,Z2834⟩⟩,⟨⟨Z698,Z3859,Z698,Z698⟩,⟨(R Z1356 u94 94),Z4923,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2361,Z5577,Z2361,Z2361⟩,⟨(R u57 Z2948 57),Z7056,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z807,Z4176,Z807,Z807⟩,⟨(R u30 Z1515 30),Z5115,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2537,Z5752,Z2537,Z2537⟩,⟨Z3198,(R (R Z7271 u40 40) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3339,(R (R Z7652 u40 40) u104 104),(R u8 Z306 8)⟩,⟨(R u21 Z1044 21),Z4412,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1893 101),Z5312,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2714 37),(R (R Z6462 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z586 u4 4),Z3637,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1208,Z4626,Z1208,Z1208⟩,⟨(R u44 Z2229 44),Z5458,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2863,Z6932,Z2863,Z2863⟩⟩,⟨⟨Z726,Z3888,Z726,Z726⟩,⟨(R u91 Z1389 91),Z5039,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2386,Z5636,Z2386,Z2386⟩,⟨(R u121 Z2981 121),Z7112,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4226,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5140,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2580,Z5843,Z2580,Z2580⟩,⟨Z3245,(R (R (R Z7354 u40 40) u98 98) u104 104),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3272,(R (R Z7426 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z924,Z4290,Z924,Z924⟩,⟨(R u30 Z1622 30),Z5172,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2642,Z6044,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z437 65),Z3446,(R Z7759 u98 98),(R u65 Z437 65)⟩,⟨(R u30 Z1109 30),Z4472,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1973 37),Z5357,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2786,(R (R Z6612 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z650,Z3757,Z650,Z650⟩,⟨Z1238,Z4679,Z1238,Z1238⟩,⟨(R u37 Z2290 37),Z5504,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2900,Z6979,Z2900,Z2900⟩⟩,⟨⟨Z765,Z4108,Z765,Z765⟩,⟨(R u91 Z1426 91),Z5083,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,Z5691,Z2433,Z2433⟩,⟨(R Z3102 u108 108),Z7170,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3292,(R (R Z7466 u40 40) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z977 91),Z4338,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5191,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2659 36),(R (R Z6204 u40 40) u104 104),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z488,Z3517,(R (R Z7806 u40 40) u104 104),Z488⟩,⟨(R Z1147 u94 94),Z4512,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2117,Z5408,Z2117,Z2117⟩,⟨Z2804,Z6887,Z2804,Z2804⟩⟩,⟨⟨(R u30 Z679 30),Z3820,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4718,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,Z5538,Z2341,Z2341⟩,⟨(R u121 Z2935 121),(R (R Z7015 u40 40) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4144,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1503 30),Z5102,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2477,Z5734,Z2477,Z2477⟩,⟨Z3155,(R Z7248 u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3310,(R (R Z7542 u40 40) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1022,Z4386,Z1022,Z1022⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5261,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2686,(R (R Z6320 u40 40) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u91 Z544 91),Z3598,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1195 u85 85),Z4592,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2211,Z5431,Z2211,Z2211⟩,⟨Z2840,Z6917,Z2840,Z2840⟩⟩,⟨⟨Z704,Z3864,Z704,Z704⟩,⟨(R u27 Z1374 27),Z4960,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2368,Z5587,Z2368,Z2368⟩,⟨(R u57 Z2952 57),Z7064,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z815,Z4184,Z815,Z815⟩,⟨(R u30 Z1519 30),Z5123,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2554,Z5799,Z2554,Z2554⟩,⟨(R Z3207 u94 94),(R Z7297 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3376,(R (R Z7664 u40 40) u104 104),(R Z326 u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4422,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z5323,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),(R (R (R Z6538 u40 40) u98 98) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u68 Z602 68),Z3663,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1212,Z4644,Z1212,Z1212⟩,⟨(R u44 Z2233 44),Z5463,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2870,(R (R Z6938 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z737,Z4056,Z737,Z737⟩,⟨(R u91 Z1393 91),Z5061,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2395,Z5656,Z2395,Z2395⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7129 u40 40) u98 98) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z894,Z4236,Z894,Z894⟩,⟨(R u27 Z1571 27),Z5144,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2590 u98 98),Z5849,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3252,(R (R Z7371 u40 40) u104 104),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3276,Z7432,(R u65 Z31 65)⟩,⟨(R Z933 u66 66),Z4302,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1641,Z5177,Z1641,Z1641⟩,⟨Z2647,(R (R Z6072 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨Z455,Z3465,(R Z7767 u98 98),Z455⟩,⟨(R u30 Z1113 30),Z4486,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z1997 101),Z5361,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2792,(R (R Z6616 u40 40) u104 104),Z2792,Z2792⟩⟩,⟨⟨Z666,Z3780,Z666,Z666⟩,⟨(R Z1248 u72 72),Z4686,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2307 101),Z5508,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2908 u104 104),(R Z6997 u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z771,Z4122,Z771,Z771⟩,⟨(R u91 Z1430 91),Z5087,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,Z5696,Z2438,Z2438⟩,⟨(R u57 Z3112 57),Z7187,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3298,Z7476,(R u65 Z125 65)⟩,⟨Z985,Z4352,Z985,Z985⟩,⟨(R u36 Z1726 36),Z5206,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2663 36),Z6245,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z501,Z3524,(R (R Z7810 u40 40) u104 104),Z501⟩,⟨Z1158,Z4528,Z1158,Z1158⟩,⟨Z2135,Z5415,Z2135,Z2135⟩,⟨Z2813,Z6897,Z2813,Z2813⟩⟩,⟨⟨(R u30 Z683 30),Z3825,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1319 30),Z4726,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2350 u38 38),Z5555,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2940 121),Z7031,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4156,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1507 30),Z5107,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2485 u104 104),Z5739,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u30 Z3174 30),(R Z7253 u98 98),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3315,Z7563,(R (R Z272 u5 5) u38 38)⟩,⟨Z1028,Z4392,Z1028,Z1028⟩,⟨(R u37 Z1882 37),Z5283,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2695,Z6365,Z2695,Z2695⟩⟩,⟨⟨(R u91 Z554 91),Z3604,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1199,Z4600,Z1199,Z1199⟩,⟨(R Z2220 u108 108),Z5441,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2851,Z6923,Z2851,Z2851⟩⟩,⟨⟨Z712,Z3875,Z712,Z712⟩,⟨(R u91 Z1380 91),Z4998,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,Z5601,Z2374,Z2374⟩,⟨(R u121 Z2973 121),Z7078,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4198,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1524 30),Z5129,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2563,Z5812,Z2563,Z2563⟩,⟨Z3211,Z7302,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3384,Z7685,(R Z348 u72 72)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4436,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1902 101),Z5334,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2758,(R Z6556 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R Z614 u108 108),Z3727,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u8 Z1217 8),Z4656,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5481,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R Z2880 u40 40),Z6944,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z751,Z4068,Z751,Z751⟩,⟨(R u27 Z1398 27),Z5067,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2407,Z5674,Z2407,Z2407⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7137 u40 40) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z904,Z4250,Z904,Z904⟩,⟨(R u91 Z1585 91),Z5157,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,Z5854,Z2594,Z2594⟩,⟨Z3259,(R (R Z7375 u40 40) u104 104),Z3259,Z3259⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42872 ok42872)
