import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s22956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080969474154692636) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 666609716033650700) (lf 53330676293663) (lf 53330676293663)) (lf 745551) (lf 991351)) (node (node (lf 221195) (lf 806221308240166920) (lf 221195) (lf 221195)) (node (lf 12550791331) (lf 1071944681774120974) (lf 12550791331) (lf 12550791331)) (lf 6376104027) (lf 141304359002337)) (node (node (lf 117108525703317) (lf 84667764465690) (lf 117108525703317) (lf 117108525703317)) (node (lf 958517) (lf 96767358402586) (lf 958517) (lf 958517)) (lf 141302345490653) (lf 3408183)) (node (node (lf 15944730714125) (lf 1949815) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900736126495326236) (lf 13153992772) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 13429788191944845590572) (lf 756690508969213980))) (node (node (node (lf 872488965) (lf 9150359766565317345310) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 8191075021639542636556) (lf 106113677893785) (lf 106113677893785)) (lf 14832738445) (lf 17114816747)) (node (node (lf 918828892453707908) (lf 1062947927477813256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7315234829) (lf 122055320911886) (lf 7315234829) (lf 7315234829)) (lf 12839366271999406669852) (lf 3514795)) (node (node (lf 10671546515) (lf 12013797408) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 1071978767440396314) (lf 1564851) (lf 1564851)) (lf 7315693637) (lf 3162443)) (node (node (lf 88521223397525) (lf 1071934785766670344) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325151) (lf 14764703824) (lf 17114325151) (lf 17114325151)) (lf 140203907735727) (lf 1008898685172187176))) (node (node (node (lf 882786900221427845) (lf 1080980470344876076) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 6778363945) (lf 9445615748240659480588) (lf 6778363945) (lf 6778363945)) (lf 184723389923400) (lf 139104664527069)) (node (node (lf 97316511015053) (lf 130851279921164) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040583343) (lf 1071944682176774164) (lf 16040583343) (lf 16040583343)) (lf 9298167940976408625308) (lf 3244303)) (node (node (lf 84122774184073) (lf 1112511165563125808) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 130852621778976) (lf 12953526453) (lf 12953526453)) (lf 15504023721) (lf 3277151)) (node (node (lf 52229017165851) (lf 8707655911099364409352) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197630113) (lf 140753327095916) (lf 141300197630113) (lf 141300197630113)) (lf 141303419347121) (lf 131953878761530))) (node (node (node (lf 9740061028098481635332) (lf 9298167925027583557696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670247) (lf 6493920524759159963662) (lf 3288670247) (lf 3288670247)) (lf 117112149942421) (lf 9445881521099734106302)) (node (node (lf 5570256915) (lf 81369229582356) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827497320616) (lf 130851816472596) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 8265145767599913156766) (lf 3277083)) (node (node (lf 85232590957988797898440714) (lf 974928) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362559517) (lf 1071964475265417264) (lf 4362559517) (lf 4362559517)) (lf 7315742819) (lf 3219847)) (node (node (lf 105014166282383) (lf 1071978766232436744) (lf 105014166282383) (lf 105014166282383)) (lf 954875284611965060) (lf 1859763) (lf 6346391613663047041048)))) (node (node (node (node (lf 286727) (lf 1080981568782778396) (lf 286727) (lf 286727)) (node (lf 10625756950164884652056) (lf 1071938084570038284) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12175328519692063621130) (lf 2023655)) (node (node (lf 1206988891270258698) (lf 693629112828510216) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128655344107682) (lf 8117360104038119899150) (lf 128655344107682) (lf 128655344107682)) (lf 14832853203) (lf 141304224686273)) (node (node (lf 7822122132367603810436) (lf 16577151002) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134152566751380) (lf 107762474844186) (lf 134152566751380) (lf 134152566751380)) (lf 140752589668572) (lf 3326269)) (node (node (lf 51129237069837) (lf 1062971569863491678) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592287) (lf 120959433146436) (lf 4362592287) (lf 4362592287)) (lf 139104127590573) (lf 900805697045331996))) (node (node (node (lf 1409392645) (lf 9298185920734395400222) (lf 1409392645) (lf 1409392645)) (node (lf 106113677861009) (lf 7231916387398939181068) (lf 106113677861009) (lf 106113677861009)) (lf 6376005711) (lf 2072701)) (node (node (lf 9961593105863866925062) (lf 806222408020246540) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577741) (lf 8707854072781503954958) (lf 130304007577741) (lf 130304007577741)) (lf 139103053766869) (lf 3178761)) (node (node (lf 14429642887) (lf 130852622098464) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 792721500716531744) (lf 1564823) (lf 1564823)) (lf 15906676933) (lf 3244369)) (node (node (lf 121506572230805) (lf 8707529810309797806088) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543137) (lf 17180917840) (lf 4362543137) (lf 4362543137)) (lf 8855513644349823500462) (lf 1026915282704957484))) (node (node (node (lf 1543626759) (lf 1117024660526923820) (lf 1543626759) (lf 1543626759)) (node (lf 10773348923201055637508) (lf 122055186694156) (lf 10773348923201055637508) (lf 10773348923201055637508)) (lf 14698602707) (lf 1153060609606910172)) (node (node (lf 88520417976457) (lf 882803942785318926) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781505959783715618958) (lf 96766955749396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 69825498701855) (lf 3391763)) (node (node (lf 101715094446217) (lf 130853695283248) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 129753110380576) (lf 12953526425) (lf 12953526425)) (lf 16711999657) (lf 3539297)) (node (node (lf 34636696870927) (lf 1071964472581062664) (lf 34636696870927) (lf 34636696870927)) (node (lf 1153027620231053472) (lf 1153052361255551068) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1007667) (lf 131954281414720))) (node (node (node (lf 9740205152083657170948) (lf 1080980472223924296) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825541129) (lf 1071938084704256014) (lf 3825541129) (lf 3825541129)) (lf 134704470204565) (lf 2105473)) (node (node (lf 10403111059) (lf 990873288056397844) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827363070096) (lf 129752305074196) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1843297) (lf 3211553)) (node (node (lf 120409073885339) (lf 122057803939920) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389091381) (lf 1062946276331094064) (lf 8389091381) (lf 8389091381)) (lf 16846266603) (lf 3441023)) (node (node (lf 122606218076303) (lf 6493893502061884063756) (lf 122606218076303) (lf 122606218076303)) (lf 126458200178888) (lf 8121131061) (lf 1080950782456741916)))) (node (node (node (node (lf 1106053) (lf 1144046257217454108) (lf 1106053) (lf 1106053)) (node (lf 88521357631633) (lf 7231817308207136849932) (lf 88521357631633) (lf 88521357631633)) (lf 1794255) (lf 17249018101)) (node (node (lf 112710479126669) (lf 882803942382665736) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702989) (lf 107761669537806) (lf 3288702989) (lf 3288702989)) (lf 16846151899) (lf 9482770506747171569856)) (node (node (lf 7822230220957885309060) (lf 999897533902471194) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417831) (lf 10335420442) (lf 417831) (lf 417831)) (lf 140752589652128) (lf 3178821)) (node (node (lf 51129505521685) (lf 8117197971152999383048) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575599) (lf 140750642741316) (lf 12953575599) (lf 12953575599)) (lf 8855504637150434525356) (lf 837756401773658142))) (node (node (node (lf 4630683653) (lf 7084360464600666636328) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 8707655913298387664908) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1958095) (lf 8389501021)) (node (node (lf 113810124972175) (lf 792710503654096908) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819243183) (lf 1153052356021059598) (lf 12819243183) (lf 12819243183)) (lf 139103322218653) (lf 3178765)) (node (node (lf 18143619751945) (lf 98418102501424) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361316282518) (lf 8707655924293503942688) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1892579) (lf 3490133)) (node (node (lf 121506840682637) (lf 8707556831907562078216) (lf 121506840682637) (lf 121506840682637)) (node (lf 70922862469153) (lf 122060555403356) (lf 70922862469153) (lf 70922862469153)) (lf 16175194349) (lf 864790094165835828))) (node (node (node (lf 10134560903) (lf 1080966177230372916) (lf 10134560903) (lf 10134560903)) (node (lf 3154452519) (lf 8191345237617185357836) (lf 3154452519) (lf 3154452519)) (lf 51132995625029) (lf 14093889002893577470014)) (node (node (lf 720655664502898824) (lf 16577052686) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369121227842879528) (lf 107762072190996) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 105785658228184424664121374) (lf 3277077)) (node (node (lf 828750302635278484) (lf 107764152664132) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9150449853405299277976) (lf 1071977668331405344) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16174882985) (lf 3285391)) (node (node (lf 86441664369572614550798358) (lf 130851011166216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 1153052362329292908) (lf 1613893) (lf 1613893)) (lf 2007251) (lf 131956428898400))) (node (node (node (lf 6198790635083801870468) (lf 1135039062526099552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416589993) (lf 693632413309550606) (lf 12416589993) (lf 12416589993)) (lf 1098995421161226388) (lf 70927023808609)) (node (node (lf 46730922074131) (lf 1062947928283119636) (lf 46730922074131) (lf 46730922074131)) (node (lf 417827) (lf 8707863083279293595668) (lf 417827) (lf 417827)) (lf 70925010329681) (lf 3227941)) (node (node (lf 981886983952629915) (lf 16577691740) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362510365) (lf 129754184122416) (lf 4362510365) (lf 4362510365)) (lf 1958123) (lf 131952938606636)) (node (node (lf 8191075032088930599054) (lf 8190993956846249820172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 126458200178822) (lf 16712114357) (lf 7084360458003596869660)))) (node (node (node (node (lf 1335431) (lf 8412471989217083588638) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 6493974566855176880140) (lf 123705863954585) (lf 123705863954585)) (lf 14832738501) (lf 17114833147)) (node (node (lf 774704907479523460) (lf 990866690986631176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926672416781) (lf 1071964472983715854) (lf 59926672416781) (lf 59926672416781)) (lf 9224371956933029675162) (lf 3162371)) (node (node (lf 10268893331) (lf 882803943993278496) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 129752707727386) (lf 1564857) (lf 1564857)) (lf 1053968771944571042) (lf 3293509)) (node (node (lf 1946329101) (lf 7231763262812585050120) (lf 1946329101) (lf 1946329101)) (node (lf 12819325087) (lf 1071978770258968644) (lf 12819325087) (lf 12819325087)) (lf 140203907735787) (lf 774711504548495400))) (node (node (node (lf 13221568645) (lf 1080962878158569516) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 8117450174931155845132) (lf 319523) (lf 319523)) (lf 16040714383) (lf 139105067180253)) (node (node (lf 927837191354318991) (lf 12013633548) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131403519221903) (lf 6493974571253223391252) (lf 131403519221903) (lf 131403519221903)) (lf 8265136760400524181660) (lf 3293453)) (node (node (lf 10330428896601853558792) (lf 16577331248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 8191237162221244547104) (lf 4362543145) (lf 4362543145)) (lf 16040911075) (lf 3277149)) (node (node (lf 990878240020267148) (lf 8707583853505326350344) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744801) (lf 129757271130206) (lf 141300197744801) (lf 141300197744801)) (lf 16175194289) (lf 1135006071808557108))) (node (node (node (lf 1171591) (lf 1080987067951611956) (lf 1171591) (lf 1171591)) (node (lf 11745419427) (lf 8707863078881247084556) (lf 11745419427) (lf 11745419427)) (lf 64327135043605) (lf 141304358756543)) (node (node (lf 792721505079361672) (lf 1112477078823108628) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030849681) (lf 9932767252) (lf 132503030849681) (lf 132503030849681)) (lf 140202699612375) (lf 3490073)) (node (node (lf 1269787) (lf 1062957276212330564) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 1153052357229019168) (lf 12819325083) (lf 12819325083)) (lf 1117019166727536808) (lf 3252619)) (node (node (lf 88521357615247) (lf 15973023752) (lf 88521357615247) (lf 88521357615247)) (lf 11953940565910645915652) (lf 2056419) (lf 138554572406908))) (node (node (node (lf 7379454317793767399558) (lf 9372081019704308629600) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745468579) (lf 7231844330904412749838) (lf 11745468579) (lf 11745468579)) (lf 14430134423) (lf 70926889590849)) (node (node (lf 83418980840616371656237074) (lf 792718200235491354) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466531) (lf 87971265249306) (lf 1466531) (lf 1466531)) (lf 53332555735073) (lf 3178801)) (node (node (lf 18143888236565) (lf 15839158380) (lf 18143888236565) (lf 18143888236565)) (node (lf 8389042205) (lf 8707854091473201627184) (lf 8389042205) (lf 8389042205)) (lf 68726792478821) (lf 900803498022076440)) (node (node (lf 8191210140077751713934) (lf 5682263784414951669772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1646789) (lf 16443547861) (lf 7084387479601361141788))))) (node (node (node (node (node (lf 155653) (lf 9298023790048298139676) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 81373255860236) (lf 53330676293661) (lf 53330676293661)) (lf 876623) (lf 1040503)) (node (node (lf 1155085) (lf 806222407751811080) (lf 1155085) (lf 1155085)) (node (lf 102266259734690) (lf 7231916388498450808846) (lf 102266259734690) (lf 102266259734690)) (lf 6241869851) (lf 141304359002305)) (node (node (lf 117108257235077) (lf 98416626106394) (lf 117108257235077) (lf 117108257235077)) (node (lf 101167217918100) (lf 8191147086930162090010) (lf 101167217918100) (lf 101167217918100)) (lf 123710025212065) (lf 3424567)) (node (node (lf 1946378261) (lf 2023662) (lf 1946378261) (lf 1946378261)) (node (lf 11658900732827557789724) (lf 990899676335702084) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 1639378441399468076) (lf 810733704497758236))) (node (node (node (lf 1409359877) (lf 1080962877219045406) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938201) (lf 8707583855704349605900) (lf 123705863938201) (lf 123705863938201)) (lf 15906480269) (lf 17114816731)) (node (node (lf 1171471) (lf 1112518859460280328) (lf 1171471) (lf 1171471)) (node (lf 11879686285) (lf 129751902421006) (lf 11879686285) (lf 11879686285)) (lf 12839492374438441861148) (lf 3358983)) (node (node (lf 14429642899) (lf 990879885126164512) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 1071986464021905434) (lf 1466535) (lf 1466535)) (lf 15906676963) (lf 3195211)) (node (node (lf 88521223397517) (lf 7231790284410349322248) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 14898937936) (lf 1581121) (lf 1581121)) (lf 140203773452463) (lf 131952670801960))) (node (node (node (lf 1105927) (lf 1080981569856520236) (lf 1105927) (lf 1105927)) (node (lf 6778429481) (lf 9395896332) (lf 6778429481) (lf 6778429481)) (lf 184724396580942) (lf 9445872513900345131228)) (node (node (lf 88520417992841) (lf 806229005224329230) (lf 88520417992841) (lf 88520417992841)) (node (lf 16040452239) (lf 9445453623052120358932) (lf 16040452239) (lf 16040452239)) (lf 1826911) (lf 3260687)) (node (node (lf 88520954929289) (lf 1062946276330856496) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 1153009474127659040) (lf 12416622761) (lf 12416622761)) (lf 16712081639) (lf 3318163)) (node (node (lf 18144022421519) (lf 1071953477464621064) (lf 18144022421519) (lf 18144022421519)) (node (lf 869299194036617376) (lf 17181819008) (lf 869299194036617376) (lf 869299194036617376)) (lf 17248952497) (lf 1135009370343440442))) (node (node (node (lf 9740205143286557491204) (lf 9371954901322555981888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2751782921) (lf 81373390077966) (lf 2751782921) (lf 2751782921)) (lf 134705007206597) (lf 9445881521099733975230)) (node (node (lf 82814444134824463330082835) (lf 9932529684) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8855234388183685070992) (lf 1153002877057892372) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9371954918371161194654) (lf 3326235)) (node (node (lf 85232590957989897410068490) (lf 2023504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8389140539) (lf 11811815472) (lf 8389140539) (lf 8389140539)) (lf 8255283307) (lf 3416479)) (node (node (lf 122606352326799) (lf 9445732839631948070920) (lf 122606352326799) (lf 122606352326799)) (lf 1026932878649892996) (lf 1728691) (lf 1080950782188306456)))) (node (node (node (node (lf 548871) (lf 9150593952646429409308) (lf 548871) (lf 548871)) (node (lf 10625756967207516225564) (lf 9445399575458545303564) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1695949) (lf 2023639)) (node (node (lf 9887652997285959254020) (lf 806229004821676040) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128655344124066) (lf 8191147080333092323342) (lf 128655344124066) (lf 128655344124066)) (lf 16846135515) (lf 141303956250817)) (node (node (lf 7822230220957885309074) (lf 990876586591281178) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 466995) (lf 8191237158922709663770) (lf 466995) (lf 466995)) (lf 123709958095008) (lf 3350935)) (node (node (lf 6241361947) (lf 130856783339614) (lf 6241361947) (lf 6241361947)) (node (lf 4228243487) (lf 122058944790596) (lf 4228243487) (lf 4228243487)) (lf 139104127393965) (lf 131951865495580))) (node (node (node (lf 106501) (lf 6641602578033813061672) (lf 106501) (lf 106501)) (node (lf 123708011454609) (lf 96766418878476) (lf 123708011454609) (lf 123708011454609)) (lf 5436465167) (lf 70926889492573)) (node (node (lf 9961593105864873598986) (lf 806225706555179020) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 129754184654988) (lf 1071977667123445774) (lf 129754184654988) (lf 129754184654988)) (lf 121510733455517) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 1153009474127421472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 96767761055776) (lf 2023615) (lf 2023615)) (lf 16443547845) (lf 3260753)) (node (node (lf 121506572230797) (lf 1071938084301602824) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362477601) (lf 130856648409168) (lf 4362477601) (lf 4362477601)) (lf 9372026984762365821102) (lf 131952939237420))) (node (node (node (lf 2617368583) (lf 1135039059036438572) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927599102148612) (lf 129751768203276) (lf 10773348927599102148612) (lf 10773348927599102148612)) (lf 14430134419) (lf 1139548161054703836)) (node (node (lf 97316510998665) (lf 98415820800014) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 8191147083631627206676) (lf 1450033) (lf 1450033)) (lf 69825364418591) (lf 3178773)) (node (node (lf 101715631349897) (lf 130853897633840) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 15973220384) (lf 16711688377) (lf 16711688377)) (lf 16175112361) (lf 3195245)) (node (node (lf 52228882915343) (lf 9445615746041636225032) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602264933327044768) (lf 1071986468585308254) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 111830139851395718072385586) (lf 1135012668878323776))) (node (node (node (lf 84122371432581) (lf 1080987069293789256) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920724719606218145800) (lf 9445399576558056931342) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1098999269653364932) (lf 70927023841401)) (node (node (lf 14161240211) (lf 990890334245060628) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 15973122068) (lf 1466419) (lf 1466419)) (lf 53332690051153) (lf 3277089)) (node (node (lf 120409073901723) (lf 129754385449040) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959791645) (lf 130853695520816) (lf 3959791645) (lf 3959791645)) (lf 1941739) (lf 16107307019)) (node (node (lf 122608365592731) (lf 7231763265011608305676) (lf 122608365592731) (lf 122608365592731)) (lf 117661570236550) (lf 16980582645) (lf 7084306414808068325404)))) (node (node (node (node (lf 1204357) (lf 9298275991627431346204) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 84671790792716) (lf 106113677910173) (lf 106113677910173)) (lf 1925327) (lf 17249018041)) (node (node (lf 112711552868493) (lf 74772159815688) (lf 112711552868493) (lf 112711552868493)) (node (lf 7315267629) (lf 8117450176030667472910) (lf 7315267629) (lf 7315267629)) (lf 14967070875) (lf 9482770506746634698944)) (node (node (lf 1677910035) (lf 1062947928685772826) (lf 1677910035) (lf 1677910035)) (node (lf 417815) (lf 130852219125786) (lf 417815) (lf 417815)) (lf 1859683) (lf 3195205)) (node (node (lf 2214830093) (lf 8707493781512778776584) (lf 2214830093) (lf 2214830093)) (node (lf 12953575583) (lf 8707854102468317904964) (lf 12953575583) (lf 12953575583)) (lf 9298240007368015970476) (lf 864777999537930270))) (node (node (node (lf 565253) (lf 7084387486198430908456) (lf 565253) (lf 565253)) (node (lf 8265006124671624741008) (lf 1071953477733056524) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1695887) (lf 114852675792889672658419804)) (node (node (lf 783713206245908614) (lf 806241099718197260) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702671) (lf 6493947549655459119124) (lf 11879702671) (lf 11879702671)) (lf 139103053717709) (lf 3195149)) (node (node (lf 31337759285257) (lf 96765009854512) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 1071953479075233824) (lf 3825639465) (lf 3825639465)) (lf 1958119) (lf 3178845)) (node (node (lf 121506572181645) (lf 7231844327605877866504) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268019740704) (lf 129757136912476) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 141303419363565) (lf 900818891184865332))) (node (node (node (lf 11208302727) (lf 9298059832039456702516) (lf 11208302727) (lf 11208302727)) (node (lf 11342766243) (lf 8707854071681992327180) (lf 11342766243) (lf 11342766243)) (lf 46734814781461) (lf 141304358985951)) (node (node (lf 792713258540826760) (lf 693635709898276884) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1369129474381430828) (lf 8707745989688981749780) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 105785658223678075989245982) (lf 3326229)) (node (node (lf 828746454143238280) (lf 13154803780) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1531963) (lf 1071978767843049504) (lf 1531963) (lf 1531963)) (lf 16711753897) (lf 3482023)) (node (node (lf 86441664369572614550765582) (lf 120955406614536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 55531042054213) (lf 2007219) (lf 1135030261064368224))) (node (node (node (lf 7379382255801213173892) (lf 1144046261780856928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653513) (lf 84671925010446) (lf 11879653513) (lf 11879653513)) (lf 1098999269653250196) (lf 70927023808577)) (node (node (lf 46732801155093) (lf 1112518860265586708) (lf 46732801155093) (lf 46732801155093)) (node (lf 417811) (lf 1071978767037743124) (lf 417811) (lf 417811)) (lf 53332689952801) (lf 3309861)) (node (node (lf 981886983818403986) (lf 14898937907) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8389140533) (lf 15973351472) (lf 8389140533) (lf 8389140533)) (lf 1925347) (lf 131956428505155)) (node (node (lf 8191210140627843104918) (lf 8707502790911056789516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1646665) (lf 16980549861) (lf 7379508363183486566428)))) (node (node (node (node (lf 1335443) (lf 6641602572536254922782) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 720652911562194956) (lf 106113677910161) (lf 106113677910161)) (lf 15906480325) (lf 16980599019)) (node (node (lf 918820095555379332) (lf 990890333439754248) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 368653) (lf 9530114062) (lf 368653) (lf 368653)) (lf 1810525) (lf 3195139)) (node (node (lf 10671562903) (lf 87966299349024) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 15973171226) (lf 1515687) (lf 1515687)) (lf 1876069) (lf 3342661)) (node (node (lf 51129237020685) (lf 78074452492296) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325179) (lf 9445732872617296904260) (lf 17114325179) (lf 17114325179)) (lf 140203907735783) (lf 810740301567524904))) (node (node (node (lf 10000375941) (lf 1080966176693501996) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 8191237151226128269324) (lf 1368227) (lf 1368227)) (lf 53331750412361) (lf 141304224719085)) (node (node (lf 927837191354310790) (lf 16577036300) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745419407) (lf 720657309608706068) (lf 11745419407) (lf 11745419407)) (lf 9298167940976811344028) (lf 3326221)) (node (node (lf 10330428900450345598984) (lf 990888681219186736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543129) (lf 1071964474191675424) (lf 4362543129) (lf 4362543129)) (lf 16040911015) (lf 3293533)) (node (node (lf 990879889489035404) (lf 1071944681371467784) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115288670369) (lf 15973728350) (lf 106115288670369) (lf 106115288670369)) (lf 141303419363505) (lf 1144013271063314484))) (node (node (node (lf 1237127) (lf 9298059835337991585850) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 1071978766500872204) (lf 15503581351) (lf 15503581351)) (lf 12544308438262509879316) (lf 140204578824415)) (node (node (lf 1204243) (lf 792714901700608020) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 990873288056635412) (lf 97318390276241) (lf 97318390276241)) (lf 122610245099679) (lf 3522841)) (node (node (lf 85231410240267290920763402) (lf 130855038509124) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16845856923) (lf 107763951239216) (lf 16845856923) (lf 16845856923)) (lf 1117024664419893416) (lf 3449251)) (node (node (lf 105014166282395) (lf 140746616209416) (lf 105014166282395) (lf 105014166282395)) (lf 125908377215173) (lf 2056403) (lf 139654084034686))) (node (node (node (lf 7379454317793767399556) (lf 1144050660901109880) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12550791341) (lf 720654011073822734) (lf 12550791341) (lf 12550791341)) (lf 14967038103) (lf 70926889394241)) (node (node (lf 83418980840616371454885892) (lf 792718204798894106) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 8117288053041151606810) (lf 1466515) (lf 1466515)) (lf 70925010313249) (lf 3211569)) (node (node (lf 18143888236557) (lf 16577822828) (lf 18143888236557) (lf 18143888236557)) (node (lf 8388976669) (lf 1071977669405147184) (lf 8388976669) (lf 8388976669)) (lf 1639378441399517284) (lf 954846693550620696)) (node (node (lf 1318945) (lf 5903624713299868942348) (lf 1318945) (lf 1318945)) (lf 13490495625) (lf 16443547829) (lf 7379535384781250838556))))) (node (node (node (node (node (lf 286725) (lf 9298059818845317169180) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 8117234002149041668108) (lf 53330676293657) (lf 53330676293657)) (lf 647179) (lf 2040055)) (node (node (lf 1206980094170578948) (lf 666607515064238088) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128654538801314) (lf 792711605111881742) (lf 128654538801314) (lf 128654538801314)) (lf 6376087579) (lf 141304358969537)) (node (node (lf 117110136316053) (lf 10335182874) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152768102578) (lf 8707655920994969059354) (lf 134152768102578) (lf 134152768102578)) (lf 141302345490593) (lf 3277117)) (node (node (lf 51129237069845) (lf 999920075568562268) (lf 51129237069845) (lf 51129237069845)) (node (lf 11658900736126092673052) (lf 999906875724660804) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 139104396091627) (lf 837755302262030364))) (node (node (node (lf 73733) (lf 1080969474288910366) (lf 73733) (lf 73733)) (node (lf 106113677893777) (lf 1071944681639903244) (lf 106113677893777) (lf 106113677893777)) (lf 1062970472097415308) (lf 17114816699)) (node (node (lf 25840603750407) (lf 130853897306120) (lf 25840603750407) (lf 25840603750407)) (node (lf 15906250925) (lf 15973072910) (lf 15906250925) (lf 15906250925)) (lf 12839492372788973043740) (lf 3383707)) (node (node (lf 10671546503) (lf 999887084515123232) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 1153052356826365978) (lf 1466519) (lf 1466519)) (lf 15369789637) (lf 3178833)) (node (node (lf 121506840682651) (lf 666607517010395144) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592305) (lf 15838576720) (lf 4362592305) (lf 4362592305)) (lf 9372026984762366017742) (lf 810742500590780460))) (node (node (node (lf 1006706695) (lf 1080987067414741036) (lf 1006706695) (lf 1006706695)) (node (lf 10773132750418941853700) (lf 130851279601676) (lf 10773132750418941853700) (lf 10773132750418941853700)) (lf 184724396580936) (lf 1153060609606975724)) (node (node (lf 97316511015049) (lf 806241099852414990) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384938639) (lf 7231916391796985692180) (lf 131403384938639) (lf 131403384938639)) (lf 69825498701911) (lf 3293455)) (node (node (lf 88520954912905) (lf 1062947930162167856) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 120957017227296) (lf 12416622745) (lf 12416622745)) (lf 16175128777) (lf 3408225)) (node (node (lf 52229017165839) (lf 882780299124572168) (lf 52229017165839) (lf 52229017165839)) (node (lf 1153027620231119024) (lf 8707863122861712195676) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1153054011731837104) (lf 1008911879311720512))) (node (node (node (lf 9740205152082650513412) (lf 1117024661869101120) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 8191020979543525720078) (lf 26940786663433) (lf 26940786663433)) (lf 121510330671253) (lf 9445881518900173848766)) (node (node (lf 10403094675) (lf 12013699092) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 120956211920916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 9371954918371161129118) (lf 3440927)) (node (node (lf 102815008792731) (lf 120952453726259) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857197) (lf 990888681219424304) (lf 3959857197) (lf 3959857197)) (lf 16040960235) (lf 3441021)) (node (node (lf 122608365609119) (lf 1153052355618406408) (lf 122608365609119) (lf 122608365609119)) (lf 1026937276696404100) (lf 9224480056518695862450) (lf 6346436649659320827928)))) (node (node (node (node (lf 286739) (lf 9298167905236374257692) (lf 286739) (lf 286739)) (node (lf 10625756967207516225560) (lf 5903651734897633214476) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1794253) (lf 13872528070710259515448)) (node (node (lf 95117487743109) (lf 720650710592782344) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 8707655914397899292686) (lf 1417261) (lf 1417261)) (lf 14832853147) (lf 9482770506747171700960)) (node (node (lf 7822230218758660702340) (lf 990890334647713818) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466967) (lf 8707745992987516633114) (lf 466967) (lf 466967)) (lf 1153045214564941984) (lf 3375425)) (node (node (lf 18143888187405) (lf 7231754255613330292744) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341871) (lf 129755526299716) (lf 8523341871) (lf 8523341871)) (lf 9298240007368016167116) (lf 774706006990356510))) (node (node (node (lf 4630618117) (lf 7084324435803647606824) (lf 4630618117) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 8117360102938608271372) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 6375989263) (lf 8658067565)) (node (node (lf 96216999387271) (lf 666609718650896396) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433647) (lf 8707863079980758712334) (lf 1433647) (lf 1433647)) (lf 139103053766813) (lf 3227913)) (node (node (lf 1253401) (lf 882803945067020336) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 8117360113933724549152) (lf 1368215) (lf 1368215)) (lf 1099008066820260036) (lf 3293521)) (node (node (lf 88521223348365) (lf 7231817306008113594376) (lf 88521223348365) (lf 88521223348365)) (node (lf 8657575985) (lf 130856782643280) (lf 8657575985) (lf 8657575985)) (lf 9372026984762097385646) (lf 131953073455150))) (node (node (node (lf 9666265043505212620807) (lf 1144046258291195948) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 10773348927599370584068) (lf 15973056524) (lf 10773348927599370584068) (lf 10773348927599370584068)) (lf 981902380739747986) (lf 1153060609204256988)) (node (node (lf 97317584773261) (lf 9529876494) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622121) (lf 8707655917696434176020) (lf 35737416622121) (lf 35737416622121)) (lf 105785658228184424664186958) (lf 3195157)) (node (node (lf 6789122479188201341064) (lf 130853695840304) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 140748226822176) (lf 12416524441) (lf 12416524441)) (lf 16711983305) (lf 3244397)) (node (node (lf 52228882882575) (lf 9127460872) (lf 52228882882575) (lf 52228882882575)) (node (lf 1153027619828400288) (lf 9445795937305731367006) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 2023669) (lf 131954818285640))) (node (node (node (lf 92918464454789) (lf 1080987070099095636) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653543) (lf 6493947546356924235790) (lf 11879653543) (lf 11879653543)) (lf 990909030104334484) (lf 70927023841377)) (node (node (lf 7748434236364146507923) (lf 999880487445356564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 8707854076080038838292) (lf 434227) (lf 434227)) (lf 70925010329693) (lf 3326241)) (node (node (lf 837756402579759250) (lf 14764703795) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8389091357) (lf 120958090969136) (lf 8389091357) (lf 8389091357)) (lf 16040943843) (lf 16107307075)) (node (node (lf 122608365592719) (lf 78074720927756) (lf 122608365592719) (lf 122608365592719)) (lf 126457663258758) (lf 16712114405) (lf 7379454319987958022172)))) (node (node (node (node (lf 1335429) (lf 9372062967922403770396) (lf 1335429) (lf 1335429)) (node (lf 88521357598865) (lf 8117261023746805940236) (lf 88521357598865) (lf 88521357598865)) (lf 1925339) (lf 1153058410315284664)) (node (node (lf 95118293049477) (lf 98415418146824) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702989) (lf 8191237152325639897102) (lf 3288702989) (lf 3288702989)) (lf 14698569883) (lf 9482770504547611443392)) (node (node (lf 2080579607) (lf 1153006175592538138) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 120956614574106) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15504023779) (lf 3227973)) (node (node (lf 51129505521677) (lf 1071933686255026184) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114341567) (lf 1071977670747324484) (lf 17114341567) (lf 17114341567)) (lf 9298226494919463764140) (lf 1008893187614048286))) (node (node (node (lf 9463472261) (lf 1080987067146305576) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 882782498147827724) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16040845519) (lf 141304224768237)) (node (node (lf 927828394321764486) (lf 792710508217499660) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16040468655) (lf 693635711844433940) (lf 16040468655) (lf 16040468655)) (lf 139103053652125) (lf 3244301)) (node (node (lf 10330320810210796666888) (lf 11811577904) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825639449) (lf 107762877497376) (lf 3825639449) (lf 3825639449)) (lf 16040911015) (lf 3195229)) (node (node (lf 720662262378037388) (lf 720650712538939400) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 15973711964) (lf 106115691323553) (lf 106115691323553)) (lf 132507192107185) (lf 1008905282241953844))) (node (node (node (lf 1122439) (lf 1080980470881746996) (lf 1122439) (lf 1122439)) (node (lf 11745435815) (lf 1071977666989228044) (lf 11745435815) (lf 11745435815)) (lf 64327672045637) (lf 141304358887647)) (node (node (lf 792721505079378060) (lf 806229005626982420) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1369129474381414440) (lf 1071964473386369044) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 123710025195735) (lf 3375385)) (node (node (lf 828750302635278472) (lf 990899682174271556) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341787) (lf 9445732852826087604256) (lf 4228341787) (lf 4228341787)) (lf 1117024664420122792) (lf 3391859)) (node (node (lf 86441664369572064459407374) (lf 122054918258696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 11953868501719538221060) (lf 2023651) (lf 131956697333860))) (node (node (node (lf 7379454313395251101828) (lf 9298276029010826690656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416524425) (lf 1071941383239188494) (lf 12416524425) (lf 12416524425)) (lf 1761367) (lf 70927023611969)) (node (node (lf 83417800140907063963435012) (lf 1153002877057654804) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 1071986463619252244) (lf 1482931) (lf 1482931)) (lf 70925010329633) (lf 3424553)) (node (node (lf 981886983952621714) (lf 14899634270) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389140509) (lf 140749300564016) (lf 8389140509) (lf 8389140509)) (lf 2056427) (lf 711652313672171544)) (node (node (lf 8191210140627843104910) (lf 1071934786035105804) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 44535120437257) (lf 16980549845) (lf 1080962877084827676)))) (node (node (node (node (lf 89070240841860) (lf 7822194193255813709854) (lf 89070240841860) (lf 89070240841860)) (node (lf 123705863954577) (lf 87970325725196) (lf 123705863954577) (lf 123705863954577)) (lf 13758931085) (lf 16980599003)) (node (node (lf 918828891648401540) (lf 999873890375589896) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 892973) (lf 130851413819406) (lf 892973) (lf 892973)) (lf 68725987057749) (lf 3227907)) (node (node (lf 10268893319) (lf 87968916832288) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 8707854079378573721626) (lf 1515671) (lf 1515671)) (lf 59930162520133) (lf 3457353)) (node (node (lf 6241361941) (lf 8190993954647226564616) (lf 6241361941) (lf 6241361941)) (node (lf 12819226783) (lf 1071986466840477764) (lf 12819226783) (lf 12819226783)) (lf 132507192058031) (lf 837761899331797032))) (node (node (node (lf 13221601413) (lf 1080969475228434476) (lf 13221601413) (lf 13221601413)) (node (lf 1859747) (lf 8707745985290935238668) (lf 1859747) (lf 1859747)) (lf 1513262256791076936) (lf 141304224719069)) (node (node (lf 79724190736521) (lf 999897532962947084) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040452263) (lf 87970862596116) (lf 16040452263) (lf 16040452263)) (lf 9298167940976811278492) (lf 3162383)) (node (node (lf 10330428900450345582600) (lf 999895880608145456) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825541145) (lf 10738073632) (lf 3825541145) (lf 3825541145)) (lf 16175128805) (lf 3342685)) (node (node (lf 1302559) (lf 96766150443016) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 140752387571806) (lf 141300197695665) (lf 141300197695665)) (lf 17248952557) (lf 864793392700719162))) (node (node (node (lf 1368199) (lf 1080987068756918336) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 9445732841830971326476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 121510330785989) (lf 140203773386943)) (node (node (lf 1812111379) (lf 792714906264010772) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 999880487445594132) (lf 106114751766673) (lf 106114751766673)) (lf 140202699579551) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 655411) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998078618) (lf 8191237171017337569328) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1117024664285675688) (lf 3506553)) (node (node (lf 122606352326811) (lf 8191345235418162102280) (lf 122606352326811) (lf 122606352326811)) (lf 125908377182341) (lf 2056371) (lf 6198808653873847435288))) (node (node (node (lf 106507) (lf 135800423866400) (lf 106507) (lf 106507)) (node (lf 12550774947) (lf 87970459942926) (lf 12550774947) (lf 12550774947)) (lf 1108007568553951382) (lf 70926620958785)) (node (node (lf 83418980840616371656237060) (lf 1112485875318915098) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 7231916395095520575514) (lf 1482805) (lf 1482805)) (lf 70925010214945) (lf 3309873)) (node (node (lf 2214830107) (lf 1949747) (lf 2214830107) (lf 2214830107)) (node (lf 11658630516849915559964) (lf 8707863098672456384560) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 1639370194860933164) (lf 1008889889079164952)) (node (node (lf 18144022470681) (lf 6493920523659648335884) (lf 18144022470681) (lf 18144022470681)) (lf 1646729) (lf 16443416757) (lf 1080966175619760156))))) (node (node (node (node (node (lf 155655) (lf 1080980469271134236) (lf 155655) (lf 155655)) (node (lf 10625612834976808796184) (lf 8707529812508821061644) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 876635) (lf 2089207)) (node (node (lf 1206988890263601156) (lf 806225706286743560) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128655344124076) (lf 96766553096206) (lf 128655344124076) (lf 128655344124076)) (lf 14967087323) (lf 141304224751809)) (node (node (lf 6641530511650192507012) (lf 12013748250) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098979476296319124) (lf 1071953478672580634) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 141302345474209) (lf 3309885)) (node (node (lf 1946378253) (lf 1153042459476590643) (lf 1946378253) (lf 1946378253)) (node (lf 4362592303) (lf 130855037698116) (lf 4362592303) (lf 4362592303)) (lf 139104396091565) (lf 864776900026302492))) (node (node (node (lf 4630585349) (lf 1080987066475216926) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938193) (lf 9445453618654073847820) (lf 123705863938193) (lf 123705863938193)) (lf 1695823) (lf 16846119099)) (node (node (lf 9961593097067773902854) (lf 1152996279987888136) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218125) (lf 140747018862606) (lf 15906218125) (lf 15906218125)) (lf 12839492374438441811996) (lf 3424519)) (node (node (lf 14429708439) (lf 130852621541408) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 7231916398394055458848) (lf 1564839) (lf 1564839)) (lf 16443613413) (lf 3211601)) (node (node (lf 86322065875085) (lf 81372987424776) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543153) (lf 1949776) (lf 4362543153) (lf 4362543153)) (lf 9372026984762366017710) (lf 864785696119324716))) (node (node (node (lf 2617319431) (lf 1080989266438029356) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927599370633250) (lf 120955675049996) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 14430150867) (lf 1153060609606975708)) (node (node (lf 97317584773263) (lf 1112485874513608718) (lf 97317584773263) (lf 97317584773263)) (node (lf 131404458745999) (lf 792714903646765076) (lf 131404458745999) (lf 131404458745999)) (lf 53332690001951) (lf 3326223)) (node (node (lf 101715631349909) (lf 1062946277069520944) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 122056528871456) (lf 16711622837) (lf 16711622837)) (lf 16175128745) (lf 3514795)) (node (node (lf 17044242358287) (lf 107761266884616) (lf 17044242358287) (lf 17044242358287)) (node (lf 1153027620231119008) (lf 1071978771869581404) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 958515) (lf 1026926277821235264))) (node (node (node (lf 9740205152083657170950) (lf 1144046259633373248) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3288670217) (lf 8707529813608332689422) (lf 3288670217) (lf 3288670217)) (lf 134705007206549) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 16577101844) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497287824) (lf 122055723565076) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 9371954918370892693662) (lf 3178785)) (node (node (lf 120407194837147) (lf 122052099571763) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959857181) (lf 999895880608383024) (lf 3959857181) (lf 3959857181)) (lf 15906726115) (lf 3383707)) (node (node (lf 87421577519247) (lf 5460875833932270125068) (lf 87421577519247) (lf 87421577519247)) (lf 1026937276964839556) (lf 8121131093) (lf 1080958478769815576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954881531346681884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516209176) (lf 6493947545257412608012) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1925325) (lf 1693419988264583224)) (node (node (lf 95118293082253) (lf 806232303356608520) (lf 95118293082253) (lf 95118293082253)) (node (lf 401453) (lf 1071953477867274254) (lf 401453) (lf 401453)) (lf 14967070931) (lf 9482770506747171700928)) (node (node (lf 7822230220957683957892) (lf 999883785980239898) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 1071964473789022234) (lf 516147) (lf 516147)) (lf 140752589668512) (lf 3547567)) (node (node (lf 2214830101) (lf 76974940848136) (lf 2214830101) (lf 2214830101)) (node (lf 12953575611) (lf 15973515332) (lf 12953575611) (lf 12953575611)) (lf 9298240007368016167084) (lf 810734804009386014))) (node (node (node (lf 172037) (lf 1080958479843557416) (lf 172037) (lf 172037)) (node (lf 8265006124671624773784) (lf 8191147079233580695564) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1827023) (lf 8658067549)) (node (node (lf 96217938927759) (lf 806229005090111500) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702695) (lf 1071978766635089934) (lf 11879702695) (lf 11879702695)) (lf 123709890928797) (lf 3326217)) (node (node (lf 13745439023113) (lf 96762392371248) (lf 13745439023113) (lf 13745439023113)) (node (lf 2023575) (lf 8191147090228696973344) (lf 2023575) (lf 2023575)) (lf 16040911075) (lf 3342673)) (node (node (lf 121506840682645) (lf 84671522357256) (lf 121506840682645) (lf 121506840682645)) (node (lf 8657575969) (lf 1153043558988234832) (lf 8657575969) (lf 8657575969)) (lf 9372022478413690945710) (lf 837768496401563700))) (node (node (node (lf 9597689991) (lf 7379535397975390371892) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927599370633220) (lf 140746884644876) (lf 10773348927599370633220) (lf 10773348927599370633220)) (lf 1744981) (lf 2089087)) (node (node (lf 97317584773257) (lf 12013649934) (lf 97317584773257) (lf 97317584773257)) (node (lf 11215908654132681343016) (lf 1071953478269927444) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 105784551419033653416149022) (lf 3227925)) (node (node (lf 720660063086346376) (lf 1153018270220443696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622809) (lf 8191345248612301635616) (lf 16711622809) (lf 16711622809)) (lf 16711983273) (lf 3309933)) (node (node (lf 52231030431759) (lf 990866690986868744) (lf 52231030431759) (lf 52231030431759)) (node (lf 565315) (lf 1153052361389768798) (lf 565315) (lf 565315)) (lf 2056437) (lf 131955623592020))) (node (node (node (lf 92919001325701) (lf 1117024664016584800) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766217) (lf 7231817309306648477710) (lf 11342766217) (lf 11342766217)) (lf 1098999269653364884) (lf 70927023841345)) (node (node (lf 1220629) (lf 999897533499818004) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 9445723839029763080212) (lf 483379) (lf 483379)) (lf 53332690051105) (lf 3195173)) (node (node (lf 981871590655615122) (lf 14765416540) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362510381) (lf 122057602613296) (lf 4362510381) (lf 4362510381)) (lf 16846282987) (lf 774706001822973982)) (node (node (lf 7010483411371519295630) (lf 8117206980551277395980) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 126458200129670) (lf 16712114389) (lf 1080958479038251036)))) (node (node (node (node (lf 1204359) (lf 9372080982320913285148) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 1071941383104970764) (lf 106113677910169) (lf 106113677910169)) (lf 128657491869900) (lf 8389615675)) (node (node (lf 112711552966797) (lf 12013600776) (lf 112711552966797) (lf 112711552966797)) (node (lf 7315267629) (lf 8707745986390446866446) (lf 7315267629) (lf 7315267629)) (lf 16846119067) (lf 9482761497348356702400)) (node (node (lf 2080563219) (lf 792721498770374688) (lf 2080563219) (lf 2080563219)) (node (lf 1515699) (lf 122056126218266) (lf 1515699) (lf 1515699)) (lf 15369789603) (lf 3260741)) (node (node (lf 6241394717) (lf 6493893499862860808200) (lf 6241394717) (lf 6241394717)) (node (lf 12819325103) (lf 8707863109667572662340) (lf 12819325103) (lf 12819325103)) (lf 9298240007367613317292) (lf 131951999713310))) (node (node (node (lf 10000343173) (lf 8412526040109193527340) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 107761535320076) (lf 1335331) (lf 1335331)) (lf 14966972559) (lf 141304224768221)) (node (node (lf 927837190414786694) (lf 882803942651101196) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131404458762415) (lf 8117261028144852451348) (lf 131404458762415) (lf 131404458762415)) (lf 9298167940976811344076) (lf 3260685)) (node (node (lf 10330428900450345598996) (lf 12013928496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639541) (lf 8117450185926272122912) (lf 8120639541) (lf 8120639541)) (lf 1892519) (lf 3244381)) (node (node (lf 990879889489084556) (lf 87970057289736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197744817) (lf 140752253354076) (lf 141300197744817) (lf 141300197744817)) (lf 17248952559) (lf 131953476108340))) (node (node (node (lf 11208351879) (lf 1080981570393391156) (lf 11208351879) (lf 11208351879)) (node (lf 15503532199) (lf 9445723834631716569100) (lf 15503532199) (lf 15503532199)) (lf 51132995510293) (lf 141304358887615)) (node (node (lf 792721505079378056) (lf 720657307662549012) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751783057) (lf 9445615752638705991700) (lf 106114751783057) (lf 106114751783057)) (lf 140202833862871) (lf 3473689)) (node (node (lf 828750302635262088) (lf 999906881429028932) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8254873627) (lf 1071986464424558624) (lf 8254873627) (lf 8254873627)) (lf 1080990369708572840) (lf 3506547)) (node (node (lf 88521357615255) (lf 129751499767816) (lf 88521357615255) (lf 88521357615255)) (lf 11953940559313576148996) (lf 2023635) (lf 136355549151352))) (node (node (node (lf 7379454317793297612932) (lf 9372063005305799114848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 828759099802173576) (lf 6493974567954688507918) (lf 828759099802173576) (lf 828759099802173576)) (lf 14967038163) (lf 70926889590881)) (node (node (lf 83418980732527781374738436) (lf 720660606197432346) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 1153052356423712788) (lf 1532083) (lf 1532083)) (lf 70925010313297) (lf 3457321)) (node (node (lf 1286173) (lf 16577708126) (lf 1286173) (lf 1286173)) (node (lf 3557138461) (lf 8191345257408394657840) (lf 3557138461) (lf 3557138461)) (lf 1941613) (lf 774702708455473176)) (node (node (lf 8191210140627843072142) (lf 9445372553860781031436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 180324806459400) (lf 16980549813) (lf 9297969746852769595420)))) (node (node (node (node (lf 1089541) (lf 1080958479172468766) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 8117288045344570212364) (lf 88521223381137) (lf 88521223381137)) (lf 15906611405) (lf 16980598971)) (node (node (lf 918828892453732493) (lf 999897532694511624) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7315234829) (lf 120955809267726) (lf 7315234829) (lf 7315234829)) (lf 12839492374438441861204) (lf 3252619)) (node (node (lf 14429659287) (lf 10737836064) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 8707863086577828479002) (lf 2023609) (lf 2023609)) (lf 64328745918533) (lf 3490121)) (node (node (lf 6241361933) (lf 8707502788712033533960) (lf 6241361933) (lf 6241361933)) (node (lf 17114325167) (lf 1153052359644938308) (lf 17114325167) (lf 17114325167)) (lf 140203907735759) (lf 864783497096069160))) (node (node (node (lf 13221666949) (lf 1080973873275011116) (lf 13221666949) (lf 13221666949)) (node (lf 6778331171) (lf 1071964472849498124) (lf 6778331171) (lf 6778331171)) (lf 1513262256791076936) (lf 141304224653533)) (node (node (lf 88520417992845) (lf 130853897338892) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819226767) (lf 8117288049742616723476) (lf 12819226767) (lf 12819226767)) (lf 9298154428528259072156) (lf 3211535)) (node (node (lf 88520954929301) (lf 999895882286219312) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639513) (lf 999887084515360800) (lf 8120639513) (lf 8120639513)) (lf 16711999717) (lf 3162463)) (node (node (lf 18144022454287) (lf 8117360100739585015816) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197695649) (lf 15973843052) (lf 141300197695649) (lf 141300197695649)) (lf 16175177905) (lf 1008908580776837178))) (node (node (node (lf 1122313) (lf 9150593972437638709312) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1153052355886841868) (lf 1384489) (lf 1384489)) (lf 121510330785941) (lf 9445881521099734106334)) (node (node (lf 1812127763) (lf 882803943187972116) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1062930883168305172) (lf 132503030833297) (lf 132503030833297)) (lf 9371954918371161194702) (lf 3195163)) (node (node (lf 85232590957989897477251082) (lf 1466448) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362559541) (lf 8707746005082144538672) (lf 4362559541) (lf 4362559541)) (lf 1925227) (lf 3187075)) (node (node (lf 88521357582479) (lf 1071977666720792584) (lf 88521357582479) (lf 88521357582479)) (lf 1026937276964864197) (lf 1859795) (lf 6641530511643681980440))) (node (node (node (lf 122891) (lf 135804450734131) (lf 122891) (lf 122891)) (node (lf 15772115117) (lf 8707583856803861233678) (lf 15772115117) (lf 15772115117)) (lf 1794139) (lf 141304359002361)) (node (node (lf 117108257235091) (lf 882803943590625306) (lf 117108257235091) (lf 117108257235091)) (node (lf 434197) (lf 792718202181648410) (lf 434197) (lf 434197)) (lf 12987084341976450695200) (lf 3359031)) (node (node (lf 51129505521691) (lf 1949875) (lf 51129505521691) (lf 51129505521691)) (node (lf 11658900736126495391788) (lf 1071978768916791344) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 1639378441399517228) (lf 131951597060120)) (node (node (lf 53328528793625) (lf 7231790286609372577804) (lf 53328528793625) (lf 53328528793625)) (lf 13490495625) (lf 9298276040562678857908) (lf 9297996768450533867548))))))
set_option maxRecDepth 524288 in
private def p22956 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3342108c9e9a8f307c2be4d45884206c46a1c03501351abe38586ae9a830694324407b84e601e603c801100f534fe2b882b505092fd631884a2858b0c542e58bf50e01015e02b82c5016d34f62f9864a9a770d0c0834d39891217925edcbdb19dd1cee39d858099b709d41984cd78d26335c34a46df8ec21b7a418c57319b51cd641887349a6f184434b4d358d561ace3b086b29a670bdc5ed4d318556212a39cc7390ea21c5a697c1d9195d34b631186629a5718c42bf4d2985561eaa649c0211925349e18c81529a4b304c1694d23857e0cc2690c04f1a3f00dc0384d1d8cae0b1c2d54d138726344c0fb4afb869233f40a646fd8e860ab437e82d286bb0bdc1cc835c942b2bec0c9817d032e285268dc2c317b12bee57d819f0316283257dca1f030e2bea68cc6fb05a9345e27d84a29a2b0bdc1ae4d13863a0f0a688c3ab05a50e061d683809a1f15c41434d0d846208b41a483c49a17111c2f24d09825a03d2683c08f0f2d1d563aa85ca99cb0b0c2b88ce49a0b0ffc62e4cf799ee1792681c11b18b134062508cff99821c9a652c1e919491d2e3a587610e4d1b3615682d280d31d84366406780d200040334cfd86520f0a67dc46308ba33a267cc0fb0d9f1d6436746dd8dba1d7c3884cf78ae6105a67ac5750ae61792679c6dd0ebe1b9a678c04f017a02da677c2c3197d313e2438c4e99db083c39786ed8e161bb2675c41719d315bc2b685e499cf0eac1054ce58516006405d4ce398fa0cc4309869699c30b4c10582ad037a02ea66fc1dd19453376096810899b708f41454c8f8a0a323a66cc65d09c9335e2f5864a985710646154cd5890e32ea61fc1a3187e026a669c3490785334627684a2999f0bf41274c3f881a05ba202c405080230fa666c14500e5332e00c8ca6999310541454cc7889e1292662c49302e91c163a887048d771c2c35d46eb8ea21baa661c57105560a1a660c7610e6932fe2b885aa997b02fc6508011016932ee2b88416997302e405d804f01b132de24386550a021392322c5f50c8932d602780bd016932ce0cb84a29963099c16a4caf81ca1922656c04f018602d2655c021190132a61a98ca78ae20a2a652c0e51947124c0b74ca1884202fc64fc1b10135327601080869937111464cc2d5192f31a43964c818806320264ac60b0c0e137a649c0850d621acc3af87610dba1aac0ae800700c9324606382b9016d306e01080648dc31d4437041d389f22ed208bc15f02c2045c60d81d2991f19542724c8d807201da645c05507f60fb2644c40f0816321e2db8c858a661692641c26705a1320663c808698ff18c4150819f0afe2f84044473b8e9e1cea63ec3b9077e0cc263dc2fb05f2007263ccbe10afd31de133824498eb2ec427c8b4698e710ac5504c718a660fe41f64c6f825a081403b825f05a931b634b85a10d2131ae16180b698d31d0c37e4c678e5e1cf421f8401094130de0168c3698cb004c631c4230141094e12b833107da0fbc129842f003a112c23e4c6198be09bc1984c5f84ea052403b4c5d807e106423283e0980f107c6034c5b80fa00a40c6808498b301d4039834d02a1315e0ef81e10661315627c84448e9f1d0c3a744e7883a0282271c4e70822138a091c12308f91bfe303839b0dfd198e303866298a7187c32246bd8d7a1d7c3544c51863a0c640fc4c4f8a0612f2626c7130e4d312e0168c49810e10fc623c6bb0e161cba356c7590d5931163b0874a97f718145fd4c43890a072c0ae43cb86520f2a620c225079130fe06e815c987b30d404347138ec21c4a61dc15d18732f943584c37810a0f5461ac6bb0e161c6a619c73f0ebe1c92618c5230bc930be1cf85a883a3074460dc31518361b92616c19d14292fce30386190cbd1a862f9864686131a843ae41f585ea0c220f8c1f1065207d2419c2090d6620c63b086e88c87176432147eb8daa04da37fc6250cc51a9635286ff06291bd63ad86f48def04dc18a8bf30da91b6619e826b02761bdc3a986d68d431a8436c430585ea0c12183c2f5060d1c3608c81528da31d44368464d888e11c2324c48d02dd0c0e17a8302879b19342e7864887671fac41883671065047e305811f088e11f21c3c38707660c545f9870c82af173c2ed846e829f055c18e814e87930f3418c83c8985706bc23284b898530774613c0e502dd309601e809a984706b4610c03b01350ef61de83b70661307e3a687158eb21c5260ec421007606cc04d4bd7807a2f5a60dc75b0e05166601e841d013911ce3058599082e112426c862308fa0ca4331446d88da17442394c198b9e176c2354c1780560a440438c1585a2304e35987610df5304605a80b700ea01cc093839d069a095a607c2b50b511a7e04386b50d3e1c541eb4c0d8d6e302e3a8873898130f3c290803307ad301e2b58416980b0a9c2c84c03828a041a600c033079e0f5c1268bff8e321bce3a186f297fb124c20b4bdf80562f7c043c07d010d2fee2f58614815301fc0544bf9856602da5fbc27300e92fd63b1875497e71d9c37f4bf180322fbe29983ec97db04c41044beb8d622fa63af86bc97cf050c1984be58ebe1b725f1c6df0ec21afa5f0c74f0e861ae25efc24917bb1ad4378c7590de1095e304825706612f6e1cd862506b92f6621c80ba97af10741f14bd5823e11f2136c27104da0cc25e9c05b07e1) (q (ReplayFast.packedGroup 6 0xf6266ec02707aa018c2278cdc85fb0f6422782fc9bef0ffc6fb4e3b996a0e74678459f886601541f6859f07d5389601a8e249c7310840d5809a8deb0cdc300426b8dea09aa330c66101ed38de25e84b90bea186c2f24661800e018a312c0dd0e3d0e6e312839b0cc138d61cc81729b6b00c46da4e33819638c6154809c9c5f111c23746bb8d76384c363873c9c5b15d420b4e15808a3852715c023008a382435586a90dbe2fa470a4d039a0601ca714c2a30141389e01e841d1c4b032c151809c9c47107c2c84cb983da32e2062c04f0189336e1378cda9c43121c6034d23868a0c1a5fcc6d30e790aee15d8d228d7713bc35d40c5818a2fe270fc1a901ca05ca706c6ab0d66358a073c0e71bb311dc22642fd81b6003408782fd0499370606d815c8e3f0704242815c8b9706346e08e0888b7116c38f85ca99e733cc1044479803a123407281730c920e647068c071bb208f421785e503ee117c23c844c9c3b384c1048e1b8dd61b0a70cc1410661385e02e83309c2710b47094e15837e10140534e13838a029a708c5bf0b21383e0538beb0109383620f864108ce12fa705c04500c537a66f480849c1304c40314bfd8ae22ff21cbc285051209541cb82c897df10c45f74e0789da127a701c4231c05381601a80c90135380e15380a09c03108c06682a9013d37fe61a8d669bfb14dc1f74dfb8522021a6fcc23d0a3137de20d85291abd01ee067807a9beb10b40e580aa9be7041c2fe81089be3187c1ae4def83c610dc6564c6b887231aa6f6c5070979324621c8c909bd7021c6f4cc3507ad379e35f86b3010d379608381090bfa0c126f1c0dd030218326f0c5c11bbf18fc2c94ccf889e0f4c667810a822304441224ddd85860a2a6edc41b082d376624b835b02e5375e2168c709bab0a942c84d1d8aca10c42d88d1c9b7b10b46de4dd38aca35526abcd5700c5044617e810b8222004c0854dd18522099c60dcc9d1a6a306a6e7c56b054a0a126e6c1d90175372e24a85e49b93107c2c68dc78c8234e420b4dc583b235ea6e1c1811b2d370669a80849b7f066c22b87569b7b072c0534da58ad60a946d247b3854e02723bcc3d50ef203cc3d94dbb8d66022a6c0c0391b0118ee31d85e49b73107c6dbc63f0b1936d622b83d49b670d0c2fe83069b630aa42cc4daf8d2e1a5430c86669b5b02dc10880ba9b570e6c31286669863149c6184da9888e11f26abcd5707a92f9e24181608d771204250423782962f9a0adc6bb0109029603e82ad050e0a141a98237014a1ac404240a597ca1a64052815a9b4f0e5c68a4da5883616fc29485909b470fcc1f64d8187f6015403947318b6e1cc432a8d8089bf195426f4da181ba06140ae4d9f8c4e0d726cec3311b370484092801c9b332fa40534d9781ba05726cac62b0b05364e06682a31a7e005404c4d91802e01ca69fc2a31a7d363e29983e897fb10d45fe4d8d805e093c07d851b089e0f9a6c5c05500393626315857e9b0f355c1eb4d85868a0c1265ec4391979360e0668d82984b10746124d83854616626c0c4150b4935fe15a82e69afb1c3c1fc801107c935ee0d08c269af3033c13982e69aef10cc02c82ad017535d623085e49ae7066c014808a9ae315fc6b7c4070945310e0d08c429adb00541424d6b89261cc26b4c5b70f55359e22b83d89acb19543494769807201541fd8074862b0c543b44d638042021268fc1451a3d35861fc8c5c9aa315c4697c4311a3b14cc2d44cef890a1d5266cc045014d32de14c8c9c995704fc0a38330991f031c15c8439017131c602280a898c3104c1424c5f8866016405d4c4381ca042261bc087000202a2608c1cb0c1a1d9e00380a68ec7016438747618866016405a475f808a1ac45f480a88eb710e467241178102045a3acc03718c1167e0278c1088e7167c239475780fa30da34fc02d0d3d1d560148c3a8ea70a646554747879e35423a1c4391a391cfe01b8c5e8e6310d46474651886a3362306c08118850f561e783d487b30f3c1ec43d7879e0f5a300c6010c19183e300860e8c07180c32841638102058a0adc08102b50586040816082bf02040af415d81020572055c07f0155029e03f80a6810b01f4042408980fa0222045c07d01151c8e0d08d2e8e4310e4677470f886231c2385c435196d1b6e38786da862b1d6c18a469b8eb61a6a384c70b0e111b8e38586e28da71c2c36946c78e161b1a204c7610811003e3b0800e8ddf1d84377471f8e8e1cc238ec7470e3d1c1e3a9871c8e071d8c3aa40e38ec6038a026c76700991c063a187068d3b1d6434e46a78ebe1a9a34cc75f0d311b263af873e8b971d5c2e544098e461022353c72108110c5638183148d471c0418a40e38d92038a026c6a300991a6e353804c801f1a6c007469d8d3a003a34cc699001d357e01c83e28247112c091465f8c0e197a333c6070ccd198630386608ccb181c33240ed85f603b230ac6050c292fc62188bf097ab182c5ea447d8c1611f202bc43900ad357622784b89ab7031c3a8c05908662fe23a0c7510e8130ee03e818101ba30ec0454d59803609f40b94d578e261aaa6aac431082d34e62458d389aa7149429585e49aa300b414f85210d3d353e30f82889a9b01fc35586bf00c6029c09681bd045935260288d489a97033421081b10546027a6a2c0c91a8935260298330993f) (ReplayFast.packedGroup 6 0x121c47789098a4634e2473cdf512ea1afc0018dba8eab11fc48488d1127222ec473897703960a543aa4a9782420cac1cc82b5082a06c411e8ebe8d0b2a5c56980dd161916760168de8847b0be411e8d38873304a4418432b891a122c09084ad1a660e3c2db8692846b0b0c6d68c8f00320a1465382f717b616cc1554121891612342088121058604a475e8ce50c7e11c46cf8ee1106104a620a84110c12181c2d741218252123424382350b3a04841cc827d024b366c0fc41218b3a08d409481210c7a1a1425d4121891a121c19581f9065e0494090883104f20072342c129046a16742548685091a121c20885ef1da51a162468487081a086c1dc83c1013607e419781250242007413c82ab10623b84238459d8252123424384150822367c144828705f208f416081f9065e049c69c863d097617bc76a4235891a04a420a8015046a367c1444235802a04a42468235056a3a1a11ac2351dae04a4243848d002a3b6c0fc8127081a167473182aa846b3b7c0948487091a005476d81f9024e104404682351b3e1a0c3428ed5194d3b5e0948487091a005476d81f9024e0cbc19284111dae3b8631e85f909753b7e0948487091a005476d81f9024e0cbc19284110b3a3b7c31e8ed69dbf105420885a509761a342f78edd8a5e34e276dc39d0732329a2cec0150252123424384111b3e329c160859d17a607e276bced71a710cae195839d10610e1e1668251070d3b6621580aa9daf14e45e9485b86f20d9c42d4ed58b462f4a769c6910d2e195c2cd81f9024e2f4a094c5b702513b4654a8e158856110237acc4d08811a2622080311c2904a62998689097604a42fc85ef045e0f041df8415082216a415e86f51a8a09dc2aa46f5845e0f041168e9f01a511c620a840d0b661632094c689045e0f041df822d081a04a42d98e95054e11c22f4c5e90de93b0650789e913fa0374760447181a616cc766840d082a163425d84890a52148c69c82fb08e200dc6f24ecf805a30f41ea4ecd882a1044765c6090c0e1692094c5b702513b260128ec7808a0192762c415081a028400a82889b47061c0444b97885602a422080431b4504ae02d83ec825308bc299868b0d121234245838f07720efc116841508221a342d48607057a04a40958b9705112a5e54b8b0c8d3f0f3c34f4ec1945e3b044fe4b978d1a181c25d822f07820efc20882ab1a8a09dc5e983e918fa17842aa83db0a592a5e5698b971d822a5a094c68b0d1a181c246848b071e0f042448487082a048c23e8325025234e411e8289003a0234155468b882a1044342868b0b493b0e06e8ec1830625d66fa860d97c61832418cca710620be469c45a38b4616743464689845e12342438415082212a431e86830d12169430485391a720bd40858975120e233c47281cb03061fa275fc2ab051104ae00d8019002a04ac12c4ebd8916123420684110586323c6728d9f1986329c00a8ca099cb08bc1c78ce49b3301146cc86b09d7711142be83f30a360f9275cc76702b93ade0cd84551d6b30342504eb38e4e1c4c6da4eb1890210a42044eaf8d6a1acc38a872707aa10fc22784e9097513062158cd8897712ec20684c09c5705e47154ead824a046c0394e6f805a39ba2cbc0350b2d31e663c808a9d57124c0ee84e09d5300e41fd859e9b43120c6d04ea7854e3a962b582889d4710e46564ea18e721292384c7090e791b8e371873c9c670f5439c84a08d47311c22145798d721b140438001014d1156014819b010907262bc84a2838f009c1e7848301021c9c39287290e2610245f486ad07aa15842b180a700c6019422a84510e06071c0e4833d04a21a8a70acc4d07a91d260c486db805a021207bc13102f2037407b86cb17d22f9470a4597884638ca2c7c58f081e165a30ec6db0e91096600e8c7b04b20cc209dc11503fe04ea30dc61b0c3a105a301c38d0c050b1e16381e101713a7e1fe805517dd3a7620c84168c1f10840d884b88c030f3c1fa869e8bcf17a4307438f871e3452184c059086602da09bc5e7026e0c24300435d82ca0d7274dc4030e52110274cc42b08823a5e36380a89d2b15942c94e938c32198a668c48119a13a46066809e9d1f121c21a84169d1b00ac745c29f010d3a26275843c991f0acc2b884391922323c20b801903b23a1e6cf8ca684d709ac3b24e858742199a741c55f0c52164a71ac6ad19b9309e71a8c269d0310542c84e7f834a39f624684b89cf7105425c44df8a02137a73cc03b03660282704c0231c1139de2348d749ceb124c0d38c269ce739c46238e5c9ce30084737c195010939b6071843e9cd706c47004e69891a05ca26fc43509bd399e6cc86a8985306846144e658c0a155234ec69d0d69398e31f8507097a10542c645698e4e10fa2b3c5690ace118c22e85e49cc3366439246c78d8e1cba72fc72517d2336272ec4f9087d038e357872e801f003c07186a28b9700842e54e5b804215f45f0cbe1010d396662380869caf120c2044e558052021a729cbe90df1145e28b8515003a0fbc1f6842f0245394629b83309c9f10bc1f64e4d892607da725c71307a9392622e847c9bbb15c46ee4e4787ae1c6438d86f30d5e0924722c00900c9390e28d86290b29390630f8d148f67108c3d94bff97fe092271fc0c105460acc04e80b7081e00641424e2d892238b271ec0330a42))) (q (ReplayFast.packedGroup 6 0xd3602c843307d50cfe2188d8e865f0fd44eb432986920f1a18fc5330aa90b161fa843e84f30b741e4423d885610fa0a3c1cb19b104fe0cc8084826f10641ef41298c8218f45e04121884206c404f411d9c9e11f208dc0451cce0192089c29b146103b631e8d36814b044c31e811b014a18fc245848d082a104415580ed003208f408cc60b0231046e246841508220ad42dd839901ff34cc2d540ed8b420a12052c1130c7a02946c28113095a18f4254833f014a1224243841101da04fc0a3803b17aa043c00b80ff0a46046630483f081ff04a476e811c81db3514052848b091a03b468a83291a4d03b6089863d067e03b43048edc81db121c24680a5022618f41cc82c30582046c2568ec504f20ab407f863f051a351431483dd067e122420a8411026e34e46fc851b0b6e16943418231011a04640768523003a0d34021855b07e604844e68e991335048608c8523069a156c1f980ed003a010c09681211702009c03186ab188a160c5d2411b823607e2090c2c3055a04b408c80ed0a4600741a680430ab60fcc11086850b061d3c39681208443009c6c3834e826f0cbc18f81528227103409b822109560294162822901360044243811f082203fc246848b0226005465385a307e10b1605280ff044212342458113090e047c20886970d2231b42cd8ca700320fc209bc52f044203fc1aa83dd067e0294245848d022614d41dc85ed0b660b1476685f9106208f415e81370a46046465580408bdb029407f8355091a122c08985350822121c110811f067e330c15e85a30b6e3b345e98c7c8a5f029407f83490b6e1a5a1eec33f01fe029420a85ed0952118c34583dd0a5e0c7c1a48d390d2e1a442cd8df88a5f17b434583dd01fe12a423284630a5e0cfc052848b091a10540a9832f1a7237e42d185fe8d1717b42328463095214bc07f80a50d1631b41df8153065e08f408c468b8bda118c07f84a90916123409485ff822620c22f6c5ed044312ec0d882208bdb0cfc31e85ec823b123420a8411106234cc2d74119823a046400e45ed882a16dc1308ecd1a71168615a82c105563454144452f881a00e4297854d87fe0f82110c0ff014a122c24684bb06aa044c11085358d2e31b42d98cc28a5f123424480a5028a050c076803902960cfc07f84a908c614bc2db868c8a5f181c32b823d1a92007219fc2fb05f20cfc29780391b1514be17d82f5067e14bc18b832502a60292297c1af08ca00fc087433f8ba60bdc1cc82c3055a0294096833f12be233c215804501521b043568953069f0fd40138062867f174c17b839905860ab4052848d090e0cfc74f834e88e300b4043434f913e220c4458ec3110d0cfe0a28896820710ac05440ff814a04b4244848d090e10542088605069e184411e833f035e051409f8bd50b6e14bc25d844f08ca040c07f801d008614d42d085331b1e16a41f985530a9a0ab415a82c10a4611c40fc85ed0bfe1a2c0128d568d173a6444145ff9d3223222f6c96b112a25444658969120624c413381cb0a4220622d0c41505861d0c41882f7066114d620a84110a6a0af42d4452f8b6e1054208867f1909148e15e82c1066109862928260867f1844052834f0c0a08f4245848d067e06c46a281530e1a0c94194811b023a34e468a801d0a5e3b14345808d04610cfe244848717aa1814208833f0a9a14fc1f4433f847a10541308d3905ee0e6414482b505560b1631f847084c314bc6fc4137857a0b0411b41219da210a422040a5814a0cfc130848b024206bc0d884ad09560b2c0fd86690b6e184434b82c5044a0efc18181368a271c9422140a584c21844052435d97ca2fa42168c1086af1b8439542358d6605863938440814b029419f8261091a122c09081af036212b425585ff06aa044c6618c6d077e0c0a052c33f04c210442068415091a122c09081af036208d42568177090e17b41aa811319860ab476080a5150a2d9c57f8b690542239a052c487091a10442068415091604840d781b1046a12b413085ed06aa0cfc0898cc3055a3b0463682250b460b142fd851b095605dc23f81fb0cd202940b085a1026d058601480850d661c9c3588be517d21ae43a78b9714da2a2c54682a101ba370c0b084290b060da4180c44309921eea089cd33071e1a42052c48d090e10545308acb156627f42f685fb03962b34155829f11ce00ac3f0876f0602044c0524355878216ec34b433f84c2048425684ab03f619a42d984710bf617b434b8225042604da19ac1cb187504de3db877f0f9e1e5c3eb833501e6045409b433385fe1e3a195c5b31d290c0640d8821103a1f8419f80f3026d0b16109835d18da330a130c411081a10542468121035e06c411a848706560e6415a8755047a2a5c144828d095a06bc0d8817708e2121c2468755055a148c13088a9121109862468261115e2422130c487091a3b0428d8261117a2422130c47f1bea072c4ba86bf001a000c17980dd01c2037c36f86ef115622b40af8d39049a09241aa83570a260ccc18082610589148e23888ef0a46233c69c48ef88e223bc488842d0a360ab404486b117d202a40218bef07e6167424685230a5223fc69c4911891a121c488890891df11c415688e711de00a423882ad11ce23bc28d848701161ae435886f317d22b4c4b4890895a70ab421580a9001225de17f824c91df) (q (ReplayFast.packedGroup 6 0x4fe09f843f083e092c01683cf00fe0bcc178829b010e1ac434c8045111212346e9897c827f017c21f824b0aee1d5c01683cf00fe028c17982f105da06a414680870d721ac437987010d32010c09f830b0b920c442e382ef05e20bb40c98d9f07060df41d7824504d618ca0d4c56b087e107c125802d079e01fc05182f305e20bb43ac829b010e1ae435886f30d32010c09fc3fd027e00dc0d4814500ee097c12241a985d621f447b81a901ca11e23acc2ef05da064c36d86b90de61c0414d8dbb1c860e0a21fc43f04961d5c01683cf00fe0bcc178887f121624ec14a80870d721ac435987010d321c9c6cf8043008a248c44c875907e638544b2475987a20bac3ac813e92cf12346aa46d9989a0f5a2c8c29b010d10fe1528e4f083e16fc2b585910a360cd6016829b1c3a021a125c1870db61ac41ae89730eae25b4102c42f1c4104fe47181990146238c19a813f00be00b4041831305e60c4417882ed0db61b8435c86b50de61b3c07a82050496035414d82cb0db20912102c6db0d661c9c35c87010de610ac17782ed053636ec1be83d3040a10fa09fc8e30eae259c09f4905891a069425e413f8eae00b417782ed12da24d4482841f091a069409f8199052a1ae437087010ef3113c1c18629097d092e01682f305da1b6c37086b90d6a1bcc367871501ea04b403c825f11ce1de417882ed07a6092a4b3c0cf059607ec02f802d06260bcc18882ed12da24140d2813f03321ad436780f50db209cc3c04335866a238a370c02d05e60bb437086da866b0cd4497875712ca107c152856b005a0bc4176813f05361ae4379824d0a36384219ac335086225f219ac75712ca00b47108967180e11fc246890105220cd2727c75712d938fe1d882d29c4716f416983ad11e937ee6fd82911c3b1ae43798dba9c2f12042674e0d99f2238a3acc037034205144ba807703b6075c3ac47578eae25f26ffc72715fd367e14a8d9e97cf0ad4172489d8dea0f523abc757079e01fc0cf869d00862fba3a4c1890e9230e45f34893923e30a44b94757833e0fcc1e7807f0eae1a7436d8cf9008a1ac43598893110a2f94393842b1aae39745f3889d111a30a4444475787e61d5c73786b30e4e340c4ae475787e60f3c3ab86db19f2113c3588be517ce2414471891f1bfb00dc0a28c4297cf0bcc1778be68d3b0bcc178802d0d3a1b6a617cc2f0b4937d628184b899f300b417982ed08aa115c67c4df3805a37fc22a4de989ee110a6ddc2f105da00ac1264cf983361b8667c86b48d0b1b8434286da9b5b0f3c3ab44e7807a139a657c1a9195d31de17882ed18ed367e17782ed03260eac1be4d999d6639726c7c4811d6d333601b8ccc986b30d46b94d8795fe311c60a4bf780720ffc5fb4c538bee314a202c17908090d5e69183570c49361621784169adb05bc20880b49abb34d40334d4d808a35326abc4291d1135262b58e229a4710a46914c67808a384a312c1790c491b4e0d380e519b9198627c83f5004e115c098819118ce1abc3698660981f15c42dc8c0e9853124c6144399894210a460583989a8704c43ee454d8072153269bc42b1cbe3972297c4210a5d05ae0b58d9e97ff2ffc1eb4d2784ce24c2691c4f3087d340e2158e5c8b5b10b40534329838a387210bc2170651169e2d684130b4d33fe072816c820b17f40828d2283f3049c0fc434186821a1e2fb830486971a1c1a58bfa873f0e7c3324ce5885636646b14bdd97ba0932456c483115a30e40444b17838a2c5a647c021008a38340324c8199020572642c08b07061c1638286b6990310040534b15962a2be40c48b44962b05ec0ca8b1498db0ef43474c618d5a018261fcc3f14fa07045504c3f839606fc5a34c3b83b2068c61f809b002e102c05a4255873a01cc03a8ead1a06052412a8330984319640f284e4982b06540444c1185a20ce41694a3d852a28f2050c1ab01412fb614a819f011101c6039855100e12f6e0158dfa97ab099c14882d481bf037c08a815c97a7016400e4b97834e30825b3c28f0edd051e2168146961b394c1684aff89f2110a569c19117d92ace31b85e4868b0d1418145ed826217b254bc05500e927f623a83f08f7733fc25141c385461eea024c0490386029a4bac0e51af612543248df308d604224b4c05507d925460de812d09d208ca498c42b008a11040718064922330540444903884206ac6a148ef81d2075c0b748e786860c0a465c19719cd22f602c8bee915b06240ae48ab981a022244fc6a308a9225605d821d016d20c627588218852110a40ec4291731206e2068e80903300e41f247df8aca107c7478d2d082d1eee06082b30f760274008801518c202da3ddc2b30816103c6b68e3e8edf0eac16a4755890605fc0ae4743832e13bc2408bf48e1b009c1fa83d48dc300b41ea46bd87fe357a2c2c41f082a161425f46918532021a345c403053e15f2342c1771ab91a0e14c8c808bff049c23e415b8946056c39e444d892611dc075844c8be317d423745ed84ce019a186c0bf03c61d8209eceb5011104d609e830d0269168e76d81f68b4301746fe459b80b6385a1a3c5f1068e0c1229ac41d07c114be0d58e7c89570d7435844a9830e0d721f3c03d07cd0f76022842b1cda018a1e3c29b01110e66395843e865f2e941978b8c86ab0bfc3ef434f808a10ac66c86bd069d) (ReplayFast.packedGroup 6 0x25962798a58929f193c2d741638036036c0b14949855a247a49dc719126b1d3c2c140e981d20072495c5210fa9249627c8b76924736d45d9491f852e344248bc1c111d924560c78ce6921f013c48580bd006a31ec1fe859e8eb33024019852105261c5474d875892173a7c52641f3824e07ca480c4f318e923de1fe873f1ca20fb215dc73f057523d616981bd1aed23b60be8ce684ab09543a4c4330e9123a614b8d2a91c705e46cb41639952058a12ac25512be0fd444b804f18f600d445c46fb8df6160a470c00d01f5028621080a091af06ac24684be841f063c107425584aa234e1f988bd174d1bee16a8c450df5233607281a70211229e0d58171891a05c215dc331057632e23a8c4930ea1095612a83f507e622f44ec48998a420a4c2be425587e610cc12a88bd1499224e1c983c284ab013c05e8035196a0954678488d832e13bc3a1873519cd22262108966910b123470f482189f6206e1d7820a8ef3064c0cc8aba8ecb303404547498c12182c02c83f08e0b07640b84585883e163c2c285948dcb067c0cc8abe8dc3067c5a846dd9b6a1b746d046d988522f1a34ec3bb04e20ba234dc96f08ae2392319c1451a41172661a8db48b8f00b421fce5908810dfe2b58dd486272d642788b52862313ac27b8b5485df102c21f42ed8db2348a125c429090a1a9a104c4850382057a0b9c56b05660a1a09fc2fb05ee05ca026c13f119a1b944ae804d051a00b404386b90e020824125863f0c520bbc1768d9f0dc20e0c1bf8199075a24ac39188f484970134146802d010e0f3c03e82f105e61ac434c86b90e021bcc104849b027e0c4c2e483110b8e0bbc176857704960e0c1be83ad0c661d9461d869a8497092c01683cf00fa0bc4179804d051a021c35886990086082420f8177189e06640c3869d121e234c2148eaf07e607541fa88888d3b1c8c471424b809a0a3401680870d721c04104841f05de0bb42b5824b0a36163434e8d9f06fa0eb42de892a8d3b0134146802d010e1ae438086f318761a741e7807d05e20bcc3588699008608240bb81871b3e066447b88d7091a039401b8d5900391a766cf888c84131b9434e895d12da08244858922841301344b68cf9051a00b404386b30e4e1ae437982090c5218bc3828c3b0ad62214453824b1b8a146c20685bd0b191c160ec8cf91bde32b42088dc5106223b234ec6e5009a0a34016869c8dcb24d4152804d827e013446641e7892e372a0eac0c319990136026851b03ce092c49a404d83ce013449a841f005a075414a80870d721c0437286e1852a0bbc17686290c7e0e0c1bf8187075a245236ac2891b4e0a120eac1e7009a1b5449a841f03aa0bbc176802d034a12340ec872302de006c14a80870d7231a4380870503321de43704705852a15ac14282ad1c451b560f38935005a0a5434ec0870d721c046cf891e86f713cc410404d83ce01341bd892f12ca08243a48cf90c52240447086d51b890dee02681d503ce0dec34e87490e0a082431785bd12291c1667c8705041218bc2de88f48e0b371420684150b2a18a4104469d805a0a5404386b90e020bbc176889911d206641be83ad0b7a261a1bdc02d1276206c48b819f18521a7404241398d660c3a026c1e702720134497891b1cde1c146cf404d83ce04e43a481d5027e01344a4837b0d721c044498d9f11ed224e0ea837b0d661c9c41886b718161bac0f389490c5238342b58595081a24940bb894f09f2224a4a7c443088a100425083d3049524960728ca502de24940de84f911950dee016808706f602124a4c62f129e16cc4a44c4d989a1112491c74919f2234a48bc8db19f224ea485c8990e920a445ed86b90d661bcc3938c3b106222246f7890e91330bcc17882ed005a0f3c03e829117b61ae435886f30d3230ec12280431132097c0618d1e903723e43a4893a8dcb15ac2ca46d5881a10542ca469d8d6624f4187c72710610c2e27984290d4507560f3813f1036163c3148d4903aa04e40268209125d07560ea874919f20c2c104c2ef05da00b4104430b91f2371446d404d85de0bb40168139009a245c104c295033e32120eac2ef05da00b449d8295010e1ae438083830332061c4748dc5121504e6016893b12460a546cf8705010d0136737819509f2013435b83f51ce6302c20084a2809b33e43a4831306160c4418783cf00fa39bc0ca84f90d6e1a743758c0b0946120434d804d0dca1b540ea81390411079e09f81e71199351e351808497b310dc0f180b8924f10dc05d475181ca05d219ac60b024e0cc2175c6091cc9079e3a885bf0ad60bac06381e7124e064c19a41e785660a1411d8019050e10e4765872117b234cc1d081e903ce1bfc13683bd05c1031621980c497ff0f5c4bacc4d1aad0cd601680850d721c0417782ed05360cd41c1851b0c52163a2eac03317fd0e1e0d0897486730ce41c345178baa145a61bc42b186d22b60c488ac84430fd41104c7f883e398a398c4350e6131de03e8c7e9877009463b4c218a0a308207bc02301ed25ce1508da2814b141c052487f879e36fa2f3c0311acd085e1c982168ae702fc61d42618ae6098219bc3370bcd0b1e21c82c690fb07746b547599a8e0f5a3abc4211cf114d601e853487cf10741f344798ae637e2091c60b024510fe209859284d7313470a424b805a37ea0d4c6d90881)))) (q (q (ReplayFast.packedGroup 6 0x24d621686a692473a7c4ed43a586360e9414f802d17861484043862d11c724d435c48d39816129245dc05507dd11e62988478893f120424f473989d208f2371c199033e2bba36ec407093d17264d285c9139d1a7e0a2807a8d17148449d8c088d0b148431685828caf00b428f4651993a34d470546338a3637aa30bc6050c0e1a5228fc42b087d116e0168be0874b0e9428f845b174d18065d0845715b1147e1e083a5019e170c13982e9051a35e4156802d0a3e10ac04386b90d621bcc5f480a90012010c2908747049a0fcc66682b505fe2baa28fcaa5074a116e1e080cf0b8609cc6bf44058b8610c4299845b0256101413643a5874a0c6c4ec445b8b86116a28ec3fd152d12762278e4a874b1d1c18d83a488b710c42998bef0ab604ac02e86130662101615b86570b4d0e961fa8ba6863710c42998c0e85771acc389868481c306543158d1680af038402b8b7083030604042405781c2015c5b18521053e18044de81d59d3e2dca0afc31b08f9045e1338d5d17b5038607088d300ae03843a38ba481c3015c1e880e1022e0fcc1fa856905760a640af8059086627645dd8cad03aa06f40ec8aeb19de2c6a15dc3f3065e01642198def195a07541488bb9037a07645748cef1631045e070805705760a4408b42bb8eb200b4148843f08523a7c5dc805913ae02ec132c26704b30ab460b415f9bde276208bc1fb005a028c043843f1d9e1ae435886b3080210a42278c6917ca1c9c5df897d13022eec222868300b237bc274849d0c5202ec4ec8bb5055a12ec1698c1105a205dc0d28363074a099408b8b1a81c303841f9815f117a2d2a0afc0e100ae00b431986910d661c9c35c874f06f615a412c815f1775096622185210d15057e01686910d721d3c2b483f50d6a1c543588be518d20a6404183f31c7a057c219805907d611ec1f685370e9225fc4ec82bb15d5057e32883d30afa101c47186dd1635038602b8633005a0a6421f86830c523b3c34886b30e4e111424e84e9089e10a421386b918d2020c0708b45168e2d2c02c8e9f090e12dc06c8b550ec20c2426e82ad19120b4c33d8b4c81c3015c319802d053210fc3418ecf0d221acc393844508521a7c28e851f0d622f9435c8c6904b218a424e84e9089e10044be8bbb176a260425d865102ee1b7458d840502ba057c070861708b51b760f4894918bd096602b808304b118ce31983f30d9b22f45df4651837a08043668c5e8c67015c1488b4900ae00b404386b30e4e020c5df844509fa3a7c5e082ab01b235a212cc0591d3e09622b9c1a502e103c60cd862b18f1018e078806284b3036463541e185560a12086c2f50219058e246817480cf10a45e5405784b22e9c2b4805704b2019c3198b11021325ec2b9405784b22e9c0338633017e2f640338633017e1d8412c8ba700ce07840de86510c66096405f80571942258c4af8ba11812120c36e87110e2e2b645f28c0b035a32ac1618163031618c466381088ca309645d2463384b2290a0f1c503090e194205dc43703c602ea12cc067117609641fa85690c6600d44ec463387ea15a41f980bf058e27622cfc6330dc636822b4c3f311790b1e0278c7b0b3d096603388bb0ad209645b980bf17b2259c5b78ca10ae602fc02b82c707a22db449b8939160213ac39c8ac9035a32ac1618c6b002e00640848ca71832345212cc75904b10c6e223810884b32dc412c801118ae2efa12cc0bf0ae632e4261892309d612046ab872700b21d243b089791632330436f8713037a07840ef82590c661c3418d8ae9089e06b465581090316370265cc30d177132d6227870c994b06b404c47399b6a1ce43194aed88ea06f470b497b8022004c05f81d9034635b2491c42908821cb463487270dbe32842b980bf163a12143b08309037a0ab44918099051a320a491c177035a057406e8aec8c67120c22b8185094115a603388bb197215a44ec8b73194a35145da456993ae37bc6788bb9085213ac2b48d450e26248c05f897912f62ba46118633081638ec65a81df19b533c66a28bb29973016462b4ca9852e18c42c14ca59812148414986311275315e05f8c6a97b300446354967817e0b0c5ec48bb80ce259c1f983f5131e22ec45c804f0186300621983ed0ec214dc0f081df12db336c11b807892cf259c515490f8c62062c2514687834a12ea1e2cd3319850e460ec8d4084b310cc184876103c2315c12c825b02460fc212ac3910789042e343810a80cf0954487806712d92d9e013813105fe063c5b38c0092db25b45b14c858c5212ea5bbc4e90a5d2d9e00680f492db27342ea8ba48ccb04c456c45d5804e3024290829304ce1c6c2ea86af1c8917b61ca866480cf243c12a896d00ce2dcc0338b2b00ce2d9c5bb85ed004e2dbc29082ec989b1c9c62a45ed96ce019c59585ed190a313460445ed887217b2642c4f916d92dde03389bc96cf019c5b845ed88423352033c75900cd044622b8b4480cf2d245bb80670eb2044462a8bb282231cb4634826716cd019e3ac8b7700ce10846918433177233545df4067804e1c9c39486ef0e261ab4386844f0bda099c0338065025a0024574875703660a3408845ed8e521ab42f64c3b91ea232a61ac63d096d2dde3ac89d696ab14cc1f84abf852e18c44c3c1971ae103c6078869892db28ac12a89678eb2292a125c0810495) (q (ReplayFast.packedGroup 6 0x2fa43938897085601146728e13037a058c57f898485bb05dc6b180890542228216bc09505ae1ac416e813f02ee0f1a16ece8d12250b5e2158be905ae0b7405381bd0cc10b7604a82dd0cc3241c0b1c2f705f6058a16ec05506420c9417b81ef110a1e944a989790542000400488e50a421a7216bcbe908560b740538e13037a198402a87a5012a365c01682d68cc30bdc17d8913198a262216ec9790002010c3d2809508560b5c4aa8d691942237a16bc5211ad20b5c09f8177010a1ad438a869b07b10b5e4868df311a9025645c836f05ae22e43c882dd0cfe10ac17c82fb0cc2069c3548043008a221c450801d007a025441b88908d532fa417c82f705f6029c05481bd055a33240ba466185ae241a16ec13f121a222c16e88ff0cc20fd446142dd921a244c2ee85d305ee0bd461284e705ba192c31881970ffe1fdc1af88028cff1e4445c82d70d521b2c37387250e66209433f813f120d19fe0bb867f121a226c0d3804511d63824098802307e60fd44aa8535089e0bfc07e467f920e340c1f985d30bc6069c33f846f0a6919fe27c842b0cfe25dc46f82c5110d25de27c89771b2e2b4c448497789f2115c368467f86460c8418b83250cfe256433088a0904b0dbc45c4823805e25da3c8c8b905ae359c483478f884238921b7c0351ad50b6621581bf19b22fa43928afe85af0c84192815903de22e40df878f05f20bdc17a82a305060b5c16c881f104a0dbc411478f85ee0bd43c8878f06ca0a8c3c64be185f20bdc5f04cb59b1624da09fc321064a0bdc17d816d1c9a04fa461c4f9004e230c46a8d0307ba00ec393812d0e2632d40864d9785ee0bec0de81bf038a23fc6628956930b0bdc17d890d198a261241bc5770bc2174c17a82ff053a148429688369b170be417b82a51d4935fe1568ca69aef0fd403e45699aee15a267cccf915a52d9e20d83f916cd35de02c870f12fd35b64a983f5112d010617c82fb00b2010400e45699aee24dc4a98d6d0ad235fc4bc4569818a15a26b6c2f905ee35b26bfc2f90cad15a66ae87470ad222926bbc1c3126d35c666087429adb22fc15c8ca699db33b41624d6b85f20bec6c54d678356359a6b4c2f905f600dc6c547f9809e1e923dac80306d21fe23c3c0550f491e163df87b506be1f123c1c2f705ea1e143c1835f0f0d05560aa81069acf123409f4d35832634d26aec3f50e8d353e28d844f07c91b460cb86d08d271a5c34986130cb20cc269ac2a1011134ae0108e8a9a4336a425f4cf9837a26921cdc39b09c92426150843e8a4f149c4844cb9889e14d263cc5c118f1328627c889e98f318fc2c74c199b4a292a5eec56b1bb510de21b8e2096cf14a41ef4ab7884638c2506c1e90ea127fe12f855a8da318c425343a998121c5c3688521053a2d9a18ac3a9062923ce0d38c2491e3070c52647a5807231ea3ccc1d9016a10440ba4173854a05ca3b3c4fd08851d56209840b1bc103d6017818f05fe03d237bc02b005e27fa34ec19905fe2f74045467f91e623c419846578566373a328c4f909d62882323c42914b518ce1a280788c3328340c789f88bd7061c0cf8ab68223044455e45c98d46021a2c2c187033e2c722aac0451c110eee22b8bb2867b0664574431f837e1d9c3aa410b87ae0f5428d844f0b0901f60858cf900fa32e414d831f10fe195c5d0431f95b22af46078ae480fb01f463c810b053600b404386b50e2a0f5c06782730b7e0a9434e87990606090c3d242e99d3e2aba03ec29b18f216fc085802d010e1ad438a83d70a360eec03e8ca10b9101f667c83bb005a0a6c04386b50e2a0f5c767810b079e2b6404386b50d5a1ac403e82e885d70f5c1208ec685d30114763823f00c50b8e0c4835c8283353c36a410b821631e414d802d0c6616fc13983fd0aba00dc02a80770282155c29b873f05d631ec19882a50562163c1a582e0821731e467c829b0106042c0688657139a195c0168c9d0d6a1c541eb851b0d5a0a94763825f0b7e163c174834b063e2e9a085ccb918f233e414d83bb02162732138c33d008a31c405382510ded042e0168651025a3b3c64e86b117d21ad4356871507ae146c763825f0b7e0b8c13885bf0216109c5d385650a66169433f855485c7146c12f8c9d0d622fa42df82710b7e17ac085cc7102160ab415282e104560b8a2f5c427174e159429985a50aaa18642f586468217113c63882ad054a16fc08582e1044a0b8a1ddccf90536195a138c2a50b1d042e2df810b04e20eec1708c19045d347e15285929a2f121c0d78df48ecb00b40cf87651a2318bc6684cf986362a92538c1c114e132e6016829b010e1ad438a83d70a3632e463cc29b18f21d1c32b8ba48def04541c586f699e303940d0810686ff146c1bf4cbf87fa0faa608cbe9182132e62df8ca1883e0dfa2ebc5d708d531e63a38aa2821b0bec0864c578c1218142ad4c19837a304615680aa981f340c6238e6e97f72fec30a85ef097d2f8615a8ca6952f195454b4bd9810e1acc39386b117d210ac3288aef99b207fe0ff823c952f0ad465f49a58566317a0fec42b0e4e1c9439486b317d21ab46b18cd903fa382a1d2c3a5018e269418449cf85ee0be414549a585660e924bdcba707ea27624b3cba307ea27524a4c4f1087924ee4d38c29135d116e22d8582927314cc19f812b0b4a30bc23e85db0cc5) (ReplayFast.packedGroup 6 0x9c470541818052370c61c81808f3706344198c5a8e5718fc6f644a189d612042508c0b0e5620c23ccc1a31c09018e28d83e68047008c031479187e631723c3c05701a51e0e28d858e8d97124c6c246a98076380a34dc03b035a380a33fc6df17d20c7a2b3c5671d391986217861980aa0fb42a080748bc310d454b45dd813a005436a45d78a0a35922e6ccfb064116b627c8aff0e4e33046228abe81c30a6460a86b90d6e1d3c6058d89080e03822ccc1891ac5162e02789268b0f022435c86b70e9e302c6b785808af317bc71745698b9a175a256c4f1078511ae2358bb709d62ea2235c4ed09e22e821e1cbbd174613dc5d843b385863472195c7270d662f6a190c4191d1d02d605b839d01690c0620f863f06550b7e0d68e04859306b406b4203831202120bdc0450b5905b65f0897e82cf016421983ec82bb1b7c0ae410f807630740d6810e821b1074611404182ce25e40bd804105be0fcc0a88203116e35b416583230642043474f82c8821b2f6c35987270d622f9403585dd06420bd40278def018606dc0b68ccd12ae207433388ff11be12146e182ff060101060bd897902ce01040a888b6808325e409f817b12f2059c08680290082147c4644041821a03bc041804100d6013c6f780c302da255c47f8cef12b606f4751410f8ba6178c17a82fb08d6043a086c8df021a0b7e6c5892c837710ac638410d8056021c35a86ad12b606ec086889104ce3b1c0db88c8821b01ac2e985e3006e11ac08641bb80d60bd417d81af037600dc60141bb883e00ac2f183251122099c76380651192010c21c81bb08fa2d520bdc9791b1605ea0bac49305ee0bec0ba41bb8aca3a3a0bdc1bb12f2059c01981511ada02b4101828d055a05ec44082df036e22fa0bdc51f0766305c133817b036e220a1d9c94b036e231216fc8b31a4e22a216ec267182d06ee4bc8d6b002200dc16e832306423a7c0dd414d8aca053216ec1511172239403580c302da241c09f806b1bde0b7465681bd19de06dc4c542dd887225fa086c14502190b5e062805682cf25e40b381ef883607ba141c2f905f62f4a0f7c52907f20f8a0b3c03d1172059c0f788ce82eb07740ba41ef853607bc4bc801f0856021c3588be918e20ab4101c56b139d07be0b380390022228438783230642362c0ddc56b0592273a0b3c16712f105b617b82fb0f31059e1fc84330bc60c941a6847d007e174c2f18b671c4211ba057c4eb1b1d02362f1832508fa0d32035c16702da023403582cb015e036418440af80d60b2c057816d00ae06ea0b3c06b059602bc0b6805702ce06ee3fc895282cf01ac0b382ad182e099c44b41b785f20bdc6ee416d82da0ab417c82f7194e25fa0b6c92102ce01ac1658243051a233c215816d186e02ac35c86b318d21c9c1698201088505b635f86c517d21acc634872501120b4c101844282cf023445c4163992e38fa0a6c41f1d1d03ce20d85290b1902be0358921075602b417c856b05ee0a2c1658321062e0f0c04680f3029a03640578d6902ce05b40db81b502c606ea0dbc2f705ea1ed43f8416d85ee0bec0bb819302fa05b44574167811a01ac1658321062e0f0c2b580ad12420eac079814d01b235a417c82f7051602bc21982fb0b0e162c20b816702da20040c9817d0c31059e25681ba829b10cc17b82f503de1ec43de87610b160d9c20b8783095a059c0db40f3815a0be42b582f705160c8418b83c306460bd406a82c903de1ec43de84310b12162c1b38cbb0f8e1e0c25681bb1ad209dc079413f851a02b2018c4f90062366422b84011c6502b617c82f71d4902361b7808d00d60b2c1418242811b01ac056808d029a0b2c190831707860c8c13b828d04ce0bdc17a879b0f3a0d7c09f415587ea1d620a6c2cb06420c5c1e1832304ee17842e982f5111e0a3c1d587a701e607bc3e385890a59023616b82a700d602b416580d705ae023c0468317064a0bd417d805702aa053216bc06b0596035c141c15105ad05361928317029a0c8c16582771232224446f8267050604c44aa87dd1ace05e447f42d7862e0c8c03582cb04ee02b417c832505f6015c48c895911220a4c1338059003a00ec0a688df02621f92141c1911a85090e191832105f20bdc14182890ae20b220f7c2f705ea05663d887bd06d21f2a056c06b12420b2c1908317078605641b7806b075615c41658323062e02b41468277027e05ee13388a4815b01b417c82f70b320a0c05680d682b30544035892105960c8418b83c305f20bdc144828d00da0b2c191831707560dbc13b813f05f20bdc14582ad0086099c450891f0df22fa40ac81031105056617b82f905160b0c452415185f20bdc753413f85ee0bd441683b3011e1e7a079c79f04861ec204ac2a7051101be20384a480d724dc2b48921196a01aa036c03d18f501ae467842b012a04fc0df817b00d60a3417c82f7005602143588c11050501ae04a82d700d601f43c3895280d7025409f817b01120b5c21581bf0d622fa405380010086002435a87150af21bcc190832502b207bc63d803918f600dc035806d00de03cc3ba406b98f600dc1f98317064a01ac0a8807880d731ec01b806b05ba03cc3f042dd98f601ac01b82df0fc603ce472895312f2148471e80f304990b5e09f81bf012a05ec6728896827f241c16b8095027e05dc16e86b10d66))) (q (q (ReplayFast.packedGroup 6 0x2fae5f58c9c87970c741e54bf780aa32fa412c039081a123c6af882507c128160cc83c68c3b121c231845d17c104d627f861d026927ee0cb8d10929310a44a440e981d2064c0cb818f140923fe75085e68c0318045c046e59092213433888448d4b23fc62d438987f20cfa114c22919a503a637289fb033a287a028c05101d1045608a83890d4916262c48d3c8c4b00dc3124be3846a02222d5c0331139096e2d2825b0b551646015859097c338b467b467f885619fc2214b938c5613dc5c94bdf8aca16c42d2446788be119c675474b89ee1d2c6ca4bd9805a1a422e4c42b0b912e4e34186a290e321bc438867910b91cae39585bd17252f4e20c854d08ba118c35e805507f600e4208848b10ee35ac28b85e4976310a427886a38d461a425c9c52718fd2516227894490f313c4195c32b088521de305860907d1105622e85e51aa611e21efc4190912122c6a983df08c61052419c2911065105620884151a7214c428c801907d9218e43b88790cf2218a38cc5b51d290c6618e831903ed1c5e38b8c0b0e321d3c0ce8631094a15ee203857a965f12043158e06965b009c7234b178bee0c1a586c4230076069c5cb8b0d01ad191630d86448bff136c2ff44a387f2117409b4393872607da169c3ad051e0b4a204ccc108123a0c2514b0d8552318a1ccc4eb09020e62483c6b3120d2b4e1488c4a957f336c54bc05507fa01da51ec2a50eaa301a2a0c0390a8125464a8824693f315bc69744ab807e35ec20684ab07c5273e148843e9317009c1fa8d268deb10ac1fa86f4916703940d3803b1165262622484d9093126160a0859292f3069c35441e581860792306c56b0846105a29dc60d028d05760a381cb090a03740ae86be85d70fd402282eb0d82040a02ec05d0a760fb221ecd01087925de2de8dde92eb108c15388de8d1718c4345493580fe24d24b6c39d1b3901d6223811c80e709cc28e4063889e018a029c07300a601444b6407380e601d4137823692d710ac4fa49458a360f620b6c16d126d246624084eb02b506de5f5817a827f195466b40f79c56246407b40ad815a25d409f896b128902b60db828d015a06dc1498882827f04fc0db49759b16220c4b5c29d036d1d7e3af8c9c85f3146c72d41b7836e25fa17bc3ad05a506de2dc8e9f12be06dc49b8897119e10ac02282f905ee099c6bf879c92b710ac3ce47c3885213c42218c33099d1ee6010843e86bf1ee41af87c28e971d2c22149598d720f643a7844f190a160a2b7c70f00220fe419f840f0ade0f841f184471aa509c6022842b010e1f1c1388c1a8f970fd43e54221808a0882443cb2f110e2cb21ecc02d187a0f624abc3950cc5255652985211471254e06c82d701a91f2e21587ca9297015c5af481585220a4c5294677806a318a2cfc1cb0b3d171e1fa85c68cdb19dc3368814910f13bc2758b28902f1c741fb480f910e2d12235c40b081a13921e1c46b0785203633888169017202c406866b101d24b6136855c8c0f102c1f646058c0a181c34649278c5e18b45c945eb8bd6249c4fc818b1409249e0c18c2c8bd706642f5438f8c3e0e3a490c297147924661f98cb8922702fc086490d817a0792042c027085a323c43f808504e31ad435686b117d200841384181890a06023d8c48109d623121c3c145070d189603c87b11a761892330c9751b691506330854083fb00840fe4907885637fa480c47b03d61d4247fcbeb1c2523de0168de71c2523ae00a8d3e91cb0a4c64148df806a02f404e48d5856a343a464c6210cbd231622b8eb68dab103c73d4627987e2be458b8a72849f15ac1434247804a0182002c24f000a091a2ecc6270da911a623483e68b9f173c2ec852c864f0c9c18c8276918710ac33f8d02838f11040e38e98917f10bc66a48b78ae20c82459c7131c6922be01f81ee9153378c5f18146914b0f343e944ab892e12546a9420384060624255434385ea0d0c198454180aa0fec01c8d8100ea047c2a088ba9143348c3638e128f7b108c3de489384ce3b1a448ce130d8e0dea05dc059061202ec06c488f80720fec02a807682f307040bc479f8ce61e7a395c41f0e55222e1098892910f07ec480431189f20c42400c50310011fe60728c2681cf123c07341e58ff23aa20f1c1e503c5220e020896a8b3700cc66742538b36094a440c0811925218620a8e36906f188420b483384ce00845ed8bdf0d6a0024630482d83b2031c3b048258bf211ba401c0cf17ed1196246803f08ca32bc615821918852006243860e8fff03940d38493037a05ba3fbc42b008a398416246a7855a3542005c42d00fe2fa4353800b1c2518963d88de482f318942798179026233ca3a8c05511ed07ae0f583590ea104f609e86b90d66113c3a787271d7519fe393867f0e491f9615385948fc700f40f747e18d6631323eec2671d911f2e22080e31c1510161fc840485d7009c356871505d51f1e0108bd8817310e405c47bd854e15ac04e8417002a05ac14447b58e1e00440f744a78b4a30bc696434982ee129a05ccc6b0ae20b0c00c8417017205ac653422d825636a20a9c22d04620d240a947b180263642321cafd16ba072c54145f38be6190c29647a58026005c03a479f8cd619c4430475d96b62db422b8ac8864b0c942f1847c8e3b1c743ae479d961a02a23ccc4230f310e1e01b838684e3) (ReplayFast.packedGroup 6 0x2282007c1cf001d00662118dd308621594299825917be00646998094892b108c6e98495092e10c42b285b11d9630c24a4cb7509ee2db2164c03b0846318c164809c901f31d4275880e84b310c42998bdf07e2188c4c441bb8376290c0dd8d1d1d3e0c6c5b1825904ce273245ac5390b4916ce02c83091b9a03620ddc1bb0aee01042b284310b651f7e61e89488b6716c42998bdf185e15942d88ecb083e105c3ef85270b6508fe63987b883773a7c11f81bb13a522c614d8c4a84c706246a3423f83760ecc11f8e9f0636266c21888b109d612042998bdf0c9e098c4de48b1886214cc5ef89bd19fe275432a89da8f6b067c0ad42eb8d661642131c42900562f6c14886b118920fcc3648263067d06ee11f83b3063634743da82ad116a22c40dd82eb17d522d654881bb0d7e1acc5ed8b5a91630b74543488189ba0fc2228c1890906220211fc23f148d09a627c8a1c847f0ecc11f426388ea133211fc31b047e27b42b284510f6a098c2d88269146d11463da8a3707ea073c07188b51162003a134c0450856293c69784f7055a3a5c16242638862292432a853317bd08fe74f898e81c7038c3ee41cf839613ac3fb400f87ea0f3c012804500fe13ac6ab87f70e4e1ca401181cd039e1c4c356870d07ae3b1c228826904c608fc00747e18fc239ba635c4f9195904e609c8bda8dd313742d746e78dd21b9c36f8be91d71300e0038e0e97c700dc5f147f185fe063c3f8416382c637a247fc45711fd28162788b90930b06245804945855a06f476c451383160b9621584f106ba144a15bc2b7076a0b92470c481033a10f2078c2ff140a03c447086b490370b0c3908c6b1a66332a384c423054e1c240d1809e8e13108c4c24385833a0eb43178cd10e120e1227ac4f51035190611b807a8813102437444bf883e07d42fe8641097d060e20f82a70306380a381c1c5180516360cc81871569116620f858d128a12da0d0c0e503423792229c45308b21c0a618cc31180932b60ca8c150d721adc63486eb0762338227dc4fb16792f8e072801c941b0eec5c6490f88ae280a363cc0d00dd0e0631683808caf0a645f145b3883e16cc656449f89d6127a2c5c6c710610e66241890e867730bc19d85a485df265406289f485032834140858a8567031455240c7833e0e6205bc5bf01670a9406381730cae0acc00c80b701660bbc0ec8df09a9333146a44d6389e22eea6afcbb51a8713ac5dd4d3f9d620c3a31ac6350d1d34f627889da9a7713e4623406f8c6201bc63b48e9988a330431888e9033a01ba623c1951a8d1d6e6238d568b5315c41618439098616a42d785b70c9e1bfc3ad84d09a5b06946864d2789fa1722685c19f1a213406015829f0b9133fe148802b19fb13dc2e44cfb80560a442e447eb8a361faa67bc299087d23ae4758e2899e70bfc3fa4cef8c6e12f255bc5bf0552380455b84230346060a3ddc48109d61eec418494b92962a3209fc0bf024100be63d813e801b00bc0ce828f05fe003414782ff1b1917ee2fd83e6830700540c14ceb8e5a1112233c50308cd1cae31f86050e552616153856b0d26261266fc1a319bd339602b8aa299af37bc5484cd380ae2a1a667c05713351b7631886dd11d115ee2bd80630da1324e53481a714e90bb601382ec8af718c42bd8c929993106466a4cc58a4e301a65fca17195e282265cc2ff10b132d627e84f314b932ce2468cba817302f405c4467886a121c64a84211d1e06cc23386d4995b15946db4ca1884222fa64cc4fd1785325e2798bba95ff0eac1d78b74930f13f42798bce81270a7404945898b9e1622049c63109f22bfc3938cc1188a261a048c09301220a1400d8ca2906f00bc14788368eb706f43ad473b8c6200f420e853507c6113c28d873b0da1324e3188cb2991f069c7144837831e20da642c4351d9a3252234cd5307ce11a46ba4c838b2e28da63fc51b180b108c2b58c04870b0a3c17f862f070902060408e5698f710d47164c6189ee351a3c1c435197518ce39288308b3b1e0c2ce45e191ce18ca2ddc5bb0bc13136231852b07cd0b4e27882d3192e110a621c6c71aad176631784f70f7608f2144c5d905111ede17f87b6943f16f46dc40f98e6e1b3c07c41838ad62612032c651143d008e01287270e4a1ca438986ad07ae0f54032823f004505760c1815c89bf121c26f4c3f875a0b52071c0e31aad2fd60cf8bf4800b00141b982d4987b0eb464c46998c6a18ea179c1a119fd0bc617882f30d31238636788e09873072c21681891c1d30de1488470986717e46854c2d83661d5c246816e906f0bfc47088228ff3227c2008eb68fd7113c40c466396ba015c545416f81ca00ec0b787f903ee35646cd40fd96222b6454d8ba31bc6290a07cc0fd000603e219dcd2d106e198a08ac33b022a1faa412c487104930ae1fd834c984f10fc51b47cb804e1f2a611c65318610eee1dd8ae8983f0c7467e4c1b969204c45744c179c7a307c44c493996b614845b848cd80ae2a3a089c28f022517fe30885e481e300bc07844ad8cd212b2087c03b11990436086810e889311242ff405d88620172349c0150f65185e30b86928d3b10c449c40f185361a72014c02901e121862078860806306440184821832e2082608c05701ad300e0e58af88cff0a6c1478a28848b13e433f400d801a0912344c4570d11)) (q (ReplayFast.packedGroup 6 0x2960528cba86cf00b414c88e30d210b7e1138b670866159a11ec8af0be22d9a107c02707ea06a2072c0e5094d08363f88ae0816306ac246841f0cee027c63280d70c9202c430640e581ca18ba0bcc1c518ce386c27a40e581ca05e416584f100f208320fcc8c90cbe188c20b417980f205e407282cb085219a400c8b3b03f20f241d687c9017a0b7c4dd41f988460b2c278866903f20f241d6885d0f92035c01a856b054e380c258859283f30b2c334850d079207e20bcc0e500f200640bc82cb09e20836334850f0cd210220c1c42910f105e621484f11676110c39386b3186e2892072c07906ce060c0bc80e5041a083c1c2841f085213c4334801908a5083e00c8396841b006451940e581ca070c03c8367030605e4072837f00322892072c179030601e400c80e505521d5c2cb842909e2083422187250e5e2fa437683af047a26841078a68847b071463384f5031e26aa106ca81158208f44dd40e583060d9c03c8019085213c451289f5088622440e2872f008a1bb44ca83af09ea08340bb818f02fa04b45048cbf142e00dc18c80e51bc905e60c1836709e201e400c817888a72bfc153875711be2b3c4e18131031e33b21cbcb33085213c454781c50fee270c1538035038a19dc0508177160e13d424286e686ff028c20f801905de0dfc176420f8262083a11ec3f5079e01fc0228023047905e620f8a3f16762d842cb82a913921d5c56a813102f22c3c0d5809f01822a640228329831e0ca20c1c36709e201e433480190a1a060c1cb838508130f2457f885c870b00645994183870a10a4278818316f62a3c59981c508861cbc3768820830710242788773030510264be8a2516a224a45408597001e26ea1cbc4f1149a03043e8418388120e5c2cb8a5513ea07140cb81831041102621484f1058a1c9c3928cc117d2319c4fd8aaa872f10a4278899513be26841d7819708460aa4240807f038a1024105438588522a6451f8b9516762d840e285971392336436186eb1041092e0c98d46842f092c58d41838e6a344203cc01900f22eea059c46d10d901e631780b300f200640c1821685a7067c3dd4217885213c41958a4c830702fc38440b380f200640598b7280f3006410b8bad05a6085c03c801916d60e140d88d4513a2099c14782a70ad61aa4701818315c2005424682ff072e12fc415438580322eac1c2869b15c10f1e01982ff01ba114c07d43b3852a0f1a169c21700f200645c38b6b153a29145ed86b105a60ecc2548b13034a123402a83fd0b1a00dc0a2859f8e7e06822c6c01915c212fc0cc8cf28767006454e8bdb0d6a1ab401689d10c3a224a169c019170e0a441d942178032085c5dd4219843a350210bc219042e00646a28429171e00cc4bd82d285bf009c1fa82d398fe06a210bc21900f2006410b424f80322a9210bc4f1042e10a433482d3055a108c153856b180a164c127861f0d41085e4be842316c22dec54782170f320b7c583859f159d086610c84a780322eea1e3cd2508e1086603c801904310d9e21484f105d5086621484f1043213c45b98cfb14990866547832b13e9085e4a68b7b001e270a0a5ca3314aa0e14504407980f20334384407980f203f600c8a4c80fb0fd44c7407980320d9c20f866900f2178403e83f30c6a033c13984a700f61a7c3d2814b01fa19a40d2848d1a822fec10b821902a103f62c683c70d622f9407e46358c3a01f20dbc1b7193918be00c8ba68bdb0a946a445e1970201e62f6807d07e601e44b380cf0d3e17843db8ae680f301f41f98d77005a13c414d85c91336033c139869f0bc2298c17f819910b201e43fa461d803225ea2f6cb8b003213c440e82ea8bbb0a6c2e44367803229341b38591819e0a6c15287aa894f17b41cf8d7886ef16446068d0a86cf0d9c1bb8a4300320a6c1d9c4a717550d9e1b3837780320ddc4be83b31aee27844ef829b0ec90ece4fa8995118229540078a5a86ef00641bb42eb88860bac393437797322e544e48a3f0c5e067c012891886cf2e0c51a83b3170a18bc24085b50f690d961b287ef10720d9c41d436586ca0ddc1b5885086cb1ff41b287f482a305442ee867d0cea21ea2eec15110ce19c443245b5804200b44e2415b82b6100463044a78eca2eb2166c7a30f920b343d64395872a3a4a208c411094d0e0614b838085db0fd41764313930e0c4a2d8c1930dc10c46334831089f713dc27d4565883e25da2a0c60b186514e62478dd884e3008413844978c0a338a1efc41f1b8d0f6e20c861c844f0fe41ef422387b6150203cc227044601e224ac9fd099907063818a7114f506fe0e08a95167206fc58541c18e0629e40e08a6e862313f418884f1169d0ece5c184ed17090db62758a5c86d3221c279892486c71f5c3ed866b0fb10d7e3ec87d70cf21f2219ac7bf0f8a0d8c3e943018602216c427836d10a50c0640287fb06d21fca144c80b0cda2034409425b90c61e7c43a866f10bd096631a863b0d1d07e61d6885c83770cd40fc84dd04b505660ac835f06c60dcc3d7415190e621bc339885c829b1b8c505819d14ad006674f81bb003205342b288890846374c1d98258829b0b2c0b6814c803306ec0a8801884b3122c21182a70512177400a80d70362380a0a6c4231ba610c40a685650b6a0aa438c8ecb0602371c29c84a68033125400c4095808a) (ReplayFast.packedGroup 6 0x2e3c24ac48109d610a42b88d2f0a6610c415685a50206193c02184948aa710c45aa44d3833a134c2a9815513a5154e31d84d3833a08fc4188727188a14846544249879a1f6211cc571058634ba084c0bf0212206a0cec07717022e8415e8553033a08fc21684810b12009c022866d123624745a082930a4217541338571086214cc69783f30b4a0ab419f864f015211d435f86c50d821b0c377871318d21ab43a082490bce0b3c12384d30472073408a45898cda26d215ec0571535067611f83050aa612043188521033a27345d3896312be2b642b88d2f0a6610c401d81ad05820af4655815f07d30fcc2ea415f87d204ac0af455380ee154c5c0419d833a23fa2a9cba1047e015c2a98a9b0cda2cf22a9c30500ee032414b86310f561f642c4892a860b0c144858552860b164c2a98305047e10a401686a309d618ee74f8bb48b27154c03b863b1d3e28fa2a9c305047e10a403b84250aa61e1c2c9841112aa083c4c84553860a01dc11f855301a61dac3b6863b147227ac4c6829304ce34fc022895b0abe0ab46978a3e8c7708fc03b86230609154e214843300b2188c5208a39131a0a4c13384eb090220c4396872518d21b2416a82d107460ab462f8309042e06f406c84d1112a193c41a85530d29188e214832b09d62e22208c76b079e34fc2af84eb149a1f4421885331aaa169420886810b6b18c43ec459388520a6401685c70e321a8a182c10500ee08fc5c0805706090cde2168c6718e218ec5a04305948616d434886b117d2273454d808d974e10b43538c7080ef023403b83f90b2614d203bc08d07a20c1420c862300be00e402a83fb1a0a15343038077066d03c601580f0866f0aac08983368ceb1c945f48b4913ae319c551467389e62d22311c3051ac202343398993140e099c15581130c4519ce046867301a60a44694467387f21b322f4c6951b5e0e841174593845a2efa182c673047e10a404683050656292a182c673011a08fc2758bb2811b164c046841d047e19cc33e86bd0a9a032422783051a0a3a7c2f48b4b0852110c39386ef00d2146c41b8aea8bd313cc5a54305811a10742c986bd0a9a17e433e80c907f6015402f803d0ce608fc1e88e9f0cea181c285886f10d61b7439f83050bd11b76435805f00ee17a642c88170bd119d627584f316a1164e046803d083a1b7433a83f9189a14d422e866b01ae164a371c70303e21e5a33ac08d0dba1074339823f085206c4273828d07f235846268bd70a6a146c22e822d03ea19d422187270e5a311463485830dc627944d5850719711b8e658837506e61fd233ac4e912fe2f0c4c186748dbb023411f867307f214d41168d5f176a20c41c2c72700c733046228ca900c61b72046c23f0ce60e1404645678c32197a1c2ce9f149a10a4195803905320fec02a805f07a20e1420c8d0507c2181c03b82ab066f20fc424883907ee1c7419b43859d3e357a046c673011a1b8c4c780d90ace28741fc8c5d029e0e14501476589e62872032c4f300c91b8e04686e28e6b13cc4db46e381b20a64694469d8ade1a72046c673047e02344c783f90dc60a4c1338d610556280c311c82f05fe188a371c429148e0a4c13384eb090220c4396872518d21b2416882ad042e034c4f6876d126a29342af8d2e842f0d345768c5e811b0a6410b873507f22f6c04686b0842f0a642148cb700421ac467b83f30dc6023615587ab0ee2034c3a48763011a10cc1a6822702463a741c8855f042d1b8e21480210d4613ac65b86b918d20a644b8896f04ce0b4415689f90dc51cd6214832b0e3313ac4e946e388520084370cd5f0d451aa6205854c8ce719cc5d246a1833e22ac5fa4697908a207c264884c8cfb107425f4679814207040f8881e8cef07c441346738ce60fe429a822d174d19d61138cef1aa519ae3a484330506089c33544f5807a0a0c27a4355831e0d52339ca43047e19cc33a8cb70d622fa41fc8ba7067e182c192856f1a5e0ab46eb8a9a8ceb1d8c5d34673820a2732337c66f168119c633289cc8cdf27445228ae1026220ca336c1c5111919ae67a841681e30664078460787fe181c447866b023e2fdc45d840b0a7e1af2335c0390a9a0f94205853f1915181e02a83ff0a9e152430386bc820b3a7c5d34077820a36cc03b465f823e206211fc23f16dd18ee1568d2e8c6b0a642e3462391ce20e230fc0d3072d08fe11f8bb88a47107406484be847f08fc2c684a713aa17545c5415f8246057a11fc23f07f214d45dd822d87f214cc218822d0711114e4898157807a0fe41418bd70a6a0d3429281570a8108fe5dc8ba30b1a148c229823e8c3b2e6c1fa89e2847f129c5248299047e2752229c4530a472e8c30e83f91542292414c8bbb0a6610c43878389025621dc02183250ade1a7469782ad0a46256c30989fe8c3b1d8c5dd45e19476015c4f845939c7207c431387968b1b3a7c5dd45678a16203c3e842c7989a1d2421983f9044e14d474e845d19e902f601a83fd017a0b1a27ac41d08660fe429a8bd700b20fb4298834d0a82186c223853f0a1611f460f8696897f1af4111854c896303541cb44a792ce2e2a229c0571715016e20c83f90e1e0cfc008805b1c920f82211c41907fe00e41f0845d0d7a14ac5e98749086633d474e43af81b20e5e1498d28870b04c43bf40fb81f62fe4252437f8862))))) (q (q (q (ReplayFast.packedGroup 6 0x26fa03bcb631d3e2dec51980518c620b4a00dc07700362e340d4805100ee006c04d823f013e2cd4279837b0e5e1bb4071872d18d20a740df40e3922e26b204fc09b035204ec028801b01c601dc11f809f031e0a7459a837b0e5a31a40dfc2670edd063e2468421136613cc1bd84330e5a1cbc20b8c690dda247c1568c5f037a339c0c789a30eae09fc4424109887201642998c5f07e2169c1d081f2813f035c04f8108835301dc00d80e3027610840d480770036038c09d842106fe2e3a0d4c2bd173d04ee02883af037e01dc00d81a902762e3a0dfc1a9013608fc21480510036038c03b81a50e4612340ec8705037e272c5208ad70dfe00840cc88110d4613243f441bf8722005c24681a50e0a0764490850706b60d6468d86670d2e09ec62f41a980a2187a09dc2c3078a1c82075c2991ca9014602880bd00a2026c00d8077047e03ac74f8b3b085213cc1958a3e81d7030c1cb40518136038c0758d45003601dc11f8051037e3a7c6a284290276110c39786ed167623b4587413b9a8a04a62798b3480a3026c07580e3003601dc0898b9f1a8a240c0358050822715c444440eb8136006c0718077047e03ac258410983e206fc3cb40eb80be0aac1cb8e9f021228fc21480ea82130a740d281090fde207c10e821b042a20f41b88839068e17a45cf40eb86560a7421480eb0cae1fbc1088225043e207c41e87e7074e04ec36b870707ed03ae0c38b08813701dc00d8b80811b12a435889728037006c672801b01d602340718077047e044c60881290136307438181a90ce61fda0d4c9b9136226a41978356825303ac089808d003601dc11f81291372264c19784f308522b4a094c3f5008a22845a441138036038c089842102520af45e84129811a08fc03b80e3003603ac089898b0a0e00cc45181b1110610a419785ab0352113c28d860f0976122c244812908f21792089c01b01d61e1c0898d2881d708e400dc057011a03ac00d81551335006e071801b047e023407582290842070415e815513c90af621885330ae20cea114c0571822026c37141c181c6023400d80eb08420dfc0aa89d881d70704075801b01c63514287808d00ae08fc11482bd09e6071433b42bd81c6023400d80eb047e3514114889106f61c9c3778009006a015c61680a1051a3a7c57b8521104508a674f8b5881d708fc071808d0036015c075837b0e5e1bb427982bd1a8a01ac74f8051122e2c6a075cd4503ed01461fe8055006a351424681ab0142356400e8051024603ac5fb85a11176104c30485310452229c145831912d908a674f835b06b236ac2f28cdb0c2218f454b82290d1d0af66a289030dc5006e046823f00ae006c15e82cd13da08fc046801b057a0b34214876508861c945f48a1d038a319c05586a713290b362148299005a1a8c2e38734857b023402b801b047e0af44f68429005a1a8c2798a7c857b023400d823f12160a6401685c909e607de74f8b4a8037006c046823f00ae07dc21489ed0c6a266a0fbc01b0383015c092ce9f1549006e046823f00ae038c03b801b0f0e0e5a00dc1c100be0aac10682930f56141c42282bd103e084410a821b0fde20f40fb8c51006e379400d8123024a210c1d084c510990af60e58e9f163508364918bc28383069424688ef05560a4c3f787ab0212207c10e821b107a07041ba836106e2212c41d8c53107107de1ba8371109620e431e81f483830a4c15587590a420fcc4238ee10a5a14542ef847d117504260de8d410ae6070437f884d099604220e0c1bd1a82141c42284c70213048c421409b80ae304404f408d974a0af4046810901c608fc02b8c11041a108460e809f03e2070404d8c1d07561e4c57d86710ee9026e4da8af915760374166853b002205dc04d409f884238e40d58013013e39a4324831903ee0cb413b8d1306090b364da85d507e62fbc5a0420d80ae304410681f103821e5a106c29300ae304410681c5060507de0fb8393064e0b32181c2ab07561e9c689878c841b0a4c4da8a1b004e021c0db85210d6206f45f48caf0cde15c419b4109847e038c046810905790676216848502fa0d9a084c19d052e00d402b8109041a015c0e081f106050d9e37388ec86071fa4181817d1d3e2c4a181ce9f168108360ce8367167a00d40508057185a12340d583191a260c0c1d58d5900a2168c1064367833a06ac02b8c2d167a07143f4818f15b10b361ce82cc860b09ec166419d8526254c6944109835607040f88d070cf102365d480571536038c084808d084227341bf897b0ba9023611f810914860a6401680870d622fa404689cc82132ea40718d45047e290c02b8a9b005a0a4c04386b10a0e12a4290836707b218a4588844f0d0d038e03b8109171a04245d98057021201dc11f819d01c60c1419786751aad0c1608482399d3e2efa071c23f033a042403b823900ae2a8c19780e313ad08e611c810900ee032402a83fd199a11b41dd87ce8473042411f819d0272292a0cecba5021301dc2698b89047e06742698077021216241828239171d0c1641887250d922fa43968c690852193c24a83048b1310a474f83058b5a2cea084c23f033a134c03b830510621cb463485890b26193c05f810906120ab447289c88c9f2664149826705a20ab46a88a988b2702f474f8a988b130674269823f10621c943648be900ee) (q (ReplayFast.packedGroup 6 0x140c0ee857306b234b209ac1350471087e27b8bb282e313dc2788bc4826b05c4291813503a9084614f802b1d1a17243598a89061e2a2a106c42b085227c20b8c171005e08346a280c90cd2249c124420d9a8a032401a866900aa14741fe8ccd0f9a11b43e783d30faa173c2a785f30c320d7c1b1842f12ad07ce290821082e3075411c8135852e00bc31681350c5a0eb433482ab072e07cc425883d02e20d2c1ca822b0dc907ce1558397109620f41a0838f18820d920f2c52108b500a60cd862b1ae600a435b840711a505c6281848d034a07740b88e9f085e0e6a09ac02f0cd20f34698408b855a1c04029ccc306a60e02017c02f00a603243848d4501922edc1e685b51781014e045850500a600be017813502eb00645e141358116041401785770082015421781190a0a07ca017c1d5026a022c017817511062f0421783fb00aa0fac23d8c8b104a046461080fe82eb00bc09a808b02ea293c21783fb104a308421783fb00aa0fac23d8c8b00aa046445c80fe82eb022c082802f007201541fd821f1d3e03aa07fc53719b608dc44740eb885e04644bf81e5176900be045802f01d6220c5e0850500aa10bc08c8bb3090e30841fe8bf707da11ec23b80fe81d705d44858105011600bc09a8225171203ac66b40ff8a6e14c410640eb885e2b4407586b1171e2fa443e870b128a03fa112c63b044a37bc0924225890e10bc610805502320a6401685050a3e0fcc1f583ed08f611dc74f85370a6225fc106cc7d092e03b60768ab2805f04d4017849b141a11b4525829505562102017c02f02eb017c106402f8116141424d813508da109402a842f023200bc51b822502ea124c0ee86cb089a3aac1fe8c2109ca188423d896919b614dc2988c7d046e0cc424b85e50c2617dc1a84225893606e42f5890f100d00be282849b053200bc5c7806f853211c435b8c0b15d6066c22b806e805f10d443e85eb011200bc35c80ff07461bf209ac13503a9000e0c488ad0006300a10dc42b1c1d04d610d8bc1044a086c14b808b028a03bc26181fb176e140c09a422584362f0424d83cd052e18c4698421f8c622fb40cf8c770d721adc20184070e9e302c32b84a519520fcc3f5421d87e625a42998bbe826b017c1558845026a1f9a10dc2ab011614140a280371bde090c02a842f02320ff45fb8a9712d21cfc23d821b04a5014e064803506de0154217811907fa14740298969043719641dc85490d29084622b87170bcd07ce1fe8bf703e625a2101c5310bfd07ce23d84770a6214dc63e86990c2d079620c83db07c1076e3858e8f042612d42eb40ff8ae203fc661408b8092022c0ebc0c90e11060627588e0811701246fb808b01fa0122055c05507fa167a045c0490aee022c02080ab0187013c06183fd0e923002055c0490aee022c02080ab083e075c5ba85070c7e241439581af03b62d743218afd03022b120edc5770082141c395817716de141c20f863f120a1b6c3588a8706ba2c020ebc08b009200640558b8f009200645e185770082141c31f86050ad60a546dc852708b106a65758aa51bc62c6a0d0c42b155d02ae04580ab16de2d6c0168b6d150e120427588c500aa0ff4564873f006e05140d08203160105965b6802d1a8e06a44c240ab809200645dd808b0c46022c024801902ca02aa0d4c145006e0e1c6fe81db03ae15a455f4165828a00dc4c18aa5176a2a5c5ed826f0d620b8c58d838719e2076c0eb834281572bac3d88bb4811718bc02440778116304c167404b93822da44a189471296003c5af40498092006c5b8404980ee012401e841d009602ac62683f90a6a117433540ab809601dc02481e5003613d45ba404b80ee01240f2801b047e012c543803d165607140ea80d71c7230740f8814f03b21dd2025c01b150e0794285823f003601dc024804b16560da40e280ab01ae30943ca81f10632222c47981650f0a2c5c19a40ab80360752025c1e5003608fc499892f16522d940058a848093006c5ad823f003607945b18b2b0352015c54381c503aa1fdc4de400b885a13bc0e284810e86065c399873d17d21b2400586ed1c26012405584d10ac6082c0258603071a0c520f2c01b00ee07941fc8535045a2dca0f2c23f00362dd403b81e516c607cc5b6842106fe2dca0f9cb5b137a0fd4013893917fd079611f801b00ee2d8c0f28d4507fa06fc236875d10d107966a283f3037e1d7474f8b6d0c62127c39b87151c7a2d820dfc0c9035a05143124095812a27a20d4c4f31655038e6c0805507f600e425f840b0ace0faa03bc01b16ea08fc03b80e316c606a40df80d916b628ac14f8d610556053c3bb81d9965626f40988ac8837f05b40df84190a9a1af411181c1884603520dfca29164e0c2c69a41a983522d6c515829f07f20aac3d580d3117a2dca0d4c0e302da2d6c51581e508322f4c1fd80550a9a1af422e81a9037e2a1a0d4c4190a0e069448288ef0c6e11f46a9813b8c120fba071ca2b01c62d8a03bc07712a60aac14e87aa80ef01dc00d8b75047e04ec515842900ae0a7c0ea81a9034a06fc2e38996837f023458041a98f0e0a7c23886b3005a141c02b89bd150e063e1fa8d4c8277006c5b1409b92b211c203bc01b047e01dc04d40e380a22db204fc48109d61a8204dc23f00362d8c1e884250f0e026c2088a2c813710a414f85c700a2) (ReplayFast.packedGroup 6 0x2c120cbc9e9141e162c0a3416984c629b207ccb7301f228ac543802100321c3c00b816903ba21f46518b7516e205dc0a1416980322df414f8cfd02cb04145ba40f981f212042758429086205b42b8870f07f20e24299804310ee11d431986c90152133c0de84ab113e298207cc9e910621c94022848109d610a42188571071214cc23a80a997d21b2405484cd055a253a073c42b151d027e0cb809f001501d60b2807501ce1d8c07c415b8032275a07cc07513b1039e07c899b0856360c06889d90032039c0b489d881f303bc4c789d91336275c07c85bb00560a7c67e89da81f3275c02889d481df00644ec40e781de110c3938cc1188a039a077c0ef133d039e2bd80e681df26e412289b081cf0e6457c40d189f226da060c4eb13a902d62b58d1e814f1184073407582ca01d405388f11ab602d45a58e710d6e302c37584f9018233e457540c1807e0fe40ca84f9043902d605a8bbf149a03046d840b581a2126c0b683f9069a10cc02c8749177e2eec5b388af0b7e14a423d84770af224b411e855d016a0b6c2c740d1898606fc5df40a782ca1d8c03a409f8c561eea03ac16501f203440ad81e5149a008411480450856126c0b689831d1a0a7c1fc86b90d621ad435b8cfd0e9e2fa43678c0b1786029c1e081bd013e141403a80ef0336080c58d80dd03720bfc684822e8407141421785c307f2124c7558c2109ca11ec23b826d0ca6354c2ae82030aad01d6575803f18522c6c0c4863100e9027e14f809f177508a66d28bbe837f2eec5b388af089e02bc57541a1834206fa0f2c1e502da06fe21883f910ee06fa0f2c16d034316e421a83f9071214cc43b847b08ee15bc2d28c2f0cb609b46a9855682b7059406880f903422a940b689ed02b623440dfc5b907f2101434e415b82b6008453188d1080a30a45538a730312050a0adc021033607940a1c4f70c56056a068c0f901a206840df8229149a050c5df88af15d508a627c842b0452006452540d181f2034418d8b4b09f210ac52681431ce639c40ca83f30d6e302c575803f043908a60108c4681a305b407c80d1063627d45408a6909f239c40ca803f0d6e302c1fc821d853e18c43688d4f0b0d07964688405154d034655280ef01a2126c53e88d1029e13e4098877d080a144207ccd8301f205b40f282d903222d2a0f2caa503af05b40c840f982da03e40eb41bf837e2d2a0ebc03d032207bc5df41bf80322d220d4ca7f00322a020d0caa50307006455140f981f20c6c58d40f982da03e401e841d030606446478ac083230fe45eb85250a6a10741c4822d18f615020c1c03d083a13e40c18045032e05a471481a707f214d414e844f0e761aec2af86cb15e5060e01e841d02d2324c7144169883a05a207cc41d01f22d2c0b4c2a30ae2235447581691aa903e609884f905fe03e422783f90a6903e60c880f90da105d6249860c8127024c53c416586362e3a0acc1a31b2505162dc85331102169a0a1c90708a900ce01982fc826b19a4082c5b7009103fe7508e3c809f013c0f4828117c50326217890117ed01d62c1857f0a36101c66383e4805f007474f8df7003a0fec01c802f015a1714055888f028601d4304853d01fe1af41f2840b081a2fdc610811e80eb0fec02a8c8b117601d435440c3885e38b2055c5470a96322c20586bc803b00740ea409b8a3e2a3a037c429034100760558e9f171e3a7c00e806f010f3514526406f805e01bc2de801d040a041474f808719f6358c5e14087955e060c558407189e212a4592406f805e007474f81050b8a0a3c2838669154a00b404386b50d9e1ac45f286b90e9e172424d81fb12fa2efc4c085211132026c2b0856302ee06940d78b1b03522bac1e3874509fd007603780c9006a1ecc0378055019200d401780ad1d3e0ff428e80710b8a333400e406f80de02ae01780ad018501be74f8b8f1d3e01bc5da409d89ee0db2037c90b005e01bc2de8019013a02ac0ba84f7023b2bac22b87f880df049404e80ab1d3e00b4147851f023a10bc037821c823b00b42e484eb023a2f2a055c0ab026a04e600c8bb4815704d400c809d005e06fc2de896b015605941fe825f0a8e25a421781590e5a31a414781388157051401b80aa837f04d400c809d154a00bc2de8cff02e904e616a8139075a27da0accde91062297209cca1714b6144c52f4135813a00bc09a8e9f07fa05942a38bb312d2109c2178a55005a1b8209ac145006e027401780551d3e0ff40b2873f051e151c4b488bb085e048c6f28177027204d4525413982722eea09ac631023a1eec524411d833e18c45f686c7005a116c34183d30cad027609a80c9006a1ecc5c0809d0cd200bc74f85c4813b2ea40178135037e032401a80ad00aa0ff428e8071003b09bc13a854702860fbc1f6860b023a102c63e85d10bb6112c04e8307003a09f43258158837f16dc5d58035019206b404c828d037e0fcc3458ba4826b2e04521862f0269059601b8145152d04d65d08291026a2e9431581e4826b00bc5d385b7175100be09a8df7026a00bc03c842f1c4204d40eb822b145608ac5ad822b005e19a409a8079045225246f7893716da2a1c215889f02ca2b22115c22b1bee04d2115c135005e01e42178e21045508de1d683b2845704d40eb802f045204d403c80191bde2a945268cff176908a63178134844b))) (q (ReplayFast.packedGroup 6 0x1941fa80f5000e28ac0038051129201945b6812708562dcc00c8cd2824f0fd443f82c50e4e2b243598c290b322c02084c42916fd03d60cf86db0eb62dba028c00700a202de00c8b72810b001c5b64051800e019401181fb00ae0fd41e8805116f228c44a5894712862df40cf808480a307a454489e900a22a2a011c42f000e2dcc32a8571190d001e00381c3000e02dc0b5802280d310a45e7402380ca001c011806901ea292c1fa8bb91a461c9c35981930db503d618d8d5d043a296a034c0691ab62d22034cd5d004e0fd4034882d1442148421483d70e2a1ca43b282c480d3016403482b9192216e408440699ab62892011c007004605145df4023800e01946ae81451499001e05b8065044207fc011812703560aa43ab83f515420bb4691851b0e4e1ca463c80690d5a08a47048007026203d2114c3d114d616fc07241ab9cd629f2093c2210546019405b822103fe008c3ab81270356049c09883f50452348c393872900d21ab4704800701e908a61fa83a9155906ae533821d14c9049e151822914f9008e0ff8221016e01941fa816d008a06ac15487570046228457381310f95008e15487571cd6049c022842b00fe0fd41e780230881049e1e888d90b7e049c0728755158506ae0ff8221016e019411582a30eae01141fa88a1004e08f409885551c560f7435584e90e260f54227852f03562c7a11ec04507ea22840d58af0845702dc11082a304520c6c5a54229884206c474841ff816e08840ff8487084210bc65d8aa483ff088415180b70442352c05b8757090e10840328783004e0fd40ff83d5089e2d2c57581311c560f745bb8b1a83ff10ac388871b0e2a2fa4357872919b2382c0ff8b4a80eb140c2438435192a01d2110c0651aee0c6c5264161857605820b4c4770bca33a445a40b7816e070c0b4421d8a420bb20b4c31b02d1043e215802707ea39d40de834f19b204b435f849d021d06ae21583f50a42302411087110e2a2fa43948aee831f10ac01383f50e2a1c4c3948739031d05a65528bb5016e01941fa8045035608741158b5302d2355c57c87270e521c4c3568db504522b02115c04507ea00c44618d0311422c84393872911662bca114c03b0da5087603280b7176a06ac1fa821d045208f41158b4a847b0fd45868b4b11862c6a115c03115d508a61fa8b570062230c69b8af50ffe2c8a10ec3f518121c543948d03169506ae0f480cd004e0fd415181ab04d60f5455b83ba83d30fd41358c0882e7148410740b7863608a410e8065149a07a45df80b702e608ac2d886da84570fd435987271aae2eea0b9c3f5016e05ca0f4cbb31ab607a436c83f5101e22c20f4c3f502e716fc4d28173054a07a450a8df10b3908a60328d77149908760328d5d149901d62108e8f0ada10c40d888010a06313c430864508ee137a032c06516b605b403a821d044f1064387838907f2004430583e10b9a08b210ec06516e501d6032807516d9019610e8065138d08760b681a100ca2762108c73513a903de38c89dc80cb0c6c03281c301ed07d60fa84630bf503de032807501ee2e3a0d5c03b019a329207bcbb5007a327c6268d6103ea053c10880f715d606ac0988354842300f464f8b4a81ef2c6c57580f71549051615c8c5f00b210e40a24065863601920b5c433134a05cc0b58c06827713cc12541278b7e17b205ac63f0b8202d2032cb8f00ca01d40b68bb5024e04ec10e874905be356c4d281bd1ac2084460d8b490f362ba210ec74905be292a10dc5c30a020ef430b4127976a05b410d8a4d1ab610cc3a482271d3a157c1fc81670a6e0d3420c89a50aea049c742847d08ba128c28d853f0a7a0a7c64e86b90e9e160431484b718da143a10dc16d02771d24046406580ea01940b68bb5026f10bc1fc8877011b0fe420c842f07b638b41f08137002614e46a9406580ea01945528a4d176a2eec046804511222d2a046c16d00de0114010841902760fcc62e898315d60a8404682270332172458d8e0f09d213c40d28e7f11de131c5e1845d08fa170c4044203844e106425e84b90c6e105209dc021121103e6305813a80cb019460c8da501f2358458c8aa315d222a45dc40f980422aa45e28585163a01140e5821a80cb03e403282031b4a08463398bb8840701bc1754065840601942468211147a25945114211996a28842788a2680cb019452842039b4a288c52989f314b235840228a0702620ca207cc2031b4a13a45d9841908ca069424689051cfe23bc2fa845d08fa292c0108aa315d22ee407c804509e207d410d8bc105fe131c2e1885684073694101829b1495080e5258aa30042172207cc33d149501d603a89bd01f201d45ad40f980ea03e43b18b7283af055c1fc853508c2059c5eb853d0a7e0d34285847d09ea01241e58870832f38b46a9414388fa142418e825504b503e603a814303ae03e20b4cc43028d059621584eb032d050e03a8b7281f305b407c8169003210c4515802102ca2a344638a77032a050c5ba85330ade16dc2d2865500910596215802102c9079621584eb0902065e054863282d303e4515802101ce059669d8b2a81f303e45b9801902d228ac5438021085601140b285331602062410d8c61037a1cc45ba41658856008400c8b03031231840b24169885213ac0cb802102d2065c01084eb0986126c0228c390422) (q (ReplayFast.packedGroup 6 0x10c419f812b08f9003e0188007084222fc04c4007802a026429980230132003c04d8077000e15c404580d100fa26dc4ed802d0532349a011c023002b026400782cb07a2005409a80770856001c0528441088634f4253408b801e02dc04d4023813214cc00a800f05961e1c04d8077006210ac003857101a20894052844100fa276c5ec8023046e022c35c40a5801e026c00380a48063001c01889d2801f003c18d8098806300c404d807701be10ac00385ad136d037e00389d301be026406083f300ee0f442538481086214cc19f8bef0ae211d4021816481bf026404d80070a66037c4d38457006201dc21580070ae203444ed8de911d21c9a06fc0990a6601dc04d842b000e30a44d7857101a2276c27b8de90e4e33041cc40d1886a05aa060c0770856110439387131812026a05bc0770856001c22080a58e4e1acc5ec898e81370264003815a8133001c4ec4077802a001c03b8030810b005c0918552800f001c4c5800702aa005400382cb19c901de1658cce80eb03444e94015802a03ba023c2670fbd005603b804700ea001c165802707ea021400a80d701320f5c28d841f0ad60a9c349809b0162050204dc56b0fc902661fa80190aee1c5437a87290352348c55740158032011c042806f00ee01d401383f508822274393844f0e2606c420f856b054e380c0908015021502161028074808f011c219874900ea15dc0208cc50109011e0238075000e0fd4133828f165a146c00c856b086e287c52d87df14bd025647a8206810b10cc3a4841f0ad60a9c2ca847907bd01fe27c8b4a80eb001c1478075003201fc2158aa480ff001c1fa801908821ca435687dd154901de02380fc80eb04e4003807507ea00645a58c5509f21cb43978c690dda0eac61d4075808e051407e404d9406115c5234047800e0a4402385c7085200641028bba808f001c0238019009a0a445da83f510fe26041388aa4808f011c003829107ea006403f8c9c808f00640238bb507ea1f845a540478106001c16580bb055a00645da829107ea21fc0fd804d004e006464e86b100ea26045f28c29163606242418267022e374406f807708a2011c08a407f8d661c9c5dd8d57176901d65da887f15d5012e215804a80a3030407b404b88522672018c0310636003a018c00713b1008e0c389ae801f26f4003c06507a2001c03f800f01ea05cc5b8400f800e019403f8031001e015c06b8023183a07643e58a86804700c4003802316ea019403f804b00ae07a4543404b87ea0f44518894b166210ac0fe84fd058900c6007807f02da00c403a806500fe001c5b88d5d145500c60038b72804701941e8800700fe008c07a83f508821ca43568031001e015c06b804b183a009c0ec8e0b150d012e003806500fe015c01883f507a2012c07a80510882171c39386b3010a1b6a025c00f0096121c21a8655191232ea042c29f03262cc2025c065000e01fc519805700620fd4547829b0f8e2caa018c00700ca01fc02b800f004e0fd41e8816d0a0e00c40d8804b01ea2274220820f089e1c9428d852f0c1e12ec5f4863d010a11e469c4085918e25040a388fc809706c4210850700ae0f440b684871002313c22780750c7a1c340738711085e2fa4025864d09c206f466c8a8e8097121c210842f192a117c5f04031800e019403f8031026a012a018c06500fe001c3c38057001e05b4018844f010a16dc26f84870a0e10d464a870b03c6025425980a4812b111c43e8655086a175c34683bf0bde33a40dd40858e1a015c1fa8a331b5a05dc0c78a8e8063019403f8007006216dc025c057004e0fd40258a328063001c007806500fe141c0b680310c7a18dc042843509be19546428168810b0194003800f00fe00c43c3850700ae009c1fa8a33010a121c5198057004e0fd404a878b0136066414f8acc812b28cc02b80e707ea12d40b040858c6e121c68b81af1852102c6108d150f16026c1b587c08063121c283805707ea12ec25b8177081e076c07380311465005663280150282086473f408187e215141f54051945e025450c404b8536026a018c2350db5003e0258051000e019403f8c1116da015c1fa83d100620da407a82c50e4e1c943898be91b6a003c0428acb0386319c55c400f87ea009c38983d707a203d402b83cf001e29dc0408a6c810b00ec0d38b97013210340b7403187ea00c402b8b2b010a043c543408580ae06ac01383f507a20f3c72e87270e260f5c5808081998213e424188c302fe02040e4894a80632cac0188ac880ff001c05b404b810a049c003806507a201fc07a817300ca0f440258b7c801f040c58188f911f6003a081c04507a203d41fa81cf127a24fc0e38b7c80ff049c0fd8051000e019401383f5079e006408481450d36070c03f804503fe08746da87110e361c545f482f10d5e1ca466c81031c163b1c6ab8251071604cc097893f03a1087656588dd11b6003a0ffc10907ea073c3448aca83872a2c3308a60828b02fc21987bd0ec1049e0038065028a049c02b81ab88562a1a093cb7300ae009c1fa83d1150e049c299842f07ea30a45808483031617642b88b7502d719542db85a4828b014400c800700ca009c1fa83d1061a039c15382c9024f1d7444e4051800e01440328a2b16da0fd405b80571656303c54340f5885610a43314051800e28ac0038b6d000e) (ReplayFast.packedGroup 6 0x3c165800d0a6601f403b8293004a099c2b880d10102011421589310f3a0fcc156833f17e235442d78ca7050a197426e84d708e6025c69980911a1901de006807d00e2001c032800f00ee020421585ad166902060038a9080fb14cc0038065059600f420e819107f20f8417d82f50bc60c5c19185d3015a01ac2378277021a06b4083855b042a1cc430a400d806210bc01e841d07f20f841f188770a4a030c28d8bb5083a00f4007800700ca25fc6548e7704ce1d3457586cf0de20032038c42f00b201c429985530ae20b0c3748d1a80e301c40184077800e2e22038c30d00d61d24217803d083a055c1fc83e3014e065a010c00f000e01941c28442803f001c03282cb001e15dc256810507850046041800f000e019403382cb003e034c00883f9196e1ad435686b117d21ae4634874f053200840388431071208b443b83251afa15bc113851b0afa100c16e86a3055a0f0c2db8d2e80e32eec5528c6700e22d2a008c00700ca0b2c00f80d3001e019c1fc842f10ee32dc35a86ad0d622fa435c8c690532008403b853307122fc423b82dd055a004403e80810856172466c806b0ade03442d7865b1aa635f428c8e770af2156412f82d504022d1467e8b4c80231c3c00883f908323a3c1f1855f05f1020665b86b50d5a1ac45f486b918d20a64010807d00e3099c5ea83a300e101f629983f9085e21dc4678a9f0ade2e4c0688aa680ef0084552842b0b9233641338bd504020e8c0388b4a803f01dc03383f9069a059c3b1800f000e019465b86b30e4e00842bb82cb003e2eec1568bb110620c2462f8049176a14f4251847d03be0362033c00700ca003c14982cb00ce036403e8a37196e1ae43588c6917d22f540128b35152210ac2e4820119b101f618482ad05ba0b0c51f4067800e019400782930596019c0698a3704ce32dc35c86b10d6a31a45f486ad17aa0e8c5488071804a10ac0228cd912a21722033c0590866028c0038065001e15dc1658071147e154c23a82c318be02ec2d981bd0bc204d45088067148101c60038065001e0b2c65b82dd0d720ab463480bb17aa01c41f988bd171d01c665b86b30e4e15dc1658441088a10a440e8753026a19ec5cd4047808e04d445e83f307861112023cb9510622e62007c047001e275a034c5330ade16dc0688048808f003c077402395d604c45a5401f85ba293200dc1291715003e007801f003601040c88bbe803f001c5c6801b801e1f8c00c8030801f001c03282cb0046028c069800f171a292c020801b044e2efa00dc01f176610ac19582cb02e213ac00d8bcb0b6e2f3200fc2910042010409b85c9177e14cc2b880d1043e2f02007c041008e003c07e83f903de004407c852908f2007c20d8b670ad600640348a1f0946118c2f286390b2a0a342e48c9d09d20c4c3588bbb120a01c2034c019037e2ed2007c1ef0022106c45783f90ad6081421786cb07da003c2f581b90a8e099c3c04067890a1f0a023c019171d008e003802300322e343b1818280472efc03380230082001c032804700d227b4037856b000e01945488529143e2a8443c8aa680d315ac003806500820b2c3a4843305be301c40e85270cfe287c5268007193a1ae43598c690e4e110c502800700ca01f430e40478ad6011c037808113d627c42948a1f04ce0a3c3ef89f6808f15ac165874908660b7c603881d0cfe149c50f87b91476011c5204067804601040038137040a2e72011c02300d2001c0328a4b00ce0a4464e86b30e4e110c5d984eb1771020601089ce80d3008c020806907e600c44578b67089e02044fa8aab14d202bc557408183de004407c852908f2106c5b388af0ad6010400380650596020407985950b7a0a340458a5b0296297a045cc9d0d7231a40df8bc900fb0eb45ea40698ad601f42948479000e0194034864716ce113c457808b13e2279c0c089ee8117191c1fc81ef002203e45b3844f083614a4457800700ca10cc1a680811bb6111c2bc80f30b2a16f414681f90116295c0238a50811711fc1a68433000e0194165809d087a17ac0a681430b6501a61fc81ef002203e45b3844f0522327435987270116020407985bd0882111403484f70db1022e55580c7155d02062fa841b08660d346ed861b088e079c24c407d800e28fc010829b103a10fa011c0410046001c0328a4b0522001c03282cb15462ecc05d819f04ce0ab44884023800e008c03e843b171e22bc5b38aeb089e2ed43fc8a4c80fb10bc003806500622f741fc81ef115e124c00881b90bd60fb4007854704ce1fb2018c007171d008e217802307e621dc0038065059601f45ee81ef115e14a45b3848f0926124400881b90bd611e42f283eb0bea17bc00784d509b216f41448a4f00622a9a03ec007146e2a4403bc00700ca0b2c018c2650175008e00380650596008c06c8031085e2f741fc88af092603a40da87888063001c0188064804715ac011842f0926376c614800700ca0b2c37b867f184d008e2b5842f000e0194165802300622f741fc81ef115e14a45b3841b091e00440dc85eb01021e2426d80d318be11bc2fe85f10b2a09ec1804031859619fc22087270d66327451f4023800e0194165800f0cfe110439386b3193a28da007c56b085e2f744578b6701e6123c2f84007813210c40078031000e108465d8489002a0fcc06040158a66)))) (q (q (ReplayFast.packedGroup 6 0xc01cc02f004707dc001400f8072000c01780050046003c0188593009310ac2d64047800a000c0178b348087000c00a80cb006a01ca01cc005171100564858002801b000c74f800d002a293401c805700d600fc5a58aa50856000c2108487085e105c2af805502322fdc23b8be11132305c3a7844f0e5a110c2748c35193100fe0ea8002807300145c74031800a2cd2011c00516b5008614e85210f5614f43d4401580061e3c526400d801a021c0014011853a1a12007ca37000b0014006ce9f000500160068003001e000c00284191c4a000c002841907fe1af4682851b149a000c01c800508320f8422780f115d5003e00284190a9a1af4111845d08c60fec02a80f9005e2f4c0358011011a33d4303800f009219a41e4850f02a236ac5f9839f097a023c1434011800600bc03581c0801b37dc0014005800637dc0068005177d00360018055100600ba002c015002201bc002800d06d2110c3938cc1004203545bd8577001e012400183fb0a6a113c5978b7e8043038c001400d801a00445e38b51002a2aac27980031c4e340452a400d802200840068b4a804325f40018e2700be296c17780211449003614f800c8043230404f4011976a2d2c008829f0022003660a86b30e4e13e422184010806003200ac003018a00145b9400780421d42002c007000a0b2c001801501aa038a00ac005000e01bc165857700060fec5eb85350a36113c00780490cd20c44286801508122d4200ac74b0c5637a4146872709ce33041a4400f80060fec29a8bd700aa02ac29e8c8d023e22ea003c005059615dc0018055086624340038049001e10a432386d916a60a64635400f800a15dc165800700920c441958005000624340078a54800f000c1fd8167185601542a38006801f0a4c165800307f6243432884430e4a1b243968c6902ce30ac2bb8055144a296c10b82ad02c60b44024825f000f14f432f8c8c800b0a4c001803907f60b2c0358005002a035400380550022003c075402183da0afc62f400f80fe003a00ac00300720fec217806b000a01541f5847b191636043b4861918b205242a3881904ae04040f58a150f15001e149800300d6001400a801f000e2d14001803907f601ac0028015003e001c010818d162a013c57240218006015404486b90d6e31a43758c6f0756025200fc269148d00561958011800601ac0028a4c801f100c2008b4b001b000c01c8c15032a04f2003cd87169500161fd8055085e0fac23b8c8b01f210745eb85350a2a17e471685e48007000c0038005138d000e001842b000a010c4cd40038022000c02d804700070054010800d000a0144001803113a5000e00289d3000e0194007800d05320044218865707e621dc02e80430042008c0028051002a13a404182cb01a613dc44b89db0caa21f44d78003037a138c235847b18fa08c411981b9007e04041f0401580420044218801f19920052023c8b70021010e3b18010806300140c4819b127500860038065065600360068031004200144c740218042016c0084021800a014404b80050096008444d8190806300144c78011083a10bc66a807d0021008e002899a803f00141084015800a01d2008c00513b100361fc8763000a00344ca807101150036002898f069a10cc02c803d083a01b45eb85350a2e38b42a04005801a0014033801500b6003c0038065001a00440028023041a005400f84430e4e311439280670aee0fe429984310e1e0e241168877008611d41928d7d0ade146c52489ed0152079420388150af9008e0028076802b0244002c005008e00340038065004610840188431004a099c040893107e600542448cba80470014023800d000e0194018801f004610a422187290d5a02641f987dd01010266007800700ca003400280470062007c011842908861ca4356872517d21cb463482cb0aee04d42848bef00860a4c133808105aa091c448814709820e8c09681bd166a2c240d1822e8047001c5c54005808e00340038065001e0b2c2bb83f917ae14d428d852b01323584116806f1776008c0d884e7051a001427484f1009202b42e28983040500160038065001e110c393872d188a1bbc634858304ce0012011cbbb007a001c03282cb01ae053c6128e39095e07c40fa802309e6189c1998abc8047008c3be409987f214d4006822d008e003404bc06f176a350c0104047800e0194165800f0aee003404b8099026a016445e855307e6011c04d8421001e04fc65e81b1051a077c224847d1a42355422386290abe1b542bf84e90e9e33aa04dc00700ca003c00d809d1669011e00380650596003c2bb800d012e04d4284801f117a011c05f87d10aa2099c3d04047800e0194165800f0aee02640068097008e1c94364801f117a0fcc2998135013602765c8829304ce0ec464d409b801a007c0038b371672120421485a881331d8c04bc03100e200c4006808b883a00f400380650596003c2bb805908661d2422983f905060fac4078bd70a6a111c0eb861b1aa500360068067012e1c3c02183f917e2001c03282cb011610bc43b8011001e15dc4f688b908560a4c133856f0f3a0ab40f04097801a02460088a4c8117003403bc06700221d8c526400d80ee0034243842f084232ec0184077801a1084243842f197600344bf813680e300f414182c6801b01c4217800700ca) (q (ReplayFast.packedGroup 6 0x12401880470086003c09a804109da01ec01c84810baa15c401c8049008a0fcc2188533067e2fc423a806d00e60ab437c8050801f01ec03a803f0b7203340ac801d03960ad41518d93001e343c15b8e410426148468a86310b9e20a203acc671ae21afa029c03100f1014614b82f6806300c401b404f80a60e9447b803e806301ec03a807d0062013414c88a9036e06f40428d4100cd00c603d807500fa0b2c09a80270d221ae46348299008a00c402780510b9638fc1f982ad17e210c4299806c8063009c03e86910d622fa435c8701059601143528dd7055a00c203ec07d074a001a03ec045000a1a94026407580f600dc001804d084210c4659815d00cd01b62b8828b00b301d42d74053853e0162018c083026a00c4036805280f73a7c00d407983e60022031c063075a346203bc57101a101d603886fe80df035c0a7806f0ef501ce21680a880e3006409a400180021802037c0010ce101b6000877880d70004332406780022c42032c00112bd016e000896280b3000456f405580022e92028c001175d013e0008b3e809b00045d1404b80022e02024c00115b9011e0008ada80870004500404180022b8a01fc001157500e60008ac6806f000456c403580022e9a018c0011685008e0008ba8804300044ae401f8002258200ec0011569006e00089cc802b000454d400d8a06121c0d288ef03ba054a004c0011741001e0008b62800b000459e40039486000600680010032007400480071cde1acc393800310622eea001c015000a0034004801d0006007c0008019023a001e0018050800b1d240034003803a011c00d800307fa00540b38531069a10cc0008019000a1d24165802f083e15dc020856b180e0f7c29384490b2a287c6e4876104f2143c0fc854304b62f0a00ec00500060b2c01c400d801a0052002c00100322dcc002800100320072003c00308662fdc00085770082001a00ec2b3000500360008019001a293200ac005049e0002006c00112ea000a002c015003a001400681fb0856000400c880f007e110c39786ed176a2eec0e288ca802b005400e8005001a10ac000801916e6007c1954015803a00340008019002a10bc5da824502ea2c6a00fc0010032074a00ec01d008e0014006842b00360cac01f401d808e0014006842b0002006401f80150036110c39786ed177607140ce8915163625e4575401b8002006464b400580360014016842b001a34ec000801900422ed2002c0010006165c00d8021001a10ac0fd801f08861c9c38985bf07fa09cc62b857700820014152801d0a2220d44228241149e291c2f380e5048a280c0648a12803b000c13980550062000415285bf07fa315c2cb801f000a007401180350a1601340594021803600840168001083e00342158005016a08142df80e502762ef2010c001083e000c2cb8005016a293c2df803680370084006842b000a00ac69d8b89001a07ec00080050086081400d40438056177201bc20501c900860028021000500d600183fd00aa00042bb8041006e1cfc70c8a968047000c13983fd00aa00042bb8041085e2fdc1f6847b08ee14c41de83310c2615746118258801b003401140318476012200ec3b705620b82006c00d000a000c00e80010b7e1642006c04b001a013c021880f00622d1c001803508560004701817708861c941ae8af912f204442508b448087012c0068043009e2d1c0008003006a15ac1538e03016215940bb8af905ca2d32027c04b001a2872021c04b001a000c00085971439003600680030002001400e859700860ff42df807b0d3e11b4026834510aa0bfc501400d80060004002801d0b2e107c2df80790019012e0008019169610bc001805507fa0fb429b8119000215dc0208005003a033c13985bf0c820ed415882e6808f08140004043800a000c00e802199060002006c0b5149d0006000823900050006001800100960022003c47b000d00060018e9f01460004006842b001200b4351804309e633dc1f98083059600bc06a8bbb085e25a415580208087000c74f800d00060b2c02c400d807e000c0b68001085600243a383f31d3e003474685210d621acc5f48be50e4e1d9c0218e8d0d661c9c1bd8bba80873a7c02a80f9085e2f0c1f583ed08ee11ec29b853100862ed418f8df3163603245754043877a170c28080ed04350036001800100123a7c1d28b4a8013000c0028e9f171d00060068043000600540008009008e012e16b8124808f012c2148003005e02f4002809315250026000800d0086000c00a84210012011c02782d705d213cc1bd87270e5e311438986ed053a148471e8583089e18a446b8e9f122e29d2027c003017a0014548404b800a000c05e8a94808f005402180010006011c74f88cc808f10840028003150602e45b04009800600bc74f80bd1501000600680150086013c023842b009613cc0e288910886002400087270e5e311437786ed0a420a74126858306f20dcc1054059805e2d2a023c00500063a7c023805916c219b45ca4059800600bc0028b3a808f000c74f842b014600bc01a8005008e13cc0e284430e5e1bb45b0891719ce2454587817715aa12340b780a0809f00342c68002809314dc157825c801f0a8c5f3400d8086003400780570096013c02c80031d3e01245524059801a014631d8002809f010c01f404b8086) (ReplayFast.packedGroup 4 0x3e006802d000a0c6c00386910d721ac46348be90ae23a7c299801b18ce0134068802307622f52006c00d001e0b2c0008065000600bc01d81ad003601142998571002e019c00e846701a2002401182930baa099c2908d950e9a1ab43788715048e38f4096859a803b14cc017801b008a019402d8431000201340428dbd0d7e1b0438986ad19ba0fcc02e8bf102be01b41608caa802f15c4165802f003630a444480710012008c14b8631075a099c29086fa801b003c16585770002028c0018e9f0036035c0228c1d001a0024299857101a2008c28884fb0c562292007c31b000d0036002804d038a384c35f86df0dde1c4c006888d00110036002803b009a028c0d98757185a0a34033817d0a4200cc38f40018032012c02a803700f6005c041800f00be00a41d28787000e14cc00680090002007403b8022801b009c1d280070d221ac45f28be90d721d3c022805f001a066403380dd190206f438580118022008a014c07b002e009c022800500d6316c35a86ad00c20c6c1338006802f0c6c007807b0052000c0038ca1001200041f4853317de005c03b80230c56337c0338483030a03fa014c05f0146000c0028ca1000211b4037401d853200a2007c03100f6009c022800f00a60124023804f00721a4435b81351816342c020400f80a6))) (q (q (ReplayFast.packedGroup 3 0x10747168bfd1976019c23f848f0c62062c032805b04c211a46a9803707ce037417f844f01f5002e74f85770002000c026801b0016001c1498267002e04d400480230786018a00bc04d0016001c216801b04ce0004012811300ce072c0ae811b0f2200da005c001083a00f400d8021003e0a8c6c188eb11aa00140bb835318ce1afc0bc86df0016082400480a100cd0046011806500b615dc0348000801f01940d0800180960004006c01900a90006006802d001e0e94017800700360a6434886b90d621d3c5f485330ae200040338147009a034400840018a6600bc00d8431000230a402681b71bae06f4156805905e5) (ReplayFast.packedGroup 2 0x384008400b80060a7c2bb8001009a10b474f801b008a34ac3af86b90d621ad4379870117d21b3c709814702f6019c0de81cd001600241bb8023001e04d2005c005053e008400f8419195e35042b980370026036c1a9819905fe36341be83830c5a0ce2001c5710002002c19084351d3e000c00d8009004a)) (q (ReplayFast.packedGroup 1 0x52001c0190069000601a800d001e0044001802b001e001c3488001005e006c13386b918d20a7c61f40018ae2000400583210012000c002800f000e) (ReplayFast.packedGroup 0 0x6001402580350ec60002002c00100ae0c6c01a40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22956 : (runProg 6 (evenMask 217) (s22956,get4 s22956 0) p22956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h30 h38 h44 h55 h56 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s22956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5144 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z787,(R Z6909 u104 104),Z787,Z787⟩,(R u37 Z1879 37),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5954,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1079 85),(R Z7080 u55 55),(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R u37 Z2278 37),Z3293⟩,⟨⟨Z498,(R Z6261 u104 104),Z498,Z498⟩,⟨(R u30 (R u18 Z1325 18) 30),(R (R Z7336 u44 44) u108 108),(R u30 (R u18 Z1325 18) 30),(R u30 (R u18 Z1325 18) 30)⟩,Z2464,Z3574⟩,⟨⟨Z676,(R (R (R Z6647 u44 44) u55 55) u108 108),Z676,Z676⟩,⟨(R u30 Z1524 30),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R Z2778 u38 38),(R Z4752 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5219,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z815,Z6941,Z815,Z815⟩,(R u101 Z1940 101),(R u121 Z3142 121)⟩,⟨⟨(R Z298 u69 69),Z6018,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u30 Z1115 30),(R (R Z7153 u44 44) u108 108),(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R Z2351 u38 38),Z3337⟩,⟨⟨(R u91 Z550 91),(R (R Z6322 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R Z7390 u55 55),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u18 Z2560 18),Z3661⟩,⟨⟨Z698,(R Z6746 u55 55),Z698,Z698⟩,⟨(R u91 Z1598 91),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2841,(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5477 u56 56),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u18 Z896 18),Z7000,(R u18 Z896 18),(R u18 Z896 18)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3201⟩,⟨⟨Z382,(R Z6095 u55 55),Z382,Z382⟩,⟨(R u85 Z1189 85),(R Z7200 u55 55),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2381,Z3385⟩,⟨⟨Z593,Z6476,Z593,Z593⟩,⟨(R u91 Z1421 91),(R (R Z7466 u55 55) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2677 116),Z3754⟩,⟨⟨Z728,Z6826,Z728,Z728⟩,⟨Z1652,(R (R Z7831 u44 44) u108 108),Z1652,Z1652⟩,Z2900,(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5736,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u18 Z990 18),Z7041,(R u18 Z990 18),(R u18 Z990 18)⟩,Z2152,Z3259⟩,⟨⟨(R u1 Z424 1),(R Z6201 u104 104),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1249,(R (R Z7270 u55 55) u104 104),Z1249,Z1249⟩,Z2430,Z3446⟩,⟨⟨Z643,(R (R (R Z6603 u44 44) u104 104) u108 108),Z643,Z643⟩,⟨(R u30 Z1503 30),(R Z7650 u55 55),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R u37 Z2706 37),Z3868⟩,⟨⟨Z758,(R Z6876 u55 55),Z758,Z758⟩,(R Z1760 u97 97),(R u121 Z2943 121),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5168 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z799 u8 8),(R Z6915 u55 55),(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R u37 Z1888 37) u38 38),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5965,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z7112,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z2307 101),Z3305⟩,⟨⟨Z507,(R (R Z6268 u44 44) u108 108),Z507,Z507⟩,⟨(R (R Z1358 u82 82) u94 94),(R (R Z7355 u44 44) u108 108),(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,(R (R Z2482 u104 104) u108 108),Z3604⟩,⟨⟨Z680,Z6678,Z680,Z680⟩,⟨(R u27 Z1559 27),(R (R Z7748 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2797,(R Z4758 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5301,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z820,Z6972,Z820,Z820⟩,(R u37 Z1960 37),Z3158⟩,⟨⟨(R Z323 u8 8),Z6030,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1137,Z7160,Z1137,Z1137⟩,Z2361,Z3351⟩,⟨⟨(R u91 Z558 91),(R Z6343 u55 55),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),(R Z7426 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2579 116),Z3691⟩,⟨⟨Z704,Z6761,Z704,Z704⟩,⟨(R u30 Z1618 30),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u30 Z1618 30),(R u30 Z1618 30)⟩,Z2855,(R Z4807 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5503 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z906 18),(R (R Z7017 u44 44) u108 108),(R u18 Z906 18),(R u18 Z906 18)⟩,(R u121 Z2102 121),(R Z3208 u94 94)⟩,⟨⟨Z390,Z6130,Z390,Z390⟩,⟨Z1199,(R (R Z7231 u44 44) u108 108),Z1199,Z1199⟩,Z2392,Z3403⟩,⟨⟨Z605,(R Z6485 u55 55),Z605,Z605⟩,⟨(R u91 Z1426 91),(R (R Z7471 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2682 116),Z3764⟩,⟨⟨Z738,(R Z6846 u55 55),Z738,Z738⟩,⟨(R Z1656 u94 94),(R Z7842 u55 55),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 Z2925 57),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5757 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u18 Z1003 18),(R Z7051 u55 55),(R u18 Z1003 18),(R u18 Z1003 18)⟩,Z2163,Z3264⟩,⟨⟨(R u65 Z443 65),Z6209,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1253,(R (R Z7275 u44 44) u108 108),Z1253,Z1253⟩,Z2435,Z3470⟩,⟨⟨Z654,(R Z6610 u104 104),Z654,Z654⟩,⟨(R u30 Z1507 30),(R Z7664 u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u101 Z2734 101),Z3883⟩,⟨⟨Z765,Z6889,Z765,Z765⟩,(R u99 (R Z1812 u97 97) 99),(R u57 Z2950 57),(R Z5069 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5189 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z6922,Z805,Z805⟩,(R u101 Z1895 101),(R u116 Z3089 116)⟩,⟨⟨Z288,Z5990,Z288,Z288⟩,⟨(R u18 Z1107 18),(R (R Z7130 u44 44) u108 108),(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R u101 Z2316 101),Z3313⟩,⟨⟨Z511,Z6274,Z511,Z511⟩,⟨(R u27 Z1368 27),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R (R Z2487 u104 104) u108 108),Z3632⟩,⟨⟨Z684,Z6725,Z684,Z684⟩,⟨(R u91 Z1584 91),(R (R Z7753 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2802,(R Z4772 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5341,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z827,Z6979,Z827,Z827⟩,(R u101 (R u99 Z1996 99) 101),(R u30 Z3178 30)⟩,⟨⟨Z335,Z6053,Z335,Z335⟩,⟨(R u85 Z1176 85),(R Z7172 u55 55),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2371,Z3372⟩,⟨⟨Z576,(R Z6462 u104 104),Z576,Z576⟩,⟨(R u91 Z1393 91),Z7431,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 (R u99 Z2623 99) 116),Z3713⟩,⟨⟨Z712,Z6776,Z712,Z712⟩,⟨Z1626,(R (R Z7818 u44 44) u108 108),Z1626,Z1626⟩,(R u116 Z2886 116),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5594 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),Z7022,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2122,(R Z3233 u55 55)⟩,⟨⟨(R Z401 u104 104),(R (R Z6144 u44 44) u108 108),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7250 u44 44) u108 108),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2406,Z3417⟩,⟨⟨(R Z614 u108 108),(R Z6538 u104 104),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1446,(R Z7477 u55 55),Z1446,Z1446⟩,(R u116 Z2692 116),Z3823⟩,⟨⟨Z747,(R (R Z6861 u55 55) u104 104),Z747,Z747⟩,⟨Z1712,(R Z7852 u55 55),Z1712,Z1712⟩,(R u121 Z2933 121),(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨Z188,(R Z5848 u56 56),Z188,Z188⟩,⟨(R u116 Z1033 116),(R Z7060 u104 104),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R Z2167 u108 108),Z3270⟩,⟨⟨Z463,Z6222,Z463,Z463⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7284,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2443,Z3491⟩,⟨⟨(R Z668 u69 69),(R (R Z6632 u44 44) u108 108),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1512 30),(R (R Z7670 u44 44) u108 108),(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R u101 (R u85 Z2742 85) 101),(R Z4355 u56 56)⟩,⟨⟨Z772,Z6896,Z772,Z772⟩,(R u99 (R Z1817 u97 97) 99),(R u121 Z2976 121),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5202,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,Z6934,Z810,Z810⟩,(R u101 Z1936 101),(R u121 Z3132 121)⟩,⟨⟨(R Z294 u69 69),Z6005,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1111,(R Z7135 u55 55),Z1111,Z1111⟩,Z2325,Z3317⟩,⟨⟨(R u91 Z541 91),Z6310,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),(R (R Z7380 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2537 u97 97),Z3639⟩,⟨⟨(R u30 Z688 30),Z6738,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1591 91),(R Z7761 u55 55),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2834,(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5439 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z6995,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u101 Z2000 101),Z3192⟩,⟨⟨(R Z350 u69 69),(R (R Z6074 u44 44) u108 108),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1184,Z7190,Z1184,Z1184⟩,Z2377,Z3378⟩,⟨⟨(R Z589 u44 44),(R (R Z6468 u44 44) u108 108),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),Z7448,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u99 Z2632 99),Z3746⟩,⟨⟨(R Z722 u94 94),Z6790,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1642,(R (R Z7824 u44 44) u108 108),Z1642,Z1642⟩,(R u116 Z2892 116),(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5634 u56 56),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u91 Z973 91),Z7028,(R u91 Z973 91),(R u91 Z973 91)⟩,Z2137,Z3247⟩,⟨⟨(R Z405 u104 104),Z6176,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1237,(R (R (R Z7265 u44 44) u104 104) u108 108),Z1237,Z1237⟩,Z2420,Z3437⟩,⟨⟨Z618,Z6558,Z618,Z618⟩,⟨(R u85 Z1487 85),(R Z7488 u55 55),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u116 Z2697 116),Z3854⟩,⟨⟨Z752,(R (R (R Z6867 u44 44) u55 55) u108 108),Z752,Z752⟩,(R Z1737 u38 38),(R u121 Z2939 121),(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨Z192,Z5852,Z192,Z192⟩,⟨(R u85 Z1069 85),Z7072,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u99 Z2211 99),Z3277⟩,⟨⟨Z482,Z6245,Z482,Z482⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7300 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2450,Z3545⟩,⟨⟨Z672,(R (R Z6642 u44 44) u108 108),Z672,Z672⟩,⟨(R u30 Z1519 30),Z7675,(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2758,(R Z4741 u8 8)⟩,⟨⟨Z776,Z6901,Z776,Z776⟩,(R u116 (R u99 Z1847 99) 116),(R u121 Z2980 121),Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5146,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z793,(R (R Z6910 u44 44) u108 108),Z793,Z793⟩,(R u37 Z1880 37),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z247,Z5958,Z247,Z247⟩,⟨(R u85 (R Z1089 u69 69) 85),Z7108,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u37 Z2285 37),Z3294⟩,⟨⟨Z500,(R Z6262 u104 104),Z500,Z500⟩,⟨(R (R Z1354 u82 82) u94 94),Z7338,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,Z2465,Z3575⟩,⟨⟨(R u30 Z677 30),(R (R (R Z6648 u44 44) u55 55) u108 108),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1525 30),(R Z7742 u104 104),(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R (R Z2779 u38 38) u56 56),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5243 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z816,Z6943,Z816,Z816⟩,(R u101 Z1941 101),(R u121 Z3143 121)⟩,⟨⟨Z300,Z6020,Z300,Z300⟩,⟨(R u85 Z1124 85),(R (R Z7155 u44 44) u108 108),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2353 u38 38),Z3340⟩,⟨⟨(R u91 Z554 91),Z6325,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),(R Z7395 u55 55),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u116 Z2568 116),Z3663⟩,⟨⟨Z699,Z6754,Z699,Z699⟩,⟨Z1606,(R (R (R Z7798 u44 44) u104 104) u108 108),Z1606,Z1606⟩,Z2850,(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨Z88,(R Z5484 u56 56),Z88,Z88⟩,⟨(R u18 Z898 18),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u18 Z898 18),(R u18 Z898 18)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3205⟩,⟨⟨Z384,Z6106,Z384,Z384⟩,⟨(R u85 Z1190 85),Z7201,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2382,Z3386⟩,⟨⟨Z596,Z6481,Z596,Z596⟩,⟨(R u91 Z1422 91),(R Z7467 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2678 116),Z3756⟩,⟨⟨Z729,(R Z6827 u55 55),Z729,Z729⟩,⟨(R Z1653 u94 94),(R (R (R Z7832 u44 44) u55 55) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u116 Z2903 116),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5737,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u18 Z992 18),(R (R Z7046 u44 44) u108 108),(R u18 Z992 18),(R u18 Z992 18)⟩,Z2160,Z3260⟩,⟨⟨Z429,(R (R Z6205 u44 44) u108 108),Z429,Z429⟩,⟨Z1250,(R Z7271 u104 104),Z1250,Z1250⟩,Z2431,Z3449⟩,⟨⟨Z644,(R (R (R Z6604 u44 44) u104 104) u108 108),Z644,Z644⟩,⟨(R u30 Z1504 30),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u37 Z2708 37),Z3875⟩,⟨⟨Z759,Z6877,Z759,Z759⟩,(R Z1761 u97 97),(R u121 Z2944 121),(R Z4933 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5175,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z801 u8 8),Z6916,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z1889 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z272 u38 38),Z5966,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z7113,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z2310 101),Z3308⟩,⟨⟨Z508,Z6269,Z508,Z508⟩,⟨(R u27 Z1362 27),Z7357,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R (R Z2483 u104 104) u108 108),Z3613⟩,⟨⟨(R u30 Z681 30),(R Z6682 u55 55),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1570 27),(R (R Z7749 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2799,(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5314,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z823,(R (R Z6975 u44 44) u108 108),Z823,Z823⟩,(R u37 Z1962 37),Z3172⟩,⟨⟨(R Z324 u8 8),Z6034,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z7161 u55 55),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,Z2362,Z3352⟩,⟨⟨Z560,Z6345,Z560,Z560⟩,⟨(R u91 Z1389 91),(R (R Z7427 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 Z2581 116),Z3692⟩,⟨⟨Z706,(R Z6762 u55 55),Z706,Z706⟩,⟨(R u30 Z1620 30),(R (R Z7806 u55 55) u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2856,(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5504 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z907 18),(R (R Z7019 u44 44) u108 108),(R u18 Z907 18),(R u18 Z907 18)⟩,(R u121 Z2106 121),(R Z3209 u94 94)⟩,⟨⟨Z391,(R Z6138 u104 104),Z391,Z391⟩,⟨Z1201,Z7233,Z1201,Z1201⟩,Z2401,Z3412⟩,⟨⟨Z608,(R Z6486 u55 55),Z608,Z608⟩,⟨(R u91 Z1427 91),(R (R (R Z7472 u44 44) u55 55) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 Z2686 116),Z3811⟩,⟨⟨Z739,Z6847,Z739,Z739⟩,⟨Z1657,(R Z7846 u55 55),Z1657,Z1657⟩,(R u57 Z2929 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨Z178,(R Z5770 u56 56),Z178,Z178⟩,⟨(R Z1014 u52 52),Z7052,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R Z2164 u108 108),Z3265⟩,⟨⟨(R u65 Z450 65),Z6210,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1254,(R (R (R Z7276 u44 44) u55 55) u108 108),Z1254,Z1254⟩,Z2437,Z3472⟩,⟨⟨Z660,(R Z6618 u104 104),Z660,Z660⟩,⟨(R u30 Z1508 30),(R (R Z7665 u55 55) u104 104),(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u101 (R u85 Z2736 85) 101),(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z766,Z6891,Z766,Z766⟩,(R u99 (R Z1813 u97 97) 99),(R u121 Z2973 121),Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5190,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,(R (R Z6925 u44 44) u108 108),Z806,Z806⟩,(R u101 Z1896 101),(R u116 Z3096 116)⟩,⟨⟨Z289,(R Z5997 u104 104),Z289,Z289⟩,⟨(R u18 Z1108 18),Z7131,(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R u101 Z2317 101),Z3314⟩,⟨⟨(R u27 Z515 27),Z6282,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1369 27),(R (R Z7375 u55 55) u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2488,Z3633⟩,⟨⟨(R u30 Z685 30),Z6728,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1585 91),Z7756,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2803,(R Z4773 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5352,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z828,(R Z6980 u55 55),Z828,Z828⟩,(R u101 (R u99 Z1997 99) 101),Z3179⟩,⟨⟨(R Z347 u69 69),Z6054,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1177 85),Z7176,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2372,Z3373⟩,⟨⟨Z579,(R Z6463 u104 104),Z579,Z579⟩,⟨(R u27 Z1396 27),(R Z7432 u55 55),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u116 (R u99 Z2626 99) 116),Z3742⟩,⟨⟨Z715,Z6783,Z715,Z715⟩,⟨Z1631,(R (R Z7820 u44 44) u108 108),Z1631,Z1631⟩,Z2887,(R Z4828 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z964 91),Z7024,(R u91 Z964 91),(R u91 Z964 91)⟩,Z2126,Z3240⟩,⟨⟨(R Z402 u104 104),Z6169,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7254,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2408,Z3420⟩,⟨⟨(R Z615 u108 108),(R (R Z6542 u44 44) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,(R Z7481 u55 55),Z1447,Z1447⟩,(R u116 Z2693 116),Z3830⟩,⟨⟨Z749,(R (R Z6863 u44 44) u108 108),Z749,Z749⟩,Z1726,(R u121 Z2934 121),(R Z4887 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z5849 u56 56),Z189,Z189⟩,⟨(R u116 Z1034 116),(R (R Z7061 u44 44) u108 108),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z2169 u108 108),Z3271⟩,⟨⟨Z475,Z6224,Z475,Z475⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7285 u55 55),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2444,Z3495⟩,⟨⟨(R Z669 u69 69),(R (R Z6633 u44 44) u108 108),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1513 30),(R (R (R Z7671 u44 44) u55 55) u108 108),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u101 (R u85 Z2745 85) 101),(R Z4659 u56 56)⟩,⟨⟨Z773,Z6898,Z773,Z773⟩,Z1818,(R u121 Z2977 121),Z5117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5209,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z6938 u104 104),Z811,Z811⟩,(R u101 Z1937 101),(R u121 Z3136 121)⟩,⟨⟨(R Z295 u69 69),Z6006,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u30 (R u18 Z1112 18) 30),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,Z2329,Z3319⟩,⟨⟨(R u91 Z544 91),(R Z6317 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R (R (R Z7381 u44 44) u55 55) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2541,Z3641⟩,⟨⟨Z689,(R (R Z6741 u44 44) u108 108),Z689,Z689⟩,⟨(R u91 Z1592 91),Z7762,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2837,(R Z4786 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5450 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z6996,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2016,Z3195⟩,⟨⟨(R Z352 u69 69),(R (R Z6076 u44 44) u108 108),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1186 85),(R Z7194 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2378,Z3380⟩,⟨⟨(R Z590 u44 44),Z6469,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1400 27),(R Z7451 u55 55),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u99 Z2639 99),Z3747⟩,⟨⟨(R Z723 u94 94),(R Z6791 u55 55),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1649,(R (R (R Z7825 u44 44) u55 55) u108 108),Z1649,Z1649⟩,Z2894,(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5670,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z980 91),(R Z7029 u55 55),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2140 u44 44),Z3251⟩,⟨⟨Z406,Z6185,Z406,Z406⟩,⟨Z1239,(R Z7266 u104 104),Z1239,Z1239⟩,Z2421,Z3439⟩,⟨⟨Z639,(R Z6562 u55 55),Z639,Z639⟩,⟨(R u85 Z1493 85),(R (R Z7645 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u116 Z2698 116),Z3861⟩,⟨⟨Z753,(R (R Z6868 u44 44) u108 108),Z753,Z753⟩,Z1752,(R u121 Z2940 121),(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨Z193,(R Z5870 u56 56),Z193,Z193⟩,⟨(R u85 Z1070 85),(R Z7074 u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u99 Z2214 99),Z3280⟩,⟨⟨Z484,Z6247,Z484,Z484⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7301,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2451,Z3546⟩,⟨⟨Z673,(R (R Z6644 u44 44) u108 108),Z673,Z673⟩,⟨(R u30 Z1520 30),(R Z7676 u55 55),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R (R Z2774 u38 38) u56 56),(R Z4742 u8 8)⟩,⟨⟨Z777,Z6902,Z777,Z777⟩,(R u99 Z1848 99),(R u121 Z2981 121),Z5128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5155,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z6911,Z796,Z796⟩,(R u37 Z1881 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5961,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z7110 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u37 Z2291 37),Z3297⟩,⟨⟨Z501,(R (R Z6265 u44 44) u108 108),Z501,Z501⟩,⟨(R (R Z1355 u82 82) u94 94),Z7340,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,Z2471,Z3602⟩,⟨⟨Z678,Z6654,Z678,Z678⟩,⟨(R u30 Z1526 30),(R Z7743 u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2781,(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5264 u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z817,(R Z6944 u55 55),Z817,Z817⟩,(R Z1957 u104 104),(R u121 Z3144 121)⟩,⟨⟨Z317,(R Z6022 u55 55),Z317,Z317⟩,⟨(R u85 Z1125 85),(R (R (R Z7156 u44 44) u55 55) u108 108),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2354 u38 38),Z3341⟩,⟨⟨(R u91 Z555 91),Z6329,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),(R Z7397 u55 55),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u116 Z2570 116),Z3689⟩,⟨⟨Z701,(R Z6756 u104 104),Z701,Z701⟩,⟨(R u30 Z1608 30),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2853,(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5490 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z904 18),(R (R Z7014 u55 55) u104 104),(R u18 Z904 18),(R u18 Z904 18)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z3206 u94 94)⟩,⟨⟨Z385,Z6122,Z385,Z385⟩,⟨Z1193,Z7228,Z1193,Z1193⟩,Z2388,Z3388⟩,⟨⟨Z602,Z6482,Z602,Z602⟩,⟨(R u91 Z1423 91),(R (R Z7468 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2679 116),Z3759⟩,⟨⟨Z733,(R Z6840 u104 104),Z733,Z733⟩,⟨(R Z1654 u94 94),Z7834,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2909 u104 104),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5747 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z995,Z7048,Z995,Z995⟩,Z2161,Z3262⟩,⟨⟨(R u65 Z437 65),(R (R Z6206 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1251,(R (R Z7272 u44 44) u108 108),Z1251,Z1251⟩,Z2432,Z3463⟩,⟨⟨Z647,(R Z6605 u104 104),Z647,Z647⟩,⟨(R u30 Z1505 30),(R Z7661 u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R u101 Z2729 101),Z3876⟩,⟨⟨Z760,(R Z6883 u55 55),Z760,Z760⟩,(R Z1762 u97 97),(R u121 Z2945 121),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5176,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z802 u8 8),Z6917,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u101 Z1891 101),(R Z3074 u52 52)⟩,⟨⟨Z285,Z5969,Z285,Z285⟩,⟨Z1095,Z7115,Z1095,Z1095⟩,(R u101 Z2311 101),Z3311⟩,⟨⟨Z509,Z6270,Z509,Z509⟩,⟨(R u27 Z1365 27),Z7359,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2485 u104 104),Z3614⟩,⟨⟨Z682,Z6721,Z682,Z682⟩,⟨(R u27 Z1571 27),(R (R Z7751 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2800,(R Z4769 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5316,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z825,Z6976,Z825,Z825⟩,(R u37 Z1973 37),(R u30 Z3173 30)⟩,⟨⟨Z332,Z6035,Z332,Z332⟩,⟨Z1148,Z7164,Z1148,Z1148⟩,Z2365,Z3353⟩,⟨⟨Z565,Z6454,Z565,Z565⟩,⟨(R u91 Z1390 91),Z7428,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2592 u82 82),Z3694⟩,⟨⟨Z708,Z6769,Z708,Z708⟩,⟨(R u30 Z1621 30),(R (R Z7810 u55 55) u104 104),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2857,(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z113 u35 35),(R Z5505 u56 56),(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u18 Z908 18),(R (R (R Z7020 u44 44) u55 55) u108 108),(R u18 Z908 18),(R u18 Z908 18)⟩,(R Z2112 u97 97),(R Z3210 u94 94)⟩,⟨⟨Z393,(R (R Z6141 u44 44) u108 108),Z393,Z393⟩,⟨Z1206,Z7235,Z1206,Z1206⟩,Z2403,Z3413⟩,⟨⟨Z612,(R Z6487 u55 55),Z612,Z612⟩,⟨(R u91 Z1428 91),(R (R Z7473 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2687 116),Z3813⟩,⟨⟨Z742,(R (R (R Z6856 u44 44) u104 104) u108 108),Z742,Z742⟩,⟨(R Z1658 u94 94),Z7847,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z2930 121),(R (R Z4864 u8 8) u56 56)⟩⟩,⟨⟨⟨Z179,(R Z5798 u56 56),Z179,Z179⟩,⟨(R u116 Z1022 116),Z7056,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z2165 u108 108),Z3267⟩,⟨⟨Z455,Z6213,Z455,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7280,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2438,Z3475⟩,⟨⟨(R Z665 u69 69),(R (R Z6629 u44 44) u108 108),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1510 30),(R (R Z7667 u44 44) u108 108),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u101 Z2738 101),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z770,(R (R Z6894 u44 44) u108 108),Z770,Z770⟩,(R u99 (R Z1814 u97 97) 99),(R u121 Z2974 121),Z5078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5191,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,Z6926,Z808,Z808⟩,(R u101 Z1901 101),(R Z3101 u108 108)⟩,⟨⟨Z290,(R Z5998 u104 104),Z290,Z290⟩,⟨(R u30 Z1109 30),Z7132,(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R u101 Z2320 101),Z3315⟩,⟨⟨(R u27 Z518 27),Z6289,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),(R (R Z7377 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2516 121),Z3635⟩,⟨⟨Z686,(R Z6729 u55 55),Z686,Z686⟩,⟨(R u91 Z1586 91),(R Z7757 u55 55),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2804,(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5399 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z829,(R Z6993 u104 104),Z829,Z829⟩,(R u101 Z1998 101),Z3186⟩,⟨⟨(R Z348 u69 69),Z6055,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1178 85),(R Z7180 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2375,Z3375⟩,⟨⟨(R Z587 u44 44),(R (R Z6465 u44 44) u108 108),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1397 27),(R (R Z7446 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2627 116),Z3743⟩,⟨⟨(R Z718 u94 94),(R Z6785 u104 104),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1640,(R (R (R Z7821 u44 44) u55 55) u108 108),Z1640,Z1640⟩,Z2889,(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5621 u56 56),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u91 Z967 91),(R Z7025 u55 55),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2134,Z3245⟩,⟨⟨(R Z403 u104 104),Z6170,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7255 u55 55),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2409,Z3432⟩,⟨⟨(R Z616 u108 108),Z6546,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u30 Z1450 30),Z7482,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u116 Z2695 116),Z3835⟩,⟨⟨Z750,(R (R Z6864 u44 44) u108 108),Z750,Z750⟩,(R Z1734 u38 38),(R u121 Z2936 121),(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨Z190,Z5850,Z190,Z190⟩,⟨(R u116 Z1035 116),(R Z7066 u55 55),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2170,Z3274⟩,⟨⟨Z480,Z6229,Z480,Z480⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7290 u55 55),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2445,Z3510⟩,⟨⟨(R Z670 u69 69),(R (R Z6634 u44 44) u108 108),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1516 30),(R (R Z7672 u44 44) u108 108),(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u101 (R u85 Z2746 85) 101),(R Z4734 u8 8)⟩,⟨⟨Z774,(R Z6899 u55 55),Z774,Z774⟩,Z1831,(R u121 Z2978 121),(R Z5123 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5213,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z812,(R (R Z6939 u44 44) u108 108),Z812,Z812⟩,(R u101 Z1938 101),(R u121 Z3137 121)⟩,⟨⟨(R Z296 u69 69),Z6009,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u30 (R u18 Z1113 18) 30),(R (R Z7150 u55 55) u104 104),(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,Z2341,Z3321⟩,⟨⟨(R u91 Z546 91),(R Z6319 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z7385,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2547,Z3656⟩,⟨⟨(R u30 Z690 30),Z6743,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1596 91),(R Z7766 u55 55),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2839,(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5460 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z6998,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z2032 u38 38) u56 56),Z3196⟩,⟨⟨Z380,Z6082,Z380,Z380⟩,⟨(R u85 Z1187 85),(R (R Z7195 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2379,Z3382⟩,⟨⟨(R Z591 u44 44),Z6473,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1402 27),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2674 116),Z3749⟩,⟨⟨Z724,(R (R Z6822 u44 44) u108 108),Z724,Z724⟩,⟨Z1650,(R (R Z7826 u44 44) u108 108),Z1650,Z1650⟩,(R u116 Z2896 116),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z5734 u56 56),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z985,Z7030,Z985,Z985⟩,Z2148,Z3257⟩,⟨⟨(R u1 Z411 1),Z6187,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1241,(R Z7267 u104 104),Z1241,Z1241⟩,Z2427,Z3441⟩,⟨⟨Z640,(R (R (R Z6601 u44 44) u104 104) u108 108),Z640,Z640⟩,⟨(R Z1496 u94 94),Z7647,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u116 Z2699 116),Z3863⟩,⟨⟨Z754,Z6869,Z754,Z754⟩,Z1758,(R u121 Z2941 121),Z4905⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5894,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1073 85),(R (R Z7075 u44 44) u108 108),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R Z2219 u108 108),Z3283⟩,⟨⟨Z485,Z6248,Z485,Z485⟩,⟨Z1307,Z7333,Z1307,Z1307⟩,Z2455,Z3550⟩,⟨⟨(R u30 Z674 30),(R (R (R Z6645 u44 44) u55 55) u108 108),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1521 30),Z7679,(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R (R Z2776 u38 38) u56 56),(R Z4744 u8 8)⟩,⟨⟨Z778,Z6905,Z778,Z778⟩,(R u116 (R u99 Z1854 99) 116),(R u121 Z2982 121),(R Z5134 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5161 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z798 u8 8),Z6914,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u37 Z1885 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5962,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7111 u44 44) u108 108),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z2304 101),Z3303⟩,⟨⟨Z506,(R (R Z6266 u44 44) u108 108),Z506,Z506⟩,⟨(R Z1357 u82 82),(R Z7341 u55 55),(R Z1357 u82 82),(R Z1357 u82 82)⟩,Z2477,Z3603⟩,⟨⟨(R u30 Z679 30),Z6669,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1558 27),(R (R Z7746 u55 55) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2794,(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5294 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z818,Z6945,Z818,Z818⟩,Z1958,(R u121 Z3150 121)⟩,⟨⟨(R Z322 u8 8),Z6025,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1131 85),(R (R Z7157 u44 44) u108 108),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2355 u38 38),Z3343⟩,⟨⟨(R u91 Z557 91),(R Z6341 u55 55),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z7424,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2578 116),Z3690⟩,⟨⟨Z702,(R (R Z6757 u44 44) u108 108),Z702,Z702⟩,⟨(R u30 Z1617 30),(R (R (R (R Z7801 u44 44) u55 55) u104 104) u108 108),(R u30 Z1617 30),(R u30 Z1617 30)⟩,Z2854,(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5495 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z905 18),(R (R Z7016 u44 44) u108 108),(R u18 Z905 18),(R u18 Z905 18)⟩,(R u121 Z2093 121),(R Z3207 u94 94)⟩,⟨⟨Z387,Z6124,Z387,Z387⟩,⟨Z1194,(R Z7230 u104 104),Z1194,Z1194⟩,Z2389,Z3390⟩,⟨⟨Z603,Z6483,Z603,Z603⟩,⟨(R u91 Z1424 91),(R (R Z7469 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2680 116),Z3763⟩,⟨⟨Z735,(R (R Z6841 u44 44) u108 108),Z735,Z735⟩,⟨(R Z1655 u94 94),(R Z7835 u55 55),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z2918 57),(R Z4853 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5749 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u18 Z1001 18),Z7050,(R u18 Z1001 18),(R u18 Z1001 18)⟩,Z2162,Z3263⟩,⟨⟨(R u65 Z441 65),(R (R Z6208 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1252,(R (R Z7273 u44 44) u108 108),Z1252,Z1252⟩,Z2433,Z3469⟩,⟨⟨Z648,(R Z6609 u104 104),Z648,Z648⟩,⟨(R u30 Z1506 30),(R Z7662 u104 104),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u101 Z2732 101),Z3881⟩,⟨⟨Z761,Z6884,Z761,Z761⟩,(R Z1763 u97 97),(R u57 Z2949 57),(R Z4962 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5177,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z803 u8 8),Z6920,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1892 101),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z287,Z5970,Z287,Z287⟩,⟨(R u30 (R u18 Z1106 18) 30),(R Z7116 u55 55),(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,(R u101 Z2313 101),Z3312⟩,⟨⟨Z510,Z6273,Z510,Z510⟩,⟨(R u27 Z1367 27),(R Z7360 u55 55),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R (R Z2486 u104 104) u108 108),Z3620⟩,⟨⟨(R u30 Z683 30),(R (R Z6724 u44 44) u108 108),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1580 91),(R (R (R Z7752 u44 44) u55 55) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2801,(R Z4771 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5323 u56 56),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z826,Z6977,Z826,Z826⟩,(R u101 (R u99 Z1995 99) 101),(R u30 Z3174 30)⟩,⟨⟨Z334,Z6038,Z334,Z334⟩,⟨(R u85 Z1175 85),(R Z7165 u55 55),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2368,Z3359⟩,⟨⟨Z567,(R Z6461 u104 104),Z567,Z567⟩,⟨(R u91 Z1392 91),Z7429,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u116 Z2621 116),Z3696⟩,⟨⟨Z710,(R (R Z6772 u44 44) u108 108),Z710,Z710⟩,⟨(R u30 Z1622 30),(R Z7811 u104 104),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2858,(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5588,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z909 18),(R (R Z7021 u44 44) u108 108),(R u18 Z909 18),(R u18 Z909 18)⟩,Z2117,Z3211⟩,⟨⟨Z396,(R (R Z6142 u44 44) u108 108),Z396,Z396⟩,⟨(R Z1222 u8 8),(R Z7236 u55 55),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2404,Z3415⟩,⟨⟨(R Z613 u108 108),Z6489,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1430 91),Z7474,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u116 Z2688 116),Z3816⟩,⟨⟨Z744,(R Z6857 u104 104),Z744,Z744⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7848 u55 55),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2931 121),(R (R Z4872 u8 8) u56 56)⟩⟩,⟨⟨⟨Z181,(R Z5847 u56 56),Z181,Z181⟩,⟨(R u116 Z1025 116),Z7058,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R Z2166 u108 108),Z3268⟩,⟨⟨Z459,Z6214,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7282,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2439,Z3489⟩,⟨⟨(R Z666 u69 69),(R (R Z6630 u44 44) u108 108),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1511 30),(R (R Z7668 u44 44) u108 108),(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R u101 Z2740 101),Z4195⟩,⟨⟨Z771,Z6895,Z771,Z771⟩,(R u99 (R Z1815 u97 97) 99),(R u121 Z2975 121),(R Z5098 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5192,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,(R Z6930 u55 55),Z809,Z809⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3112 57)⟩,⟨⟨Z293,(R (R Z6002 u44 44) u108 108),Z293,Z293⟩,⟨(R u30 Z1110 30),Z7134,(R u30 Z1110 30),(R u30 Z1110 30)⟩,(R u101 Z2322 101),Z3316⟩,⟨⟨(R u27 Z524 27),Z6301,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1378 91),(R (R Z7378 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2523 121),Z3637⟩,⟨⟨(R u30 Z687 30),Z6736,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1590 91),Z7760,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2805,(R (R Z4780 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z830,(R (R Z6994 u44 44) u108 108),Z830,Z830⟩,(R u101 Z1999 101),Z3187⟩,⟨⟨(R Z349 u69 69),Z6062,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1183,Z7182,Z1183,Z1183⟩,Z2376,Z3376⟩,⟨⟨(R Z588 u44 44),(R (R Z6466 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1398 27),Z7447,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 (R u99 Z2630 99) 116),Z3745⟩,⟨⟨(R Z721 u94 94),(R (R Z6786 u44 44) u108 108),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1641,(R (R Z7822 u44 44) u108 108),Z1641,Z1641⟩,(R u116 Z2890 116),(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5628 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),Z7026,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2135,Z3246⟩,⟨⟨(R Z404 u104 104),Z6173,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1235,Z7256,Z1235,Z1235⟩,Z2414,Z3436⟩,⟨⟨(R Z617 u108 108),Z6550,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u30 Z1457 30),(R Z7486 u55 55),(R u30 Z1457 30),(R u30 Z1457 30)⟩,(R u116 Z2696 116),Z3840⟩,⟨⟨Z751,(R (R Z6866 u44 44) u108 108),Z751,Z751⟩,(R Z1735 u38 38),(R u121 Z2937 121),(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨Z191,Z5851,Z191,Z191⟩,⟨(R Z1036 u82 82),Z7070,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u99 Z2207 99),Z3276⟩,⟨⟨Z481,Z6233,Z481,Z481⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7292 u55 55),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2449,Z3512⟩,⟨⟨Z671,(R (R Z6636 u44 44) u108 108),Z671,Z671⟩,⟨(R u30 Z1517 30),Z7673,(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2753,(R Z4736 u8 8)⟩,⟨⟨Z775,Z6900,Z775,Z775⟩,(R (R (R Z1842 u35 35) u44 44) u52 52),(R u121 Z2979 121),Z5125⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5218 u56 56),Z35,Z35⟩,⟨Z814,Z6940,Z814,Z814⟩,(R u101 Z1939 101),(R u121 Z3138 121)⟩,⟨⟨(R Z297 u69 69),Z6010,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u18 Z1114 18),(R (R Z7152 u44 44) u108 108),(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R Z2350 u38 38),Z3322⟩,⟨⟨(R u91 Z548 91),(R (R Z6321 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z7389,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2558,Z3658⟩,⟨⟨(R u30 Z691 30),Z6745,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1597 91),(R Z7768 u55 55),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2840,(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5469 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z887 18),(R Z6999 u55 55),(R u18 Z887 18),(R u18 Z887 18)⟩,(R (R Z2033 u8 8) u38 38),Z3198⟩,⟨⟨Z381,(R Z6094 u55 55),Z381,Z381⟩,⟨(R u85 Z1188 85),Z7196,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2380,Z3384⟩,⟨⟨Z592,Z6475,Z592,Z592⟩,⟨(R u27 Z1404 27),(R Z7463 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2675 116),Z3750⟩,⟨⟨Z726,Z6823,Z726,Z726⟩,⟨Z1651,(R (R (R Z7830 u44 44) u55 55) u108 108),Z1651,Z1651⟩,(R u116 Z2898 116),(R Z4842 u8 8)⟩⟩,⟨⟨⟨Z141,Z5735,Z141,Z141⟩,⟨Z989,(R Z7036 u55 55),Z989,Z989⟩,Z2150,Z3258⟩,⟨⟨(R u1 Z417 1),Z6194,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1243,(R Z7269 u104 104),Z1243,Z1243⟩,Z2429,Z3443⟩,⟨⟨Z642,(R (R (R Z6602 u44 44) u104 104) u108 108),Z642,Z642⟩,⟨(R u30 Z1501 30),Z7649,(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2700,Z3866⟩,⟨⟨Z755,(R Z6872 u55 55),Z755,Z755⟩,(R Z1759 u97 97),(R u121 Z2942 121),Z4908⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5930,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1077 85),Z7079,(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2276,Z3291⟩,⟨⟨Z489,Z6254,Z489,Z489⟩,⟨(R u30 (R u18 Z1324 18) 30),(R Z7335 u104 104),(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,(R Z2458 u44 44),Z3572⟩,⟨⟨Z675,(R (R (R Z6646 u44 44) u55 55) u108 108),Z675,Z675⟩,⟨(R u30 Z1522 30),(R Z7680 u55 55),(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R (R Z2777 u38 38) u56 56),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨Z784,Z6907,Z784,Z784⟩,(R u116 Z1860 116),Z2998,Z5136⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22956 ok22956)
