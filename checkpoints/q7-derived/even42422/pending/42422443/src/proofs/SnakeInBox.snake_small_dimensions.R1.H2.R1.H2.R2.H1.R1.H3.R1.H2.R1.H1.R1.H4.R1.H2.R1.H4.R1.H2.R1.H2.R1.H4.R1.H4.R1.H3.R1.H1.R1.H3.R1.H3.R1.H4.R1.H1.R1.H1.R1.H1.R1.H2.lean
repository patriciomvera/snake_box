import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 8707908158857985982556) (lf 57349)) (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 135800424103968) (lf 1695939) (lf 1695939)) (node (lf 15638241449) (lf 8707583860102396117012) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 9298185919634883772444) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 135805524607056) (lf 1761367) (lf 1761367)) (node (lf 1007733) (lf 129752707727386) (lf 1007733) (lf 1007733))) (node (node (lf 981886983952629915) (lf 900827138327379996) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564839) (lf 9371846808334429126708) (lf 1564839) (lf 1564839)) (node (lf 139103322218701) (lf 8117306059743079727116) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114833147) (lf 8707655926492527198244) (lf 17114833147) (lf 17114833147))) (node (node (lf 1318945) (lf 954870335466537012) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 806225706555179020) (lf 106115691323553) (lf 106115691323553)) (node (lf 106993846205060452603936802) (lf 6493947546356924235790) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304224751841) (lf 15972810820) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 15637749927) (lf 8486511163792654336024) (lf 15637749927) (lf 15637749927)) (node (lf 6241755149) (lf 1112519960850972708) (lf 6241755149) (lf 6241755149)) (node (lf 2056427) (lf 8781442893991406600212) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 3391859) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719405) (lf 9298185920734395400222) (lf 3288719405) (lf 3288719405)) (node (lf 6510272537) (lf 8117206980551277395980) (lf 6510272537) (lf 6510272537)) (node (lf 2056371) (lf 8781388857392947822624) (lf 2056371) (lf 2056371))) (node (node (lf 10478164982626875817996) (lf 963877533244899358) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8120639513) (lf 9150485886046581620800) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 108861046964236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14020102025498824900700) (lf 8560181053094384680996) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 88521357631641) (lf 1135014320964337722) (lf 88521357631641) (lf 88521357631641)) (node (lf 680003) (lf 98415686582284) (lf 680003) (lf 680003)) (node (lf 107598678076773038304034852) (lf 8117306060842591354894) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195149) (lf 129757136912476) (lf 3195149) (lf 3195149)))) (node (node (node (lf 81000834017453136196747268) (lf 3260753) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128654538801314) (lf 6862963500321660567580) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449731087) (lf 1071955129416925232) (lf 7449731087) (lf 7449731087)) (node (lf 16980484269) (lf 1044916484390387732) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 12953460905) (lf 9150620980841263448104) (lf 12953460905) (lf 12953460905)) (node (lf 12691900407449651839000) (lf 8559955859918876213260) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 16712114405) (lf 130852622024736) (lf 16712114405) (lf 16712114405))) (node (node (lf 990879889489035404) (lf 1026927928699289640) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16845856923) (lf 9371972920119112007752) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918370892693662) (lf 891789697402585100) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 127555160834096) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11208532131) (lf 1035937878545055816) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 806241099852414990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 122055320911886) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326235) (lf 122052099571780) (lf 3326235) (lf 3326235)))) (node (node (node (lf 113261375897743) (lf 3244383) (lf 113261375897743) (lf 113261375897743)) (node (lf 15906218125) (lf 7896107269240841109532) (lf 15906218125) (lf 15906218125)) (node (lf 8043744303020015894674) (lf 108863664209988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 90170288537626) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416458905) (lf 954870333587488792) (lf 12416458905) (lf 12416458905)) (node (lf 1098979476296319140) (lf 9150593961442522431532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 6493974566855176880140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 8191345248612301635616) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 1144021519279570988) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 9371954913417183887446) (lf 17114341567) (lf 17114341567)) (node (lf 70925010313297) (lf 8707863078881247084556) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023611969) (lf 1062946276331094064) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229436579) (lf 1117010368419266646) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 135799618699284) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 1071934784022380558) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408175) (lf 1071965570347958342) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 1035923583082487970) (lf 7822131139562495524888) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1925315) (lf 1112518861070893088) (lf 1925315) (lf 1925315)) (node (lf 16712016041) (lf 738671707312914452) (lf 16712016041) (lf 16712016041))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155279) (lf 7822176178857304195102) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 1112518865097424988) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 1071941381092048922) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236565) (lf 1026927927893983260) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023591) (lf 9150539925943575281722) (lf 2023591) (lf 2023591)) (node (lf 8265136760400524181660) (lf 8781388846397831544844) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816731) (lf 120957285662756) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749209) (lf 1035935128759353396) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695665) (lf 806234502648332300) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 87970459942926) (lf 15504007331) (lf 15504007331)) (node (lf 141304224555201) (lf 122059079008326) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 4764852231) (lf 4764852231)) (node (lf 12416524453) (lf 7895918118056491204636) (lf 12416524453) (lf 12416524453)) (node (lf 15906480269) (lf 135801497747504) (lf 15906480269) (lf 15906480269)) (node (lf 68726792478765) (lf 122055723565076) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 8412490009113151242280) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510256201) (lf 8781289767206029213708) (lf 6510256201) (lf 6510256201)) (node (lf 9224480056518695862450) (lf 792721500716531744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682651) (lf 1116999920575774750) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 8412670170690432434248) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 127552744914956) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224719085) (lf 1062939679261327396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863954585) (lf 963877535526600768) (lf 123705863954585) (lf 123705863954585)) (node (lf 1859779) (lf 1112511163147206668) (lf 1859779) (lf 1859779)) (node (lf 134705812644005) (lf 792711604306575374) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326221) (lf 130856782774366) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13691617421) (lf 3408215) (lf 13691617421) (lf 13691617421)) (node (lf 1417261) (lf 8486276978811053899804) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 974916) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 8707854076080038838292) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 8412499018511429255212) (lf 1482931) (lf 1482931)) (node (lf 8255152219) (lf 5903651734897633214476) (lf 8255152219) (lf 8255152219)) (node (lf 16980549845) (lf 990879885126303776) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 1144021519011135528) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592303) (lf 8265105231896812109908) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051153) (lf 8781541968785162420236) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358756543) (lf 891809487940780080) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1859747) (lf 963886881576763476) (lf 1859747) (lf 1859747)) (node (lf 1035945575462789314) (lf 98415820701710) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608413863) (lf 140747018862606) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440927) (lf 1062970465587003460) (lf 3440927) (lf 3440927)))) (node (node (node (lf 3288604687) (lf 3514795) (lf 3288604687) (lf 3288604687)) (node (lf 130303739076749) (lf 8412670146501176623132) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820741) (lf 135804584968260) (lf 6241820741) (lf 6241820741)) (node (lf 17248936169) (lf 96767358402586) (lf 17248936169) (lf 17248936169))) (node (node (lf 85231410240267290920763402) (lf 1035935126880305176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 466983) (lf 9371981911925203976236) (lf 466983) (lf 466983)) (node (lf 53332555767837) (lf 720652911562194956) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445950943288) (lf 8707863089876363362336) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87421577519247) (lf 900827139535339566) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 9298194964217533874272) (lf 12819226783) (lf 12819226783)) (node (lf 6510223393) (lf 8781695091172493295628) (lf 6510223393) (lf 6510223393)) (node (lf 70926620958785) (lf 8781641067768174051376) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125906229502117) (lf 1035951072684589152) (lf 125906229502117) (lf 125906229502117)) (node (lf 745549) (lf 135800021352474) (lf 745549) (lf 745549)) (node (lf 57731139051561) (lf 9445732842930482954254) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375413) (lf 1071977664975962192) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582308) (lf 9150485864056349065240) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436448837) (lf 1112485875990003748) (lf 5436448837) (lf 5436448837)) (node (lf 1925227) (lf 8781388850795878055956) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226767) (lf 8264979101420431556638) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553853078) (lf 5682236762817187397644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007251) (lf 6493992592248802672672) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069845) (lf 1144021518205829148) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825639465) (lf 9150548933142830039098) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 7305703363693911605260) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072701) (lf 130852890460196) (lf 2072701) (lf 2072701))) (node (node (lf 2214830105) (lf 878307492936286266) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119024) (lf 9395658764) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930430971973) (lf 8191075022739054264334) (lf 59930430971973) (lf 59930430971973)) (node (lf 17248821441) (lf 14764703824) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1638568) (lf 3195211) (lf 1638568) (lf 1638568)) (node (lf 15637881001) (lf 9371657643955939688476) (lf 15637881001) (lf 15637881001)) (node (lf 6376005711) (lf 135801497845808) (lf 6376005711) (lf 6376005711)) (node (lf 13429788191944845590572) (lf 891794094777991188) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954848893111279762) (lf 3473785) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 106114751783085) (lf 8412553059507934543912) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704851481) (lf 6051198665889813790732) (lf 5704851481) (lf 5704851481)) (node (lf 8121131093) (lf 8781442900588476366880) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223348365) (lf 878297596123529256) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416524441) (lf 8265105225299742343240) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 891789696731480076) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 8781641061171104284708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123708011454621) (lf 1116999922857476160) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681079912863791333380) (lf 1112518859728715788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040484) (lf 8191147080333092323342) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227925) (lf 140753461313646) (lf 3227925) (lf 3227925)))) (node (node (node (lf 3154239495) (lf 3277145) (lf 3154239495) (lf 3154239495)) (node (lf 59926403915789) (lf 7822203199355556839452) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223433) (lf 974928) (lf 6510223433) (lf 6510223433)) (node (lf 13503584176538449985582) (lf 6051252716781923729434) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2214797333) (lf 117660831105035) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 9298023798844391161900) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 693631312992616460) (lf 14967087323) (lf 14967087323)) (node (lf 16443416757) (lf 1071944679626932256) (lf 16443416757) (lf 16443416757))) (node (node (lf 86440483642843358226989070) (lf 900827139401121836) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228341791) (lf 9150593983432754987092) (lf 4228341791) (lf 4228341791)) (node (lf 8657838175) (lf 1062926485121794060) (lf 8657838175) (lf 8657838175)) (node (lf 9445881518900173848766) (lf 1044931877553078320) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 55528894308389) (lf 1035944475614822484) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 135799216144398) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 999877188910612494) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326245) (lf 1153043558988234820) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5436088333) (lf 3424613) (lf 5436088333) (lf 5436088333)) (node (lf 61026184060943) (lf 8265105201110486532124) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726246480931749908) (lf 135805658841156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15906709681) (lf 8117360110635189665818) (lf 15906709681) (lf 15906709681))) (node (node (lf 85232590957989897410068490) (lf 878288799225069596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104730989123072213014) (lf 8264979110216524578862) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105180088500219139439820828) (lf 8707583855704349605900) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1153058410315284664) (lf 9445795903220870905888) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218043535) (lf 1026927929101942830) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862583857) (lf 9150621013826612281444) (lf 70922862583857) (lf 70922862583857)) (node (lf 141302345474209) (lf 9445804899425009385484) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067261) (lf 8707908134668730171440) (lf 17249067261) (lf 17249067261))) (node (node (lf 1026919682631049378) (lf 1035953271707844708) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 876623) (lf 1112485875721568288) (lf 876623) (lf 876623)) (node (lf 13282196222757233557544) (lf 6051252713483388846100) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506485) (lf 1071978764487606352) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 10920940896786848227364) (lf 8412670144302153367576) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6241755205) (lf 135800692441124) (lf 6241755205) (lf 6241755205)) (node (lf 16040960235) (lf 792714903646765076) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715618958) (lf 9150539910550412492830) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120885333) (lf 78074720927756) (lf 8120885333) (lf 8120885333)) (node (lf 2023635) (lf 8117306070738196004896) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 878304192522305566) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543129) (lf 9298167921729048674362) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 8560081960708442816524) (lf 53332690001951) (lf 53332690001951)) (node (lf 14020102025499227619436) (lf 999889283538518052) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 53330676293661) (lf 1008913531397734458) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027619828400288) (lf 98415686483980) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 107598678076773038304280644) (lf 90169483231246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 15972810832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122891) (lf 3342667) (lf 122891) (lf 122891)) (node (lf 12550774947) (lf 8412471988117571960860) (lf 12550774947) (lf 12550774947)) (node (lf 7449731143) (lf 1044933531652653104) (lf 7449731143) (lf 7449731143)) (node (lf 16980484331) (lf 1062930883168206868) (lf 16980484331) (lf 16980484331))) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (node (lf 12953460911) (lf 9298167911833444024360) (lf 12953460911) (lf 12953460911)) (node (lf 8120967193) (lf 7305577262904345001996) (lf 8120967193) (lf 8120967193)) (node (lf 8389566517) (lf 120957017227296) (lf 8389566517) (lf 8389566517))) (node (node (lf 720662262378037388) (lf 900827139132686376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629402) (lf 9150593976835685220424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9371954918371161194702) (lf 1044912086343778316) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1139548161054703836) (lf 108863462883376) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1008911880453079196) (lf 963880284506996808) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630687899719) (lf 806232303759261710) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 9530015758) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 1062958370958917700) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11678236815) (lf 3277149) (lf 11678236815) (lf 11678236815)) (node (lf 11879686285) (lf 7822257242551085383708) (lf 11879686285) (lf 11879686285)) (node (lf 102157552558725185994768402) (lf 16577822828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 7305631313796454940698) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805780631) (lf 878300893584719896) (lf 10805780631) (lf 10805780631)) (node (lf 93091568007182266614972436) (lf 9150485875051465343020) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846151899) (lf 8559982881516640485388) (lf 16846151899) (lf 16846151899)) (node (lf 974951) (lf 8781541979780278698016) (lf 974951) (lf 974951))) (node (node (lf 88521357615247) (lf 1026927928967725100) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 9371972926716181774420) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329633) (lf 8560280119092047478796) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841377) (lf 8560181059691454447664) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044227608580) (lf 1008923970718318603) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028807) (lf 1071955127135223822) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 891790796914212878) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457321) (lf 990900775847329862) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (node (lf 11142328850567662002190) (lf 9298167905236374257692) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1098999269653364884) (lf 127550328799283) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 130857723297968) (lf 10335420442) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 102815008776339) (lf 878297595318222876) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515671) (lf 8486457132691753697326) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 90169349013516) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849851) (lf 792723699739787300) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 1144021519413788718) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806492703664705568800) (lf 9372063007504822370404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140752589668512) (lf 81373390077966) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358969537) (lf 14764703812) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6912548903) (lf 1117019164512288870) (lf 6912548903) (lf 6912548903)) (node (lf 1695949) (lf 135800424005664) (lf 1695949) (lf 1695949)) (node (lf 15638257865) (lf 7305631310497920057364) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 1071986461069115472) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 8781713149551467921500) (lf 90117)) (node (lf 11745419427) (lf 1144052856904466556) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 1044933530578911264) (lf 1794255) (lf 1794255)) (node (lf 136904835899593) (lf 8781370836397368541204) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094675) (lf 3309929) (lf 10403094675) (lf 10403094675)) (node (lf 11879702671) (lf 9150620974244193681436) (lf 11879702671) (lf 11879702671)) (node (lf 6376054855) (lf 135805658841168) (lf 6376054855) (lf 6376054855)) (node (lf 958563) (lf 140747824168986) (lf 958563) (lf 958563))) (node (node (lf 981886983818403986) (lf 954870333855924252) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564823) (lf 9371846811632964010042) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 8191093036038052151308) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 8781442902787499622436) (lf 16980599019) (lf 16980599019))) (node (node (lf 18144022470681) (lf 963877534721294388) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744817) (lf 1112470481216372748) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 84671925010446) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751809) (lf 17180917828) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222821) (lf 9150593950447406153752) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315496973) (lf 12013928496) (lf 7315496973) (lf 7315496973)) (node (lf 1941613) (lf 9932668948) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 3424627) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622121) (lf 9298275992726942973982) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885321) (lf 8190993956846249820172) (lf 8120885321) (lf 8120885321)) (node (lf 1859795) (lf 9445471644047699640352) (lf 1859795) (lf 1859795))) (node (node (lf 10478164982626875768844) (lf 1008913529518686238) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953526453) (lf 9371846814931498893376) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 9395896332) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 8781541981979301953572) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677910173) (lf 1144021520219095098) (lf 106113677910173) (lf 106113677910173)) (node (lf 811075) (lf 135799081926668) (lf 811075) (lf 811075)) (node (lf 130307766132963) (lf 8560027918612425900046) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244301) (lf 130856648556636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112711552966797) (lf 3293521) (lf 112711552966797) (lf 112711552966797)) (node (lf 128655344124076) (lf 7822194192156302082076) (lf 128655344124076) (lf 128655344124076)) (node (lf 14966972615) (lf 1112519961656279088) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 1062930883168305172) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 9298194933431208296488) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 8707529812508821061644) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 140748226822176) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 1035935127954047016) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 9371981927318366765128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371950412022486253726) (lf 8117459182130410602508) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747966) (lf 129754184122416) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 1112485874513608718) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214755541699262988326) (lf 127552879132686) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490077) (lf 127550328799300) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2214715405) (lf 3277151) (lf 2214715405) (lf 2214715405)) (node (lf 97318390243469) (lf 8265042150715703230492) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 135802974158916) (lf 1744981) (lf 1744981)) (node (lf 16040960233) (lf 738675006653104154) (lf 16040960233) (lf 16040960233))) (node (node (lf 828750302635278484) (lf 963877532842246168) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1098979476296319124) (lf 8486529189186280128556) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 87970325725196) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 8560280130087163756576) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 878300895061114926) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 9298185951520720978006) (lf 12819325103) (lf 12819325103)) (node (lf 53332555735073) (lf 8781650055176219508748) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590881) (lf 1071953475720052784) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 99517413531813) (lf 1135024766928781398) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 990890334245060628) (lf 15638012103) (lf 15638012103)) (node (lf 57731273269289) (lf 8707854072781503954958) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440943) (lf 8781650087062056714310) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 8412490000317058220056) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 1071955128343183392) (lf 1925339) (lf 1925339)) (node (lf 15638012073) (lf 738671708118220820) (lf 15638012073) (lf 15638012073))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 8264898036627138740254) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951430) (lf 1112518865231642718) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 891797393983979546) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 1035935127148740636) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 9298113878533520130106) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 9445471633052583362572) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816699) (lf 122056797306916) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362346527) (lf 1116999922052169780) (lf 4362346527) (lf 4362346527)) (node (lf 141300197695649) (lf 1112479277309526028) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 720654010268516366) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 127556637229126) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13490266265) (lf 3260743) (lf 13490266265) (lf 13490266265)) (node (lf 15637749925) (lf 8264852999531353325596) (lf 15637749925) (lf 15637749925)) (node (lf 129757137707148) (lf 891811144321777712) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792429645) (lf 127553281785876) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703017) (lf 8412499016312405999656) (lf 3288703017) (lf 3288703017)) (node (lf 8120967253) (lf 9445372553860781031436) (lf 8120967253) (lf 8120967253)) (node (lf 2007157) (lf 8117360113933724549152) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 1135014319085289502) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526441) (lf 9150539933640156676168) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162959) (lf 129751768203276) (lf 123710025162959) (lf 123710025162959)) (node (lf 141304224719069) (lf 1071946878650286116) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123708011454623) (lf 1008913531800387648) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 1044933529236733964) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079461) (lf 7305703364793423233038) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162383) (lf 140752387571806) (lf 3162383) (lf 3162383)))) (node (node (node (lf 112161730035853) (lf 3178841) (lf 112161730035853) (lf 112161730035853)) (node (lf 26941055082509) (lf 9150359765465805717532) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972559) (lf 2023492) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 8781641052375011262484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963857191877664914) (lf 3539327) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1532083) (lf 8264979109117012951084) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 6051225687487578062860) (lf 6241869851) (lf 6241869851)) (node (lf 16980549813) (lf 999887084515262496) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165839) (lf 878297596391964716) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592287) (lf 8412679184486756958292) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329693) (lf 990868890010124300) (lf 70925010329693) (lf 70925010329693)) (node (lf 140203773386943) (lf 96762392510512) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351717) (lf 1008922871206674443) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442498) (lf 891811142040076302) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407143297191) (lf 891790796243107854) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473695) (lf 1071977664975962180) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5436088335) (lf 3309923) (lf 5436088335) (lf 5436088335)) (node (lf 1062946280693858444) (lf 9150539909450900865052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241820693) (lf 135805256138820) (lf 6241820693) (lf 6241820693)) (node (lf 16040927409) (lf 792718201376342042) (lf 16040927409) (lf 16040927409))) (node (node (lf 85232590831888008332066826) (lf 1116999920173121560) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466967) (lf 9298276000423524368428) (lf 466967) (lf 466967)) (node (lf 68725987057693) (lf 8117288045344570212364) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 8781650066171335786528) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606218076311) (lf 954870335063883822) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 9298276029010826690656) (lf 17114325167) (lf 17114325167)) (node (lf 70925010214945) (lf 9445777877827245113356) (lf 70925010214945) (lf 70925010214945)) (node (lf 14167680482238421467232) (lf 8560289146082511536176) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 810742502202319010) (lf 1117015865977405536) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 876621) (lf 1112518860668239898) (lf 876621) (lf 876621)) (node (lf 66527500509225) (lf 8707908115977032499214) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391797) (lf 1153042459476590672) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331929636) (lf 9371846792941266337816) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6241787981) (lf 12013830180) (lf 6241787981) (lf 6241787981)) (node (lf 7449976939) (lf 96766955749396) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 9371846796239801221150) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 5903597691702104670220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 90170691190816) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069837) (lf 878294296917508126) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639449) (lf 8412724206189379584058) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 792710505600253964) (lf 1826911) (lf 1826911)) (node (lf 70926889607277) (lf 140748495257636) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 35736342732825) (lf 900827140340645946) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119008) (lf 12013633548) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 59930430971941) (lf 8560009904213916385294) (lf 59930430971941) (lf 59930430971941)) (node (lf 9482770506747171569856) (lf 14898937936) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13423149208) (lf 3244363) (lf 13423149208) (lf 13423149208)) (node (lf 8560118009301034123428) (lf 6420223628153316507676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449747535) (lf 990890336124108848) (lf 7449747535) (lf 7449747535)) (node (lf 13429720636300764741676) (lf 81369229721620) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954862087250813074) (lf 3539321) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879702701) (lf 9150422822457658785832) (lf 11879702701) (lf 11879702701)) (node (lf 8120868889) (lf 6493920523659648335884) (lf 8120868889) (lf 8120868889)) (node (lf 8121131061) (lf 10737975328) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682645) (lf 878300894658461736) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622825) (lf 8412679177889687191624) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 76971183210508) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606975724) (lf 8707863092075386617892) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123708011454617) (lf 1135014321366990912) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115941660810297348) (lf 1071955127001006092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099005867797004452) (lf 8560081961807954444302) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277077) (lf 108857020432452) (lf 3277077) (lf 3277077)))) (node (node (node (lf 3154370575) (lf 3178845) (lf 3154370575) (lf 3154370575)) (node (lf 1351106279510409228) (lf 8264925057125391384604) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396644407632502292552) (lf 2023504) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17114718443) (lf 6493974574551758274586) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330428900450345598996) (lf 878287699444989976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 64324987297813) (lf 9371810775139363586092) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853203) (lf 7305604284502109274124) (lf 14832853203) (lf 14832853203)) (node (lf 9298276040562678857908) (lf 1153009474127560736) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572614550798358) (lf 954870334929666092) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 9298167936022699835476) (lf 8523341883) (lf 8523341883)) (node (lf 6510338081) (lf 1071933684510752780) (lf 6510338081) (lf 6510338081)) (node (lf 9408965512754617893054) (lf 1071953475719954480) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894341157) (lf 1117009268907638868) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 990890333842407438) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1044913185855406094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375401) (lf 1071984262045827140) (lf 3375401) (lf 3375401)))) (node (node (node (lf 5436219405) (lf 3457381) (lf 5436219405) (lf 5436219405)) (node (lf 61026049777679) (lf 9371909845535072895004) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206549) (lf 108863664291910) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248919729) (lf 8191147086930162090010) (lf 17248919729) (lf 17248919729))) (node (node (lf 87421711769747) (lf 878294296783290396) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515699) (lf 9150422825756193669166) (lf 1515699) (lf 1515699)) (node (lf 105181121531399715726917660) (lf 8781370831999322030092) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1121531563521933496) (lf 96768029491236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365592719) (lf 1035935128356700206) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862469153) (lf 9298194966416557129828) (lf 70922862469153) (lf 70922862469153)) (node (lf 140752589668572) (lf 5682263785514463297550) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002337) (lf 8781695110963702595632) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1026919682631073957) (lf 1117018065000661092) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 647179) (lf 12013797408) (lf 647179) (lf 647179)) (node (lf 15638257893) (lf 6493974571253223391252) (lf 15638257893) (lf 15638257893)) (node (lf 3522869) (lf 1153043558988234832) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 13020446866) (lf 3195205) (lf 13020446866) (lf 13020446866)) (node (lf 97318121824421) (lf 9150539907251877609496) (lf 97318121824421) (lf 97318121824421)) (node (lf 7315497029) (lf 1112497970618089508) (lf 7315497029) (lf 7315497029)) (node (lf 1941739) (lf 8117360107336654782484) (lf 1941739) (lf 1941739))) (node (node (lf 83418980840616371454885892) (lf 3309935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 9298113863140357341214) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 639588117464072204) (lf 5839167513) (lf 5839167513)) (node (lf 2023603) (lf 8191093047033168429088) (lf 2023603) (lf 2023603))) (node (node (lf 51129237020685) (lf 878307491057238046) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120705081) (lf 9371954898024021098554) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 8707655913298387664908) (lf 69825498701855) (lf 69825498701855)) (node (lf 14020102025499227619420) (lf 1071946878650187812) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4362346521) (lf 1026927929907249210) (lf 4362346521) (lf 4362346521)) (node (lf 1597507) (lf 135799081828364) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 738668408778031118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 17180917840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3178833) (lf 221195) (lf 221195)) (node (lf 15772000419) (lf 8486258964412544385052) (lf 15772000419) (lf 15772000419)) (node (lf 5302181903) (lf 1112516663121346608) (lf 5302181903) (lf 5302181903)) (node (lf 16980484325) (lf 1071938082557165588) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838675991) (lf 3391869) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 9150611973642008690728) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120770585) (lf 666609716033650700) (lf 8120770585) (lf 8120770585)) (node (lf 7852564533) (lf 122056528871456) (lf 7852564533) (lf 7852564533))) (node (node (lf 990879889489084564) (lf 954870334661230632) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1414197357364863026) (lf 9371954905720602493000) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8265145767599913156766) (lf 1062926485121695756) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153060609204256988) (lf 11811815472) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1008911880453079192) (lf 1008916280780783688) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768226848834) (lf 1112477078420455438) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 61029942616163) (lf 108861181181966) (lf 61029942616163) (lf 61029942616163)) (node (lf 3195163) (lf 1071965570347876420) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13825720463) (lf 3342685) (lf 13825720463) (lf 13825720463)) (node (lf 15906250925) (lf 8264979100320919928860) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 15973376110) (lf 14430150867) (lf 14430150867)) (node (lf 17114718415) (lf 8560009910810986151962) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780629) (lf 878304192119652376) (lf 10805780629) (lf 10805780629)) (node (lf 101716973625493) (lf 9371846803936382615596) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070875) (lf 8781343810401557757964) (lf 14967070875) (lf 14967070875)) (node (lf 974935) (lf 990879885126402080) (lf 974935) (lf 974935))) (node (node (lf 105014166282395) (lf 1035935128222482476) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 9372081013107238862932) (lf 12953575611) (lf 12953575611)) (node (lf 6510321745) (lf 8781641047976964751372) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841345) (lf 8707755012281399296048) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 95119098552483) (lf 1008923977362178134) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436416069) (lf 1112519959374577678) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498697) (lf 8191246159524894654478) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522857) (lf 999907975236288582) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122137102) (lf 9371954881531346681884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134154714497172) (lf 127551335628880) (lf 134154714497172) (lf 134154714497172)) (node (lf 140753462198448) (lf 120956614574106) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 120409073901723) (lf 878300893853155356) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023609) (lf 9371900848231422787630) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 738667309266403340) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 8117360116132747804708) (lf 8389615707) (lf 8389615707))) (node (node (lf 8191210140627843104910) (lf 878304193998700596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806492703664705503264) (lf 9372081021903331885156) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 140752589652128) (lf 666610814739972110) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249067233) (lf 14898937924) (lf 17249067233) (lf 17249067233))) (node (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 891811143248035872) (lf 1679555) (lf 1679555)) (node (lf 15638257833) (lf 720657309608706068) (lf 15638257833) (lf 15638257833)) (node (lf 3473719) (lf 8707863122861712195676) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 8707908159957497610334) (lf 155653)) (node (lf 15503515811) (lf 7822122132363240767512) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 1112516662047604768) (lf 1925327) (lf 1925327)) (node (lf 136904835899561) (lf 6493992585651732906004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403111059) (lf 3342697) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 9298275991627431346204) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 1112511168515915868) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007715) (lf 84667764604954) (lf 1007715) (lf 1007715))) (node (node (lf 981886983952621714) (lf 963877533110681628) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023615) (lf 8265096210403906191418) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 8560027917512914272268) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 11006410788) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214846493) (lf 1008913530995081268) (lf 2214846493) (lf 2214846493)) (node (lf 141300197744801) (lf 806232303625043980) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772459235) (lf 6051252710184853962766) (lf 15772459235) (lf 15772459235)) (node (lf 17249050849) (lf 13288210502) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 11879653541) (lf 6198817663272125448220) (lf 11879653541) (lf 11879653541)) (node (lf 15906611405) (lf 16577331248) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478821) (lf 9932767252) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 99516339626131) (lf 3539315) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719401) (lf 9372062969021915398174) (lf 3288719401) (lf 3288719401)) (node (lf 5839069209) (lf 8559928838321111941132) (lf 5839069209) (lf 5839069209)) (node (lf 1859763) (lf 96767761055776) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 1026927928028200990) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622761) (lf 8265105220901695832128) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 120955675049996) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224768221) (lf 999889283538616356) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863954589) (lf 900827140743299136) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630403) (lf 990890333708189708) (lf 1630403) (lf 1630403)) (node (lf 134706081112293) (lf 8707601871202370748430) (lf 134706081112293) (lf 134706081112293)) (node (lf 3260685) (lf 140752253354076) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11544002701) (lf 3162451) (lf 11544002701) (lf 11544002701)) (node (lf 128655344107682) (lf 8264916049926136627228) (lf 128655344107682) (lf 128655344107682)) (node (lf 16040714439) (lf 557107) (lf 16040714439) (lf 16040714439)) (node (lf 9298226494919463764140) (lf 1071938082557263892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 9371981909726180720680) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 8781316788803793485836) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 891800691847757856) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454295) (lf 1116999921246863400) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564735) (lf 9372062992111659581512) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8191246158425383026700) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 130853695766576) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15235063971) (lf 1135017070347386952) (lf 15235063971) (lf 15235063971)) (node (lf 963883583378350274) (lf 12013649934) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 131407277777095) (lf 129751902421006) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359007) (lf 130849266335812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 3288457229) (lf 3318163) (lf 3288457229) (lf 3288457229)) (node (lf 130304007577765) (lf 9371846795140289593372) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933445) (lf 12013142084) (lf 5704933445) (lf 5704933445)) (node (lf 17248936173) (lf 8117306067439661121562) (lf 17248936173) (lf 17248936173))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 9150611975841031946284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057755) (lf 720652910756888588) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 8781641058972081029152) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326799) (lf 878304193596047406) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 9150621006130030886998) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313249) (lf 9445732841830971326476) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590849) (lf 8191345257408394657840) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125905692598437) (lf 1144031966183538774) (lf 125905692598437) (lf 125905692598437)) (node (lf 15570903238) (lf 1112518860265586708) (lf 15570903238) (lf 15570903238)) (node (lf 66527500738633) (lf 9445723835731228196878) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 999920069864292432) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 286731) (lf 286731)) (node (lf 57727649128485) (lf 7896107267041817853976) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173398220994) (lf 1112519960582537248) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 136904835670185) (lf 8117306064141126238228) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745419407) (lf 9150341752166807830558) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951382) (lf 1112519965414375528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056437) (lf 1044919782925271066) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521691) (lf 1116999920441557020) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 9371900854828492554298) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 96766418878476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16846119099) (lf 127554355527716) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830175) (lf 1135014320561684532) (lf 6509830175) (lf 6509830175)) (node (lf 141300197630113) (lf 806241099718197260) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139264581) (lf 720654011073822734) (lf 57731139264581) (lf 57731139264581)) (node (lf 17249018049) (lf 130855172161606) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1376408) (lf 3293511) (lf 1376408) (lf 1376408)) (node (lf 12416589993) (lf 8412426952121298173980) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 1112497971423395888) (lf 1695823) (lf 1695823)) (node (lf 68726792429613) (lf 129752305074196) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477613) (lf 7822257249148155150376) (lf 4362477613) (lf 4362477613)) (node (lf 6510256153) (lf 5682263784414951669772) (lf 6510256153) (lf 6510256153)) (node (lf 8389599349) (lf 8191147090228696973344) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230805) (lf 1144021518340046878) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526425) (lf 9298113886230101524552) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 130851279847436) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653533) (lf 8191345250811324891172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 106113677893785) (lf 1026927930309902400) (lf 106113677893785) (lf 106113677893785)) (node (lf 97926681115943860034904130) (lf 1112516660705427468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1099008067021611234) (lf 792711605111881742) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211535) (lf 140753058660456) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112161730035853) (lf 3211609) (lf 112161730035853) (lf 112161730035853)) (node (lf 59926672416805) (lf 9297933718055750565916) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714383) (lf 655411) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538450182222) (lf 8707908119275567382548) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1253401) (lf 3309953) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 8412580083304722071596) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 6493947545257412608012) (lf 6376087579) (lf 6376087579)) (node (lf 16443547861) (lf 1044923081460056096) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915351) (lf 878300894926897196) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523358271) (lf 9150548947436481200212) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051105) (lf 999876089399083020) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099734106302) (lf 990888681219326000) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078370853) (lf 1008922877850550356) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 1112497969141694478) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 78070694838286) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490079) (lf 1044957166320730180) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5436219407) (lf 3375461) (lf 5436219407) (lf 5436219407)) (node (lf 1433647) (lf 9298113862040845713436) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 135805524607044) (lf 5704818709) (lf 5704818709)) (node (lf 17248936113) (lf 7305703371390492999706) (lf 17248936113) (lf 17248936113))) (node (node (lf 85232590957989897477251082) (lf 1135014318682636312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516119) (lf 9372062976718496792620) (lf 516119) (lf 516119)) (node (lf 68725718556701) (lf 8191075021639542636556) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 8707908125872637149216) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014032031887) (lf 963877534318641198) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (node (lf 123710025212065) (lf 8781713105571002810380) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680482238421270592) (lf 8707863098672456384560) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1026915284316102818) (lf 1135030264486920288) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 647235) (lf 1112479278651703328) (lf 647235) (lf 647235)) (node (lf 13282196222757368004680) (lf 84672327663636) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424565) (lf 1044957166320730192) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378440740) (lf 7896161310237346398232) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7315529805) (lf 90164517298212) (lf 7315529805) (lf 7315529805)) (node (lf 7315742819) (lf 792714902841458708) (lf 7315742819) (lf 7315742819))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452239) (lf 8265096195010743402526) (lf 16040452239) (lf 16040452239)) (node (lf 6510272597) (lf 6051171644292049518604) (lf 6510272597) (lf 6510272597)) (node (lf 2056439) (lf 738678304382681120) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 878297595452440606) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639541) (lf 8486511182484352008250) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 8117360102938608271372) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889492573) (lf 90165322743844) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346525) (lf 954870335869190202) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231053472) (lf 9396215820) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 57731139018789) (lf 8781370833098833657870) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 15570108496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13423149208) (lf 3260747) (lf 13423149208) (lf 13423149208)) (node (lf 12550791341) (lf 7822176177757792567324) (lf 12550791341) (lf 12550791341)) (node (lf 5436465167) (lf 999897535378866224) (lf 5436465167) (lf 5436465167)) (node (lf 13429788191944845393964) (lf 990873288056537108) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751783081) (lf 9371846801737359360040) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967241) (lf 81373255860236) (lf 8120967241) (lf 8120967241)) (node (lf 8389566565) (lf 108862389141536) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682637) (lf 878304193193394216) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622809) (lf 9150548940839411433544) (lf 16711622809) (lf 16711622809)) (node (lf 122609976598687) (lf 990868890010025996) (lf 122609976598687) (lf 122609976598687)) (node (lf 1153060609606975708) (lf 8781650068370359042084) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 864779649745649816) (lf 1144021520621748288) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926681115943859833552900) (lf 1112519959240359948) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1099008066820260004) (lf 8707655914397899292686) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326229) (lf 990900775847247940) (lf 3326229) (lf 3326229)))) (node (node (node (lf 81605370723245044522893318) (lf 3195229) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1351139265060642828) (lf 8412499009715336232988) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 5839167571) (lf 16577691740) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 87971265249306) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520954929301) (lf 878288798956634136) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363716797751741530148) (lf 8412616112101741101100) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846135515) (lf 693631313797922828) (lf 16846135515) (lf 16846135515)) (node (lf 991351) (lf 8560181050895361425440) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550765582) (lf 963877534184423468) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 9371954912317672259668) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329681) (lf 1152998479011381260) (lf 70925010329681) (lf 70925010329681)) (node (lf 2105473) (lf 891809488611885104) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 1135023667417153620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 1044933529370951694) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1062927584633323534) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408169) (lf 1153049056546455620) (lf 3408169) (lf 3408169)))) (node (node (node (lf 5436219425) (lf 3539301) (lf 5436219425) (lf 5436219425)) (node (lf 11142112670088899641358) (lf 8412724189696705167388) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134155184283858) (lf 135802974240838) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248886961) (lf 8707655920994969059354) (lf 17248886961) (lf 17248886961))) (node (node (lf 102815008792731) (lf 774704900767711243) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 9371846805035894243374) (lf 1564857) (lf 1564857)) (node (lf 105181121517887267174711324) (lf 9445453618654073847820) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1153058410315186360) (lf 792723698934480932) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7010483411371519295630) (lf 1116999921649516590) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11806208975238511067168) (lf 9371981942711529554020) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123709958095008) (lf 5903624714399380570126) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304359002305) (lf 13288128580) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368103) (lf 1135032463510175844) (lf 1368103) (lf 1368103)) (node (lf 876635) (lf 16577200160) (lf 876635) (lf 876635)) (node (lf 128108608659657) (lf 87970862596116) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359031) (lf 1062977062656868432) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 11342766245) (lf 8265105198911463276568) (lf 11342766245) (lf 11342766245)) (node (lf 5167947789) (lf 135800692539428) (lf 5167947789) (lf 5167947789)) (node (lf 1958123) (lf 8560081965106489327636) (lf 1958123) (lf 1958123))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941189365801) (lf 8412724190796216795166) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510272585) (lf 7305550241306580729868) (lf 6510272585) (lf 6510272585)) (node (lf 2056419) (lf 8560027928508030550048) (lf 2056419) (lf 2056419))) (node (node (lf 10477894764999764770828) (lf 900827138461597726) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 3825541145) (lf 9150611983537613340730) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 8781442889593360089100) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020102025499227553884) (lf 891802891542118436) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6509830169) (lf 1035935129162006586) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 891811141905858572) (lf 565315) (lf 565315)) (node (lf 107598382910851810972958756) (lf 7305649321597894688782) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3383707) (lf 122060555403356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 15772115117) (lf 9150341751067296202780) (lf 15772115117) (lf 15772115117)) (node (lf 7449862223) (lf 1062947930162167856) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 891794095449096212) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 11879686313) (lf 9298185926231953539112) (lf 11879686313) (lf 11879686313)) (node (lf 12691900407449786155080) (lf 8117234002149041668108) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 7852433461) (lf 127554087092256) (lf 7852433461) (lf 7852433461))) (node (node (lf 990879889489084556) (lf 963877533915988008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11585104751532957909018) (lf 8486529204579442917448) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194654) (lf 1071933684510654476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 120958090969136) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453062808) (lf 1026930672914726923) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98530627489893313900199942) (lf 806234502782550030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 9530114062) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244315) (lf 1153030364848504900) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13825851535) (lf 3162463) (lf 13825851535) (lf 13825851535)) (node (lf 11611185293) (lf 9150422815860589019164) (lf 11611185293) (lf 11611185293)) (node (lf 14698602707) (lf 17181335680) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 8781370839695903424538) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715631349909) (lf 878307490654584856) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702322458773) (lf 8265096202707324796972) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 9445426597056309575692) (lf 14698569883) (lf 14698569883)) (node (lf 2040055) (lf 1044923081460154400) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326811) (lf 1116999921515298860) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 9150593984532266614870) (lf 12953575599) (lf 12953575599)) (node (lf 8657838173) (lf 9445723834631716569100) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808609) (lf 999895880608383024) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517145063587) (lf 1026938375871692886) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729796874309) (lf 806241100255068180) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 1044913185855504398) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457325) (lf 1044943972181082182) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (node (lf 11142328850567594819598) (lf 8486529180390187106332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098999269653364884) (lf 135805256138832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753462165680) (lf 122056126218266) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 837756402579759250) (lf 878304192388087836) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 9150611976940543574062) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 7305649320498383061004) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 8191147092427720228900) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843072142) (lf 878307492533633076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268019740704) (lf 806222408020246540) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1859683) (lf 666610815545278478) (lf 1859683) (lf 1859683)) (node (lf 17249067201) (lf 15570108484) (lf 17249067201) (lf 17249067201))) (node (node (lf 11342766243) (lf 1144040762276560998) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 1112497970349654048) (lf 1794253) (lf 1794253)) (node (lf 16712016101) (lf 8117288049742616723476) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 8781650099156684619868) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 8781713150650979549278) (lf 90119)) (node (lf 15503581351) (lf 8264843990133075312664) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 1062947929088426016) (lf 1794243) (lf 1794243)) (node (lf 16712016073) (lf 90169885884436) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161240211) (lf 3178861) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 9372062967922403770396) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038389123694614) (lf 1062970470351863900) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007699) (lf 990876586591420442) (lf 1007699) (lf 1007699))) (node (node (lf 1286173) (lf 1008913529384468508) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 8412670162993851039802) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 8707601870102859120652) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980598971) (lf 11006509092) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749213) (lf 1026927929504596020) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288670369) (lf 1112477078286237708) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 6493974567954688507918) (lf 15369789603) (lf 15369789603)) (node (lf 17249050817) (lf 120959567364166) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289445) (lf 7822131141761518780444) (lf 128104984289445) (lf 128104984289445)) (node (lf 14832738445) (lf 98418102403120) (lf 14832738445) (lf 14832738445)) (node (lf 59930565189677) (lf 120956211920916) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477615) (lf 8264916056523206393896) (lf 4362477615) (lf 4362477615)) (node (lf 8120885273) (lf 8707502790911056789516) (lf 8120885273) (lf 8120885273)) (node (lf 1728691) (lf 792721499911225376) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 1035935127282958366) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 8265096218100487585864) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 122055186694156) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105067180253) (lf 1044925280483409956) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910169) (lf 954870336271843392) (lf 106113677910169) (lf 106113677910169)) (node (lf 1728707) (lf 999897532962947084) (lf 1728707) (lf 1728707)) (node (lf 130307766132901) (lf 96766553096206) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293453) (lf 129757271130206) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13691486349) (lf 3490133) (lf 13691486349) (lf 13691486349)) (node (lf 128655344124066) (lf 8412490002516081475612) (lf 128655344124066) (lf 128655344124066)) (node (lf 13893165199) (lf 1466436) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 8560280123490093989908) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 7379481350381815316524) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 9445399575458545303564) (lf 6241869907) (lf 6241869907)) (node (lf 16980549861) (lf 87966299488288) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 1135014319756378152) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592315) (lf 9372081006510169096264) (lf 4362592315) (lf 4362592315)) (node (lf 6510338141) (lf 8560181039900245147660) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887647) (lf 140749300564016) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368227) (lf 1144024269602144328) (lf 1368227) (lf 1368227)) (node (lf 1035941177416278210) (lf 16577052686) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407277777063) (lf 130851414065166) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408159) (lf 999920069864292420) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5435940877) (lf 3342687) (lf 5435940877) (lf 5435940877)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132995624981) (lf 16576544836) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040960177) (lf 8191093043734633545754) (lf 16040960177) (lf 16040960177))) (node (node (lf 32437673631771) (lf 1026927927625547800) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 9298185928430976794668) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 7305631306099873546252) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034793) (lf 8560289137286418513952) (lf 8658034793) (lf 8658034793))) (node (node (lf 122608365609119) (lf 878307492130979886) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 9298185957018279116896) (lf 17114325179) (lf 17114325179)) (node (lf 8657838161) (lf 8707908114877520871436) (lf 8657838161) (lf 8657838161)) (node (lf 70926889394241) (lf 8707854091473201627184) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125906229469349) (lf 1026943873429831776) (lf 125906229469349) (lf 125906229469349)) (node (lf 647245) (lf 16577151002) (lf 647245) (lf 647245)) (node (lf 66527500738601) (lf 8560289127390813863950) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506479) (lf 1044956066809086032) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 8265042148516679974936) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679437) (lf 806241101328810020) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 8191093040436098662420) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 7822257243650597011486) (lf 16040452263) (lf 16040452263)) (node (lf 1108003719927611542) (lf 5460875833932270125068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007267) (lf 1062934181703188506) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543157) (lf 8265105217603160948794) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 792710504794947596) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9372081034554964132026) (lf 129753378816036) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293663) (lf 1144021519816441908) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194036617376) (lf 1112485874379390988) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 64328745951333) (lf 8117288046444081840142) (lf 64328745951333) (lf 64328745951333)) (node (lf 141303956119745) (lf 140750776959046) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1638552) (lf 3162443) (lf 1638552) (lf 1638552)) (node (lf 15637815465) (lf 9150296715071022415900) (lf 15637815465) (lf 15637815465)) (node (lf 5436465223) (lf 98418102501424) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590604) (lf 140747421515796) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 810733705035423890) (lf 3449251) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362477609) (lf 8264979106917989695528) (lf 4362477609) (lf 4362477609)) (node (lf 8120868937) (lf 5903624713299868942348) (lf 8120868937) (lf 8120868937)) (node (lf 8121131109) (lf 8560081971703559094304) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230797) (lf 878296496611885096) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 9371900862525073948744) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 140746884644876) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 8707854084876131860516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863938201) (lf 1035935129564659776) (lf 123705863938201) (lf 123705863938201)) (node (lf 97926090784102505085681668) (lf 1062947927746248716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 8117360104038119899150) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178773) (lf 140753327095916) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171471) (lf 3227993) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 9371720694350722990108) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978770998018190) (lf 1466448) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13503516619794991923246) (lf 8781713109969049321492) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677910037) (lf 107215269134347) (lf 1677910037) (lf 1677910037)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 6107586587) (lf 84671790792716) (lf 6107586587) (lf 6107586587)) (node (lf 16443547829) (lf 1062937480237973536) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 878307491996762156) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 8412724220483030745172) (lf 4228341807) (lf 4228341807)) (node (lf 6510338129) (lf 1044912086343876620) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099733975230) (lf 999895880608284720) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528357437477) (lf 1026937276360065108) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 98415820800014) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 990869989521653774) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 1071978764487606340) (lf 3309861) (lf 3309861)))) (node (node (node (lf 3288604685) (lf 3391845) (lf 3288604685) (lf 3288604685)) (node (lf 26941189316623) (lf 9371900838335818137628) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 130853897093188) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248919785) (lf 792718202181648410) (lf 17248919785) (lf 17248919785))) (node (node (lf 85232590957988797898440714) (lf 1144021517937393688) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 319511) (lf 9372080991117006307372) (lf 319511) (lf 319511)) (node (lf 105181121531399715726983244) (lf 8560009903114404757516) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445854497302812360888) (lf 8781713116566119088160) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606218076303) (lf 1008913530592428078) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 9372081019704308629600) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 9445795892225754628108) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002361) (lf 8781650074967428808752) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1026919682362613922) (lf 1144037463741677664) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 745551) (lf 806241101060374560) (lf 745551) (lf 745551)) (node (lf 13282128667113555558440) (lf 693635711039127572) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473717) (lf 1062971565098647632) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 10920940896786848227366) (lf 8265096191712208519192) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436448781) (lf 98417297096740) (lf 5436448781) (lf 5436448781)) (node (lf 8255283307) (lf 7305703368091958116372) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980732527781374738436) (lf 3260783) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403384938639) (lf 8412670147600688250910) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167561) (lf 6493893502061884063756) (lf 5839167561) (lf 5839167561)) (node (lf 2023651) (lf 7305649331493499338784) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521685) (lf 878300893987373086) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543145) (lf 9150593969139103825978) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 8191147079233580695564) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727329366109) (lf 990882084149559332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 963877535123947578) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933327044768) (lf 16577036300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162274341) (lf 6493992582353198022670) (lf 59930162274341) (lf 59930162274341)) (node (lf 3318163) (lf 15838576720) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106507) (lf 3293515) (lf 106507) (lf 106507)) (node (lf 15772016813) (lf 8264898035527627112476) (lf 15772016813) (lf 15772016813)) (node (lf 6375989319) (lf 1112511165563125808) (lf 6375989319) (lf 6375989319)) (node (lf 13429788191944442740780) (lf 1044916484390289428) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 8265096200508301541416) (lf 11879702697) (lf 11879702697)) (node (lf 6510157849) (lf 666609715228344332) (lf 6510157849) (lf 6510157849)) (node (lf 8389566549) (lf 10738073632) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572181645) (lf 878307491728326696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 9371909869724328706120) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 999876089398984716) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606910172) (lf 11811717168) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1008894837821505688) (lf 954873085252239432) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 806225706689396750) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611172) (lf 8781442890692871716878) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3490073) (lf 1044943972181000260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 113811198828687) (lf 3244381) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686309) (lf 9150368772665060474908) (lf 11879686309) (lf 11879686309)) (node (lf 6107603027) (lf 15839158380) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 720660607338283034) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893333) (lf 878294296514854936) (lf 10268893333) (lf 10268893333)) (node (lf 11363716797751741530132) (lf 8486403088396713525292) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832853147) (lf 8191048000041778364428) (lf 14832853147) (lf 14832853147)) (node (lf 1040503) (lf 8707755003485306273824) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 1008913530458210348) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 9298185950421209350228) (lf 8523341871) (lf 8523341871)) (node (lf 53332689952801) (lf 8191345237617185357836) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841401) (lf 8191246178216592326704) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414891845003001860) (lf 1144030866671910996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 1062947927880466446) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1071934784022282254) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 1071986461069115460) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 11142328850567662002214) (lf 9150593952646429409308) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 120960574963860) (lf 1112516664597741638) (lf 120960574963860) (lf 120960574963860)) (node (lf 140753462198504) (lf 10335322138) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 102814874558611) (lf 878296495806578716) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515687) (lf 8412670156396781273134) (lf 1515687) (lf 1515687)) (node (lf 105181121531399715324264476) (lf 6493992581253686394892) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056315) (lf 7305703376888051138596) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 1135014320159031342) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11806492703664705568816) (lf 9298276031209849946212) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1153045214564941984) (lf 6493920524759159963662) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249067257) (lf 655428) (lf 17249067257) (lf 17249067257))) (node (node (lf 3154452519) (lf 1144039662764933220) (lf 3154452519) (lf 3154452519)) (node (lf 99740291233317385855844362) (lf 98417028661280) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16712016103) (lf 720657308803399700) (lf 16712016103) (lf 16712016103)) (node (lf 3408183) (lf 1071984262045827152) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 11879653543) (lf 9150548914451132366872) (lf 11879653543) (lf 11879653543)) (node (lf 7315628109) (lf 1112516662316040228) (lf 7315628109) (lf 7315628109)) (node (lf 1925347) (lf 8707655917696434176020) (lf 1925347) (lf 1925347))) (node (node (lf 86321931657363) (lf 3359091) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622125) (lf 9298167906335885885470) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120967255) (lf 639588118269378572) (lf 8120967255) (lf 8120967255)) (node (lf 2056403) (lf 8707601881097975398432) (lf 2056403) (lf 2056403))) (node (node (lf 10478164982626875818004) (lf 954870333990141982) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8120639529) (lf 9298276008120105762874) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 9395798028) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14020088513050675347548) (lf 8117459195324550135844) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6510092321) (lf 1116999922454822970) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 1112497969007476748) (lf 581699) (lf 581699)) (node (lf 107598678058756990325784612) (lf 738668409583337486) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178765) (lf 127558113624156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 3020136461) (lf 3244369) (lf 3020136461) (lf 3020136461)) (node (lf 102266259734690) (lf 9297915703657241051164) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989263) (lf 1112518862144634928) (lf 6375989263) (lf 6375989263)) (node (lf 16980484301) (lf 8117459186528457113620) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 12953460909) (lf 9371972902526925963304) (lf 12953460909) (lf 12953460909)) (node (lf 12691792315561036808216) (lf 8191020978444014092300) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16980582645) (lf 129753110380576) (lf 16980582645) (lf 16980582645))) (node (node (lf 990878240020267148) (lf 1008913530189774888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325083) (lf 9298185943824139583560) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161129118) (lf 1152998479011282956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023825007) (lf 122057602613296) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1335331) (lf 1026930679290298440) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 792711603165724686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 120955809267726) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277083) (lf 120952453726276) (lf 3277083) (lf 3277083)))) (node (node (node (lf 113261375897743) (lf 3211615) (lf 113261375897743) (lf 113261375897743)) (node (lf 15906218149) (lf 7822320292945868685340) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 17181892736) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 6493992588950267789338) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393365) (lf 900827138058944536) (lf 12416393365) (lf 12416393365)) (node (lf 828761849185206420) (lf 9298113870836938735660) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16846119067) (lf 6051252709085342334988) (lf 16846119067) (lf 16846119067)) (node (lf 2089207) (lf 1062937480238071840) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 1135014320024813612) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 9298167937122211463254) (lf 12953575583) (lf 12953575583)) (node (lf 6510321697) (lf 8560289126291302236172) (lf 6510321697) (lf 6510321697)) (node (lf 70927023808577) (lf 1044931877553176624) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517413499043) (lf 1035945575126450262) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 1112485874916261908) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 1062927584633421838) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359023) (lf 1062958370958999622) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5570256915) (lf 3539303) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 9150611967044938924060) (lf 11879702695) (lf 11879702695)) (node (lf 134155184283796) (lf 129754385449040) (lf 134155184283796) (lf 134155184283796)) (node (lf 140753327947952) (lf 127553684439066) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 981871590655615122) (lf 878307490923020316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466535) (lf 9298185929530488422446) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 738667310071709708) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 8560081973902582349860) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140077751713934) (lf 900827139937992756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664302850080) (lf 1112467182681440268) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 6913040483) (lf 8117234003248553295886) (lf 6913040483) (lf 6913040483)) (node (lf 17249050873) (lf 15838576708) (lf 17249050873) (lf 17249050873))) (node (node (lf 11745435815) (lf 1135043458626453624) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 98417028759584) (lf 1925325) (lf 1925325)) (node (lf 15638241481) (lf 8560009907512451268628) (lf 15638241481) (lf 15638241481)) (node (lf 3522871) (lf 9445732885811436437596) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p33751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa44185434385960d941a15171852a40628b7c16f20f545b636e905aa2d70b2c1a15169804a459e23683aea2cb09748b1c1c30489123e371848e90f722bc43d5161837206dc8afc32d07214576196802ca2b708a48aac0df00594496892842f087636f421c91551f31456613582950c3a443a450c8a10d11455e14a805e8f9b21a43e65155885a44b264fcc9f00de36328a9c55f09e1440606091009113222445b883ca2a3120425f514f8dc6032424747b1914e1ec28a6c7b9116a20628a5c1c303dd45261d4861f081943be26890eea1931b8c86451479fc63f8421e8fda9fc710cc2188fe2a24b44947c251459a8201946ec514389b604028a0c1c9048d44362b7910c8e971d2c29f511581c2445289fc25d009944f61d486a8a277187489b51398c3a103289bc25d210944d60e181eaa1a3049c8688046a2670cb41c750d187fa03fa1f9c3f307de4342898c0db005d44ae0e1912aa25f202c3d45125886a36ec8928431225e05947c4512f886610b403a8ed9225b0a5402e4855916e2152895c25d03d544a6268853ea24f0a5430e9084a24b10d46dd9123885a016a890c6c90e65447e041873aa23b1874123511b8106136c07f5079884e41e288cc6e30dbe14e288bc3ff051a071c12042ff85fe1a942e75115845200ca839d0730761444e145805c8f7f22643df5111838609aa887c1c3048d44363a3853ea217156c6505109838607b2883c38507160c2a882c3fb22070b3c166801a85db0bb431a4ee18ab615a47704ff38ab6355a7f5c65d0f253f967f28feb0a9e156c7ff4feb9fca3fac2a38ff29fcb15442b3855d1fc9411e2129046a20300c4017833101c543fe0af8163061543f60fc900aa1f7108c00e804105da18ca446c865111915062a084030a7943e6063848ca1331b7c1b390988e9f1b7c3a750f78e0e1cca87ac2c9014e0c9c17150f399c2044c75550f185f20bd40bf50ef8ada143241cc83907ed43b6867883ca1d70d841c846f18dba1bc223fc6dd08fd43a636e86070fc51bd636e86f4a1cf0cac01650e5916e222281fc6dd207d438e84d82d6a1c30cd481f50d78c12435a86fc3610efa0e5a19ec2c701ce0cf286ec2c70679230e46288c2a1b7325c0388daca1b3181c01850d78dba0ccc37750d5899a053c07550d386060e5a868c07b01d5433e45b881aa19b03ac865d0230f3d11fe306847ea193116c24750c78f52202c41150c590ba22d441d47ed915e1fb2861c09305ad200646288009aef35dc70c8067196543060338ec69bdf044c6f750bf8bf642f27accf5f1eb20f3c7a850bd8402174285dcdf7196e042c6f745a38b461aa285cc17b05ad424e36e8333212542de36e86050ddd42d6363863b0e6142ce36e83330d7e182437750a18d8e4282858c32b06c20b041c8502d815614223f9c2f1205a1f4a3cdc79b0fe50b5e16282d6a15f0b2419186cb05c51f6644e87d8a15b190439b50ab902222b645788aca1531c2c3a650a78e021cca852c7d9113a22c2851c2c906460b8a850c63b0e6505ee3f588aa82ef05dc181817a9bdb37b40898e26a13f1b2c39a48158f36205284ec5830b5921f644e887c913f1b7436283290ddd1e763ce889f0d11426e40787eb917a1faa84cc70b0e9d1fd63ce87f505e1425e1ba8217212b20443ebc8af0fad21de4628876a1271afc37747b78d420c2a3ccc7990f6d424616586df0e161aa2170c2c905c10b9616482e4a11f0d3c846c6fd06770b1c19d508b8e021d32844c61b2109421e09981bca10b070c120508383820822840c81f20ff22643d9507d88b611ea39dc4d701fd0b7e16482de8e6f1cec346873694371b743608a1aa0b31b2439c45b78dba41622d8c6e1040a16242e743998b621a3c2db439587320bd41ca507b810603fa83cc135008d41de36685aca0eb04c4023438987120e0c1855073904217bc3cbc797110541c6134906f88520122836c88b20d7229c40e506986020e42833c427026e011a3f1c32f0de91c2640d88b7109909ee13d865385e21f8c45787f8878f0e941e345338dba11fe19986f488bb1b8c329840d08ba14cc384848d06061d3a23bc4770d2211fa832c68d0d3e11d2831c26300911f9644e87e4a0c30cc416780bf2039417e10085d294370ccc3794a17942e286c50f849514454176055847aa0b70cd437a5059866a1bca50bca15143a126450b4a15893e12ac50a5057840e160c2e750558d821bb2829c0c90a6e0db4246869f0e9d414602d805d006200bc064836906624072827c41b0b2218ca826c3230725412e44c8858a0930e7420d8597004e0ec2823c61b0819411606d80aea0872084820c8650f9d40fe35f86f0a07b009c106859503a940ee141805ca07308bc0185037866208ca81ac32d072d40ce45e88a0a06322d4412502f85e21fa4816c8c50fe940ae1128030a05308ac018477386da1c043b95027916a1eaa812c0d90615408e45a87b885db223443287a685d70bac1768378a043139c35b871a8ee71b7c29887730e9d407e04f801aa03b1b84100830aa0370d9c3858342a033113403050178186123c807844300560f1a80ac32d035a038a32fc6df0cbe404e10385d4a02308042e74a19895612e424f8a1896970c3c16281d305a9286650c8b4b201f030c2464b658db21b6c5b2500d868e0d24579500b8afe1702804c1db0035) (ReplayFast.packedGroup 6 0x1d4636f875081130b3c04442e385920b8a2e8c6e10ba1404637090128bab1b842ea45cd8dc217325a5c6bb1695403e37090108b9f1b842e745d38dc2174a1e4c3a507910f161d283c48d371b8c807448b8dc6122a249c6e309251236371848c89231b8c2484297889a0a5a17fc69b05fd2d963bf90b29437097c84446058c0a286a44bc6d516c9218e141815900be101484240879e76021c8d2481d888e40ea3e7c523112e1ee644c88628a7b00dc087807b219a0102043cf970846021c7c28f3b0a7a041c4418e25003a043c73c881b1e0e09447bb846d0f723e5c7838f770b2e0e746298c4f075e467441086110c2621947cc87cf050a2074142820b03aa06fc15e8240903b00b407080d9103a00540e3873b02b60c2a40ed11d067e0c2c2e582088473005411c81029037389400e8225006200b41e683e301c23ddc7ca839d10362074453888b2326413c30886131f320a148cac2572109464e6278249038607b40f586cf05c5220e7cb842301b600bc01683cd07c6082c7bb8f95073a00842c883b1058220840de88650ae2220c8c5cf9b22cf1b9c2f84a4789aa462a29eca630a7a1ece1e687b31eed14f65238e25003a3e5c2118037074a3ddc29e839d08da01dc1d7881d114e1e8c02082511e0e43be0e1801a948f3e5c06d802d044a08bc78383991eee09442cb82bd148d298e09481331cf2389403d8f770a7a1ee61e687b387be467a29ecf77073a00747cb8423006e11b41d7881d103e229c44c87a30f66010404d824904a20b4478382252269021e79d8c53189e468c691853d1b7a021c083876b1c4a043c73c81590e7601640428289050e0c2c3d4c0e1045a00b2043cc53189e1ea43b58e25010e1ee4531408798a6313c0ac84d70202406c02d873b0ae215b4226808721f23e6c7c990991f32120c3a08a728ed7036c016822d043e43fc3b581b494c73e5c8d18d23084600dc1cf801d1eee298c2c885971f2a3c1c117884d0082431c40d47a98f723e5c8d18d23025204cc7128f77003a108c01b839f0f5142a61fc84030a11416e1439082a037056439d81b9010a0e041c3805916430a1c185489b90ca226a3d4ca630b2e3c1c42680410f52202c4119166909b09244264a63884600dc1d88a07103a3c1c45382510f460102503c257109b0a0c0e1823f210a1014310834300bd20963a086508f571134889476ba1fe0ad402c453d8a7a15c479d838d00520e7c7cb84231eee00843dc876b020e06e40de80db1c4a043c2368e79075e057440c8f93116a120c3d547b987a23dda3b5cf77005200e47cb919b0cea3e5229ec04f076e3cec7cb876b020e14f46918427234114f67bb804f076e3e5c3b58f3b07a23ddc0108029073e3e5c3dc822f1036206445a8825077a120c29e856d1f25206e20d83af08da206a29ec10718a612042418f9309a214f473c810f1037469c712453d82ba06e429d853d02020e0422490a88f733ddc0108f970836041c7cd8029073e0edc6298f950b220ec440e88211032206c4538865116a22dc4458883104a21341de83bf007e12042de86371f321c441f286e7090617c47c9820b09a215b422480350a1614ec066905b08c6069c260876716411e8681986768ed71dac6d38dc90f42468c64c47a19b7a10541cf80371b720f3c010856708a620f445b87a1103601041d8824904a2162c6cc822522111dae8c98a63079a00a41cf876b082a019c83c8d1f1a5e0f94117919508a620f441d88b7116a206c41283bd0906349c2b687b9075e00948d38cb48f7311b424d8cb50266036c503476b94c646947bb83cd005200e41cf919b1f2a08bc3dc88b50ed61eae41283bc8ed70e7c01c8f770f7222d43d5802909061dac7c947b98042106c3cf881900820ec412482510b164424783476b8ada13442408f770042106c7cd8c4f007222448d5826d00a643bc3dc83f907fe14ec29c815d0e7a406c3b580410492090a3b5c7a70f52219440588cd10460ebc2318499092a142c388876aa35700e402a81430a7614f4224873d1f3246a63098650a1df15b42688f77083600e402987b921de142436487330d3e11ec8d3c0db00591ee613687b90f2a008409481331cf2389403d846d01d2004c1d78337037e2074453823f0f460924020519b8042106c1cf85910762207440c88a7116a1e8c412804123360efa531ca6323273cec03390791a19298e8c98a63234b348c8d1c427026a468612c804aa33b0ec48b4d06d0c65298e0149193073e10541ea90791a3e34bc8ca8453107a20ec45b88b5103620941de84831a4e15b4531813322d232d28c9d1930072019c7bb919d233f40e47ca519d87a20084211839f0b221b9c1d8881d1042229c43287a3110601042f6919b849209442de8f071f3246660e19032a32f11b471251958ace348a8c9c0671f3546461178034a067187414282408fef0bc434490330fed0a5e14b805ca31f0c8c19680aea31b05a4185518b89a61aa28a3d147086e10e47f85189865a0c8c059518784620c2a3ffc2f1102e1ffa3ddc8b70f75449e12e9126a2830054059461f8c3e45028c2c16f00b5460e8c08ce3199e04346925181a302042c08c8e7aa3033ae40898e54a2ff22dc3d0517d874e10328bdcf790e2a3e0a8bcc2cb203545de4d589b50eba26c242cc8591132207a8bac159223d08de11b840ca2e7)) (q (ReplayFast.packedGroup 6 0x22d473c50a38286184c21180370f3e22d473c8113002122d60ae91a28023408c265801101d50f063098423189e314c12482511e0e08940e181ed0b1618bc38a8f9b071a22d487482c281ab28547cb8f99010e3e441e0917501aa428c089811b1cf2389404180db036a02c405783870da200b411282e0a147108c8a382511e0e08948d382511e0e070c12481ed03d61b3c8c990a301c206d206ac613084600dc3d3879f111a035431a87151f3615bc8d140d58f4e226c3098423006e4694136827f0502194401f80d4874313143fd40d58f4a412c2a28613189e31346288c532342389406a83a11cf2020c83d80b10986118c27843a18f4a412c3cf84cb235613c427986fd06a61adc1d051a18a8a46847c984c5235b11ac27851a584a23c1c0e182490f3e108c01b9085047e102c19b91a51c4a41ec73c81132357408c26580ef002300443fd51a58f4a412c3cf8423006e046c8d091a39f2613143fd839d1eed46862a2856f1f361c5423584f6a33f132c03d80eea2eb3e5c2118107035e45d445a919d808200847bb519b8b7a0efa8ccc3bf0c9e461644d882ca2eb041c2a28f971f32184c0438f91084600dc3d3879f0f4a2234811904b22ea18d438a8f9b0ade3e4c26287fb09e2004423588a31c4a049473c5175835e3e5c45ac2510d13443478343c1810e3e447cb91851f2e108c0839175020e3e641e08f851f2e184c0438f91084600dc6278c530f4e1e7c3d1888d11361ec445a86350e2a3e6c1c681bb019a036406d80e11c4a0074235809700221fec26184c51f26110c29f873d0e9219443269017061609b42dc83a3838e08221d0d02309961fec1d18011074203bc3448809067522d645a8f9687833e5c0438f91078246160db81b901b60e347128f9b0e6e046c38a855d14f1446e089811b1cf2446c71243c18846041c1e09175916a451e020801d003e389488acf072223036c886c225005922d612482511e0e08940e181eb03da1b3c1f9d0f500590f06014839f0c26108c01b87a70f3e223444d90310ff6132c2628e791f2604941e085bd1f2a0fcc441c6350e2a19d47cd43f38492094478382270386464c0f685ff22290f0632683c10e7a12042a043eda02e469a043c087085a0fb41f98dbd103705947c9843d225a3e621f9ca15116a3e5c211808707de0fb40a1843f1f26057473c853d1c4a10ec7c283f311050fb6043842d20e62854043843f1f2610ec7c2856d085a134429d848908823e643a588b507e20fb41f98f97189e314c44190171c4a206c018801d1e0e0f3446690cd1eed43f6117802ca1f7133429e50e9818203841b4827f06150376124825123323c1a06ac0d501ba0c2a870d1711b7940661459018810f0fcc7cb8423007a313c62988b5010e0a6c8708dbd21d2056473c88bd1c4a036c01681fd21fe08c419581bd0ae219fa0fec29b03fe08740fe805d04d643e62028240a1d343846de8087053643a42b8805b089a19ea874d0e11b7a0fcc6278c53036e06e407080d900b20d74146830aa1c3019404345c78b8e082286ac61d223a4444121507380b636f22e2c5c5078d41761f18034a02f087c116830aa01711b404b4a63888e016a45bc28300b10fce0998e25025239e400e81071f2e108c45a80410f3e408c45b8f3b14c610b41f9814300b601946de4a63820e3e5c21181331c4a007445a80410f3e04a473c803714c636f445e805b089611342238f931f323e1426686131fc70e7c3fd4a63916e28560328f3a919b165c7bb48c5874a43ba45ec14302ca14f445dc4cd1f2522de0838a62916b3e5c1248251049e3c1c79d8087038610b48198f99087a11047c98dbd02ca0a0c030465b873a41ca22ec65b08b922be01b90fa914f116c80b453d803a14f2431c25710c52296224910c8e9711243a548a380764352450c6d921f92276368905c913312e450a48918db2402a2e1c6d90b85170636c85c0875f0e741d743b3873a0eca1dac39d07690eb61ce83ac87630e741d84339858e0ce2243c6db090d1ba636a86e88e8b1b5c3a247438dae1d0a1e0c39f078103c601d80f081d300ec07440ef807603ba076c03b01d90eee1cf83ba877f0e7c1df40eb807603aa16ac2c505a90b6616282d880ab00e402a43bd873e0ef2020c03700812206092917490e3205c8a348698896461240bc42f1fc5202640b88088fb7205c3ed4833915e20ca3cac8af0f29202e45788708fa3202c3e847c190161f023dac80b0f6920be45b882e908f21a442347c390d21f0a439c89d10e51f7644e87dc90df22f4450486b917a22ea432c8bd10dd200e45e88028fbf23143ef47c5918a1f122c0c8650b01217643288cc90a32264428484f914e2202422c8a7109d20a6453882888b322d422c47fb916a1fea009c8b5002520de45a8890906b22d442e4689914a1a22419c8a30d111606435858088b3211422c43f7906a0fda418c83307ed20be41883f68ffb20dc1fb47fb905e0fda178c7fd05e11fe63fd82f08f2b1fe417840138f2a004a866c41b233942fe36e90e0a17b1e3487450b78dc242f2859c6e1217d42c622f90f8a1171b7c8455089866642da82fc77d2161414e36f9052a0ab1b7482a47e38dba1f8a82bc6e120ad404e370905e87970e941e547538dbe1d4a3a6c6df0e9911861d384608de71b7437946ef8dba1bba376c6dd0dd9) (ReplayFast.packedGroup 6 0xff47bb8f970b1e107c271808b004a11bc1e081111cf204043d3824904ba08d478385972326208444683ed1f3611dc27ac66907322a5c0298af687db107c38a86368783163c7bb846f004a004469187b50c4e0b4c1fe8f97083e0f041fa804504ba3c1c2cb9193103e412c27884f50e2a3e6c45283ec87833ddc012862700720e747cb858f083e1ed40088d23008a213412e8f070b2e464c4108819111a0f043fd462785a60ffc1fe8f770b1e138c3da80111a463e5c08381270262010c73c8e25099601ec23786890c4e18a48cf88a3066e3e4c1229165114a07247838f9b0e6e165c38a8ae715be1b342da462988de009420f87bd204641ac42991930c4a13d2313c46f004a107c314862709ea21648c946899f2e1ed42c78f7705a6041c0088d230086049c73c81311c4a01ec265803907fa0e7420f87a50d121fec3e08887114646747c988a51f354386012807b0996107c142919504863c1c19b859701de185e8a69192878346741e04459a3260ec471283cd22610b4e3da90e11eee0e747cb858f083e1ed40088d23189a314401c9075008e01247128107024e0974012846f1cf23c1c265807b0b2e464c40c881f20461fec83f904b233e228c07586150c2e026c8ba84f506a23e4c169871506763e6c4028747106615042408458a36b096481951b39032132c3fd51b1a2d6187a8d7c54709e1467620f87150c69220e81883bc8f6b220c6de80111a461ed4083911b80b623d61fc80468f6b220c6de80111a46298c7c2839f1f2e3e64309919d0f6a3ddc88d800311ea0974783859707a2433288dcf971f32184c8a38f91110636f40088d2314c63e141cf919d0f6a3ddc8d5841f223546ae26584c51cf221a47c947b5910636f40088d2314c63e141cf8f97228e3e4420f8f990c26049c0988e791c4a00ec265807b10721fec3da8819234b214c7bb802508de025c27884b7075d46768a38f910022348c7cb8f990c2609247bb80450f4b00446918127026239e4712803b004a1e928a3c01120f2348a889c85309e1220e7cb8f990b1e107c01c86130022348c8898883020e1e9c7bb804707fa451c73c907b1c4a009412e919ca28f0e7420f84cb02221fec712888701b618cc82785971f2a3c1c868c22b0059220e44191131f323e5c2c7841f0c2600446918f77228e39e486880831c4a009488a919d9e0e165c836c63320da464a8a3cf77073a3e6420f80390c26132c88dc7fb110e18cc2cb8f07222b097402248839f2e3e642c788831e76444c0088d23024e39e40988e2504e23ddc1ce807b0996107c01c8613105e20e43fd88930f82221c328919f114618d437f83530e2a0cec8d18744a2273e642c78f970c262132839c2590f4d220e7cb86130b1e0044691884d11063f8e12c8044910700446918f97083e00e430981271cf2132c7bb839d0ff6221c82788831f2923362cb8f0691073e5c20f8882916b451c0dd484d8072004469182491eee1e9c02281310f4a009471247a7820e01123d2c39d1f2e107c0088d23024e04c473c8e25099611bc3fd881910a6464c31684f48d133ddc1ce8839099639e409380448b1f004469190791f2113ce114802c87db151c7c941fd824a41ea0abc281061503761e6803080ff11a41da401180fe36f4008842d10360044216807f20e5021e401880e80233e5c03f8dbd01ba021c7c88423007a313c62983ed028605940ac8f931cf2131408980110f3e22f40208e25003e055c7838f3b01b600b40fe822921fd037612780dd1e7500460438f9102263e5c211803d006e408c00880ed0c260cdc7cc8295089a444c86a43ed80fe36f40438f911f2e108c01b88b71e76093c1f691a11c4a016c06d844b089a111c02c802f005a3e4c7cc8f8504da1314309839f0ffa226c32785bd0c163e521f6cf97010e3e4403f8dbd07da45c47cc43c187823e6a1f6c79f1b7a108c01b861300b6112c2238f931f0a13147f14157803e445206ec2511e0e218c426407f810e3e447cb807f07e211047cc8a1501ba108c1f686351116223c835912f2342389406d802f079a3ddc0108469075d01fe03f8a1481ab070400d407f9f2e035406e8423119a01fc0438f912342389406d8c4f18a6055c21191a11c4a036c020801f0d1101fe0438f970f4e1e7c3d29041209613cc712807f1429056e26580ec80ff036c7c88c4f18a601fc0abc1131cf2056c0ab90a280ff050c81380db204603742118037116a0fd430886150c2e0a148ca8f07003e01fc73c8125010602c433684631f361c5427a407f989a314407680eb001e002403f8055069e00b419d820b045e20140ea8f950b1e20ca279c79f0f4a412c7cb80871f22285421180dd0236050c01b88b507ea14f473c815d09e523367cb80d5010e233450a842301ba3e448d08e2501b619b48ce8107223615cc0db519d884646728d1c8091195468608d801d0081037612780dd1e7523364668a14a32711bc1da48cd81aa021c4668f96a28f0e347cd48cd9f22108c06e91470c220a148ca8f070f4e22341f688cd0c6d13ce7c983ed0a8e13ca8bac5452359451e3d3888d0c6a0fb638a866d1f350f0626184c5114a3e4a06ac0871f223e5c7cc80d5142a313c62983c10226046c73c8e2502b6055c1f650a3a02e00b21e0d0a30c26108c01b88b5110e0f048a350e984ae07b245ac1430022))) (q (q (ReplayFast.packedGroup 6 0x10948ba40999a463ddc20e8021079a3e54008809911463c1c2ca83b110421e5c50280db005a231610588c4a36f02bc05886d105c128167bb8f9108d20f346918021083a3c1c2ca83b1104644bc40f904b20fe004c712847702364684534808d1f262814066802b013a073451a4a05802600b4502860514d61b9c25c8f9b0ade299a451c01104ca089488680db01c2070c8d740999a463ddc20e8021079a3e54008809901b644340168f07041616541d888210f2e231204ccdbd1a463ddc010841d07ca0e941e68f950022389423683af1032408c04c904709a2135c7c98e7900f6043c45151af83d607b42d582e28133348c20e8021079a11b41d7881f10a241fc41087970022110c7c980991e0e1654462820b005a03348c586731f35462e373855109812316339918a813300441328225221a0334462801500ee07ac1688098a34b120c1de519d8a8a15c425e86e71f35465e14a8246a2fb20bc42f51758c8a1cb433e514789ae39e2891c4390f69137e26f83410205438619486f0a0df00540f6506d89aa135c8b550518c36096c1204af9852a286a452c72f0e4e291c8be86a887db043c1f640138022004c426c42904c2012240dc4191149004e009881b1b79004e6918f77083a0084009810700821e8c8358af9109a313c827c447204b0f1c82883c49037348c50a8f771a46008420e8013020e01043d1906b109a0044504881a95f7111c02e4af99f0a3ddc6918021083a004c08380410f4641ac57b802f0026041c6918f770042107402087a320d6213257bc0db1c4a0f44573c46d075d2b7e1e988b4952f06840b1815f2145282601783df01b62822426c3cd075e11a44264a09a32e0eba45ac5950761229623783ae91170c94171484d88da38940998f908ea70d9c38587528b4716942d148318b06173a415c76f0e690fce22d848c80270044124906f002503de33885b280a31efc1fb4013849200446278c531a46004c6de8f7700421074028861b1436070c14a8291051a09147cc815b005e00b41e6820b045608a47ca90ff00b6298c1fc84011f0a006c2de80f70cb645ac2c587070c8901460098dbd1a4609240088f0704963cec30d8283048609040e4805900ba05641a183f90d1a1c1c33880508027348c00980110cce28521e0c15b0059004e69183f31e0e092c79d82490022206c0098f0683af1314278415b81c240920abc4890195023626291ae80a316cc3224013989e314c0ab82b71eee348c010841d1f3220ac7c2859507be0ec440c902307823e44083881f20962084820906b18a6313c0ab822d043e082c2eb80110c3611041218241066e00540df85b103ae0b440098051024a036c0598e7908c6132c27880ed0a8a15740a188b480a33e447cc8d231eee10741ce8037189e314c712813f08de03d41a0833f06160364065848908ee3e4c3a98af915f61314324883080270cdc81183c11f22348c7bb8021073a00dc083805100a6004c046812502b639e2046cf911eee313c6298e25027e11bc04680f5067e0c2c06c847714110f061d28107002204cc0948e251cf201ec45183c082af00b40d680e101b20b0c13f81569057110400880290f6a206e3388f948f6b16541e987b48f7b40c440c43f3809e0924008861b1436070c122836307e6089410e829887e707b40f585ab07e51ed61d885bd103240c41df47b186c645aa313c52108b31ee4415443f815a0b8a1f3c6c90e690f067c9807f89a2110c823401180fe10b421f80111a460f047bb91471f2201fc1f883e71f2e11047cc91151e0e189c013859708b21ec230bc6170e191ec68ce904f1f3619a47ca462984c6011222cc88b20d61162313c24900890f0603f842d078210fe6de881b224601fa1e0c0111a46049c73c81311c4a01ec08391471f2201fc1f783e70782050c31387bd20461ec483591a4878301fc0088d23026238948a38f9107e20f9c7cb8f77078210fc2c585970b223c1c7ca825d038608ac0f6443f804a41b21e0cf7700fe11047cc861d087e3e4c0088d23024e39e40988e2500f6041c8a38f91085a0fbc1f38f970492438479d824d1e0e4594024833722f20ff4077853f2046214c8ba407f9f2e0f046de807f0c263e64169c44d225901fe8a38f911f2e004469183c11b7a18a47bb841b073a0b4c0b28f9302b239e4266803b106241ac022825d1e0e009c2cb807e8e1b01ec08880ea8c530b4c1e08dbd02ca3e4c0ac8e79099a00ec0088d2302863e5c08381350262189c7c88e250f82107c31446898e1a0d0a2c7c0c500350f062c78f97083e004469186891eee0114124825904ba3cec78380270b2e116441083c12082002c01481d5207a3e141058f950f4b0f8c01843c18022348c3448f771f2e0b4c0a1858f0782011412e8f070b2e009c12c8f3b0492011c1fd839d083e00e441088192082409c81187fb00aa184c152826d1f32075400781bf223a0cdc0788e7901f2006a344c2d30b1e0f047cb841f0072050c0088d23020e04c43138e250f8218a67bb839d0c5220e2313c107024e04c473c8e2507db01ec07543c18996131473c815d1f250b4e3da82d307f20f048ab8dbc87833ddc7cb858f083e0044691862707823894344824904ba3c1c013859701b606d40db8469076a208444683ed0f223e6a344c6270022011469143c18022348c3da862705a6) (ReplayFast.packedGroup 6 0x45460348f3aa08309640244d2388d2454a530c597230d05be69180111d6e41046de816f088e45420b7cd23208236f40088eb7189e314c0b781070216046408a8e791f223894041873b02d205b453091cb22272c8480b915494c3348c0088eb702de0454712810b1cf2020c8208dbd189e314c20091cc82df05bc691801122a23ada0b7cd2302de10747bb416fa08236f420091131a46004475b8c4f18a6473c8208dbd089646f47bb90411b7a112c7c9840322263e1469180111d6e05bc73c812d20f605a424883d10aa6120c5388a610af20f9403786751e7505be8208dbd089a3e642258f93073e348c0b7801f00223adc8e88f9523363e5c33891caa337348c0b7801f04a2466c8978040a3a32b7c89188190012408c8a351cf8106473600d81c723960a0c02c91c782d205b480b91c3a2aa0c2a8dec0110aea3e147c984831d6e154c73c813d029229c451591ab81921242889cd2300223adc8899151a2a2472a8c3c6130c654546820903b1b79444e8208dbd08963e4c7128f851a4605bc00f80111d6e3ddc20e83d101a211b42a984830e130ebc38484bea04b08848c3428b8996451c2a69023222505be6918c53189e41046de8f072386111c0b791ab1e7600440378eb682df41046de91c3088e313c71290251a46004475b8115003a471c8208dbd2386111c1d283cd07c646f47bb807701a211b420e801b075e207c037885114c6017479d816f05163e4c2d8855322a20f2a8e3d0411b7a470c2238f071a46004475b8c4f18a6471c8d591cb80de3cea8e4c43d0ff546ae8d5910ca38f348c0088eb71cf2042c8208dbd2386111c6278e2500f640948decd23003a004475b83cd2379470e78390411b7a348c0088eb7189e314c7c2806f1e7640ac88683cd2386037c06b8b21085a10042258f930aa6120c4308e790106006c0e0830b02da0a2402c4861821613340a4852110be21843dd882901d600241de4b2180b62c8402e51c58f82451a8e1cd2300223adc0378f3b1a463ddc20e80111d6e389408a801d221a033481583cd044a11b41d7881f104641fc897809d00820b441249134a3830f9481551bf864e0b8a8decf77083a420623688c521020eba8bad175008145ce1469172a357016c02e80df01ae2c861b48b20a33741046de8d23006e10b4225844d1f263e6426686131071075e2a681d6a31b04b40418102a317078400d51478292133407550e98872466a870c16d23194106691801100c63ada50ac7f50fa6085a462c46d01a2025a2e2c1c321d109a6120824503fe0d8c14c4057888a1712009c42904d20132008c0110026015c0ecc42904c2012a02bc8c503b236f450a80e100ae313c629822102b643fc805c29100b12bde1e88f84918b23140184a15918a00ba504c6c521c114f60a7853c918b015c691801300220f341f18f771f0a008420e81d91b7a46e47c984370906231406680db15ee389440c881f08da40c483f8851097e0ef42a285470aa200247c88f9b012e1094396810f228e1432462c057117b182c01641d99a46015c00880650ce23cea02bcd23189e314c7ca88c503b2036c0708e25203600747cc8a151e76015c783824b041a3ddc20e83df0b2a22f432d8a630b7a3e1202bcc53189e23140ec80e120363e6469180db1c4a00748dc8f9300ae3e540188f77043a10741ef8a0921fe206453190311f0a297e24191ba942b076406d80571f2a348c0098f7707be297c7ca81d900ae23148dc8c53189e03847bb83df019a036c712846d1f2640ac78385951a46007420e83b1103e21448c58f9b071a004c018821f0ae243fc0dc48bd82b222f473c48c59a4636f44628a1494bf3ddc712846d1f2211dc08d8a5e918b3ddc7ca900b1e0e16540ec80db1a46107401083df1c4a11b41d788210f2e015c00888c50061402e6918dbd00ae40ac50a45ed815e1b4405841d980ae00ba04cc7070685015e69180130132015c7c891b91f263ddc0ec80db1c4a0f9423b811b08de151c53181a914cd07666918f770042015c7c884210bda3cec04c83cd1f2a004c6278c5323563894016820b20163c1c1258595076220844119041225e076402082d1022602bc0418e78a01708a410e90ff201546ae01080132356108408d846f075e206440f9023209613c42a281b7028605643868e78a37305948cec44b00b5406e2268297117743fc02d405781320f346918f770042107402b80db1c4a0f942368a63075e050c0b2815910323e4c73c9023099a0fb202bcd231eee107401085ed1e7602641e68f95002600446278c5311763c1c125820d0b2a0ec44108819104641043cb9023225e40f40ec8041001e06fc168861b2016050c0b281591f2639e4266810f01e2389419b80af048e015c1f290b1079616e42f7500b94c60f9245dc8bb005928160e3801a9177087411490ff00b206d40db835d0ae20e422f6c0991f2a004c0088c4f18a61dac8dc8a050132314c627801100261dac8dc8f071a46389400e83cd1f2a3ddc20e85950762208440c881f0f2e408c83f88510bda406c45d8e79019a01ec087900a8bdb3ddc1e68f950ae20f947cd846d088e1b9c8ce85ed090216e41e548bb8026313c629901b036e39e40a1816511760fb28ddc4390b7a0eea8dcc265044a443407083e5235e298c0e090fe8133348c6de8099142945d686383b09147)) (q (ReplayFast.packedGroup 6 0x91241cc26300991ff62b0845289cb114c272862e809704bc02547d18fb21fba3d9d1bd20f51c5e10887170b351eb609484d70a111c5e43287d48c2f102c28445bfa1560dda1fbc3f7209613ba2c6c12902ba06e22c0c7fb107513de3e8888e89b720ec229416f886a05ba264c45302e320a441f416f885e10c42198eb51f1a3ce46dd8f8902ca406209bc071001d02760138595207a410c1d8407d88860f1a008c4db02f9003e0b7800f020e004475b8047008a0fec1fe84271f22045c0868e251cf2020c03e40558d9e0272021c61d232d003e0b78c4f18a6003c0218055008e01141fc83fb08523ddc124805d03ae3e5c1ce8137005e00b40a38f07004e165c14a8f990c260f348664137808605bc02a800f008e0fe402d814303ae01748338f911eee04dc1fd840f00223adc6278c5301be035c1858d230406214c00d902300ee020c0758e78828f08a410e900901020c2a09bc16f084e3e441fe80550086003c26584c51cf245bc7c94055808605bc00780111d6e313c09b812b1f2239e40b88f93028e3ddc20c8055209d051e0b88f9302de003c09b8f9100223adc7c28f77028e3e5c8388f07004e11a41e88078898f1c1c8b541479eee3e141e88f7702de051c12e8f07004e003c09b8f9102e23e4c0088eb7076b11a403c414782de010c00781371f223ddc20c81711f263e1421b839f025639e4265803b00920ed41fd903b00ba051c79d82951e0e3e64243c24d098d0ed61fc804902dd051e0b7800f026e3e4420f81711f2610dc1cf812b1cf2132c01d804300223adc0e18147003620e403b91c482e305bc00781371f2204ac73c84cb0086004475b8c4f18a6112c0b9805b00ba05c424383a5209e0ed41e6830b1eee11a42af80df083213c40168857045241ac7838027075d121e0b78487109a3e5a243c16f001e04dc7c88f7708323e141cf8c53189e010c0b9844b00b605c48898f3b00ba04ac73c84cb007644942438249052a09747cc8f07098f184c06a8a60890f188c7bb8c53189e010c007816f02e6112c02d817122263cec02e80111d6e01241fd83b50616037c01682290656409478383990b2e0934505819b15990ed610181ff203e00b2145d04303a909c600d80a503e105ae590814b82e2016a0a3c6110c26421414a8f9881ab22343fe404382de004475b85bf081e109c7c88f7700861eb442a80d51f26131469140d58296010c3d690cf02de16fc2148f971eee109c7c883fd07f6103c0078c4f18a6051c73c808320f6040c1b2816b01aa037c1858469003608e40e08f0681ab313c62980b1015e118c11c8f0705b603541854239804e165c1da414780861eb442a816f0b7e3ddc2138f91081e00440a38eb68297010c3d68855001e05bc2df8f77084e3e4420780111d6e04ac73c81478996348a021c00f008639e40b7812b028d010e021816f028f36f40088eb700d2454c0224055879a11a403c80050515010e0b785bf084e3e44265800f1b7a051c7bb840f00223adc021844108763e647c284691a46214c42b902320d603ac00283af079a0f7c8e7404380223adc6de816f0b7e052c02184271f22132c00781471eee0ffc207805504da348c429902301da0cdc121414b82de16fc2138f910996003c6de81471eee103c0088eb7001203ac81188531a45051e0088eb7028e39e40b7812b00223adc0a1814b20f6136c7c9409d83d20b82007cc4f1eee003c1e6809d209e2bda0ebc05b06d201720b9c44b02e6016a04ecdbd00223adc8a887b3001d01f611c801a801f05bc7128f77004a004475b82711f0a003c2df8a63008e050c23687af1cf204bc4348f911f2601e620c81d7075d003e1388f851c4a3ddc012839d02de004475b8c4d18a20fe420784271f2211bc40d84c71042207c83f8851209603442af88c5013a13c427b84bf001e01f403c83f509921ae4240848707960f1442485b907c621bc7ca858d0b0116fe8aa8dbc84e305bc7bb8e2500223adc30b82711b7a21a47c984c71f221596213812f008d131e20c846f1036075e42c81d684e3185c0b78f7704e2103c20c8047025e3e42138cf771c4a05bc0088eb722aa109c2148f911f2e11bc40d881f209609c47cc80691e7619b47cd87150aca13da138c0111d6e05bc8aa84271f223ddc712846f1036207c82581d71f2600a421d881920620ef424083bf204e10a47cb83ff07fa0fe401c8617073a43a42df86130ff6131c26487170a76050c02a82711e7609648cd80448e2f004475b8f771c4a11bc40d881f2096214483f8025189a31442a284f70e2e1c5443788ab01a2130404e91d3862a1ba28cdc14301ea01541368242a2ab004475b915522a1185e0088eb71c4a3ddc73c86171b7a05bc8ea84272336474c02d519b82de012401d8f77073a38940088eb7085a112c2268f931f32451c26687bf23ae0fdc20d919aa3af05bc309919aa3ab05bc7128e7900f63ddc0088f910276206c265804710320fe4811805b028603aa466c5912199185e7128e791eee00940b780111d6e051c0348f3b22aa103c21384291f2204ec7cb84cb0c2e18a446651d382861ebe03d8025118a42043d783e9204603aa8e8c41b075d473e02b8f94a28f01ec8a351cd8e16472e1b3874ca37b0d94081481b804a206a8cdc2611f2d099e1338048a2ab41040b7515384b23cea880d101005d) (q (ReplayFast.packedGroup 6 0x489a926c18b0d31492e40087e8a49307dc10852478d720b5a922c8bd0cf9490e3048532a4831acc16a523f864648f636582e0a4771e0c197903ea473140c2bd5237814e038a91ac0a7027148ce11281eca4631bf486e522f86d61d42916c75b24571be43a25197a32e00b2914c6ff0e89489e37f851b0e891bce36286f2a44b0d7c1c9522386520b8a379c3290de5488619486c505c1487e1d283a71b451de6197877921d5446e0ac8127223548761b4802f0062475488080df03fe0c2a90dc03123aa409290cc6c30b6d1d263a481670a7d485e8b68533006948561008232a42700bc8ea81ff24230cc4185520f88fe48368b6802c917b22f4017520b88121982904c25d00910b7e19382dea40f116c0595205852a19e2288c4130a21480e01490e8a403104c8ffc55b08a547f647a81a100b147ee2b48452a3f30ffc122514b8bfe0e6239dc409003516062c0845289bb09648a541fd810607f426e873b0bda11d405851f78b620f1a8fac5830b9947ce116821f21fe01628f8c32505bd47be10e81c103d547b604080d7016547ae18a82d8a3d310cc208881b21da1ff28f3c31d041d478e16383510ffd47860fc91d98afe170a8b1c25f22c5452e02483f9207544b6265810d01d543be20e8021075d4356212840b0c72143a865c1c3047d415e2f990569fd705945314e1989a2411a6f5c4d1088614e26efd14b04d537563e882d88fef15fc3fb4db5888e0f126d2c32d0725368e061848e877b10ec1de4bd180821e8c8358ae696ff13f43648730943b14c41b687508c3f187c6cd8da30b22369230fc61f0b2a165c6f5461f9baa164c6e9407d891e01f4246453d8daa0c8405c879489f70704203801a89ab106c2088d508687432c02042e5a3b2344204ec09d0f0e287404e872b05ca13ec0dc42e589ae134434491e10c3e0a54060817e813b41e404e428f81560b9204ec665013a135c26a8db50cda28745bf838517a214f486a828f01b60d0c0ad4d9f83f609ea5e8c341026a2f426bbd1790cc118de05f801a8c6318c41f5863697a3027450e84d509ae0d043368db5035a2dfe7f5866521a91bae3758b7f00da2e8a375c06500e62f4229ec6930596187c14a828520f2134a27ac5ad04be16ca04ec09d143a0cd433486f289a7455c8f1409d943a134c26a84d709a2100c349868f0e561b0c37583410cca041c0998135034244b43368b350d361b74261840b080603648f4808921aa43bc8bc916b04d6198418082410ba206fc1e283cd013a35dc27a8a230a7a38646d985911b5113d667b8c971a1e479c23684f4813b2d246ef806500e6108c6cf8dcd013a37728f4c28f0526056a877c40721dd479e2cb85931a713d763df88409b6b45e479d8792943b100c50e8135225a36d47ae51e5883616441ee83b09ebb100c50e8135225a19b47ae51759a56019c6e24f5d801e3434737c0671b4d386629e8d971b5a36cc6d4801f082e0f748ba453d80ce38647ae8e6f0a7a3d2a8f1cc2f1782019c5c65157a2ae01940398bce9b6b36d46ef5157974201b45be50f19a6601b464d4ddf993236f6036800e9b6b01940398dbc91331b8c36e88989673031c00d461f9672187a50eca1d0cca455a078c07b01e12ce620584030dc21b7c3304a1d89ae06dc3448a1c85cb1b441724a1d943a00b426884d7036e43c420582450486070c0e382850cd208ca59acb351a36329c0368d50966b2cd47b080671b692cd603980651bbd288e1288ef2943f3d0c1258f0e943b06dc0de84d709a20ff42038385071a011c0bf80c50036070c332826a942334142cb8d66941f01b468c4a0d941a353c2088d38941b107420b8fc2896f12dc5068a1d141e127c5084a1d894e128459c4a0d896e2cc450684b9166912de51184b7143a12d450f44b7897612dc5ae4a23893a128c2528a22a3c30c141b4861ea3bf01946e651dd9b82476e0368f3ea3a710c42a78452969b009481e4b49849e093467c4a478d66474a50bc801117114f620e853c8c3f447430f82cd148d226650b88991692128424d8b5096932d342568b5c913312cc44c84a7169147662418d16a2af135c20182950f56455c344907921a9475e30984330ff514462628431105d142e1e18660877f00a41df43418a160ff4288433f867e0d043a651d5818200ba8e7c70701e94716017803103fe40da8dec7410a45466e213904085db108c1768040a32f059c0b09016a2df04a439d515589060ef601483bca2a70adc120470d89961c328a8c61b04894496235808c90b71f0442d50cd8f3e010284ac3af10b213c21c3c0db07020e1c8db80812145410e0ac805aa07b10441d75027805e00c4060901691eb23d402e4f93862e3e4a133c42904cd4066226805c9f3307e42ee82149f2f07ac0f685fd113d3e5600d910304060c2a7c9c217212a0df2382c7030e0a10321abc3570e853e462ec889080af0f8c02b4f89884e04d42844f858c3a46527bbc6ff21b93cee1ad916a9e0f06c41c94eb78df21d0a73cc6b70632430a712c77106d619748454c53869a0de2628c68d0d2214b424683030e9d313e32a87508d330d2c1bc43438d161a6423d40f581ea0d0a31fc63f0a021cda626c43108a6431428f4af78e021d3a503c4d108921032442c7c11109231615b81ec911f1524229482d8b7a17bc3cb882c90c7218c50348498e0e) (ReplayFast.packedGroup 6 0x393623684691c9a419c80052a3a1c234ba950d0ed20914a7e3098faaa53b20f4867929b969a4124658527d804e083432d4fd99fb2474a93cd0ed23a5456e434825d222a0124213813a9fb320f48678b4c9dab10c42ab84529a37456c8704c8387c631d61d29103209d0b6e11482da98e700540f54bfd80ea338a5fdc07519dd0e862239292801b003437086e3079a0f241d083d118e9121e4468a6105a6320a1d0c6e30dc20f341e483cf17fa01d4616430799e201d468d400d801a0c1c88183a507a231ca183c3cf03aa30ac03a8bfa83ab0e94881404b884e012a006c3db1daa0c1c1e683d1001904be1ce8486801b0e747aa8d411fbe00c493c92970836082c115842d0896113478e8fdb1fc20934530861303aa221c0068e8b074204ba27bd19310750756013859714c213dc0ea45219d1620ea16dc2db03d505260a484cd0a41014601d84cd00a2451a76ac3cd088e4a5a745c03b24f90c1e1e6929b07f21004223844b1daa4a640189279005e0124198825d238a08cc02c83070602071c0bc80f3003504be745812f1fb13b561ee8ed500ea3d6294dc3cd252d03e61b280f902f14a666a783d31a814a5e02d921d00b920de41b8886a31b135c8c643a190e20e847ed529588da3912920c141248204f2746ce630b2a3a32949c6e10dc60f2a86ac42521aa19126faceb9023637d2948c433251f159c229528d85124a2e0b18058a513478401a514d903645343865287886610c47fe4feb95f60a241438feb088e47841f183c7078a00d4370869b0d4e056a5f1c46908da2f8a863c81b1f5f431c7d74ed9886610bc76c52859dc6046c6ff5229a3c22bec144828714c6111c1d291d7005a440c06f911324521b841e551e1845a08bc57d8289050e298c22383a50f56440c91483cb0dc216c48f04ed587ba0f3c76a528387ca00c2940c43308a549fe218927d899a1fea93dc1f3056e01720b5c44b02d503b6266814901d949ae30d8283048549a616782cb02051ec612287b10481130637384c0a4cb112c0b2805ea4bf00640f55253891e150a920c083020948b636782e0a4531b8c064830aa3d7210c2294ae98b7a1d0457440e9821e03a2412c43d104947862c79016969b11b45a651d781ae00b28d0c0c101c50a2e013828a83fb04940fe5081804a4202430c43710c1467e35a9252a32710548eb515588661ff2891c02722451ebe08487ae914f1b8c45348578836215a046c419011905ee18a817a8e9315bc3a4443b88764552511c24f144502762b8809c9e0f0c8c7834a61883629828b1c02523251ed612f87b4a23f0d7c92f50e9862a4902864c34d24590efe21d83bea1630d4c91450898bba47827d8c6b323d5135620e84d48c7f1e1431f4239883608e27bbc3531eed3ebe21091a09f5b04448cf48a18bba22827d5c41b22d20ec27cdc61b22c51e063c090be851f0c9c1474f8f8d9643d27c1c0c321913d1e37190b09e271b048444ec387a643a2741c067001d01fe1d2807e8253135c094850c9c5f13142904dc98d9e16b2697c12d223d317e083804694c309345304adf882210cc56f8c5da1da114a42fc553090610dc290485788da08e23dac22b0386169e2d381ec87db00247cd4147866a1bc2004c1471a5e105c42b8ec300e6019c7a38dc90f5646e47d88fab08663e0c1ce881d1f1e00247d6854f090622dc3d58fb1028e34bc01b814302b23a0c266852110be20bc30986711f5d00260a38d2f00ce37240398f470f563ec42eb8f830866215c76191b91f56105c7c7828300b2050c0ac8e83099a00248e08f128013051c69780210f563ec462f8c5d15be1ed440c8009204603ac1f681070ed638ba909c5bd0cb53e9614191f290af051c0388d2e828f3e0c7cd81471c5e00949348e8300f6484c1e6841110ae042484048578822051c71792691d06484c1e6926b1f4a132c40d846f0222207c825855b09e1051e7c192691d06419c7d284cb24260f3420c8469001e156c42b84f1020e04349328ec3028e372441e91b923a63eaa42bd213079a215c825906b10820ebc1d680271e2641c47d785911f5a0f8c7c7842f08a5348e20c8d22828f433c90983cd18be3174761926b1f4a3e0c40d8e2f01b641d409883f907f610a493280451f5e3724824802d03ae051c7895213a4263b0c93d8dc900d63e6a93dd2131d8600c400780751e8e1eac133822f0ced49e602388f507f249d690e805aa427317c62e927524ca011c6e483f9006223d402d81d7242549d683c8fa5001e156c20992691d06132c93a8107026238bc23584f110ae41ac40d8f829ebb3d748a352759f3631741ea83e11f1e3eb482780311b9208bc0368f46a4d349d46e49269024e49e47615269a4ea49a293cc06b001d49de1e79048a4eb446c761800f09ba01d47a3408d88d20232939c0a1003513e627c840ca4e31e7445c871aa4df103489ec3a72279451e0849146a4db1874121526ba0f23b0a934d2651b91499e36186ec8d1314c43a740fb81f61a22145c28b07614996007806d008a09647a3526388b6122a8e4c4c5239123361ce88cca4c30f5c874525f834e36923a1c3530dfe0cec8d1874282f749040bd8a46a4bb020c07e51a5886e469292dc0c301c53e161428f84a4b31bf438d52578d760b5a92ac6d1015646fa929c62d0e31494635785e7249f0c7c374522786a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc5ce4ed9a2e6016274ec41107422e7c5c187af17513a6600084f3203619e270bc3a5088e2bec531816321fe3e541038f470795317e2798e9d005a0e9422383a1043a440c45d44f381c213ca5d2c41117122e9c62f8ba49a3707fc1194c5fa09215242188c5c98870d741c84c0f9a06303c6b14c41a34e036c10e82291d3a43fc5314c3f8f220e5261bc3610ea130b6095804489ef120c27b4c11890213da606c4cd0a45027e01d809e9107184c31a44ef84ba4422243c3f5219e21541d6862509dd0a5601d927e801b21bc43c88a0800300340008295174632046188c41183a41242438820852b00041d086df0dc600342088883181a30fc5f88c2d085e0a5462186131882304482480270b2e41ac7d5883f04923b542298049186e15141fc83fd0a71310634a8c5e981b1a54620829500ea30343098f5b17da317e12e911500920fe41ff805b01ea4592620c0751811220e0008b8700ea2e3a14ac44d0dbe1b8414a861d0cc1031612e81c30092445c1fc83fb03ae016c02e801b018a220a605c3a507c9220e68d8883188200b2000c001001d148601d84cd22fa052227bc0d1254d0c1e03d8109210105ce7458cd4800b0014811912c812f109c9044001801a400418380010a42025c752409f8996464a04bc52108220e7404f82d31db24ac40668eff012e13dc74b8e9b1d4205cc70b84830a9e474c309856501ae20f42ba8e990922276428844f7882241247ad906b0c2620fc8e98eea812f0334208839d089621a40a5805b0286025c83380df09ee3d6c3098c0b22e513de7508e511d3200ec2ad84cb01d713dc2294097812e41247ad881907ea184c8118e5d1c06453403d80eb1dc9025e7288df1004a2d34236914d00f6207c74c907f084e317c04b4eff9db210441ce88f500ba0164083844b01823bfc0719067025605cc8248f5b103e184c8258eeb011a3b9277fc0c1019a104417a80df02f2159470b90491eb6207c309904b1dd63b948928e029c2f104474b8e9b0f5e37c2607c6131eb505ce74d8ea11ca202fe3098e8b1076474a04fce9d181e05cc04f802b188209740e18e17009207b40f580bf07f6462a0b9c44b02e51ebe2a787ae9d87208444686309d3b00bc86883e49cdb165c1454e178522385a70fc5970b223a72468cc5d2091220e0ff82291a351ebe24192a68a434ac403a8411073a220c3d78eff1cda3db416985211c3e3b0c41e883b01be433c8248efd1dee402c77d8f030256020c26280d7090623d47ca919309222342290c4270aca012412485209d8710448048e1e9cdb39b40608f6700b539b61158c0f0522385c620c3272255303e02e8405226d1ebe03a92b1089621a40a5805b00ba050c7368295181e48743d74c0fa20a303c6208049004e165c3098ec2a033165c94f47af882215a43d7842f08a6402641e90cf20922d347024e6d889601740b9c14b02e6456c06f8e17851a346e185825d10951ebe73687af1c2d220e1f28883013e471480c8678813f00c41988d1b07f2100402380492012027c05f80e29a3700c410e81d700b647540bc8d1b2201220e018844b00ba220c8e252b1805e4abe45e83e4a54b133442f4085810a006a805ceff1dfa3bdc72f85571daa120c41d883502913db60eb83f9089a0124124852102da402a7b3c3f924113d6e0138597049a3eaa7abc2c9059a07ba290c411073a148482480270b2e41ac7d5883f0c263b547b745219dfa3c0c72f8ed50c26148277fc42f08623d5a73ac5970b223bfa70fc4531daa301e2b18f649107308c957484ba20a01221dac1e323e106460eb817900b5000675f800d20020c1c60384111cea01d47ad8f6d085e155c000822b1e02009c241884b0322034470f9067076a3d9a425d2a7254a1c22000c02d019a120c9538e1f20ce3d9c23484bf0e12212c0008882a54f00942368708a54b387c23490671ecd346e68d812b220a011a73acc07089621a40b9814b00b601740a18075187a39d4812802d0f5e487470f4c07a54e19e4603844d254903ae075842718bd4abe225817302962ff2956c02711694a9e33c844d00ea30f4952c3e5252d224e1fd8048860f224c183527d81ae020405851fb820e13c25fec229043a0c2a449d001082200345fe8d1119c210bc4498cf7209241ac827c83f23f5224e8278893045640045fe8d11085e33845c68411001a43442b48453107a433c5a68cb323ae487606f9172a09f224c115900117fa34442178ce1171a1044006839d21a2017402c80c10896113468b82e51a3a155c3098453107a20ec86790311d162d341dd8ccd196616e40b680df254d3b0e1248faa99cf2d346624bfb8c263a2a44ac0c10615224e5fd8d19200234442178ce1001a3b0c136904f1a3a184c2de864f11262254867882919cd413e5c6844d00b60f9490e4ec39a323b0c80c8d1c9d87104402e844b1a2e3b5441e883b219e40c4673d1e500023b0a5fdd001082200349528bfb0b22413c03a8ce719be49f414a85bd19e5413e0068bfb0b22104403a8ce719be49f42de904ea557006c0409172a553035c04080caa54f420c18552a5a0021044006807519ce33bc2178591240a09b414a8cf30c2616f43278893112a43944279187055617ba902c1c301f3017420084050896006c1238059018a03e2827d01919e54006223805d074a440c82783e32409) (ReplayFast.packedGroup 6 0x9443aa80cf0c5a46e4117928d234e1d447858f111e12094412480cf0e8210f414182c30356016221ec55116de00fc53d85051c0e11b45aa42ed85da383a1fbc43d07ed391644f81ee9c430f6c00740cf819e003a702c6cf237d033e1ed80ce8a97089c3d243f78e2a184c20e8037073a152c26291c907ee221c1d5862e98f746cc40d4bdf89120f2a140c1c304ae48ca067ce8317be0a040678021083a370c2c883b120d620fc1f68f851b8e4a44007462f8c2618ba5efce8317bd31e62cb85911e192f7e0078021083a188c140861f076241ac41f8821111a033c5ed8633159b159c00446338c660fc42294ac98bfe4642140ce830501282e12b824490af28240f743df8b2e3b0c8244281850208bc0678181083a1e9414d8d79001e0fb42e4856702de3172140c22f234d09ce835883f2521033e33a8281019e09441ef83cd20560f6c79340cf850219d45ef83df0cda0e343aa83cd083a033c06d902b1c0a019c7938ff71c82184c8b48856819f0f340c0829b0c4600d411282bd056e0e647028ac9159a282c1a4831906fa019c4088c7918f63fdc13987952262033c7204dd987b63762702c3db188137861e6902a9bb30f7c1e88fdc97bf19d414083df07b63772308d10302b50a0674182810c222f6e1288d988c23008431182810cea187c3368bde85033a0c3088249044a0e341618bc7178a0a0413f815b221918463368675004218446ee8de11047164494f46118cda0e34010841d1bb247942c888cd104641ac94f83f10c2244bc41f8bd917b601042298257210a0a04083854504fe056c0de4dd98cea370a42dcfe910b639147d7823897bf4a7c6e34ba587b60f446ec488181b6421a42dc4691fd10006000885b1e85196e95685f5a1da4a02000c85b0002107400783db0cb617d444082511c0a2d34835883f00e23a448dc91d31df922061698e7323720f6c20e8021174a2d34835883f11012e9670290191c4117d6733800110b6003c20e85f520d620fc8dc83db1103474c79f45f59cce317c06c84f30396196c00783db10b6000401091e5169a43bc5d28bdf17ba11a48b985f51c35196e00783db10b6000420e8037073a39c4745865b04a246e41698efd1e06184c8e9800310763bec93f88811cbd196e000885b001e39c474583db083a00848dc913101b6469c1058e99074a111c1d08a6315f60f8c88181ff1cea43fc1d8929f064a208c8978041020e02bc7a383cb0b720b4c32d8f729d33000442d800f1ce23a2c06d92af22613a2e739825100e23a42739c3db004201c47488597253e39ca738ce711ccf000400780711ccd39ce1698eb09ce3036c62f4e6790b63a92726cf47240e1232724d2a909161a4422d82e123d93876087870d2199385e27991b9074a0e848818e168beb17d402c485b90b6003a673c56d22513226279901a990f042c75f44378b22107401083d3242505960b28f2502b210dc7458e6285db046c38a82ec990b10dc74541c58752071400d4c418b2e16447934c0f89ae04125fdc6c70b6904be219812e8c4318841204ba786460c2a573c5950515216e03980018002003a386c43d1d1517260128ae689b715b4268874a80030f6c0004007800e216c386412f8c26193a062c81b10b2001a05fc14314c5001e265846f022213c2000c001000e0b4c5d38411073a46e483c911b018a02fc0018e731ede156c04f84da817f3d949438e71017e3da2062d11b237203142e480031f5210cc09744db8866136a062d11b20f246e4208839d250e03142e491d3107a20ec86790491e622fec73240c5a0f246e47fe8c850c263d6c0628f2c974f0b4c88d91b9082217245d38c0f08621524620883d08a531068678469207a009c7874c0f8822401c79984330ab611a4013845317c743b481e4ba7a0f246e42088c89190e3fec9438f2f0a9e009c229883d219e2d3481e92ad1c92118c7269075234e04c493e83f903ae40925d2cc39187638746208f0c911f4a848e947af82b64094016412f825e184c7ad8e668b93031412e81c30d2a01241ff87b0825f132c01d84111f5204bc785400787b6001a0b1c447078e298c2e4816302be40940ad8034800f001c68644878b7a17ba001c4690ab610441ce91d3107a433c243903d000614420fec431111d001e2088001073a46e469587af000e2e9476c8ba7234e44c406d8f671dd608c4110901b21fe303c0fe91d3107a20ec86790491a02332c04f8d08974f104494d92791ed9205e41f91d2800f1ebc6958001237213cc62f80cd01b6036474e84771d3208ac01883e30922001c80d9103174e2f8c5ce84831391001e208839d102e3db48e9883d1076433c8188ce7169a184c65e8cb90a22001c8d24f6d8822355c65f855b1dff317440d47af80021ebc09991a72262036c62f8f671dfe0b3c16480ae9ecf0bec184860b04653bfe00087af01b644c48d3813323723bac118822107c643fc02c81b506ba4094954926324f91ebe695800123721ebc1698411181e4a748e94eeb85a619e276cc3f108623d6c68147af800246e42088c5f019a3a64115803107c61ebc8dc80cd1d3a03642798ed90beb08ac01880d909e643fc0d481a103823b940f785f522e60822772d25505c61b2c1a04e99800246e462f80cd1d3a34ac74c86a70d261a948818b81175611ec2d6846d0b22273a3d7cba71702)) (q (ReplayFast.packedGroup 6 0x4382263c4c70c8903a603d80e88ea7003c721841d0042165403886979dde484c76b428b8ca20024141903b080a016404c8249167a071c076822f001e01c475e40ed8492090c1b284bd058600b419680c10616447c3398c58813340ec2028283232a016422583f9103a002c3288009083a1eac34b820b045a087c117802b202603e40df81c9158e0d0c0768ae701320a2c12d926b0ea619cc0388ea11d2e3a6c5748ea2851710740388e5e81330a0c25e91951e52307412d926b0c8a438404c40ed850612f48ca800901da0a2c56a43438b661b3c36691408517096c9358365050612f4322870700e23014870916a81db002420e80211e4e3fd476e8c7d1fda0a2c12d926b21c23a3419b810b068603b2563c283080a12f48ca844b083a2b1c5738bd117d601c46f84beb8286112c20e807117da3a6c87090fb1ca12f460a18c1d1c163c9487090fb1cc52b1e225841d17a201c40a18dff1dce43ec5634bd1828610747938c7d1fda390414590e121f63a3234bc02d0ca2002481d842d103a002c1f2867118120a0c02c8143080a12f4225841d004203e40e3869701be438433a8c5f00821e7c8bf8835107a2f4422980710ace3bc25e8cedf1d1e3f7c9528fee8d2f207400583e50ce21944004841d00421eac70086751c2204545e8400b8506002c94686970062087c116805902be1edc0ac805d080a09248b5824297cb01640d382c2967b40ec14190f88d2f40e400582ff226246e43288009083a1eac81d8283080a016425e814302b200c480991f30d2e322c5f590fb17c9002e141800a95b3035c0174ad580e23bb2005d0392056194400487ab00ba002c56a800f00ba101425e8e0f00e22fd256ac44b080a2bec0108ad500e20e641248ff91e523f7c7fa82410b2a16f42d88b3c8017002c57d90390ca21eac01890130d2d1e8e40c90312375002e02e844b15f640e481586510012107401087ab15aa1e8c70085c9041601c47fc8f291fbe3fd40058f2915ce3fd256aceed1dbe3a7c7778ee91dae153c56f4ac7980a300c8708e5a8d2f0174225840520561eac12d926b097a383c5638ad70ea61a2c34b86dd15b616cc56c864b15aa17646464c09990201c4604400b8016448a3d1c41d00421e8a72fceed15ce3a7a3d1c11500821e8c83580711e524ab47fa4e4380e23a7a708cedf1dde2dbc7784e019c8601c4700448d8a5e1232707c05904b649ac1b29026915f094430988ae8ca3194440e8dd88f6f1a543db4dfb88060fe485491210a193786060832d01c5321e082813e918b186c8ca81c31189317e6438e808023004408144c18ace1302111c0292245086e111821b0615307e7418c1f1b85308603380631bf5307e3388bdb9d062f6a5e6c0671799212642487b0979b018c76e47358d7e1cd25e5cbcb179a1aa260dc40b0a1d0e1e06d910d070d2f6e0048dc488830f8c1e2414f888213340a791bc904b095c1128281038607ac36785ad07521a742c287b11047020c00d4009801e01c441287ab17b6033c010800910463b02004c009019e3af25edc251001e01c40678e9303860bb414180f8801300245d3d02b0bfe0a02176c07105d92d5650486f10d8207ba42dc22f0f4900264128009026e1eac067802110b6165c94f8ec090b7033c7494851940a4a8a412c00f00e2033c176c0671b1100261178251104a1eac81d8f11085a112c0078f0b0cea0bb40044825819e0944749806317b519de2b38c5c8b9348a494144c385920b340f54437a07e1bc4361850e87ef0b245d34165850a4472067c0cf086e0fdc57d81651bb110de067816507ee2bec8e084c3019e0fdc02c815f00ba101457d8165251a1eac20e84bd0aa2082c15e8437048206fc736455195f64a0a261c0cf07ee01640af805d080a2bec0b2928d0f56188c1248251097a10dc161838d0ced10de10590171842306c21b8c1e82cb19d40b283ec897b0b2c166824687ef0a0c06742ffa51a1eac22383a115f64a241e3828705fe056a0b2c1650eaa033c31187ab0ced0f7e8158c5f07ca036470b42ed8e82184c1248021083a155421e883d1086433c44d885d07622094316826d0eda0dbc161416585da059427180cf07be0fdc6f080cf0f560f6c11791a70986216c79543df9fd646e42a842ed897a033c11791a70f5646e40b287150b92431c17683df1c210bb638a8021083a00dc1ce8613253e220c2cb888723920bb22e4c755019e1eac8dc928d0ea20594271822f234e11dc7f588710ae6107412885c91e161574234882f8e822d520b2c1650ca30f3481c455187b60f447ed44c3819e09447f583db07a23c720b2c165097b218c0674165819e1eac0b280cf083a46e47f5822f234e21c426185c90b2e4124410906b111a20fc328904920d620fc40f8851103220d42cb8021083a0f7c7d5843d07ea3f8494a84830aa212f43ab851e8ca33fc42b386328b933cac79a8e110b9210f2261c0cf237221c4010841d253e165c70784c3087a003a261c74100424a7c2cb8613019e107401b839d107a210c41d917f21ca433c417889b0e1a010444191d109861944083871108c609b402e805907f205642878e649c1f3c947078b6fa522172687685c882cb033c4318164887b15542294165819e1eac12880cf004210741ce843d07622064835883f1fd63c44309929105063c740b28058887b) (q (ReplayFast.packedGroup 6 0x20c0968463016a48f42874173886603cc17f84d517da002c0b9904920d620fc81d844b0cea2aa20b9c2ff001634aa079c65b221a05cc314906307f203cc0d0805a82e7196c112910d02e6148c1ef800b0f56354c1d9852519e6036470b92828a4b05cc29183df0f56002c662802505fe35b41d98d6923ca41ac41f841b1daa358c434830719b50ece3d581730a460f7c17f800b1ada106c5d98bb50cb644341d9928d0a4a056a32dc1730a460f7c00587ab09ba3422291c3cd205600c48f0822f0a463c9c1e98f1c8a470f3c1ee8f2087bf13741ef8523221a036470b8225251a46e417f800b09aa4a0c29287a30cb62e0c5c0815a8f472e8c5d0815a8cb72dbc7ec86751ac91496112902b0bf2416a291c3df02e6002c6588cff2372002c68182ff1a0e106c7ec40f38a4603ca1efc4dd07bd03ce3149063084e149483183f9221a016c06081d707f6098c31487ab02f203cc00d81c50b62443481582ff07ca46841e583270d3649ec34885ac8a4b21a409d4523845e00c4016906307f2016c8d0832704c617fc0f943df82e60bfc00584d507be33fc11285250506148a292ccbb19d21e9456f8869060e33521efc28305fe1354005805d08960f7c6578cbf1daa20ec41a852300ba112c65f8caf0aae2bec65c8059028610cc24185250cea1d0466343df85fe135402e844b0866002c1ef417389ba05ca326c44b029517d62b4865a8a472bec3d1417382e61eac0058d2c876733cc66280d10ad20c1c9538cdb090221a45638447088105ce17f84d50a460ecc0b985f520922064309859703960bfc1cc91b900160e743d5881d050621c41f2805902be05642488b330c9a35343868cd48c9b0e7430990491032165c0e58399137a1fec835883f08a6145469345f582e60ecc8dc82ff001635446b08d670bea4ab20b9c3b32372002c1ce87ab1fd621c457186132092206414180590cea056432681731a9919361d9805902b2412440c86132372002c1ce864d0e1a349a571c2ff001635446618b6f0cea35ba1a1c3431759223e6788d6115ca359a34bc02720310ece1d98651889640ea1d9c52300160ecc328881d15bd19460058ae320d620fc3d58ad507be32bc76a8cbe8a47002c1ed83d1103a35021d9c00b0a4633a46a68cbb15be154c1d9452385fe002c2918cbf111e330a291c00b0f562b541efcb4d1fb241ac8278cec8767111c1f18c1107890bfe00582670a460ecc17f9111234e2e2c5c48fa485ff002c29183b307be0bfc208865087bf099c3d58d09176a0f7a328c26719fe2e8c1efd10d044a0994328828717c90bfe33883b30a4646e4133800b05fe0f7c6588d0319fe2d342fac54f0be90ece29183b3097b48a434b91308767148c133800b0f562ba41d98bb517663e921d9c52315d208bc8f091b904ce002c1d984bc916f056445b43b397a2104450683b3197512f6574822f23c20f94005826717a2148c8dc8ae320d620fc141861b097a383c5d191d317510bfe291826700160f3417f8bd095d340ec223867125051f3e14190508c9b33745b78cac8a47148c81d4343804e2e7c5c383431751156687692ac8a47099c00587ab085a111c2258ae917da19c42e48559044a342467f8cdf1a06104476a8673056e210c41d8059113620d40a185228ab32ba433885c9043e08b410584012206099c5f6844b088e10b400587ab0ce60adc02c81430ab2009c3268d531a9e35043a9c595242519360a18aa9107a20ec8678835255a33bc5d68d691abe35ac2ab90e10e8230343a943b39a820ecc6a645239a0a33f466f8d031a1616f42ab87410a4515661f483eb082228346748d531a8235346aa85bd0e8215643e7864c8a4719341fa8522973b0f3c5ce4c0980ba0a245d18ba12225300e02e828917162e248894beda452002c1e6903917a12fae241852097a34a641e783dd1a8d2ba62238ae8967b104420c8d4a95d30a0c33887a380b20f9488043b38b2a009423684830f460eca572d2ad20d620fc76a4ae3804e0ebc956846d19812b1e5638cf295bf33a465d8d411a9a13de2a984f6958f33146b18ac71a912b5621984311ac52b1e2b484f69553114c5548ed50ad63592554ccf5087a33b23dfcd5f1982451c6774753804e334c66c8cc919b6335c66a83438aae2b7a074cae3155217845724099821e39ea005c0990686469c91480e900151946946910d0986056a263c0cd097d0d0e26380992372002c3288009083a1eac3a98ac715aa1efc1a14ae782be385a56acff91c9e400c8038b4d10b244923dfc6510012131c20e800f0cea1efa563ce2d02363e823dfce2d16de0fb23a9c00b0686026411784c7005a40ec14180590cea06a40d08dfb21521a7c346847a8d2f03a48d344c7801619c41a1c81d07c90a2e1c68571037907268eb91c281db369401640e9845e0f9204cc00b0ca200243d5903b050620741fc840500b2465404c8249167a071c0e480ed041608b4117802b01d20d0c09b82830492090c1b29195001210740108ac71d7a131c74f85950d2d03a63288009050640ec202844b00b202641248b3d038e03b4116820b232a10b440e87ab05161d4c00780710506092412183370286465420e8ac715aa39446f88e9b01d21efc420843d0ce63a8a56ac41d00421654956881920462b540748e03242637e256ace5924263972563c4bd17ea) (ReplayFast.packedGroup 6 0x1a8434982cd0d4e0b2c5dc807116fa099c21181d517ae2ef45e58bc9079e121c12491f90091121e1668697236a2f6222cc3db17b5108e131830682cb0b34165816488430f6c1ea8c6087bf0b34165825b22a10ece11381ee860f089426142f587b60c1a143cbef050e01c417a8b8c85ff1ae492c42f5984e0a264268000850f2f040358bee82d7108420e8fbe82971f4416a4149879e0022079c41d167903b62098511107a07f2011c3271dc9007e2099154803b0c7c108400b8016218c00582832409002e00587ab003a31c400e800b01da0074005801f237231a463383a118c6306420b802302da31aa011c00b045e469c5f091b918d20e84631839f050619c402c8c6d02b2008c5f4401f803a002c5fc801f01db13745cd401f803a002c0388c66803b002c3d5801d18de007c00e800b0f5620747dd40d18896386200fc01d00161eac00f8e3b01a203b43d5800b1da201c47e2401f8f56002c00e801f01db137469e401f8f56002c00e8f1b076e3f140388ed101da09447eb8671003d03b63d5800b00e23b448dc8fcf082e0a0c02c814302b243ec744401d803a440c200903a8047008c30982511c39007626e801c806f10542098fc8803b007406880372452002c698801d01a200dc00e80d12452002c7629229001601c47d940d181a248a494691a70ed6405c1168a971c910346225814b02d60bd4889403781da0074079800b19a234cc67280d107aa017402c844b028634dc1ef84cd1a72217c3dc88410ce200dc7bf40f3803a020c068805d00b2100450291c681db0074005828300b203e40e391c701da105c1438ec681db0074141805901f2071c8e3903b08961014914800b0f5605248d5836506da0d7c121824904b60a2407980ec8513175c2de83d907ca0bfa079c00b087203cc3098f7e850f3a1420b800b01a201742258fc10906154c43083cd07b240e450640f3801603cc1d9822f0a9e120c00585c9006219d430380710af22d747698b610ebe2c920a4c0d100ba112c02c9229204e05e41f2822f23ad03ce1cf8ec71d0a154c5f540ed88463f02068d229050e0a240e4822f202e0f9456c401f850647cc941401d803a007c14191f30aa1007626e801c806f105476a401d81e600741418afb1a410076079801d006e007c141805902860174225814908b210e40688ced02da0104241854f07d2189a068c05902860174225845902920924243805900ba112c3d581430b7a0edc2b483df197e440406884bd01da00ac51086730af10f7e1eb83de890f0f5c1ef8d608293116421c824919de0a0c02e844b1abe155c02e844b1abe016467784bd090608b410f90e119b21efc0a487c110cd11661248d4f050601742258d4d00b2050c67484bd07b208b410f845921c2133466a43df890e05b217fc03120260af456b416d87ae0bfc02040eda026174c01682f7234101061ec8a5e803b207400e8037003e002c0208cb71a7233946988d3b07ae0a0c02e80590896050c69b8487001601742258d3700b2339425f883d0f76451c668816d02d2405c02c816d04b60b0c33980ec808300740058037003e0a0c1ef804100b2050c02e844b082e002c1eb80711bee3b3c76590fb1cae05a476583e50922153c24186730af22cc21efc00b07bd01060388ec4803b20740058d331d8e38cc00f801d1f660a0c005805d08963f0402c81431f8604541ec8041090f0fa422cc48310be11648dd404180163f0c02084870f3d12f60168de10585121e8188a5e85ff20a440b417387ae121a01bc00b003e00dc0b984bd00160bfa25ec00b04a2347a01bc81d0016007c0b98651082a0f7c01b91870b260bfe17f8cfa806f10542198887111a40c442184bd097e33947628037073e0f5c8c992810b7a14541dd44bf9daa0f5c0388d30897b34dc211c0711d950f7e69c83b380e23b321a1c94d03a225620b9cfc31a663b1c78a8e330b260454457401f89ba007a06fcf5d23a5007e00580df0c260d0c8dc8feb003e34cc69b8d31082a0e7c1ea91d310761c3445b8cd0803f037c005817306864a348dc80df001643f40ad828700b2050c0ac8e230846007a1a1c0f30016347a079c0f3001d0bfe0388e9482e7094478240f3801601c475940df801619c47bf401f9ef643ec73b401d803a32dc0118cfa803b007c00e8e0880a30e7c028400b81e6002c815922907ca2e9c005c4dd01e62fb400587ab01be2ecc5da80f3050601640b987ab0016037c68482ff1ada0a0c02e844b1ac6354c824906b107e106c76a8cf282e72a5c3b540df81be12f407940df85fe13540798bed2452002c06f85c9041605cc67f8d511a9e31046a08027242505ce07980df0b9208b410582ff09aa2fb4914800b02e60d0c5c58b8919fa337c682816b0b7a164468185ef1daa213c41f43438ca203cc5f68697049248a4005834320760a0c07c840500b20b34121836507ca409a0b9c0f301be172411682ff09aa2fb40058d07175e2ec40b5888e81bf0bfc26a80f317da48a4005839d045e00b48eb80cd01be05cc67f8ba3174235446a08c0919d2009c0b58613209210046a688190aa6120c642870919aa11a404188511a9505ce079822f005a037c06691d705fe13545f6922900160e7421981731a0e2e2c5c48cfd19be300c309816b0ad20fe42018d0308a6120c001883f0a4234044228ccb097e)))) (q (q (ReplayFast.packedGroup 6 0x95c1fe840b210a20e41418b97178e018c5fa4119972e315408c8bf4945328a483d445f81b6117a514c40724e51466514851914e2147453d45198a3614645394a29945628a428b8a3096bb01cc0074adf9a2a01b465044fb89f61f86878807323bd13ee6878f4b00ce36a222fc32705c61a2c1ad845f04ae08d412f81e307ee070c018820909f6171e10485c70b964a0a1e1c3c3091d13ee2fc867888bf0d6c19382e30d1a1a2c79d86cf03860b2427d801708bd13ee0d381ad064e0b8c1ad868b07ee1a3479d84fb01fd1f0619382e30d9e48ca2a3c80106a510a61a782a104ee0cec40187e081d710540754079801e04dc68680791d4a08c48dc8e6e846308c411c80791d4a003c8d385468463003c118822b1e8208741148239026e343403c8ea5184a308c20b84291b4e322487f8f4514c605b479c4231826e34340078e6f1e6e1f041e681371a1a003c20b8ef3047208c479c83e31e82153c956906b107e0b4c56f4231876e1f04007823900f23a946128c2307ca08c411090ff00b245cc72485468f8308e400780791d4a44c42a3cb8d1c2510a609b80671a1904de79b80791d4a41e479e81371b4e46e488d82391cd2151c2148e13018a1f041e68b9e885304c45ae42f5903641ac41f81fc826f003c1ed80791d4a41e479e800f086a04dc41e841923fd04de03c8ea5219e206c7099075026210a4022840f219e412412e8ef280f33cdc03c8f3d026e34342b290671cd2384c17a800e80f3003c79b806b1b4e01e41e683cf173f31d479c407988d201c4686806b1b4e00042148047020e287c77980270ac6104c03c90950472132c4348e68971b174c79b441d883a0ec214bc44d052e00bc01881d70b9248425c2c00f170a347c00580671b712e160078b85171a2e7c2178415174e2eb48f2906b107e114c40c90310012188c25e8c99240634b43368acc975b00240128027196a444467c4ba7801e2e145c680090c46338c25e8ba69753338c5d3c06b19312e7e7ba80091a412e361eb83dd1ee92e167be8f8b029234a25c1c28524d90dfe0f1837e970309748b283ff00912df602b8daa96c307fc14c46538aca360213ac65304e9185e1ff861696bb07640004b4d8a061cda5a4c61b04852ba65748ebc964b2c9476646a38a5e46aa270c6a30d3a138259ece1f164a3bb2599c0c1166314c40bc4b2595d23a7c2ca8ece95d316442c98e948e5f17a4393c1d11e1918e639386390e5e49ba444c8890d79285e20d8e6c89b314ec2a084d910cd1c7650b90dc86ff0c9491e437b8e3a1a0439042e786fe0b9c1bd4ae5861e438c6294ae38d6642e45234863881e2d244318d0c95bf4a047a241158232045471340078832001a32dc3190cb50bd620882f48ba70f6c2e947b3873e321235ec415230d031620c80c483fb104c0fe462781061eca292c6bd0c4d0d4e1a98524806f104401b416b882e05aa505c1c31415136e0b384da95b30f6c5a64ad78832458a4a6c0c912992aa61438bfe90a7121c63f40058abe11a420c84cb1a4642540028852881f003c2078f7e952f104c2ad91ac881f0f6c25e8dc508222aa46958a971d7e103c83c8e2d1f4201b42ad8f43018a3a04563c1271fc52a5e25e806b1b89103e25e8dc5081e2a5c7a14aa9807a12f48ba440f897a103a54bc04f07b62f6c6958a5f82623f8a511c5190471103e0368dc48473003c11c8d27081e3cfc00580671b81103e007823900e6349a11cc239109a3e9a11cc2391b82188c25e8f7a8473003c8ed82590072003c11c843300d601240228ebb1ef6103c2138429020e049c098839d1f3a3e9c73e8e29013e11bc30984cb18f6214c22884f0944308ac3d24a1fa0e212f211cc2391f52003c8938f8523b908e67d4800f1e16287c7d38f7b097a3704036806b1e7e3aec83c8f9d144208e440c902304b23f8c142926d024e04c419b8e7d1f5a38a2510d07908d23e7250fc00f04ce3cfc169806d1b8128460988628941b04c40224a058d461a3c23c49bd8cb2415a4a6c52f07e522de38a83ec915f0b2419290fe911f01946bd4871941202ba327d203230a16f430984390c9d219e32e836b0e99218e5118a1e849f093c7bf486190be34d42358cb690bf11b42348cbc90a30da414c484f856a0cac6214817902e2842127c251049e3bd240ecf7f1a1e093467d48178b22165468347fb856e346a3e0c41907a2151c06247bf835e00ba21dc17108751e8e0ae916e8b1308142c485d08f3f070c955476b8016307a386c20500351c263c786f08d431d940bd465b83121a62328c2d50fa20852313c31301260b62006c6d90afe0032125cf3704963c1230cc11317cd17be236846b1ef1174e2088fd88b93030402d45539a4a32d40888cce8aa315449428cee8aa315446ac81151c8d154608b81191981149637f833a88bf07b40428bfc818f117c06380888a2b1b0c3784511850e3192183c257060d121e243851500ce14942888bd68a4b1454039800b1845148e200805c8a2b121c5c9451187be134a243c48718ad130e8338131098513565cc80671791130e34986a705920b3c23a80b4897f18642128a06897b002c0004043859a0b2c021449189a2143a143c491050e01d40398b8489230a1c14d807500da2fdc5dc8001090f186c16682cb04c20912143c287090e01ac5f9428780160a1a243c2870d4a) (ReplayFast.packedGroup 6 0x14c52b4519a27e0b7a205c0a702750b76074835f01f60c9c16e840b15560402214c4290a3201a40368edc8a33377403a8d9288bf003c03c807508bd0b761938aab05b911862a685491d5110a67578db300d63d7a202ca7714ea179c51b42dd843603ec074835f24ba443c16f405f8012017c07ec1b3187d017e08380e906be086c07d9255064e03f4214925d00be460c1a08617221e48f20e2c54f1dc1065e0cb84e909d62d5a0cbcb4f09da2d9a050c2dd01420b2493981c5080e102490f846080bf03a41af81070852002407e821b24aa0c9c8338047008a0fe41fd805f032e48f40ef9272832f101422f8185032e2a542768a9e89233aac76d806d1b1d117e03c800f00da3622214c0fd154d090e1218adf1a95008e083802305be450c11f8139023601340ef801b0802101c29f40fd81d20d7c10d800901f6036c083802301fa011c1fc83fd00be0404158c2b1080b01e46de8dbe8563003c158838980da01e2158cd790222360a07ec107157e03f408080150816091a121cdbf00ca01e211fc3f907fa14fa074c009064e03a210dc009064e0d74074c38f07ee1a2c044c0db05c5002600483ff01f60c9c07480fb043604e4004868b07fe150404483f682730c9c050842881d3282c170408986ba0afc121400982724954158923f001206cc3c8849080130c9c15882e10d16022405080fb05920e2422f82b9057e0c9c15882e10d22022409c8047047e2dc41e680e901f6447c06d8da504862d241b08405081614fc34d8519200a3f340048d5e88bf04e41588b7101f603a411f8089057e0ae41608675223e0c9c170869124aa48fc9108047079a002c06d87a51b4a368c1b08243080a102c59085430af6117c7f28a7714f2157e3ab8a7a87130e242a0c27f038e1cec12344918af212442bd445f8a3215046b28c1f1fa10f0e52c8a5d0956296a158c32724aa08fc09c808905ba0ac4481921f120a126424a890d0e12241a158c1c324e5022610d832705c61a4404486cf0d8a1a2c5b8813905be08fc92a82c90056038c1c0855f02b60ac40ef90830786117c00d4139843606b4053813b02720b7c2139062843703ec10d80a1014e49740d3800b1581086e193821b01c518862a88bcd0c4118660058ca50ed6374a2a8cd93179a33ba10dc32705c61b3c34582df01f60b241c081a7035a086c15f8618847f03a407d83270592041c15f823f15fa1e9c56182df05c61f0458e85510d161b3c1c0821b0c312b0e57e810701f6028492e918d0206069c1fe8ac28f4f0afc3d34afd857e041c022823f01d22bf40d980db157f041c011811a847f0afc0838b7101f608bc2ff8675223e011430c823f163a036c08382bf008a03ec1178b710bfe19d488f8619047e0ae492a8abf0c2e090a55fc6751b4a0d8408382bf008a03ec1178b710bfe447c30c823f0572495419385790f4a134486582e1247e1a4455f8da30a852dd66548b7380d633ca58ec3271639186692e80fd20de0b7a11fc32701f619d488f861905720afc8c1838107ee071c11f4619820e1a2c17082e30c5249745cb861918a9154e1fd84070a11046e2a98ded0133046c04c4ac3864e038c08380fb064e0b24050804702322b0a176c2ed17512dc616080309587497408181a715862b02590c3ff18352c7601181b301c52bf66948e7f02163af2574c3a51bb22402570d17b081d2b16852801c9587100c5904ac186be004255fc3f908062af6287857a88c3118438786a8957718ec2d64ab18dbe0d841fb47c1864e0b8c34582c9223e0e240e087c081d30ae4074417586ba1b8410383f681d303a407d82bf219500460088174955706b491b4aa7864e038a546ca8d1b1601c46e64a8d80c64302541cce51a6601ac64d4a7399e235440358ca69463029c80a468f8282303c09c455f864e0b24171868b02b60704919442985c61a4404440e9864e0b84347868b05be029c050923f244248b42eb80fb059228c41fb838906be0d841ae80fd01d2092416084291706173a214c249008a157c2148b7116e62dd4524c75707d910a652485e115622aac55e8abf0dfa07ec325842894932c745bc8abb15fa2ddc37e864b03f210a22afc3ed0abe17742ec8a3d15662a3401f80e7199d157e2af85e715861d5c562455f95062b0401f81cf19f103a616082df014e02841af80fd064e0b84347923f244248b42eb925501d2173c15f8b8281d30e042eb82bf008a03a4524855f081e164c5748cf9021639822afd0d5230215ec6928ce30abe2a9a524ca4b0bb22922518c2df01f629cc5184aa7954e179c5704b8d9506177451e4011802203f2102c20524e529ce00c840914e60ad41234a73803229cc15c820894e7081c538c4090032091a518c1c724e528a616f8327146103ee1ad80fb05be0c9c5148a3181b60e3a514c35b064e03ec170868b07ee071c13f82df24e6102415f824081f3071c07c462180d6353a22fc9051206126448640fb864e0d6c22f838f0386095c07d87b704fe188207dc35b08be3694514879101f528a6193835b08be0e3c0e182570f820b74164913d24e50a0e6ec8c6707c231aa07dc35b08be0c9c1c78a29050603ec15c800b232a05f42029118945343d4367828085070a0c193835b08be0e3c0e1825704fe1f043108a291e750a0e193835b08be0e3c1fb87b70d163cec17190f520f6)) (q (ReplayFast.packedGroup 6 0x1c46be43418e1e44f207bc0f70b690cf61ae82b9072d0b761a7833a848707e410b421b99a234d40888cb683bf077c5f88073180101661af835d00b108167808c791de9080e2c98f5083bf01bc0388c3082eb307c54641399bb23f0c1ea8fb682032f4469c40fb864e02ac07140a1970e2e3c03a8ba281130fec204864480bf01c403980671b0d008e2ec8fd4802706cc3c8839680130c9c004801306020e3c01180db043a0b7a011c3270012004c180838f03be0c9c004801306020e3c04483270012004c180838f036603ec050810100462c642558b1e8047017c193800900260c041c8838f034e06cc07d8139162e267c5598079054a2bcc3be820324e60b8c24a86911622008c34d413980be0c9c004801306020e3c0d980fb027212ac5574139864e0024009830107221d541c781a7036607d407d81390956266403c82ab054a2b2c57880550efa05d41018b1316362c5493985e724a20d6417188a90d2221dc461802323b248ac1db851d09262c3a09cc4ab1521040605083270012004c180838f0366017c1c88755034e040427686b70dfa496445f88b9115a200406d82e30d9e065c09c84ab1516494454e413980120c9c0098301071e069c1c889290efa04e455281e181ca3dda0cbc3510679040616380a1064e0024009830107221d541c781a7036607d40808b6b157227b454f86d50d620c7c1a88197040a2da42f0924f115222c443b87f50fb202f45af81e105c2072c10a41e18d221b3c2478b67076e47620cbc31f064e0b7c17181cb0d9e2d9c2f3925111621f6410a410181420c9c004801306020e3c0d3810109562a8a080c05f0142039c080413985be070409c801a82030024193801306020e3c06d80fb00120c9c0098301071e069c0d681b324aa0d0427482df02022afc8388e8700020ac2080c4e90202100c1fe805b008e090a050c05f064e0024009830107220e3c0d381b301f649540508b5316162a6c07387550efa2d6c91391a31eed0286193800900260c041c781ad036649541a0805f07221d540d380fb01422adc5a88a95160a1ab41a880e70dfa437403c880510120aac45688c115ba494492c8055032d028602f83270012004c18083910eaa0e3c0d681a701f6495427580a115322c241a880e70dfa437473d880924ba230417186ab24b1028602f84eb064e0024009830107221d541c781a703660c2407d92550d5a02840f085e701b60b8c34886cf14321df401141e18d5a13ac3aa81a7249e22a445588c310d64964547877d161a053628d8359245502865448aad06a2039c37e871d24b1017e193800900260c041c88755071e06b40d381b301f6495402f80a103c2053452c8a2714ce29ac51a86ad249e22a446192270efa29ba0a6c3270012004c180838f035a06cc0f080a100be0e440d381f501f61df43aa925507861c4430b82c70dfa086c5158a7714f628dc1a886d5063e493c454880111861fd40a6874484371bf42558a2f150e489c463886b2041078605083270012004c180838f035a06cc92a821b247a42bc0e081e124e5086e92a87a683c3240c48384ab12190286193800900260c041c780898d8a022202fc5d70de6017c193800900260c041c781ad034e06cc92a81e102ea016405081df81b642ba050c405068215043e0870280bf0c9c004801306020e3c36780888027077c2eb86f303be0b7400985190272017c00480a10bae0c9c119802b03ce0774074818d0bca243400d418d9212006a074c9010035028638481df05ba004c28c805f01d20d7c182821b0012495416480fd0682028420280590a821f045198a3f144a28d43b184e700a606346f291071b1d1f062f38a8114aa28b453484e700a61f022a0ca6b150a295c2a08a3d09ce1f061528dae83c307845c68a7e83c3078451c85d9147507862f085e714f9028638480e9060a2ac407d83270d9e0b8c91681e124aa028239dc40124151c2600490af0f0e1c22345c7e504ed077e0ef90af00121a2c3aa870981b60e52345c1df0abf1e1c1f641df91ea1cec16e80130a32017c558925503be1e9c345855f14ed1c0e2558a348a8f078c2fd823283bf23d492a80fb1562086c074834506be017c16e80130a320c9c2a3873b0f82002438481df01b60b8413583950d5619bc119834107861e9c5188a0b144e29bc5358703146928c65158a77146e1c0c53d4a0b89ce3b8c2b48fe68f4f1e9c536470991ea0b74009851924aa1cec1a0805f01d20d7c10d8ab1064e038c1c2870883bf495418281de91eb0c9c2a380e9060a2ac407d92550d8a488417181df83be02823e0ca5114a612ac52b878d14111cee00480fc8e071bf416386d503ee0c7c92788a91002230c3fa922b029b053486e454785ba004c28c805f04362ac400480fb24aa1cec3e08a4d1486293c5208a4b0dfa1d5c1f685471172408438147c19692432c431473ba1964882381c7911489185e35886b7150914660d69234802728c4009842720ce1462009c61704360c9c91e86cb1f1e004c39c8703226d185e02f80e906be086c558800924aa185c1ca81b3035a2824384c7090e761e9e54284ab14f11cee504873b14f6292453b473b8956139c5178a870a821d6428d8de524ca3ffa384ca6714da29bc3ac83ec8d171d8c3ac8a868c2f0b7416480e9060a441c2058009043623d422f4541945e) (q (ReplayFast.packedGroup 6 0x36c1da4a6d94da2d145b28609168e08cc0e5851e94db291c87485d7039608ca535cb23054e2bd41578ab5055a2b6c0c08a6d066229ac537c30f06362c045a281e30c121fea536cb23054e2bd41568adb0302284c18c8a6b94d208d45814a69868e0de2533c2a706920df2444cd790f8f019465a415182a22c043e38303001200ba0a8c1510f8f1a044448a568d030cac15d839082a30d141ad835d06be295c5818af5152606040d881b314ca284c02980e70626023c05c81510f921f1c3f6880305ae1a040cb4a57857e0e52444c1b300691f7e50984b916751c360d6913284ef2b6c168831f0dca0a6c52b82bf16461c342f08b4304ee1d943b48b470e8e2cea13bcb4115b60afc591870d0bae18f437282770d8e42723a3cb410d8e1c4456d863d138e15143c2847884ef2b6c1598af5057e2c8c1a48b410c7a0a6c1f6840f14ba1e4c336880d0a8a003c3ef8747082a114c44482768e1b2d0456d863d0d66271c37487550eca1da45a38b3b0d8e11e6399863f081e1c14318842d111a003c421845b882a114a051c4a708f2116c59b407d938e12ac25c849f165e284c59b925b0dc6030c22d80a306161c3403e4a5d86920dda52dcb0103a22d142f386af063e0b5452d87ef15b61f6445f8af505660abc03c4a5b968a179c58081d1063e1abc16a87ef0fb20aa410c4a57960207445a285e70d5e0c7c16a8a570fdd296692888b114af1f6410c483786460e3a29bc1f503ee14dc57a45c3853a492220dc3170afe07e40e886bb05aa1fa43f7887710e61f6445085c30b3e166c10888bf0c2610e420d82a9235220dc31a4a55a462047c3e18806896f1f8c25b4121823e043c09048f581ce23d228cc1d10a31294e189924694a3025404888d89243248449484a711a9042685d810f02123392527c6bb03a21942084c10919a1077e36c81fb03bd293605c91e294970c8c1c842078dc2081c1854a498bfe0f9250ac7670ed20abc5a38b4516ca2ad208bc11719691a0e1a481f7062e28522d0c1e5210916762ce86830b41291612482409477192c7b94a39947628e2521c1ff0a6d043e007810f1482002c0338d82948301cc03c4753841a1d4a51fc09505ad28f60d79238947728ec5688757159d28ee3af875b15d528e65778ad30eca2bb251bc3e10ab64a0231bc25d038618dc2774a35871e44cc8734a3388120064518c35b145f0d741234a2d8bae0f92515c6c908e9289e3918729227928961ad904c85c71b2c1714a198bf6403a505c1fb0c96224216fc0a705bd23d61a890dd02a623363e68806917f07dc1518210846310441ce86130461214e0078f0507b6466c784855b10a63a4c7f18131024e22fc703485390a6003a2c4d1b5050a2e0c09385891aed22fe0628e60912b0acc02e488b8ad6158475c485389ba01ac6cc484b8e6e22dc5ab484181fe046a3e0c267081d1ee6126807883b304ac0ec47a787f219823a3c435086610bc6e38afb1f191d0e37e81968e4f436c6c3471d86560cf231bc88b03e1139631b80e2881707cc205910c846310cc27291928227044c03982308e13000402f4113882e156c1ed8469022601cc729886900bd044e010811309964252381c3a117751bbe162834b205e147a280c35b0f120e4a27cc50109f11a9e18d8699830e1a62324c32f0ddd152e176800e8a6f0da444a451f8d720b5226ac6c3028d0bae18c87f10fd61e6440782eb01a5108e362922287eb1aec0e88dd5042905c624183f507d60fc41ea854f08461ee428f864923a605c41dd442387aa0fac42091d2844300bc018822102b50f7e21a843319510c1e27e8474859b16e409741378356016a021c13707be010c1838249059a0b2c26a430780860c1c211885289ab47e48204423972609446094043826e002c02144218bba1c9a021c043026e10845d08259008610844258ba08843010c5e7813707be214c09b80631552033c63240438842010c24386130c460a1c09b842309aa1a9c0678b890a9614da26ac4210086135424383db0d2d108e2108043090e0a1c09b842309aa033c5ce86968847108409b84230d4f0c1c60b4423890e0a1c09b80cf1725108609b8487008607542118421188e1a5c60946a580524982021c04318b515362a68e2e8a831d5c4da451983f21942288c7db1166493a269c6410eae26ca167c2c9059e411209bc13700f1059640782e6826f003c2438623188e00040368bc4808704dc02185190a220594269453797561a943498b990b5a0f744668027171208947ab45118016144228cd1570a8201cc38141378086199c28c40438086188c243800e8087214c29b81370085130e2ef89f280871c24007806d008641e435286930d4e2f545e985ad09862f245db847d0b2211bc4e791028e130a1c5548069179e1c0e25e8c648a6f059429b81370cfd14de0ea81370cda30ac617828720f230cc1438c3907ae30f43aa86470d4a1a4c35382cb184e130c2d6847d0b222f7417a846f186a2c1c3a3874316b1144625e8c26826f198c3358537026e12f48b88511220a22f434fc1a1008d04de09b8dbd1789185e1ea84528a8312f45cc45378cd6146602184d288c314dc1b680c90e9e1a7c24941df86aa02e43fa40a183be0282202cead08c23aaa201c06b192d01660058059072d0f0e1e18caf184235d21e1c3c3191e01ac65d43c39842) (ReplayFast.packedGroup 6 0xbdc41842018bae0a9c1578af5156a0c940f187fa824703ec03e8b4516460c6c1298b470d5a1d9437488b3102a048c55a83b5014e02b450a8a1282470c6c1298b470eca0abc08fc07914ba0acc57a40fb80fa2d14591811f168e048c58087650d5a0c6c07d86e9047a0154192803480ab080402a8b40847b0c9c100823d1681080692885d9156a2d0c15e82010a8d03ee3b286ad14ca0c6c45588b310d6205434c8a9305a2284c0d480c101f62cbc2769259160608d423242d18eca0c6c45988150d3229ac549423d83d20c9c9164123968a2c8c08f8b470eca1ab4532807d06360b4409186a10dd22b8c0e588a9116222cc04a88770fb22054597869915260ce455a8a5b168218f411e85f3168607e41578216847b1b342d7857d0b062d0c0fc82170b820a6c323867882472d1403e8a65023e2d1c0218b230eca1ab418d85d7047a2a4c1b88b4102461fac407842d156a079419c84791426064c175447986621fec232caf5054e2972216c31b0bc22d0c4de8af505462972091ca3f05aa0b5c59781cb0116023c0918a1286e30b445a28b2300fa296c2ec8ab516861b8410087650d5a0c6c19c82d70fd6203c1b88a6b14250dc606083310616290c1a28af5054e0dda19cc08b011e284c0d48331234108f62eb8b4500fa299408f8b4705a22c8c3b286ad06361a9c40887ed147e0b5416b8b2f0396022c0478a1302462d0452d85d9156a2d0c15e83312429048e2eb89c70d9a18f42d785870b0628145a185e1156a0af4198867f0ae2139208fc07d0f0a19045378a65168a2c8c03e825316021acc18d8a3f0fe21f0c3f48801012a19043c28249138e0fb40b2874709c6296c24c8ab5166e0af403c837306e2047c091803d04d6076c59c83390e661a442168b03047a13e429584b30d36284a216c0e7091a2a4a19cc6f70e0e0cec58142538c821e1438882490a8a1b544e386cb06fe43dc3998ab50c7e059423c840f16061bdc38284fd0d5e0b1c1a3842d165e003c20a8453107a439444186350c2a0cec402887b106622842328b430cae3e020b2c785215901f65a2807d02ca2c020ccc3472119059659d8253167600c42558b2f0156127c051c0a3166d01f65a28b3b00fa12ac597407d968a2cec591876909d6127c59b84b914261acc18d807d06722ad4051808b01520b5c53287eb03320592051c3310186028c0714339968a291c2eb86b305a20c6c52d85e116822d0c3668583137a2bd452e88110fda0b540e585b280fb2d145918b3b0972284c3b484eb093e2cdc52386b306360ce43f5880f033e01f219cc29b0bae271c16a81cb041a2ad41989215114d01f6591876906360de4591834716060b2c1a284b914260ce4157807d06622ad2275cb23167622cc40a8b450ed213ac0cf82e689d72d1418d88b3102a1da40cf837906920d1c57a8b03046a0ab456d42558a0a41620eecb23062e2d1c28f81d116821b042fe85b6837300c4051c339164606044e38a7515b613ac5a2831b01462cec3b48605160209540de81b905ce204445684ab165e0a3c0f381dd16821abc374849f0bb2006c59b8b4320c2059c7a346058ed20c6c35982e710221fb45a582d709562d040458b2f093e1b3483e8b3684ab13ac5a28b2301462cec3b482551f1e1e4c1f6425589d62d1405187de84a712e450940a389d62d1453a8adb06722c8c0c082551682094c0d781a514262a4c1a5831b06ea20443f68b4b160218142598b2f0da2028a302c0ad1429094e3028b2309d62d1418d8a7515b60ce40c08a65007e094c1ba834915ea0adc03c42538396204c3ee82528c0b13ac5a2825516821abc53a8adb06722c8c0c0860516021e8436886cb165e2d1c3b2862d05ce203c43584b30e42284c2768a6c8f431814580832505c1181612a8b41164613ac5a2831b14ea2b6c19c81811696074c3f5880f06ea0d241a58af515260adc0d28a65007e011467b4255964613ac5a2831b0672181440887ed14f62c0435982d7011609540d78a1321862cbc36680a389fe028a12acb2309d62d1419c8a7515b618144088a7b16021804359831b0fda0b5c0458a7910261f74532803f012a2cbc366807904aa16bc2c38a050ae21e8212ac62304a929ee2758b4516460ce430288110fda29e4192922c81d710cc0754a798396079c8748b008c0b0c6c0c082e706ea1d543b28349168e2bd4300863b056e19fa275c4eb0f16490a275ca75067206045b28b3b06662b6c5918b470ece0b9c408880f0fda21ac2758605168113ae3b38b4b0c5a2c041bd86c509d6139c532843f165d29d619c82bd00f129b60d78a6494d7129c59b894d142b12cc59743f38d760b5219ccb23055e2ad41538af5055a2b6c53583f3142a2cec1b8875514da18243008b450eca2d1c11a8b0306720dfc58043399682190419c8a6f965e13f48328b7e86731abc2598a13035e06a45328a9301ce28fc3f48801067129b659182af156a0a9c57a82ad15b629ac1f987550536490c5a28765168e190433f4a6b861a29ba1f9ca6b102222b43f68b23054e2bd41578ab5055a2b6c14d89c714ea284c53c8a6d05f20ccc5a284b909662cec59784a7166e0fcc29585270ade19fc33e8643227129b653c81ff0466078c5368b0094f3175c3048601168a2d0453bc6af0dd129d61538af5055e2ad40ff82ad15b60a6c1988a6d1602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea41d289f1216e2502348c3a9074a42dc32a8945128e1d5c4a446858bae0ea41d286850ba20bdc37a4687928e1d6c4a446858bae227c07d801913121a14320863b212607b44ad8943039a3c12342c5d701f60fb44fd868513fa1d6c3f189ae8d0b03ec4fd85d70a8e1a143bc89ae8d0b0fb41d383a50ece27a48b6926711d2274424d89df0cb714b424546498dbe1c0489e4229936217644d640fb81f6175c1d2822907ca130a2d7c5af12fe147e187851e8c7f213c82f873a8b5f27d42ed89c4898716bc26189be8b5f176c2d74229a48608a22e1c9b70bb6273a114c0fb0bae0e9411485dd0b8508a62eb89410bb248344a240fb8bae151c1f683fb080218f431d80fb0b8201241148947128a1d5c4a4867d09f6197402e42298bae0e941f282288c2b024c70442298bc2178c4e140fb8c921854789863b0c7a151c20090710c7e010c32e80fb0452343c6148f4b09f601c480d8ea681f70fb420080fb13fe257450087e1055a1d6402d89b113d606ac38e40fb87da1004114865b12be280c3f082ad0eba016c4d989ed035603ea32dc3ed08021d5c3b2876313de26d43f0813701f519262a386151e2618ec31e85b907da10241fd84010c9219844278a390caf0124125c24b1a3d19261fd84010cba012431fc05d09f518d64e189c50eae271a30ac5d70a8e19f2302c18f12cd151e2a386710cce18147be45838b06251a302c3a51eea16f47c045478a8e18ec31e83a50ce20ea433385cd0032181482845c1875200642e0460587da0ea400c82b7057215f42e0cf970d8216ca2a3c3a50ce20ea433385cd081200642a385c113e2185412082b70c0918561d282bd0c0b250c2f483e51381151e7e1801904ce34e43e785468b8310241fd85c104b619122e0c671081200641d2864104820adc2e089410b87178c1f289be8b830e942ed85dd07ca24e22d7c5d91385161e00c889f1e2607aa2bec57d13f5160e49b8765128915f64fc8765135d151e0338dd28a8726944e18765138914de20380170342321a29ac9850ec2263a295c52b096a12744f0452b9386127c4dc44f9880e100490f854289d71b2c0f744e788022252246c267072911e627f80a908ed11c6368847a88cb27344e9843d874e0e9425c849f11c2368c4e4443b88d2240a21cc0d702ad10b6846924b14a50f9e17c90d286f710ec8e942519e1a094469441118996044454b43718ada22021b2c4310879026604c8def1c690ce63c18648864b156c593431da44202ca17fc5b304ca16b2177c6410efe1cda175c7ed115a1ba42c982d485b310e48cc42d78662290a168c7010d7e1dbc39942778a0a0f9a0a5c31d0d7207340a591e684a70cac16090de847b1e1c19182078572310a100c1cf0c5a1ad42f39251116222ac439886b0b361a148cf41dd8e0e1ce20dcceab0ab63aa20c7c9770eca25d208bc771211504560c78115022e34920c7cdf519c5030e06180c10a85059618986bb03a217a416c83f50fe20bbc0a8c79901a503ee1ae82b5072d01f6197878d00fa1bc2051c6b9039a0b543e885c280fb1b143608b01168201f407d8ab5014645b42eb85f7168607e41888a4e823f038c181839281f7490c051c0a30f1a2c8a051c6c116821b1458086bf168e0c3c051851f03a2054455a40a380fa028c8b6811f0fd221dc07d8a9300fa028c8b686bf168e1b14580830f0d822d0434881d10bee2d0c36c908903f20edc3778da3017a2cda0a8c07d0146048e304916c81f701f4051916d0bae1b14580830f06de0cd43608b410d261b740dc91a1011603ec08fc609156903ee29b83f4814701f419a86c516021b0c59780fb0116025453280a3152606848d040a381f6022c3aa86bf0d8a2c04187836f00fa1b0c597834b0f162cec0c7837910221fb40ee849501462ad207dc7550d8a2c0418786ab05ae1fac40782530d561afc5a386c516020c3c16b879b11821fc442387ef0fb21d5403e83350d822d043618b2f0d261a4406080fb06f60bfc38d8b030d0e0d94238878b0b22165c59d8495166e1a6c6d18535078e40741038ab5117e2bd207dc6c3165e1afc5a384e70f162cea03ec6c516021b0c59786bf168e1a44509807d0eaa047c07d8b22823f01f450986c3165e1e3c09140fb9cf21fac407849b0cb62cdc08f8a9280fb01f45918a1302a22a4c0c480fa82a31b0c597869109362cdc08fc11f024712b459d411f8192123207dc6c516021b0c59786bf168e39e43f887990626024c05c80d280fb1b145808a130d862cbc04986bf168e1f8c52987ef0f3621cc460807d165e284c2568151167501f62eb86c116821b1458086c3165e1afc5a386ab15b618b40e9859b0b3a1a14234871e80ab01f407d805502462d1a02ac16500aa2c045a28b230eca0804581811f046a08f2129d24d152508063b28a47115220040cc4165968a015458080fb00fa2c8c0918b470eca047c0b28ab51646048c5a38765023e080411ec2a715e908065918123168e1d9408f85d70d660c6c1008b41046a2c0c1a386fd211a201440487ed11820b542c9871884030a6c0f291c482cb2d1452d85e105462d045a189bd15e9047e124831b00f2047c15e82b310222ad457a88ad03ee09da091c50302c9015603e8b23168a048c2eb831b04a62d1c3b283ed040201e408f82bd0cda204455a88ad0bce178402a8b411686) (ReplayFast.packedGroup 6 0x167600f873715c2243a2ccc6c9074e11ea2a3c0531b7113ae00c86c709d5148e27c8578825704ac0968393244a0d6c920446787f6011a10dc35d0481045e08b824b022e086c233839489a7197433d44678bae100415c82c100ba05d601883cd02ea2a0a125c3fb14ae012208bc24b022e0cbc15f85d08497102400c824b022e006419784091886090208bc4671126007c1f684d30a46012c15c835d109e310c191925f049e25744ab875d022e19744b044d388ce102400c824b09a5045e3ae876312c2045c4af44d388ce224c27d4467803e119c39b82bf0cf6134c2919079046a4562269c2bf003e119c39b907909f5119e15f821b003e0fb420483fb003219ec23380fb06c2417c32e8a4b09a6011c0938541a2f2091a269c409075200641d3826b1bbe091c2d4909088cf0fec0d8804b008e13ea19fc65d048d0a76298909884ef102400c8244849f093c40e421b8812006410d8261857e092e15c8240847b0ea41d286568437007c33f41e9928e27144fa872f1319026604c821a803f007c11e41d9841604de1d2928281f703ec09b89ef0eae27b209bc75d0ec6280a07dc9ff14021d644f5404b880204da00fc54700961a9c00f86630086102400c81d90c7a03ec0f48409080e0e9c182836106b61c3c2d141e98532090207dc54700961a9c1ca804301f6148a0ecc01f08120fec32287c904c2076429187e083b3151c02586a7072a010c07dc35d18860be417d87ae803f03ec33180430096171c19f820b0a8e0fb4204840707f60ea400c8401074a1c44320863b09a648fc1a18c191e2a3c6c31c86a71e2e17542b0860f079a007c421885d0eda1d0478c824110920d74434829881f71c14025404d8556253a025c3fb03d2151c2e3894f067e082c11e84d3049601343e48663053a259c32c89af0db2010c07d862307da102400c82450a8226b432281cf0afe167471288490e0e1cd460a8f1b10da26d40ec804b04ee26c439f8e091e2e269c35784670f3915061d483a70bfa18ec2d289b1136642442a044d38032169a0f4c7df0c8207a491088090b8e0fb44d989b10ec626ac356833f063e1b5431e89ad09a603ec31182350cb20dac32e8991135e1d4438e82c703f215fc296891b0b3226a41a88873017a1fe2404c5c70f92202419f41e98b8e1f2419f81e910130a944b341e98cb2171c3ef81e9135a0cfc07d81cb0c4616744d788750fb628244d8831f1f3119661d483a50cb240423efc5c712fa0cfc10580190fbe18f40f747df8b8e0cfc31e89ad0fbb074478242e9828e180c019421981ce39da109c21905d2084a1a1c343039a073c4c347d187aa3d223e7c5ff0bfa150a3e4c5471e6d1e863d08a030ec227b23d0c7670eb627ba3b7c7670ed227fa362c6c513fe1da44f645c7867e151c2e3471b8932276a2e3c2af1e6d15ee49f87611c4a252219fc71b067e1afc36e840907f60ea41d38401002e40fc50490bf05e60ccc46b88a5126611d449d852f8166024c711433f8e360cfc71283ed0c4603ec11e85c70f421c6c32083a9067e0e9433190110f9e251430589c313f215ec3b783b913c225744f983a70a5e1f2440587ed0b3a2d2c24781cb13160be491e457b874a1b8c63183b913c114be1f6862301f608f42e387a10e3619041d4833f074a198c80887cf14021d844f589450c16270c1a681ff13f2010c2a3840707f60e9c20086390af615cc3b781810a260ee44f0848f0a5e02dc18189290532013c0aa47cf874e1d7c4a489f712c227f430586af0afe271c2cc88750f362d2c25d898f11de12bc44e89d68f4318ec38d45c78b8e08f449b878f8c1226c41d383a50c16269425d88dd1b461e3a183c6c9060d1e3e25189a88e8f28043ad89fe8e37151c3a3823d0e36098468f8b5d1e6d1dbe1d28f748e8f0cfc2e3823d07da24dc4a385830d0e1d9c49f86630c0e219c91789390d1a14b40a3893d094a235a19fc5c7047a1d1c49b840900320904123864107da0cfc34347358dba10241fd83a908021c1c45287348e8f08f430484090032091c12085c7047a0fb43a3833f09a726c426989b48e8f08f4204801904820fb43a3876f14021d6c32089fe8edf1d943af864114051d1e2048019048e0cfe8bc8663067d1c861f686c50eca1d6c50e8a008e3b0fb44d989b10eae1d8c4da8a1d13551c660298da886e73cdc1b98eb28b8f151c20480190e320cac2e3471b8c02022238cc54722ba1742382c547065e1742377c499134d1b863b189aa8d8b1d943b389ea8d0b23ac3b288dc8bd712644d445c79886171c1c845d194660e422e3c35b048d08f67be80fb8a8e175c07d86850b8e190431d823d075200641d289f913e625742e690b70cb225140f68975039e0a7477a423d8b8e18ec320804301f6175c2a3840907f60ea400c8401074a17ac2f3823d0dbe1c04452909f03e2174432bc6550b9917461fd865712b508f631d864107da1a643af86910ba2250c11e873b0cf908f61958019047a07c43fd45d187520e942e886a785ee41a234cc3a9074a27f485b89488d230ea41d289af216e24da2f5c63b07da0ea41d289f10b9a174432a82f7060227dc1c8875f1359171e1d285d7075203ec34286910bd6173432c85d1041600642e345eb874a27e42f385eb13e229244e046918d0a03ec2eb83ed0d221b9c4fc469187520e9434885cc8d27)) (q (ReplayFast.packedGroup 6 0xdcc13184e702e90c761f682f907360b7c08b801f02460b5436281e705d21a342c187650e8e219c30682af031e36e479b80530cd60c720f3c01f07da0b7c17c812307360b547bf80dd03ce078c154876513e618b44ae42e985f20ba406e431d8e4224a2174d0f521a10b7e06e801f0032490c42b813587521b042fe85ac81bb037491080dd0736048c17c801f07da102400c81350eca1d7c16a831d0c8a280a16ac2d507d904d606e839b02460be400f83ed026a0b5628186cb214e17a209ac3ed003e045c1cd80dd02460be416f802d1efe27fc10591f10c5604cc3168373057a257206ec39b02460be408b801f07da0ea41d380dd0b160b5417486c51efe13fc369813513fe262c3a3862d212225743068f0503a2160c378c40900321bc209ac0dd05d20be409183ed0736007c3b2813513191bc615e852f048d04d678281d103a6251c09a895e85d30fb41cd82d505f2048c281850501ba007c35d876913163c140e881d305d2257409ac2bd04d604d41b946bb939a27ac259849911ca487c4ed465786ce091a2f4c5e913de1d7c4f545e98ed21d8450042e9927e1da44a242d58736048c17c801f07da0b5428186bf05d20b4486b84b1927e1d844a442e985aa0be4091850301ba0e6c00f83ed05a21f7429a42d581ba162c1cd82e9131a0c3c35d8581138a490c4a381e903a217a42fb89fb0afe167c43a879b05a90ba6174820b0b0200c2174c39b07da1d9c09182f9248624fc34384ff0b02134c49d8939092e24f206ec39b02460be408b801f07da0ea400b83a50c4a037431582e913ea261c4a087670eb6279c4fb90b30c1213fc2c084d313e245b44e789bf13ba239c05984b08c57160c31589f50eca27ca315c601073118961d4850308ae2fec307c9e70ed227ca22bc2e913ce1d8416889f681bb0e6c1f6845713ea1d944f9858101ba26fa2c0c3a50953181c1f240dd8416037222bc20b003e452c018439b822e007c1f683a90736115c2da839905d21b1c36687cf136212bc4d3445782460be408b89ad08ae26cc28185051356269c254893716ca1bc2254c117135a0e6c08b845713660be40918503135612a43ee897c8953045c00f83ed0d96488439989b10e021d744da4457803e3dfc1cd812305f2045c1f6862d129e115c4d887570ec626d44d584ff134e12a449b8f0503a225f416f84b311b914be1b5865d16c112a615e839b02460be400f8f3704d6183409a8db900d23aca22bc1170736115c921893688af3c140e8922112f90e6e08b8657135a072c467812305f2007c1f6839b074a12a44d986b51efe1c4c31686250c563dd46228c49129e14bc4d88763135613fc4d3870f03c624dc2f38f7d08ae26bc2fc84af1349115e2dc857f0c1e167c1e6886d001e1e7421784570b011c3e4d681cb075200641d2897d03de43a485987ef135e21cc2ec87058afe167a297c4a90cae048c20383fb003214bc28386c31412435c0f7452f822e195c09182f9002e13fc4d38705113e45b44be852f11b91c1600c860910ad12a632b812305f2045c28185051356269c08b8019095212ac4d890931c8912a608b84a90de312ac4d844a98c0e12a44d2465782460be408b801f07da0ea432b85030d8e1ccc4d585ad0e0226d43ae85fd1361195e08b89b3003e0fb41d383a51eea1bc43e785fd0be626c44d787570ec60ee44da865713551bc61d48f7d0b5a1b0437389b08247048c08b85a70b3a26ca32dc4d31351195e4d4852d0d3612ec46e4123803e2b8409145a99f721c547da44d3874e0e9432d41238b3a048c26982f885bb1dbc4f681af0b5223b2154c3ed13fe1d7c5018409003219120a2c95f03960fb44ff875f14061b7c18d86d5022e010c3b789ed003e0ea400c83a7128e07b40f582a90d9e16b489e90910bae17cc37b89a10afa0b1c1a381f904221f4c3eb88010fea204486e82dd06ea18140a2865d143a24aa269c3ed13fe1d7c50184090032134c322c2410aef102400c88670e160912269c3ed13fe1d7c501876f13da100426982bd0aee0dac32e81ff143a185602d82988aef0fb426982bd13fe1d7c501876f13da10040c78577034a017449582a70e3115de3068547125614c42bb44d387da27fc3af8a030ede27b400f85a911da06bc30684d3031e151c495836d018214c40be44d38566134a306c40100b6017432e8a1c8b530334016431d85be00b416f88ed07f60ed415e826b20ea066c75941238b3a048c9108123131a1854199831d0de112c604983b91c610c7600f82e913ea005c36189d50c7223b42d4831d012638e42c98e370c1a12c44e246398d8627541d383a51b4611fc4f18497138918564c6801f05d227d41d383a5128e074430a833509aa275437a8da313c6125c30389c48c2b0e9c2d485c78d8611d22d4c8ed002e275418e861485d30ea42d44123803e0ea40918f130d820ba42d64123803228240f783330a2a11fc4ea89c5024612c447645a98d8216d22cec01f0e6d0be617c859c8b4f007c57045478316014c6c442f9822e23fc1f684010b4a0be448687690ebe241c4888e250ee6018447c854711e10be608b88ff0b4a007c1f682f9120e1d84168891085f3045c47f85a50f02234c27e8903080e0fec1d383a5086e0be4247849b120916961f6840707f60e9c00b890f0a1e1d9448684d514121b0c2d1c0af08f5) (ReplayFast.packedGroup 6 0xdd407280ff02b2223c08e42df803e02641f6810b044e045c09a89f5021226340f380dd00320cd426a814713aa18e45aa80950d0e0744704411781ba041c04c822703ce063c0848117003e0fb44d9897d1efe1c5471a808f012a237426a89a685bb1e844da89b30eb226aa113c59d01321afc0f386dd01ba041c20383fb002e10dc02382f3227a1c1c08182199c46043c68f41e78212026406e8107002e02d426a80ae8217042c04c80dd020e007c20383fb0d7e1c04324873105e610da085c09901ba041c00f840707f6042c26a850f15c203740838109002e026408584d5016a0fec203850f131a275404a8e3509d227b423881448217042c06e81070132042400b80af0b4e063e20383fb074e143c091c6c308f5042e06e81070212005c05788ed131a023c71141099412026606e83ed03ce0264085810902461b1400b8107080e040c1d286311eea1a8c29889e1090608e2084c10b0132063c08482dd05921b2c324418f82160fb43b28099067e045c1d2823d0afa063c2ec85df13ea29242a1418f867e3df2085c099002e0374083840703ce040c19f8117003e0fb41d483a51362264436a82c7021626cc7bf823d0d5a1c4c3b1857d1356086448d871d06da118429886470cba26a43a786050d1a07ec2d689ad045215fc4488fb71f9a21e4242886e8217045c4d880990086192436582f88213042c17c4099802e0374083840703ce040c08b83ed031e26c44da87571366089c08482df0736026216fc117031e04244be89b107da26d43ab89b30bd20374083801709fa02d416f410987da045c0c78227136226d43ab89b302160422113c62b01b9063e1f6833f031e1b9c7be418f87da083c08b85e901ba041c00f8017031e1cda0f3c0dd020e045c00f83ed002e0dcc2f48645041e1c1c0f38b7f016a0b744e98227131519161f6811706e617a406e8107003e005c4d889b50eae26cc38381e716fe25f405a82df0e6d17a62f4917686e7045c1f683a9074e42441b986450d8a26c437089b28c8b0374083801f080e0fec36485090e6d0dce06e810708e245e219fc0dd020e045c1f6812306e626c44d987570ec626d44d5847122f20374083811706e60fb409189b313621d8c4d58757136a11c420480190432246c19f871c843308644c8437381ba041c1f681230d8a083c238917901ba041c1f681230d8a083c2388631143a19ac1b981a9117918c63188765133e08644944631934208644954471880e005c081829d01fd083e3a387650ebe280a0bac4710a1d048e06e8107003e0fb4203801702460be416486cb03ce040c324810b02ea1d7c2f4862b0132083c27e88ef0966275a315c10708cd05d616486cb0c92045c00f83ed136a1d744d58737237e13f446e84b3134d042608b83ed05921b2c32489b50eba26ac00b80dd020e101c00f81e702060e9c1d280990212083c27e856d11ba269c245849b1351042e00f81e701ba045c1f6873705921b2c3248017020e101c0818175136a26443ae89ab09fa02c44d5810707f6011c73b8d1f01ce042c48d81a91d6505d616486cb0c92005c083840702060fec3af85e9134613f405883271cee0864170817512590be606e8107022e0fb400b83a505f202d405786c91f060e6c27e84e70bd2168636f87010a83010c89e44e79352127c4d5439b81ba041c00b80b5063b1b241d3847485f3045c16e897d05be11dc4d384b309322374174d21f13510b7e1f6811701ba010c17489b50eba26ac27e82de85d31c0436f913d0d920b7e11389a685bb0fb41d3875f05ba1b2423d42dd85ba16720a2c10707f6051216ec0dd020e101c1fd85091c46041c203801705521dcc07f917905ba08644bd809513290b7648b8095123d0aa64eb8095131d048e06e8107022e0fb400b89b1024616740c7c4fd13a6063c4c580b5044f0254711418f87da037408b89b1024613f44e9801f03ce063c10788eb0122388a107c6cb237d063e0838017031e02c20f3c6cb21ed063e19386cb0246041c20383fb002e040c4cf82e11cee039c494817583520dcc75988390216347a0a2c0470131048e083840707f6005c2f489eb0dbe1c04021913d0d921b2c28480b513a6262c27480951c69037608b83ed08120fec00c82f902460e6c06e82df028a05d40c785030a0a17a436f87010086389489e84eb044e079a0c7c5d70396006436284ff031e160c0f783170f9e17cc2be81f9041e262c4e989ff0d6e19420c7c5d707520e94300860b2166150c2be818f10ea1e6c107898b0a3e27fa107c765095e27520c7c18f0eca27544fa857f0d62167a0c7c9f313fe1ad43824175828a0b7c06e81cb0736045c00f83ed08120ea40ba85ad0d1a1b1c154898b13fe1d1c187851f047a219c3f7857d031e1f6410785a10b05083e0fd82a3041d0aa600f83ed05be045c0ba83a90b5a1b1c7bf839b0d8a41dc2c580dd074a1d943af82a913aa280c12481e5047a18c42c1860d0afa221c2f090311f6e374c25784990779079e1b987ad0a8105d606e8145003207bc0f8801f057a19fa0a2c2df0736048c17c8117003e0fb416a81e70b0605d40a287650e8e08f42be81ed13e617747be41ed875237220a2c3ed05be007c17c812307360b540f380dd028a0b7412b837282eb079c1f6839b05be007c17c812305aa037400c85d705d21b3c0f6831d05ba))) (q (q (ReplayFast.packedGroup 6 0x45c4f4868d13ce435c49f80a3062e07e42ee8607137605d4527898501770ca421f4061801a02ac053801f039e045c2c08659031e134c433868d0dee1c2c0a390d700c202ec47084a5139102ee1d588e709362772030c939136e26fc46f89b91326270418b81f90d6e02ec36d8455058e0d1c3fb400d8156029c00f80610312073c0c9800d0b02045c0c7400d803e134c14e8a1d01ba1a3437b81470b02045c323818d127226dc4df89b91326195435b8455058e00344e0418d8caa079c1d58971128227c447389dd13360a8c36c85e30319079e4b5893b13a223842e189c9132a0a8c36c818d817606320c9c01f1e2611fc0c780dd0d1a435a0c7c9c713ee0eac4eb418987da1d9c1d287a112de11844ed924307da1e8449f80a3062e07dc15185d70bee17f430389e913ce26ec1dc91d910fe1f6c10b40618156029c1f6876700c21e844b78923248624fc0c780a38146279c08bc189022d063e15183ed0f420ea41d385d70bee181c4f489bb0db205d426a86c311ca424405c8999031b0b1c34140a38b1624fc00c889f047a07bc4c2842113d1018605580a7248602ac05381cf00c2092408b8581003e06342eb85f7031e25c44a08317014628244c3418f8d6a18b40c783ab0325073e1d386c302a6169423a418f927225a40c789c0832725ac49d89d1031f0a7c18b81f7039e15fc38b418d8156029c2c0916d0065045e78985fd0b81018605580a7003e00641d380170b0201842d288f7120206240c683ab0b8e240a030c0ab014e160408b8060831318f409a4153874e13fc2e3406182a600c42008061003e3c4c199851502fa151c0c3c971075625aa0bec9250756247a0a9c40100c225a42a3891c822f02ac05385810f7d04261d483a5138242cc49c40d38f9a1f9a053c3ed0eca0dbc200890d0d8a083c06989290696029c4cf870b21320d9c43385130a5a1d34302806113c2191c32a80bd0afa07ec8b580e50a8e06040a987cb054e1a2a053c0d307da0dbc3b2840900320cdc37e81090d0a045c18b830f0b06262c05383b50489045e1f681870d8a0b1c1b7820f022e24a41a5840102fa0dac917852d13c202f40c4895d05660cec402879503ea18520c4c3ed041e09242bb417d8d8a06bc494836f080205f20c3c6c5035e24a4107836f080219740bec60500c2151a084c6fd058e0dbc1f687650d8a083c08b80d312520d2c18c8189017204243ca8177828a195432e857d03f618120a2c1f507da0ea41d285d50afa07ec0fc86050b060dac91782b70a260a640278155119a0cea08bc3ed07520e9436c86db0afa278432a85d50a5a0c043a8410987da1d9406989290696201484640d387da083c362836f0eca0e941b681a50e420a742988461189e19744cf89e10afa225c302900d058e07ec06988eb063202ec3ca880524620394071c60d02ed034e1f686c5041e14c41b680c10c1a05f2055c3ed0eca0dbc00b810701a6022c0a286c5041e11c405588eb0bda02c48bc8193133e0d1c084892906da14c462780e282130e9c0738a5509c611d2055c10707da0514362820f08e20dbc0458765074a04244948187031e0d2c0558f831316045c4f082c5061e491c4cf86db017a1fa43f5870b21321fd43e2880f10ce144c0aa837504de18120c7c1870116274c8bc84ed133e0d1c0738a54828b041c00b814509aa282405a4145820e005c43840e38afa038c36c810707da1b14107847106de022c3b283a9074e138c2399091133e0b1c1a38117015623ac18c819314aa039c4948721129a19744f08605017607ec0a882f0822f022c0838017131602bc18792470fd220043a1892902130db40d48b3281c71b641f6820f0d8a0dbc3b283a708ea41943688c5110ce262c4f08605058a0c3c923834903f61fa43fa80bd125203761b6868881a703740a2818f07da1d9423b80d3022e262a069c10707da1b14107847106de1d941d483a7074a0b1418792470fd2034c3428f8313c211ec36d868d0d9a219c4f98605069204242c190b3066215f407181fb0fe9034e18792470fe21e641f687650d8a083c1d3819308f631444f080bb01a5063e08383ed0eca101c1fd850f13a613b47134145828a181c304803082eb007c4e685fd0756279a0a2c0dd020e063c23b801f074a483c0a28e2b07a60f7471e414587da1d9c4dd89b7138e45b426988df093626e206ec0dd14120fb43b2801f022e051423689d2828b0e9c08ec6d108f9045e083840707f60e9c0ba40dd820e0fb43b2836f003e101c1fd83a9074e0e9406e84e30a1a143c0c7820f131611c4162830f0d72023c3428f8313c211ec36d868d0d9a219c4f98605069204242c190b3066215f40fd80e30fea1ffc3f488b910fe147c2cb85950e3e224437e86472396267a071c0b7017a038c0d4892882130d2436d830f058a07440fb82a30a3e1fa43f587f5101e02dc05e8375125206041b68b3081bb0fb406e84770211042e4c280951399042604c801f028e45b435586c12486175c2fb846d139e260449d89d1061e146206ec7651316025423b89d2813329444c0808f11c1007e1f6801f01ba041c04c810b0212079c113818f1efe045c50187151c6a11dc1544117803e02641f68227022e04d406e810703ce063c0848407002e1d6c1a6898d13ea0c3c16f88ed0326023c6fb92570fe21fac3e1880f028a) (ReplayFast.packedGroup 6 0x23a025c3ed007e1d8c0c08033001a012c4da89ab01321c2c84c91cd053a219c289852d0c8e195448d8605135215f41aa80bd03f6014c0aa87cb0fca09f204cc3ed007e1d8c006804b135600cc4da83a5013211840d489a901fb129c46e4099801a012c1f6803f0ec626ac0c0808f035e23741f68763001a26ac01980991369039e25389a88133129c32d408f802e101c082800d1236264437e88ff032e039c40288070fda1f0c09084e309da269c04788dd031225f423b83150116491a047c351058e00cc00689b507da02e40bb853c80970fb401f87630802023c04c804b01f6241c1b081a300b629c432e86a70531012e36a8033035606c40d988f1122223f44698351021e012c16383210172191c32a88f91216014c0fd8a4d04f621fc15082a51f2223dc47989090c0218f40f28398813300cc203801702a202640d581b101fe45e448840998daa0fb407d8985120e1c2c8e682c5062a06b40d188670caa2394491863f12de27a405c893f00a60d540fd82a504e9023e1f6803f0ec600cc083808f06b6026407d80fd22c102660d981510daa06ac04c8181009624b447783210172052a0a8c35b1495052e4778151131d02660838017080e03fc204801904820d6c52583910d0245e41868949131e24b4477897903ee0a9416280b900a60d5413a408f87da00fc3b18033013226644d181ab03660d8448c88db0642012c4b2810f0caa2674525897b058a023c0ef87e914a5043e0d9924480970d8402581b30cba0a640ff802c8133005c083840702060fb401f8763081200641d38401074a091c1ae8a4b013203ec32e80fd186e06dc6d184d88133041c01f818100660e9c00b81ab036602bc08781cd01ce1d0c0a58805100e23643f687c310ce0c5492381210d1a0264271847c839b06cc0d5865d186e14b4490414b8dfa02e447a85130cba30da087c98f125a23bc0478351085903f61d281a708c2239425389da8187039c0298c91021e35ca01fc033001a26c45008361007e0c8c1c8800d031a26c201fc00d1362262c06180fd121a119c4c58019057e0b044ae894503d600fc0e68cf881fb0a6c0d688eb057e0ae4160895d12ea25140fb814a818700344d880331402030c82f802c818700344d8803314020d848af4033801a0fb439e803301f6030c3ab89b101fa262c0f38181035606cc0d8892911d6243405c831302a3023c92381510fe1079e1ca818d8812006413040fd806600341f680c30eae26c439e80fb0812006419180fd067a289412340fd86460fb43ab8409003206040d581b3036224a4475890d017203f44cf835b04c20e4207ec6f9074e0e9447a85130a3a122c4f040c387da00cc39e80fb001a26cc4ff80fd031a275406184b311d9030e2038401036600240618578831b03f40c68c0b031200ba0c9c409080e0c141ad8340831b03f445e8189874e227207ec03313fe0fb439e80fd13aa06240c9860b0319064e1f680330e7a0e9407e89d513fe302c31a8193005d062609b894701fa275401989ff131a1acc18a800d13660fb439e85d7031227d40e881e70bf227ec2bf8f990fa61f5443b8865141622842cd89770c8e188c15c867a83cf27fc0c6c18d0c69062607e89d5006627fc1f6873d01f60e9c00b83a50bfe1b3431a847b08ea13fc0c980ae81fb00cc4ff801f07520e9407e90b303122924018418987520e948598947131a00644fa81ef0756179c0e889c50bf23c3207ec01f074a03f40c489f50756271430583e4831300cc4ff83ed0e7a0e9452484af0c6903f61f680330e7a007c1d280fd149218d401984af13fd03f64fd894703f227fc2f0898d062a27d423683f48067062485e8117006627d40c4832f003e27141d5851513a900ce08b818907da1d6407e89e702a616044e789bf0066487c24b89dc806716043f18609006503f60c490bd07da1d640c4832f01fa079c0fa8515139907d60c4832f0e7a00641d28153141226040f481b322da0cf4921921f16aa17dc39d896b127627244e8864b03a20ee479141e9a48600ca0f3c9bb02a626da07ec3ed0eb2062419786d7003e0e9c1d283ab13761f8c2eb85f70c12270449c81f9141225fc162831103a203f44dc848f243e1a8c05b88df123a14941ac902e81fb074418881f907da1d6400f83ab1376079c3ed849b0422237c14d80fc83cf21fc505820712d1062639e800d003e0fb416e8153134e02ae08b8581135a029e1d589a4801b007c1f6836f001a1cf43ad82dd041e16040a98117138a27541d589f4801b003450183ed01561b141b789ff063606244fa81e70a86134c4f183a7074a129c24c83e511da27542fc860b113a15f42c180a71319079e4ff801f075627540c6c3a50976064c476418986de02ac00681890319073e2f9823c831b27fc1f68543074a063425789d503273e0c25189e2831b27fc1f68543097623b20c4c3a5149102ae08b80aa82a70e9c00b84d50d8614540a983290b4502ae0068a0302ea27ec4fa801f031218243038947138a0eac05589d483130034501817513f6227c0c489c508fe26344fa8019128e07bc2104189913e27d400f8019079a0eac4ea86c321ae07bc0f441758bee08f205dc60724cd02ae26a88ed0632029c504898c814f1774051c1f9149d018636180ba801b0fb41d483a50ece02ac053800d00c2241c3d0865f10ce)) (q (ReplayFast.packedGroup 6 0x1ba44598815116221cc45488010d42180430583a9074a42cc0a5815312c625cc4b889690afe167c1d5896b051e00ba0a9c1ff014e0a6411a834506d242344d1815186f20d4c0c58918829b08ac006866f0eaa180430485d707520e94859801d13f627fc4fa857f06361abc37488a9116222cc4008873102a167c000814b12ee029c11a8a0306a626820a5c2a714ce3be40358d96803b00740a3c2bd081200648a9400d801a004c4d94145802600cc501413785760ad412041218c4215446ee8071194904761d486ab0d6a1ab42da89f281ef28044f2849913ad007600e80130cea04da05bc34706ed00fe11a8934803b0ea41d28947016e27d407b811d003a3c342ee89fb0b9a19b401f401d823a02dc4fa801d13fe251c0e886f31319047600e90d913fd03de2e280b7803a27fc1d486c1016e03dc17f85ad0ce6161a07bc0b7003a27fc3019028816f00744ff86c1075216cc3018030803b251c08e801d016e25dc0fb875505360ea41d2866d0ce619d48fa85ad073227ec35581cb0bc22b1492740b7803a047400c8673056619d40f681eb0731007600689b3057200344d9803314060d8436f811d128e0c7c36a829b075200644bb803f03ee47343a689a10d1a0b1c1a780f7057e073c0e5925f041227ec1fb85e1016e1fcc00e411d8812006408e8121007e00cc50191cd048d04864a3811d12ee07dc4fa85e7024104764a3811d03f219644fd411d93ea251c2f3811d02431d5492888b10fb20c7c14d8216823b003415c89b2821f0f4427b410d859e0e1a082c361032503f63bd860c81f712ac21e4081810210e207cc413146d039e14680f880970f6c02540cb8042107205dc759029902e63c48b4c81571afc19c40138e22004a053c2b70a5d028e20a86328113106484a4005821a001203ec3e10981016612f88c4809710445b7400387b6000a01fc013001a26cc160866b026d004e02583ed00fa004c07d803f017202aa009c04b007e02ac196857900b20afc86f801306be13e202cc04b007e02ac19680a3074a0f9412585d700b229241e68033003e022405380b986c23692053c9f712c218b40538b348157028c1d292ae814f307c53940a380fa012c01f803307da101c1d38401074a00c419582c104a60f9c1cb8a010c6a0d7c92984930946279204cc343128224cc0e9892e80fb012c01f80330132028c85e807c8147094c85e803081330f34025832f007e045c019801f013213540c78361072502661e681e880c307dc0fc8972809700cc006801f136a012c4be8061022e05d406e89ad135e237418980990756176c4d386c321ae028c49b4099801a018404c89ab01ba2374025840707f6269405d8507033a032a04cc061001a023e0a989a70156007a030c3ed001a00fc4d88763135615e400683ed13621d8c4d5804b12fa0c541628033136a14b429889a91236023c4c8806101f9023e05e800d13621b541f68033136a0ea41d3870b2122473443386470caa18142be835503f61fe443e8f91093226b436689a680c3003401989b507da26c43b189ab0a5a26a4298806108f21bba030c337001a246c4d880a711fd012e019800d136a0fb41d483a7141226c43b189ab009623fc0309091013226a405c85311236023c0c188dd01c7062437740b9801a00cc4da803f141226c41f687631356012c23880b901c6246a05cc3a7075200cc00689b500c2424450489b107da1d8c4d5804b11fe050c053c185011d02661d383a9006600344da8061212228244d883ed0ec626ac02588ff074a14b4230869b1236023c0c188dc80c3003401f8a0913620fb43b189ab0096101c1fd86d11579012e0068033136a012c4d389b109a617aa025c3a7015a13fc08e403f801a101c1fd8181007e012c04c89ab01ba01842868a0901950186006804b007e045c4d6801f0172227c0308607014e269a05cc00d007e012c04c89ab01ba06044be80b90195037608b89ad003e0cd426a89a70756269430386f4819725f446e80cb095a269a065c117135a0e9c36180bb08fa435c4d2808b02ca24da05cc00d009600fc04c8117135a1ad401989b502ea26bc20383fb0a0e135436180bb11ba435c4d28313126e178c28c40998066003402589b5007e134c4d480b902a6269c0d780988173012c006803f02a6269c01989b509a626a400f840707f6100400b88ff0a1e13b405c8a09028e45b40d4897d016a1b042eb805b008e02544d68d7f197a0eac0328c1f1c3502e64d3809989362372025c03f0066101c1fd804b02a606c428781b1002e06cc05883fb008e101c0d580ff0dba046c48883610ef2134c06580432145012e0198407074e10041d2804b06060d841af89ef125a14fc2498a2313c9012e0c6803f065e0e4201fc04b031a012c1f6803f0ec61b54019800d075226d44d5809911ba0c840738991058e02e438e81a506da14c406e86470cba195433586670f5611c40bf868d0c0a15f42d680b7069e07ec4d687f910fa3e4205cc00d007e0fb43b189ab0132237407389910dfa0b1c1908033136a012c14d86d50302246c05c8351020a05141a880b9058e0c8414d86d50a7a1fe440287d9021e24dc15b908f0c09043e19086e7042d0416323865d0caa18142be80531b3d039e019800d136a426429680e681330fb401f8763001a26ac01989b5030206a40d7847122f2) (q (ReplayFast.packedGroup 6 0x37641d283e11f65029e0a5801d005e004c0218401014e0d740a6810500b6069c05082d6820b0074017835d029a00cc195879102ed029e0a5801d0066015439e832b005e0ea41d290b304161024200805d0cc219e40c2903720e213ec6ec80130f221e3437c8755008604244e1896903f6192c05388c910f63e444df81510b5604120c2c01d0066100402e814b065600bc0098791060205340bbc15109f505d62618693138217944fc4153921a242c2ef890082a30074017814d080e0fec00b838f0e1a069c8988ae90a1a21020a6c3fb0e1a011a053c64b06ad01560098033074a01543c687910efa28044f783e5096a271a02ac14d00660e9410580550d320f9400e83a5138e00bc90f8dd913ca0ee47a48dcb00da3eca02ac033074a0f9405380130ef61ddc01983a9074a42cc00e802f02a201544fc84b513d1015602a89b1096a26aa02ac3a500aa27ac4ba8451054e37647a54055874a177c7ac82a712de487c02a896c82a30e944e189bb095626dc7c1852a829b00cc021840100ba016c0a5814d0dbe0b5c017414d8802016c02e83a5138e00bc14182d6829700cc605411d823a066c0ce89aa823b23740cf88e480ab177c22883b91fb900ce02a803300261df43c886690cde052c1ad860b065618041d483a5216600740a68b61023a004c3378151205209aa0a8c35b071e0fec0a98046829b01540a5835b0656010c00e840100ba016c0ff838f1176056434a8f3a806701543058609138a27fc019879102a100ce02a814b06b6182c1958043003a00cc1cb8a030dbe08820a5c01d04ee052c3348663003e004c01980010de2280a0a5c60b00aa18240a58791029a27144ff8151896a27b20a6c5d70c161824300805502961e443be814d0cde00740a883850f22082c20081750212270c4df89bb02ee016c48e8b61017625a4464887b141505de0d384b911bd05d6021840100f2003c036817500ba016c000815f03fe312c8834175874a36e41e78dba82a706b4017415180aa0cac00e8409003228bc1c7414d9402271c25a89ee82970154009803320be280a08ec3fb0092102400c84fb166a40a4522895112b2256c4b0894b12ae165c32584511e55015630086090c16175c1d483a52166010c00e840907f6006400687550cde19a41158055009204744ac895b12ba253c357831b0dd222cc40a814b029a09120a5c3fb0092100402e894b09f62cd42cb814a829b254400e840106c62d84000805b02ee05d41dc8954823b102400c824f000209a202ac22b001a19bc3aa86090c160ea41d290b300860074200878f00aa000402e805b03ae08d40bb811d13f627140a689e2823b10040eb805b0002175c08e815106361ba44548801033226744c9814d132d054620081d700b600044fc89c313c205361dc817480ab05343c7822b001a19a4304801d074e0e94153805502a20c3c18d8319131625d4475828f03fe029c14c818509f2274c1818493092e27820a8c14d0f1e0a9c115800d0cd219bc3aa86010c12175c00e815302a220444568165023a1ba44ba81ff014e0a641b18a0106a6267a0a9c00d0eaa180430485d7100a22b40a9816593fe29dc4fa41539006231c40288ad04560034334866f0eaa18242eb801d023a1ba44ba81ff014e0a640c28a01068a24a437c874502ca14744f04151829a1e3c153800d0cd21d54304801d02a227fc0a9897482a305343c782a7001a19a43aa86010bae00740a889f512ee1abc0ff80a705320d8c0c286e914060d144d0892b1152059437f88c313c614743a24151803a08ac3c7814d054e0154006866902a205dc0c284a312d906160ff885082a3175c006875504561824337811d0dd222a4461801d0f1e053415380550cd205440c280a70ef612d44b7418582a625e20a8c14d0f1e0a9c00686690eaa00748648153122a14740b2896c80ab0034334866f0eaa182430585d7138a270c4b4811d063607fc053829906c61ba402a834506d222a44598801102a05420a6c14d0f1e08ac00686690cde1d5430086090c16175c105801d030a04244e289c3137e1b6408e831b0afe1ba445488b3102a06240cf818b032a066c4dd891d1202237c3bd8479032605dc02a89b700d626e437c8455177e1e720c9cf4b0b2e3d820c4c31b032e299c1a28b6112d1061600e83a5030a3d241ed8f54830b1e3c115800d0cd219bc3aa86090bae0ea41d290b3003a06144fd89f9023a0c6c37488a91166200440a818902a625ca0c4c9f9063600343aa8a5c830b00740bf83b9001a1d5430086090bae06141a4818900a605dc4948193032f0c6c1be8811115a1ba435686af13e9064e0c5819b243e23520c4c3490eaa27844f189dd0d5a0c6c37488a9116621dc40a8a0b06fa27940cf877b13b5061600686690eaa18242eb801d02ca27844f1896d0d5a0c6c0ff82990dd20d142df4183a1560df20bfcda9079e36b20bbc3a7074a453a0bac3a518c6486a0b2d21f11790536115800d0cde182c1d483a52166010c00e8165029a26bc4d28175117a05dc1dc82e882ef36740368f1c82cb1004000805b03ae306490d414d829a08ac00686690cde1d54304860b003a0e9c0b289c302ea0a9c4ba81ff014e0a6411a8a01068a0da44cf86f9125222f419d84f910061a6c46389e10a3a43220bac3a51df23bdc1e78ef482cb182408e85d70636) (ReplayFast.packedGroup 6 0x42b4120411f81f6118c00b8099016a0fec023800d0f0e048c1e1410b8216241a07dc0fb0156004410583a7074a00c401680d9217a123c38d89ea81f700343c38463013202ac2a980110416101c1d38401074a00b40d380d9091e14ec7f24099801a1e1c04c801701f60cb40d6911f0726092c1ad868e81f70044105802c813300342318017016606b43c3824b002e118c05981ad065a00340088409080e0fec1d48401003e447c1c9812b072a016c18282fd027a229415f80990022082c00c81eb00620f345ed8cf88157118c0068407002e1e2405581b10a0602e4060848d027a462409540ab88c6003400b80fb215e02ac0588303001103ee008820b08c6005c05a802d001a1e2419681b3023d0266105801903d60ea404c86c701c718ec2da40c1801a1e240d88503017212340a040aba15e1e2400b8f07209a06cc058403f896623bc24c921f13c9004601f80110156102400c813681570cac3aa85d0802300341d483a70022252436f8701015624fc02186a90d7e038a055c01112920d8401f8755005a06cc6d24011807e1d5400680ab127e03ec4a2873d002206cc25988d68023003400b8123005a0cb451e85010a460d7c06080108247100402e82b9072903ee00f81170b0203ec4a040ab8eaa007c3ae8945022e02ac4a0860701f70eac49c40e38956251205bc1a50a36244a01fc55f00190076513801d0dd62f0c5c780671861007620480190802410c3d84013855e067c755400d802600c41d284a9002600c41d28a49007e004c016921f13c2251405b8123001a00641d389f30bba00740e581ef113a038c4e98213092a1f4c4f5887711861e443bd90891362280424190c8803b007403c8013007e2514018800d017600b400e82ab054a0abc4ae89751362052c13540e38026007415282af12ea26c41ae8193106d02de01f8013006200340b280bb003a00644a189f90f1a053430389af13e21bcc157819703de081201fc013006200340b2802d243e048c3aa86ad007e02dc071814501f505961d285f907c9051618f81f90bc2144410b40fb93d2127c4ef40e3807e004c016921f01c502de01f8013005a487c05b80e3927a127c49f40bb874a19bc1f240b7855e0c7c01f81230d5a00343aa8013005a00c400e80b702ea175c2fc85ff249e22c43ec82ab054a02ec4f489e703463e640e8835d039628a44c240bb801a1d5409186ad02ea175c92788b10fb2004c01885ff0bf200b418f82a5017607e407182148177048c00680bb12e5038e90f83a7093e03ec4ee889d03a2260a05bc03f002600b490f84e680c3127c4d4403f82461ab4009802d243e00343aa8031074a1e443bd8a4907ca175c2fc803f00c20c7c92788b10fb20abc4d489ad135e3e640e880e312f9018609186ad001a1d540098199126d00fe09186ad001a1d540098061128624dc4a4894106361be437488a9115622cc43b886b102a282c8cf80b7126200fc497406182461ab40068755063e493c45888b30fb2205410b81f900c226bc4f880b70402267411a895a824700343aa801300620e944a381230f161e444ff89b307ca292418f82af0bae17e40c481648247004c01683a713da051406d921f13c6127c24a89ff024627520a2c9ed0026003401681450eee27fc90f849f13c505164f681451366067c0098947055e007420384011406066c0a885391d590516006877d0f1a06744ff400d802600b400e800d065a05120d2c5130a2e04e449e4199854e0ab418d86e9126224bc4548801046a066449a41a392de1e444b340bb8eaa19644d7895b0efa1e344fe89f90d5a493c45488c30176249c0d190b1046a26720d1c5130a2e04e44ef419d93da127c0a889e28337144c28d8517125604e44f14197832e080c7bf41978b2a165c7b84145a1d605120c9c02d01b200220c5c0011b6d062645889fb0fb2090a0c2c1b3206905de0008d0e82eb0e940099282829b1b04018802d0c0616da0a5c35d029901a6034806519d100ce68980631d51004e0a58013006627140ba89e3094a128c24b88ed13fe48644ea4175a43e00ba0a9c46502a612cc25689ea82a7239407d88ea814f054c47180a711c1054e0a980a7094227320a9c9db095a2722082c153020a276c25c89e082a72394475849f11c5054620383a708020e94245848f019214fa09cc3a7074a032424941099402145c4f54105894e12844f540a789361254472401380660e941f2801280ab0fec90480a08027029c02a873d002600cc1d483a52166082c00e840707f6005c08282fb06121b741198793005e04240ba81e5009202840d491310ae206bc420815282130e9461d8c7718fa31ac1e7807502a206a4602410580660154053801d020a04241d281388213010c1d483a52166082c08489a502ee00bc16b815082ef1cf420484010cc225a41538a3a82a31cf41d3840100b613e448e869b137214747f68f6b00da379a082c04300660154105801d0802041408481510c8e192c33c896903fe00bc16b903700b60a641b18f9a82a300bc02a80a7003a0ea41d290b3006604144d2834d00261d5475b88c70fd61cf420483fb08020cc40a8817700ba19844b48db71ec6014c0358067123a3ac434f8d1c82ef232c40a80130eaa010c16b891d03160b9a0a8c20b02120ab4153895112d21fec0e581e503c616ba082c3d9074a))))) (q (q (q (ReplayFast.packedGroup 6 0xc40568078816702a404840ad8012003420383a7080209dc8e781bb0a7e02a434d82ad015902be18d8183017502b64ae895309322552043c3a901c500c600683a90c8209ac018800d00aa190413581cb003a01341f687710efe004c0c084090032021c27581ef03ba1ce412386f70cb202b405789f313f228044a281f90bba0d341578f92815f0c6c05780d7016e22c405987d913fa3e644a440d78956273a056c0ad002102de92880bb128502ce1a688a91166230c40a874506fa0abc05b40af863624fc4f385e7055e2962043c00d0c8209ac0e5804d07da1dfc1d483a521660dfc04389eb13ce26144f485d902f5021e006837f07520e9485980550c8209ac0e5801d009a0fb43b8877f002600242038401010e1c1c07a823520b206ec29f873b012225d44fc8a0112520a9c325851b1edd021e0c08087063602bc4c389f718a6426c8744087931628044cf830f18a6021c1a940af83020c6c35780af13fa2624629840f05d62042057c31b030202ec45588b30fd62054534897b1f62022c06b8537132a149446d401d809a0fb400687710efe015400483a9074a26c44da801d0c8209ac0e580af135a02cc859837f135e25f41148a47115222ac43b88010fd6282c7d88967011608d409f81e1132102ce00489ad03960fb4006877f1362102400c84eb126e077418f9251048e22c432c87d91f3226ba057c00d075200c636384f503ca17fc018401d808601341f68013001a02bc391801c815f01341f680af001a102400c81dd048902be004894f001a006436386cb0e5207c4431404d8012003420480190eaa01342f490ad1c4a0902026c00d16ca00343aa807901ca42b4004804d126d004e004800d015e02cc3aa80430c9217a400990bf0239004e00687550012010c32485e902062d9406e84b1022e03fc2ae801281ff00344f380e501fd040e5b28019215a3e5a07fce9103a248844c240e5854e0abc2bd893081bb00345b280090183037401640b3815e00341d483a701660b2c06040b380aa04f407283ed01660024006840724821dfc3b889b1133e28041a386ff21ba200c46387450a26042407dc13913c1030638380a10d5102ce059807916ba338a059c00d00aa002408e80a90dca0242058c1530123119490f8090815f003436586bf0d92015400b81410166119490f8091013327ac24a89e0812312ac38d4055801a015404886c90d7e054a048c0af0012015408e81bd15520034324809111a605442508904812302440048055023a06f4554800d02320ea41d38098815f02440048055023a06f4554800d07520e9c48381190133030435440918012015408e81bd1552003420383a9074e005c1f68093012226ac4838099015e1aa43838b65020624fc72a82af21e502664838009037a005c2f6811481230fb40048055037a047400680170122026405880ff0d7e1b2c07d85e881ff1d84554800d015e1924211891113ae0aa407f4091801201540de811d001a0c7446e88ff002e02c44d384e9012237f207fc4e91bf903ee00b80b50ed238944e9890d131625d42748095054e386a05dc6af0bb21ba2057c009001a16842f440938dba1b7c2f440558126005c006840709be040c93483a9074e487c05786cb064e0b8c84f81dd0d520b8405d913100a902be006831d015e003418e8017016a101c07f8103001204540ac80fb0236042c4d384951351046e4c184951301042e03c82ad054e222404a896b046a254a07dc017016a042c6bc87c700f102de05b89488127003404980db243e0c7408d80af920a240c24a89068127024c0158009001a460c47f890711e60abc0cf80131d4e0c7421d40938012006420080170126460c47f890701d202840cf845115523aa4153806911f249d46c440938032005c06d921f0236241c074849d1209002620480191462063400680090f12061487383908013063451a818d0012003405789cd0126275c07d8787072103ee1c5832f07da1d744e94093812602bc2a9800912060634006877515ee0e448b091b902ba047c15840af81f602bc898411f802e463a057c00d0126005c1d280db015e00b491f822b07c903ee2cc800c8183101c00b87070e4a040c8c140b9801a02ae1d3830681330c740064093801a0e9c00b80ab0132010c049850301720304246812b1e0e369451580b28127026402180930156003400489cd0a0a02a439b848d025604da04cc093001a00241d3878901322732049c0ab001a024c3c383948127048c00680ab023e010c049812b01f604de87383928257102420383fb07521004182835b06be2294920409381260034004813702560e0c1b087370a0a275a09bc0fb21cd04ae04980ab001a00241d383930eea02644eb4093801a0e9c04c800d0012048c04983ec82471e1c00640fb82461514055800d001202a407d84090032086c6d241238156048c00640a98152035a091c78714ad047e00683a70246419c515854501560034004811e824715140558009001a035c08fc24b01f71e0c23240ab8156003206bc6c9002102ae0d681b1074e48ec0a980998d92141423a40938eba48ec4e94011874e141423e40098022082c049800d00123e3c0164009801a024c8578463002e02c406b8008812702ac231800d07f6005c04c80470aa602d407d811f022a1e1c204801911f6024c469832d067a) (ReplayFast.packedGroup 6 0x21e0898ce0807f3ad4043803f011641041ff808f1f0a0a048159195079a09b42ff8ec10c9e3af2037c25904ce30b4037408f81163acc0439041084e00fc1e78415086a00e475c885324ee165c410881920d6223441f82311d8219b41f6888b08a5022e3e0808681130894205403f807e3622043c03f08bd01be004911504ba070c02483ff0f621a3434e8271203e43442d64065879e0312031c46f09e100fe26e803f0c460004759405d8012109c024844b09a208dc02e403f909a00fa030c0270ea50156234855b0111013600480d0807f000476740318012208a017cf4f000236c200fc3db08a5007600e801f00e6019476380011b19007e00e8ea90e123a9a00ec06300e201bc6d684bd1e950066004836b1f29005e1698f528027019c6d5401195f6111c13682cd079500360138cb080130044004800d0b021e040174009803a0024009801f07da01540188017031e1d7c02689d2802f007402a801307f60034008803f0a06011c0218019002e1dcc71280fd0c9211c43659179016a018448e896901d2030c4c94061802203f40068e250ee60074009801f011600c600e80550062003201fc01d00aa004c00f800d007e274c02680318d8e021c8148030807f0074004801307da1d7c030803f13ad018600e80550086004c008800d0e021dcc71280fd0c92314485a8061003a004c00f808b874a05f404580531749022e00e8013030e007a030c9b7093226e202ac011002600341d283e5117a28f490f85f90c16175c00483ed00aa03dc3af8a01128a27e4486834d062e0abc0fc8195212d01560308055001a010c32486cb00221dcc39e83a507ca17e430585d7149200243888927124a244c20d891680c3003402186490d96389439e83a507ca17e430585d714920024388896312e625c420d893080ab002400683a500220f9430580430bf20064712820901fa1b7c45e84090a8e195c0ad404d93860eac4f940098022002400680550d92269c009801f0d8e26b41d589a5011e26c4365897d062a01341d283e50c1617e445e8937135e28f40fc88ff012a0fd202ac0090026004404789b1001a018445e921f1352126402a40619816002401889ad0026007c008800d134a0eac02ac0ab134d013600480130022023c00683a90bae01343638aba809b175c4d88229135a179c3484031801a0ea455d401d81720042009c00d0f0a0046004800d002600741f6877f13620024009801d07da003400887250e5626ac1d483a700861aa43718060803b0024009800d008600742f489b10c921b24058401d8eaa0024009800d16ca0302009c0090022003400e8505002604740cf8054802700740098755003e00240498011001a10241fd83a908020e9402188a5081e00c403c804d1d6a022c67190631d26165c312408b8292003a026c40f002200342828755003e101c00c8f890266033c026842316ca04d416884b103de14d422b81d119f101362078755003e033c0088407001a14147c4800900320b542f487012142183c2c885971a520ecc67c40318026002400680e5054e2d942f48e2512de1da44ba401d80860034008840707f61424364800900261d5432485e916ca135401640138022002400683a9074e0fb4395872500861aa40098505003a2fd4440847a803b06540cf890680270fb400986dd0dc6024404c84648027004c44c800d00221c9439585408027004c008800d0e560e9c00b85050b45004e00680110e4a1cac1d483a705921aa437182fb0dba0b8c082840707f63e3c8164011801a0fec009804700220b243658f8f0c920072008c013109a0024008800d07f6004c0238031136a022c4d887010099022e38086bf105500c639e8009002226ac0a889a90062127c4d84031801a0fec00982ef0091004600683fb002601240238031014e0bbc4f58011009b09540584011806201341f6800d130a1dc44f783fb0026012402382ef13d61acc34680b10012003400880a901160474572404d801a0fec009804d009100c600683fb00260124018804d8eaa42b2018c00d07da1dc4006801d014e00c402640a7801a0fec0098641009100c60cf800d07f6004c024804705de00c405980a7131500c60068707006101360cf800d07f6004c0248047080e100439c86bf009a262c50080a7133e473c11a805b0a7e24a44ba80530a360a9c12c8db0814f0c3c5008c53101a230c85892270a26042407d8928809b003435f83fb002602cc02340138026003402680ad0d7e02bc05383ec815f082c004800d0eaa17a471290ad058502b6026820b0086004c004800d0c92029c1f685e921b200241f686ed0bd1029e33a81d8809b010c0098009001a0e940268649028e24dc25883ed0cea4a0a026c04d001a1afc3648013028e2514255893a809b002400689ab009a04740ca89070152015600686bb0efe42fa026c013001a01544c2804d0d921afc35d404d801226ac18780430536003432489ef069a0dd440887ed014e01341f685e916ca045c49f89e703a20fca053c6410c76255c5a589e680ab010c0098009001a1b2c32480550ce619c41f6889f0bd1015600686cb001226ac0098737009b010c32489ef069a0a6c1d483a50eaa19b433a877f0b5a17344f589e7015e27a2018c151063a265c24a8994803b054418e80a6802701341f6801300aa00343bf8771003a)) (q (ReplayFast.packedGroup 6 0x354c6a080af1a9e16541068040806f35942e98cc6801b067c003c00d2372011c0708fc7000e003c42682d3006e034433c8fcb02fa320c7da40e1800e21340238f7f001a46e40278007001e010c1698679190622f40bc80e101b247f46349172808f001c144800d800e213407d8dbd000e0034007814707c628843d288bd2262082c2fd8477078e0f241fc84431e8e011c024801b035e09240df81b101c636841ed8a16828f19e4003800f1b7a051c6df840f07b636640aec0271eb60fc40474147a22a04c40d5400d801a03ee0cb800e801b003c0a380fb001e36f40d48dbb085e063400640fb801e065c00780fb028f01b46df40fb834a003c08c847707ca03ec2b781b081f7003407d806d1b7503ee1e7881b20d620fc0fe8238801b01b46bc4007832604548dc800f00020274003800d028e01cc65e85d31aad003608a8001013a003c003800d035219bc0398cbd1ab6012c6ae400d822a000404e91b9001e001c079811900e6355c0d98d5a800f0454000809d2372003c5ae8ad501f605842239043028e003465f8ff3000e335a006c5d3001a023a0a3ca6302be111c821804302c62bec1d091b901b6469c0ff88af028e39341e541478c3616c42e7869d09c2025432187b081f704548dc8001013a003c5ae80fb035219bc0ae8147036a06742b984770ba611a44178cc6833b359465f819d1a8906d66a48d63198a0f3c17a40fb822a46e4000809d001e2d7456a80f307ca44c469680fb0367174c660816d1971051e2b0814683630f6c234832483572e0489d91150526049c8b5868d0d3a16b431b41a981b622f20d3c0db20b9069633f809d0cf901861e980608347325408d8ca0833f41e408a419d879e47a20cdc42f0c2d066621a84311945065e0368db8832b105421783cf18ba49da0c9cb5d1a3d063e1ed83e11fa505161e291f702890636012808e81db0f540b880ec81f703ec04740ed873e03b20b1c3e30742058a06fce15027a037c735418980d636a209ec3e10279061e1ed87d0830b01d40368d8a830743b400f417d8c26446c74387b310760f548e9417ba24e3b420bccdb922360b4c7ba839f07aa07f441d8f81013e39da018c1c309de44ac0188e0482eb153c1ed816ba542007a0b2c3dd085105865738a62817f0f541f08d46808320b402040a181424a5a02dc44d22e201240eb856500b605e2032c06d1b29001e0328007017e35120aec751245e4a2a0acc84d1a39055e005807882a7002c7a9415199f2046e013808e81fb0f6c60f40b587ba046c05a40f382d603cc07e8d328207107c081414d87aa0dea010c3db0041007e208801e8123010c048408f87b6023a0a4d055029102d620880b48297110c5ef4113885e044a009c0131145047e3aa8ae081672cf4592409d8cc6004a045c1610375016e02d85c90166076c0164069823e37647d94013813a41c40a5809d011601a457c80128297027404591c08293227c29981f2828f15246b24139880a155c603408b813a41c409c808a827f04fc007408b81160272052c0a518e5022e2229293001e01e408a807300ea022c6714099888a195404c83ca828b031c00d4141888a195482983ca827f0f8409f4115822a003a09fc3db1ef9045603c806d0229022e0ea8c88806700cc02fc08b00be01d4201413d87b63d4207ec41701f904e67c2809c800b0014666413780ea343a09ac0711a1d0276169809c806700cc64f872680c71064031409d909a02742a541259a064ab46af411f87c237647db411d80d600fa04ec84d013901561ed805480c72b5c42c8062813b003c0928135023e047402b8445194a325464d83dd0b2a104495688210f2e199c04e8c97195608348b34135823a111408f8667013a015c27d806707b6283c208843500da33dc1f680270cee02d204ec09d014d04ae0b08156823f047c092c6671481048e1ed876a823f199c07e811d00ae199427d8cf919320f6c5078435255a01b48358d1507da20fc3fe411d80d2199c009c013228a3d52009c013193a01b4688401380e6004a089c431086a376a034c00f00d22be4089411ba1da0d92089c06920e2199c08d806d0225046e333807880d30b4c034411987ca44c2034c66700d102be5e88d3280d321340078a41193201a400784fb14820f3c208842f00da33dc68c8027016a20648359031107e0ef40578adf0ffa19941f640af876e02bc17240698ce201a208bc075007d01a6426800f00d20b4c089411580e63262089ca41193101a63388389001d00ce0348032816f010c05b4083810604948db410b82ce1d2a084c10d0369041622780a6820711a42c883ac81ff159c6ae40fd8822104c69a40fb804a32fa07bcc9b237234da07ac00b1b4103a6099810d06e10396148928a81c703446f140dd824e18a2054c61d0151035e2b1803e81a300047e440c5999a34bc65940c38ad6155c6b240b1816200b2060c85300f102ee00588691e9d02e66cd800b1de902de81281c8816b0f7445a40218042023a042c0cd00f900260048084816700242c740b180121392057c009097d02b600486108157002489c40a98012281a053c009208d0266004845c812b0024206401b8012006a049c415251d024600481c304be286c16d879e807f024401f8a4119c5024601f800b0a95021e0438eaa811f11a45f192008117017c670806d1925) (q (ReplayFast.packedGroup 6 0x222018c225221a00c402e8225006d017683183f904c618a41128043142240ac1f29293221a06bc0d681a102320f04161836b047d014e50880f4804700d401180530016017442d84151eea156c0cd885b1eea0e7c41d8ac71cee027c3358f8080a7008c42d800b0536006c6e7806b0181008e01a801b00a6008c034c00b00bb024c75940238086008c2219293009204fc711855b00ba116c41e885502222b1c73b405d801610d46dc402380160f94898855b00460f54034402380ba11dc1f28399082a114c41d90311c4611ac5948b27004615bc39b8b2d00f60efc30f407b8b523ef2011cb29164e15bc39b9217165a2cac08f802280bb10bc21a8dca80a7006c7bc404981b604c48cb8108806b022c00d8d1f006a012402b8d250892191c0c0842b0536144c7c282850cda02ac40b839901e21cdc45b8aff16ce0264293852916f62d8c5508359017a014c13c80d302a9012602480351a3e006c7c2866d0e6e22dc33583db07ca205c1cc8b3e809300d40c0829b1f0a030201acd1f003600d409d807b1a4900d668f8049006a0174080807b80160f7c0a8405d83020a6c08080c0806b0f6c1f2803501c501262eb8b84806b08941408257104a44d470280348067026c886401b803600cc21380a8803701ec095803300360124000805d00cb01d4032405d9d6201ac0c540499da201d47a9401b812e0174000842709a2159483380490492052c2218095229208ec00d80c708820f2c2e7900f05ee02c20a5c03f00ea01ac6d58d9702fe1a5a02ec14b1d4e01b402e8d8a829701d4035805d1b5100ce03d812b02960004019414b99ca017c03a817682830f740358569192a156400f413b944204be8868825013504ae03d919b0115024e0358db88117002c176407b80f6024c003866d09b604ac15f84db08864a4c021856d025e087c80b815b011504be142861d09b6110c9498043025e056c2e583a2825f110c2b68035037605042858dea8257110c9498043206600540e387a902b604ac185407b800e024c42d8007012601ec8868443252603a404d4119838248cc70291ee80f741e403d8d3907b6038a03dc0930086138c03d40e382c63c32049c0070126040407140ef81de32d2080d11101eb0a0404d8ac881c7001c8e08092814b0894140825701c61a742c287b08137089414082571c0a44d2049c0070536060427180c080f703d48dc907907be105403d8d1f07ba4ab4835883f012501ee2c991b920f2001c221929301d2134420a838d0e92040468f839d004e0f7495688211032207c446889b20fe2e545c88c991a5a32d466780390d2e18bc236807b2326092437d84cf01360b0c05290171432052a04dc755000e09b413f812f02b616ec1459271020e1ae404d41018ada163207ad07919f1030601f800701ea040406081190cd63e7a08cc1010892001c2eb85931a4a3de401383dd23ca41ac41f81191f560fc433680928183030468041198492012402283ff0b11040600390790cd604ea049c09307d903d601f800701ea040408c8a5f1f3e001c33a8e271f460fb40258f788233001c69a8d591a8634040ca867501e1040600384d10ada040406d80e902661a5488c828b1bf5040683c8007023204040af8cb7197205840ca4101a0f234e408081639ad2094434b41618ace19d4663415f800e41e433a80ef9a5a03bc68f4119a0f2001c6848f0d196233ec02586751a1503d601f85d7023203d2082c1051a01051e06d80070ada03a4099837107ca1b8c14584b681eb175c1cc803f2372001c20a814701ea164c0af8a2d07c211dc2f78b2882bf38d47258d7f044638fa082cd351ab632841118d4281eb3c5c79880f51e3e04147064147807e41e42eb813b970a001a082c02523ca1ef435240ff800e0472078c55b01fd02be20a814c808f001c09d40298052019c133800b076e10cc2de86a5015e209c1f483eb0f760b64136805320a2011c00a8337020a32d40788cce820b135c3d181048277213401941298ab615a467540fb8ad2156c6c740c98866298c2238191019200446da889b079a47aa03bc07703f9029e7cd8a1b014e0d8c83640d58c26035435e40f7886a10c401740ef80960fb2072cd7f00963792071c5c51b9244d2061c0c319da155467a40e18a9e3fca068c4e30ac606e2004c435001102be35283d7099101de8628076815b104c94040a58d3a46c203bc4310a9238ba023c25b169100de0e1911504ba006c052813a802749e4956400d886a046a004c4331b6d001e03c800d006e13cc023800720f2010c0728b5d173602b4023800d05a6001c83c8b5d1a7a013c07b803702c234c45cd8d330386006c03b80e500864a0c33c8d3904162ff4048861b04be3e6c0048013066e334410c858b099a05cc44280ee815b40a4868822b0bf2036405691732105011e01b800d00021ed4003800d0002109401b8161034a4a0c2b8872d043a04a495880d909e6070c072861b04be1edc3d84041808e331201bc00720f2010c00691b916ba00dc1d08afb02c6111c14681a5117615c41c588811a3e003c65a85d3047100de006804116ba001c83c8d1f035246e41699079000219bc00780371a5a012c65a40478ba6358a020c00716ba41e468f800720f200348dc82d316ba0104208804680c3174c6af40479a523484696806119f101066a68d3319fe) (ReplayFast.packedGroup 6 0x1c11791a7000e0004133809d0cea03ba00ec0010ce2001a00dc001013a001c133801b082210d4027801d02a204146ac401d828e00040038267013a19cc077401b8002001c13380bf013a34f45cd8d311a72480c414883f01f234d40748673159a00a2001c4111dfd000620780010006006c00e8001000612f422c401b819e001a001c00300e6000200bc44701410026888803280070004038800300120046753800b1b150026001802b000d000e0338001801200045108011003500060008025000e00240188017003601d401f8c831b16363c0018d908037009403c401780620004012801b001200b403a80010012006c0128031005a00bc2ab80350072005c25e819516fa062a00bc0171b5100e600d80250f72000401780f7001210543098039073a12f42cb86bd110e0a5432940399b52320c83385651e9238540288e6a806b02e425e8d96805b001c20a803f00ae320c6c38d8b1b0a36446ca839d0c2629844438295005900c601a80250012010c0188057008a01ac0038049086a00e4036839d000e10547488eab0b2e1ee426280d4808b01ac004803100ae00940038045009301b475840458036009401a8043086a00e4003804500da3a42022c39d000e10542cb87b901aa1334016404380d6013c003803b832e3a9a01ac001004a476a018c0ff004b006c004802500de03d2012c0010012006c012823910b600ac018803f001636ec2ab819510a500c683c800b000636fa015c00b1b710096000801b0012009442d8239023a02bc001907910b63e1a012c23910b602bc7ba401b9a3e12f408a8d1f097a32640358009003600fc510801b1a3e12f4000823903320f6c012401b800208e400481010002347c25e8199003605d464a401b8012000468f84bd033208bc1ed854f0ba6006c0b581a71961006e1ed841502d6053467e40098002002400d802b097a001c22f402d8aca3952015c02d005612f402e402d805a01bc019402d87ba00ac11c8431233607140b58852805708e4015802d20f231e47cf84c50a9200c452f8e2a806341cc031402b805600b606e81c3014900ae52f823920f2174c00183dd086238342a7816a8037002425e801b0229008e03091a71981006e0978009102e12f40008199082a0f6c00d80e118ba41241d684691a01006e00d8009097a04540048817097a00040cc83db082a008c01281410241009620a854f11a2337a011c3db082a153c229883d1086433c3cb904907623c340128cb1234e036c099820b051617c43738d0a8037000411c40118536001c08b40098002002400d80230536001c20a807500da00fc0248ecb1b16298c2a791d30286210c44d802b1d9201dc240801102f500ae01f8415084e159402d80c91da1008e14d8007082a01d403680491d963a540598d8b23a6093441e90e505a6461c768401b80120a6c003807519c9002600080091a3e006c20a8023000e04e47a78ea7027a03dc7a6845300d6210c41d8da9113620d453181430a9a12040088016804701a400d8f7d0016008c21884351ba1008e01183e1082a114c41e885504723de412c8fe3141a041c8928e228047156c2a78fc6803741e420a856520ce466c7a780df1d4d002600084150012006c005919b0226008c6e78dd11ba6372c2ad816d098a120c1f08dd7189a474c39e883b20620eec82082850c3a16e43d340239eea10540a6823880370f94021841500623d3c6148f4902da05347a982971b51002620a8d0f1a6234dc005814d193500060008075004601e2000c023003600b40158001000e00fc221844109020024029803f00da28841ed807a8013001c01f80571d56034400483db08d24804006883f21a22114263402b800e00d40158075006f320c01f402b805600d42ad85130176320c7358f49030e00ec265839f01d6005a01ac007030a001c0c48ea6805b008c0168001008a006c01a8053022a0f6c01b80070852105403680fb08d2040c40f906b209620fc22983ef23f6445201bc0071d560f6c0688d871d5e040c21a8182805b0114011801b006e01d40164037800e0a1c6878c2900aa36a422581d710d219345fe803680ab001c0358ea6808b008c0228001000e006c0b2800100aa000401a8007001a01b403dc15d1b0900360038e91001a361a02ac05300ea01ac6d74053800e1242022c023008900c60038031007d01261f08ecc808b00b401ac07500f100c603a8f50805b001c759402b800e3b2403a8f4c8047006c01a8031006a00ac42d80230036011401f802d01ae214c42d800b00d606546dd4045806a00ac42d8023053606040228853004e05bc0474045830200ac42d80528057008c01a801b0056012403d8853004e0114083808f07de015203dcc790492214c710855b20922084835888d107e028a02ecdc300d63af2024ceb9005b002c0358dbe80570e640118c79006a006c015802d08ee156c2348b4f0ade212a016d13100920f92015c0350302008c005801b00a6110c94980491c4e36fc56c843520d620fc82082591fc6007c1fe81270a8a00b410f84432526010c02e802b02b6042c0a2405d88864a4c0219197037614ec1c08489202d00b61fe87a9005a03640d781ad03420b0c11f853b018e0062024c4432526010c024405385360302011c0350036008c018c03100a618a4131805d185a03d202ed02b0bfe)))) (q (q (ReplayFast.packedGroup 5 0xadc8284027a55a41ac41f929123a60004005800d0ce601fc6f44025801a002c6bc8001009619cc1f640238002099c006800b1931007e005801d9b720036033800c8033000404e80071d6100360368019001a1ed40004019801a00048388001013a007468e8b73003a000404e80191ab6156c00682251a7a063c21a91a70006331200cc01d000202740278b75003e00040068225003a027469e91a70032010200fd1c1001900760358067003900660038443221a4a4c06c8018803b0034027800120e20454006800120e2007421a87b5004a0f6c00f8cef08d248048868023107e033467a884500f9007e00090710f6a0f6c11284e30ce6469c078885f015a20f441f90cf108a206c660801f198d0096000800d0f6a0894838801d09c6339469c8673234e218407c8d3f107e211400fc08522190076006804f000241c408a800d000241c400e8a21003e0274112826500460524013802500520fb46778ced018615e4373874116da48bc61b82c280530024006402799d63574888804b19790066886800104ca08943118487222213cc8d78119002a056c1c081670586006467340238ce6000200fc00d000241c40368ce51a1e4444886809b00190076006800120e2013c08a82250f6a4a0a006c06b00ce00ac00f800d003a013c02f401f801a0074000826719ca104466f8ced007e10d42a783db003e20f486792ad10b633ba00ec001000e19c421a8001000e099c00e802901c203cc1ed8453107a433c0118027005d008e000800704ce0074079802907b610d40708453107a433c09288551716340401680db011a041c08681bd0ce615ca00ec001000e19c4000800704ce027400e8d3d1a12358c6b48411004e02d46b88001000e099c1c685711102174c65a401d8002001c1338029082219cc00e8027006600e405a802300c208b415b8cc120a2036c0998015236d00e61ed8411002635aa019c3db0822357c6b282732559007600080070ce6099c01483db0822340c68591d30a9e174c41d8cb1106a036c0a787a90106332a006c435001a0074019801b006300d4015c84d0001006e000884d19c9003600d8435009e00040158033006200d4133803900da003201cc06d1d5500d666f811b19d500c600d802b009e00c2019c025003500c60008ce504ce00ea016cd01031a32c2015c4350002001c133802500520f6c07984432526188c243802b004e00b406d91a7232e020480b838103761514229883d219e00be95683af08d23562016c0270002001c13380f3086a217c1d7906b107e114c33980f080570004003826702a23402014c001000e099c68f402580fe000200dc03f0036) (ReplayFast.packedGroup 4 0x2746548267000e01946db4003801201cc00480750022002414d800708660034000803f0e06004c00d8015143e0f6c0948ceb00060244657401b800e00c2009c0090536001c01f80130036111c05380008037003400090711925004e00880090536001c00a8411000201344268ced07b633bc0098cde802b002414d8007001a00ac6494011801201cc004829b00ea001c00d4009801200540388010802b007c0104011802a10440048011027a003464b8b8f0ad24a0441e90cf15b232cc0008091004300240158071002a1044008813d001234642fa8cf6803f41c40004015802200240158134802300240388022801300340008009000e04f40088eaf002a21340434015801a001c6c38bf10002007c7488091001a001c6c38011000237cc2e98014803f003400380110822361c00092ad20d620fc8e98015809a3ab2004c433001a00040058267003e002400a8c930042363a00ac00104ce002c1ed8433004a08948d38673002a10cc006802101c900960008267001a002c2198025001a068a012c0211b7d00560068c8f1942442c001400987b6002400a8001001a002c1338c93082200946c891d3107a433c065858b00b10096000807f007d0056006800b0002099c01f86190822009c6c24009801200948d38001045a036c09991b7002a)) (q (ReplayFast.packedGroup 3 0x5403a800b1a2a0f6c005919d10d2050c002401b802a0044004800b000e10cc00180010f6a00d2008c001109a004403a80090016001c00180010c46121c00d801787c6005a00dc0150012002c00d8d17171e001c008856908220e7421980031a220b940b8810f0a4232cc66680c509ae04b4313816901ce02da00dc009009a000200ac02b002200240058136802300240058007006e000a004c009008e0002004c0010ce2000e00180090022002c0388007000202740398eb0802300040068003013a371a004c00900060044009c0750016001c000809d109a33ca008c0090016000c000809d02b10026001800d0002) (q (ReplayFast.packedGroup 2 0x404e800d00160562006c005001a000404e8ca904ce36da003c005001a000404e81531bad0016002807302ae001401e801d022a000c2eb80fc800b00ac00d80750012002c00380030002188c2438017002a002400580111a2a11a40028d17000e15d40948d1105ca03b44e5926313b1001600d80110012) (ReplayFast.packedGroup 1 0x3c00080730002001400980088003001c0028001000601c400c40038006175c0914001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33751 : (runProg 6 (evenMask 217) (s33751,get4 s33751 0) p33751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h44 h56 h66 h67 h68 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7837,(R u1 Z3 1)⟩,⟨(R u91 Z971 91),Z4728,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),(R Z6320 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2686 120),Z7199,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1176 85),Z5181,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2170,(R Z6620 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2915 57),(R (R Z7350 u30 30) u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4152,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),Z5616,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2369,Z6953,Z2369,Z2369⟩,⟨(R u121 Z3132 121),Z7509,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z777,Z4436,Z777,Z777⟩,⟨Z1640,Z6034,Z1640,Z1640⟩,⟨Z2511,Z7056,Z2511,Z2511⟩,⟨Z3302,(R (R (R Z7695 u30 30) u94 94) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u68 Z1025 68),Z5037,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1914 37),Z6396,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7236,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z488,Z3835,Z488,Z488⟩,⟨(R u8 Z1204 8),Z5301,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2230 44),Z6895,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2941 121),Z7409,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z695 u30 30),Z4224,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1404 27),Z5714,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,(R (R Z6983 u30 30) u94 94),Z2404,Z2404⟩,⟨(R Z3184 u30 30),Z7535,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z804,Z4508,Z804,Z804⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6070 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2567,Z7089,Z2567,Z2567⟩,⟨Z3373,(R (R Z7720 u30 30) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z272,Z3692,Z272,Z272⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5090,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6486,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2794 120),(R Z7268 u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 Z1245 120),Z5409,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u44 Z2249 44),Z6913,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2974 121),(R (R Z7442 u30 30) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z723 u94 94),Z4292,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u85 Z1493 85),Z5778,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2433,(R Z7001 u104 104),Z2433,Z2433⟩,⟨Z3219,(R (R Z7639 u30 30) u94 94),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z859 65),Z4572,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1791,Z6122,Z1791,Z1791⟩,⟨Z2616,(R (R Z7123 u30 30) u94 94),Z2616,Z2616⟩,⟨Z3449,(R (R Z7743 u98 98) u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3753,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u85 Z1131 85),Z5149,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2112,(R Z6534 u98 98),Z2112,Z2112⟩,⟨Z2858,(R (R Z7309 u30 30) u94 94),Z2858,Z2858⟩⟩,⟨⟨(R u68 Z608 68),Z4088,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1355 u94 94),Z5491,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2325,Z6934,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7474,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,Z4368,Z757,Z757⟩,⟨(R u91 Z1586 91),Z5822,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2449,Z7028,Z2449,Z2449⟩,⟨Z3274,(R Z7664 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z918,Z4640,Z918,Z918⟩,⟨(R u44 Z1835 44),(R Z6196 u98 98),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2656,(R Z7150 u104 104),Z2656,Z2656⟩,⟨Z3538,(R Z7774 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z985 u67 67),Z4928,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u101 Z1899 101),Z6340,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2691 120),(R Z7205 u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z455,Z3811,Z455,Z455⟩,⟨Z1182,Z5199,Z1182,Z1182⟩,⟨Z2214,Z6664,Z2214,Z2214⟩,⟨(R u57 Z2929 57),(R Z7360 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z672,Z4168,Z672,Z672⟩,⟨(R u91 Z1391 91),Z5677,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,Z6957,Z2377,Z2377⟩,⟨(R u121 Z3143 121),(R (R Z7516 u30 30) u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z783,Z4452,Z783,Z783⟩,⟨Z1650,Z6046,Z1650,Z1650⟩,⟨(R u121 Z2529 121),(R (R Z7071 u30 30) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3306,(R (R Z7700 u30 30) u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u68 Z1029 68),Z5065,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1941 101),(R Z6456 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2762,(R (R Z7243 u30 30) u94 94),Z2762,Z2762⟩⟩,⟨⟨Z498,Z3858,Z498,Z498⟩,⟨Z1212,Z5321,Z1212,Z1212⟩,⟨(R u44 Z2234 44),Z6899,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u121 Z2945 121),(R Z7426 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z701,Z4244,Z701,Z701⟩,⟨(R u91 Z1424 91),Z5755,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,(R (R Z6988 u30 30) u94 94),Z2412,Z2412⟩,⟨Z3195,(R Z7543 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z810,Z4524,Z810,Z810⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6084,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2582,(R Z7108 u98 98),Z2582,Z2582⟩,⟨Z3380,(R (R Z7725 u30 30) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3718,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨(R u101 Z1998 101),(R (R (R Z6495 u30 30) u94 94) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2817,Z7280,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5425,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2284 37),Z6917,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2978 121),(R Z7447 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,Z4312,Z728,Z728⟩,⟨(R u27 Z1558 27),Z5789,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2437,Z7007,Z2437,Z2437⟩,⟨Z3247,(R Z7643 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4592,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1815 u67 67),(R Z6130 u98 98),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2630,(R (R Z7127 u30 30) u94 94),Z2630,Z2630⟩,⟨Z3463,(R Z7756 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3763,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1140,Z5159,Z1140,Z1140⟩,⟨(R u44 Z2128 44),(R Z6552 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u120 Z2890 120),(R (R Z7332 u30 30) u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z639,Z4104,Z639,Z639⟩,⟨(R u27 Z1364 27),Z5502,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2342,(R Z6938 u104 104),Z2342,Z2342⟩,⟨Z3074,Z7480,Z3074,Z3074⟩⟩,⟨⟨Z761,Z4384,Z761,Z761⟩,⟨(R u91 Z1596 91),Z5845,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2453 44),Z7032,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3283,Z7676,Z3283,Z3283⟩⟩,⟨⟨Z927,Z4656,Z927,Z927⟩,⟨(R u37 Z1875 37),(R Z6256 u98 98),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2663,Z7166,Z2663,Z2663⟩,⟨Z3563,(R Z7806 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1011,Z5018,Z1011,Z1011⟩,⟨(R u37 Z1906 37),Z6356,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2700,Z7213,Z2700,Z2700⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R u85 Z1188 85),Z5251,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2221 u108 108),Z6885,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2933 121),Z7399,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z678,Z4188,Z678,Z678⟩,⟨(R u27 Z1396 27),Z5684,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,Z6973,Z2381,Z2381⟩,⟨Z3158,(R (R Z7520 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u8 Z788 8),Z4472,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1654 u94 94),(R (R Z6057 u30 30) u94 94),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2553,Z7077,Z2553,Z2553⟩,⟨(R u120 Z3310 120),(R (R (R Z7706 u30 30) u94 94) u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z3663,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R u68 Z1035 68),Z5072,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1960 37),(R Z6464 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2775 u56 56),(R Z7248 u98 98),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R Z507 u66 66),Z3862,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1229,Z5357,Z1229,Z1229⟩,⟨(R u44 Z2238 44),Z6903,(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u57 Z2949 57),Z7432,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z708,Z4260,Z708,Z708⟩,⟨(R u91 Z1428 91),Z5761,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R Z6992 u98 98),Z2418,Z2418⟩,⟨Z3205,Z7555,Z3205,Z3205⟩⟩,⟨⟨Z819,Z4544,Z819,Z819⟩,⟨Z1735,Z6092,Z1735,Z1735⟩,⟨(R Z2590 u98 98),Z7113,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3415,(R (R Z7732 u30 30) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3729,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R u8 Z2029 8),(R (R (R Z6503 u30 30) u94 94) u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2830 u56 56),Z7293,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u44 Z578 44),Z3942,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1307,Z5462,Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R Z6922 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2982 121),(R Z7451 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z745,Z4332,Z745,Z745⟩,⟨(R u27 Z1565 27),Z5799,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2441 44),(R Z7013 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3262,(R Z7648 u98 98),Z3262,Z3262⟩⟩,⟨⟨Z898,Z4604,Z898,Z898⟩,⟨(R u44 Z1820 44),(R Z6140 u104 104),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2644,(R Z7132 u98 98),Z2644,Z2644⟩,⟨Z3496,(R Z7762 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3778,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1158,Z5165,Z1158,Z1158⟩,⟨Z2142,(R Z6564 u98 98),Z2142,Z2142⟩,⟨(R u120 Z2898 120),Z7337,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z644,Z4124,Z644,Z644⟩,⟨(R u27 Z1377 27),Z5525,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2351,Z6943,Z2351,Z2351⟩,⟨(R Z3101 u108 108),Z7487,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z768,Z4400,Z768,Z768⟩,⟨Z1615,Z5854,Z1615,Z1615⟩,⟨Z2477,Z7036,Z2477,Z2477⟩,⟨(R u120 Z3292 120),Z7682,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z934 u66 66),Z4676,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1880 37),Z6304,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2673 u56 56),Z7188,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3569,(R Z7810 u104 104),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1015 u4 4),Z5023,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1910 37),(R Z6364 u98 98),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2729 101),(R Z7230 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z483,Z3823,Z483,Z483⟩,⟨Z1199,Z5282,Z1199,Z1199⟩,⟨(R u44 Z2226 44),(R (R Z6890 u30 30) u94 94),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2937 121),Z7405,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z686,Z4208,Z686,Z686⟩,⟨(R u27 Z1400 27),Z5691,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,Z6978,Z2389,Z2389⟩,⟨(R Z3180 u30 30),(R Z7526 u98 98),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z793,Z4488,Z793,Z793⟩,⟨(R Z1658 u94 94),(R Z6062 u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2562,(R (R Z7084 u30 30) u94 94),Z2562,Z2562⟩,⟨Z3337,(R (R (R Z7710 u30 30) u94 94) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3670,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1073 85),Z5082,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1970 37),Z6478,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2781 120),(R Z7254 u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 Z1236 120),Z5401,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 Z2242 44),Z6908,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2953 57),(R (R Z7438 u30 30) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z718 u94 94),Z4276,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5771,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2429,(R Z6997 u98 98),Z2429,Z2429⟩,⟨(R Z3209 u94 94),(R (R Z7634 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z827 u72 72),Z4560,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1773,Z6110,Z1773,Z1773⟩,⟨Z2594,(R (R (R Z7118 u30 30) u94 94) u98 98),Z2594,Z2594⟩,⟨Z3441,(R Z7738 u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z3746,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z5129,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2086,(R (R Z6524 u30 30) u94 94),Z2086,Z2086⟩,⟨(R u120 Z2839 120),Z7298,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u68 Z596 68),Z4072,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1331,Z5470,Z1331,Z1331⟩,⟨(R u101 Z2316 101),Z6928,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7459,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z752,Z4348,Z752,Z752⟩,⟨(R u27 Z1572 27),Z5806,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2445,Z7023,Z2445,Z2445⟩,⟨Z3267,Z7656,Z3267,Z3267⟩⟩,⟨⟨Z909,Z4621,Z909,Z909⟩,⟨(R u44 Z1826 44),Z6162,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2649,(R Z7137 u104 104),Z2649,Z2649⟩,⟨Z3512,(R Z7770 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3786,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1172 u21 21),Z5176,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2166 u108 108),(R Z6613 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R (R Z7345 u30 30) u94 94) u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z656,Z4136,Z656,Z656⟩,⟨(R u91 Z1381 91),Z5554,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R (R Z6948 u30 30) u94 94),Z2358,Z2358⟩,⟨(R u57 Z3106 57),(R Z7504 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z773,Z4420,Z773,Z773⟩,⟨(R Z1629 u30 30),Z5861,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7042 u30 30) u94 94),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3297,(R (R (R Z7691 u30 30) u94 94) u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u27 Z945 27),Z4700,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1889 101),(R Z6312 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2679 120),Z7193,(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3575,(R Z7815 u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z7840,(R u1 Z4 1)⟩,⟨(R u91 Z973 91),Z4732,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),Z6334,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2687,Z7200,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1177 85),Z5184,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2175 44),(R Z6624 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2916 57),(R (R Z7352 u30 30) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4156,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),Z5671,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z6954,Z2371,Z2371⟩,⟨(R u121 Z3136 121),Z7510,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z778,Z4440,Z778,Z778⟩,⟨Z1641,Z6036,Z1641,Z1641⟩,⟨(R u121 Z2516 121),(R (R Z7057 u30 30) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3303,(R (R (R Z7696 u30 30) u94 94) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1026,Z5039,Z1026,Z1026⟩,⟨(R u37 Z1915 37),(R (R Z6450 u30 30) u94 94),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2753,(R (R (R Z7238 u30 30) u94 94) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z489,Z3837,Z489,Z489⟩,⟨Z1206,Z5310,Z1206,Z1206⟩,⟨(R u44 Z2231 44),Z6896,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2942 121),Z7410,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z697 u30 30),Z4228,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u91 Z1421 91),Z5716,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R (R (R Z6984 u30 30) u94 94) u104 104),Z2406,Z2406⟩,⟨Z3186,Z7537,Z3186,Z3186⟩⟩,⟨⟨Z806,Z4512,Z806,Z806⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6072 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2568,Z7091,Z2568,Z2568⟩,⟨Z3375,(R (R Z7721 u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z293,Z3694,Z293,Z293⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5093,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1995 101),Z6488,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2795 120),(R Z7269 u104 104),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),Z5410,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2276,Z6914,Z2276,Z2276⟩,⟨(R u121 Z2975 121),(R (R Z7443 u30 30) u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨(R Z1496 u94 94),Z5782,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2434,Z7003,Z2434,Z2434⟩,⟨Z3233,(R (R Z7640 u30 30) u94 94),Z3233,Z3233⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4580,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1799,Z6124,Z1799,Z1799⟩,⟨Z2618,(R (R Z7124 u30 30) u94 94),Z2618,Z2618⟩,⟨Z3456,(R (R Z7744 u98 98) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3754,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1133,Z5150,Z1133,Z1133⟩,⟨Z2117,(R Z6536 u98 98),Z2117,Z2117⟩,⟨(R u120 Z2886 120),(R Z7312 u104 104),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z614 u108 108),Z4092,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1356 u94 94),Z5494,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2329,(R (R Z6935 u30 30) u94 94),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7475,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z758,Z4372,Z758,Z758⟩,⟨(R u91 Z1590 91),Z5826,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2450,Z7029,Z2450,Z2450⟩,⟨Z3276,(R Z7665 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z920,Z4644,Z920,Z920⟩,⟨(R u68 Z1854 68),Z6210,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2657,Z7160,Z2657,Z2657⟩,⟨Z3539,Z7789,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,Z4960,Z989,Z989⟩,⟨(R u101 Z1901 101),Z6342,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2692 120),(R Z7207 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1184,Z5201,Z1184,Z1184⟩,⟨(R Z2217 u108 108),Z6680,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2930 121),(R Z7362 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z673,Z4172,Z673,Z673⟩,⟨(R u91 Z1393 91),Z5678,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z6958,Z2378,Z2378⟩,⟨(R u121 Z3144 121),(R (R Z7517 u30 30) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4460,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1651,Z6048,Z1651,Z1651⟩,⟨Z2541,(R Z7072 u98 98),Z2541,Z2541⟩,⟨(R u120 Z3307 120),(R (R Z7701 u30 30) u94 94),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3647,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u68 Z1031 68),Z5066,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6458,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2770,(R (R Z7244 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨(R u8 Z1213 8),Z5334,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2235 44),Z6900,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2946,Z7428,Z2946,Z2946⟩⟩,⟨⟨Z702,Z4248,Z702,Z702⟩,⟨(R u91 Z1425 91),Z5758,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2413,(R (R Z6989 u30 30) u94 94),Z2413,Z2413⟩,⟨Z3196,(R Z7544 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z813,Z4528,Z813,Z813⟩,⟨Z1726,Z6086,Z1726,Z1726⟩,⟨Z2585,Z7109,Z2585,Z2585⟩,⟨Z3382,(R (R Z7726 u30 30) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3725,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1107,Z5099,Z1107,Z1107⟩,⟨(R u101 Z1999 101),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,Z7281,Z2824,Z2824⟩⟩,⟨⟨(R Z560 u67 67),Z3886,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5447,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),Z6918,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2979 121),(R Z7448 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z733,Z4316,Z733,Z733⟩,⟨(R u27 Z1559 27),Z5790,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2438,(R Z7010 u104 104),Z2438,Z2438⟩,⟨Z3257,(R (R Z7644 u98 98) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z883,Z4593,Z883,Z883⟩,⟨(R Z1817 u67 67),Z6134,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2639,(R Z7128 u98 98),Z2639,Z2639⟩,⟨Z3464,(R Z7757 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3773,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1147 u94 94),Z5162,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2130 44),(R Z6556 u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u120 Z2892 120),(R Z7333 u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z640,Z4112,Z640,Z640⟩,⟨(R u27 Z1365 27),Z5506,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2345,Z6940,Z2345,Z2345⟩,⟨Z3089,Z7481,Z3089,Z3089⟩⟩,⟨⟨Z763,Z4388,Z763,Z763⟩,⟨(R u91 Z1597 91),Z5850,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2455,Z7033,Z2455,Z2455⟩,⟨(R Z3285 u56 56),Z7678,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z930 u66 66),Z4664,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1876 37),Z6284,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2667,Z7167,Z2667,Z2667⟩,⟨Z3564,(R Z7807 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1012 u4 4),Z5020,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1907 37),(R (R Z6358 u30 30) u94 94),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u37 Z2703 37),(R (R Z7227 u30 30) u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨(R u85 Z1189 85),Z5276,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2222,Z6886,Z2222,Z2222⟩,⟨(R u121 Z2934 121),(R (R Z7400 u30 30) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z680,Z4192,Z680,Z680⟩,⟨(R u27 Z1397 27),Z5687,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,(R Z6974 u104 104),Z2382,Z2382⟩,⟨Z3160,(R (R Z7521 u30 30) u94 94),Z3160,Z3160⟩⟩,⟨⟨Z789,Z4476,Z789,Z789⟩,⟨(R Z1655 u94 94),(R (R Z6058 u30 30) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2554,Z7078,Z2554,Z2554⟩,⟨Z3313,(R (R (R Z7707 u30 30) u94 94) u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3665,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1037,Z5074,Z1037,Z1037⟩,⟨(R u37 Z1961 37),Z6470,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2776 u56 56),(R (R Z7249 u98 98) u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R Z509 u66 66),Z3864,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u120 Z1231 120),Z5360,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u44 Z2239 44),Z6905,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2950 57),(R (R (R Z7434 u30 30) u94 94) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z710,Z4264,Z710,Z710⟩,⟨(R u91 Z1429 91),Z5762,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,(R (R Z6993 u98 98) u104 104),Z2420,Z2420⟩,⟨(R Z3206 u94 94),Z7558,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z822,Z4548,Z822,Z822⟩,⟨Z1736,Z6094,Z1736,Z1736⟩,⟨(R Z2591 u98 98),Z7114,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3417,(R (R Z7733 u98 98) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3742,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1116 u21 21) u30 30),Z5108,(R (R Z1116 u21 21) u30 30),(R (R Z1116 u21 21) u30 30)⟩,⟨(R Z2032 u56 56),(R (R (R Z6504 u30 30) u94 94) u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u120 Z2834 120),Z7295,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z586 u4 4),Z4052,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1327,Z5463,Z1327,Z1327⟩,⟨(R u101 Z2307 101),Z6923,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2998,(R Z7452 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z747,Z4336,Z747,Z747⟩,⟨(R u27 Z1566 27),Z5800,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2442 44),(R Z7014 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3263,(R Z7650 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z901,Z4612,Z901,Z901⟩,⟨Z1821,Z6146,Z1821,Z1821⟩,⟨Z2645,(R Z7133 u98 98),Z2645,Z2645⟩,⟨Z3508,(R Z7764 u98 98),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3780,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1167,Z5171,Z1167,Z1167⟩,⟨Z2162,(R Z6570 u104 104),Z2162,Z2162⟩,⟨(R u120 Z2900 120),Z7338,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z645,Z4128,Z645,Z645⟩,⟨(R u91 Z1378 91),Z5529,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2353,Z6944,Z2353,Z2353⟩,⟨(R Z3102 u108 108),(R (R Z7501 u30 30) u94 94),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z770,Z4404,Z770,Z770⟩,⟨Z1626,Z5855,Z1626,Z1626⟩,⟨(R (R Z2482 u104 104) u108 108),Z7037,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3293,Z7683,Z3293,Z3293⟩⟩,⟨⟨(R Z935 u66 66),Z4684,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1881 37),(R (R Z6306 u30 30) u94 94),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2674 120),Z7190,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3570,(R Z7811 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3633,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1016,Z5026,Z1016,Z1016⟩,⟨(R u37 Z1911 37),Z6368,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7232,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,⟨Z1201,Z5283,Z1201,Z1201⟩,⟨(R u44 Z2227 44),(R Z6891 u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2938 121),Z7406,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z689,Z4212,Z689,Z689⟩,⟨(R u27 Z1401 27),Z5692,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,Z6979,Z2392,Z2392⟩,⟨(R Z3181 u30 30),(R Z7529 u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u8 Z794 8),Z4492,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1659,(R Z6064 u98 98),Z1659,Z1659⟩,⟨Z2563,(R Z7085 u98 98),Z2563,Z2563⟩,⟨Z3339,(R (R (R Z7711 u30 30) u94 94) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3689,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1075 85),Z5083,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1971 37),Z6480,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2790 120),(R Z7255 u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3874,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,Z5405,Z1238,Z1238⟩,⟨(R u44 Z2243 44),(R Z6909 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z2955 57),(R (R Z7439 u30 30) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z720 u94 94),Z4280,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5773,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2430,(R Z6998 u98 98),Z2430,Z2430⟩,⟨(R Z3210 u94 94),(R (R (R Z7635 u30 30) u94 94) u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z828 u72 72),Z4564,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1786,Z6112,Z1786,Z1786⟩,⟨Z2595,(R (R Z7119 u30 30) u94 94),Z2595,Z2595⟩,⟨Z3443,(R Z7739 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z3749,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z5131,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2093 121),(R (R Z6526 u30 30) u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2840 120),Z7303,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u68 Z602 68),Z4076,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1347,Z5472,Z1347,Z1347⟩,⟨(R u101 Z2317 101),Z6930,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7462 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z753,Z4352,Z753,Z753⟩,⟨(R u91 Z1580 91),Z5816,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2446 44),Z7025,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3268,Z7657,Z3268,Z3268⟩⟩,⟨⟨Z910,Z4624,Z910,Z910⟩,⟨(R u44 Z1829 44),Z6164,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2650,Z7140,Z2650,Z2650⟩,⟨Z3515,(R Z7771 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3787,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1173,Z5177,Z1173,Z1173⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6615 u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7347 u30 30) u94 94),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z660,Z4140,Z660,Z660⟩,⟨(R u91 Z1382 91),Z5558,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,(R Z6949 u98 98),Z2365,Z2365⟩,⟨(R u57 Z3111 57),Z7506,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z774,Z4424,Z774,Z774⟩,⟨(R Z1630 u30 30),Z5862,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7043 u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u120 Z3298 120),(R (R (R Z7692 u30 30) u94 94) u98 98),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),Z6314,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2680 120),(R Z7194 u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3577,Z7834,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7843,(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z4912,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z6336,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2688,Z7203,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z443 65),Z3800,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1178 85),Z5190,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2181,Z6656,Z2181,Z2181⟩,⟨(R u57 Z2923 57),(R (R Z7354 u98 98) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4160,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),Z5673,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,Z6955,Z2374,Z2374⟩,⟨(R u121 Z3137 121),(R (R (R Z7512 u30 30) u94 94) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4444,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1642,Z6042,Z1642,Z1642⟩,⟨(R u121 Z2519 121),Z7068,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3304 120),(R (R (R Z7697 u30 30) u94 94) u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u68 Z1027 68),Z5057,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1939 101),(R (R Z6452 u30 30) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2758,(R (R (R Z7240 u30 30) u94 94) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z491,Z3841,Z491,Z491⟩,⟨(R u8 Z1207 8),Z5311,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2232 44),Z6897,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z2943 121),(R (R Z7423 u30 30) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z698,Z4232,Z698,Z698⟩,⟨(R u91 Z1422 91),Z5725,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,(R (R Z6986 u30 30) u94 94),Z2407,Z2407⟩,⟨Z3187,(R Z7541 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z807,Z4516,Z807,Z807⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6078,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2578,Z7092,Z2578,Z2578⟩,⟨Z3376,(R (R Z7722 u30 30) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3697,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5095,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1996 101),(R (R (R Z6493 u30 30) u94 94) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2804,(R Z7270 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5411,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),Z6915,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),(R Z7444 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z725,Z4304,Z725,Z725⟩,⟨Z1553,Z5787,Z1553,Z1553⟩,⟨Z2435,Z7004,Z2435,Z2435⟩,⟨Z3234,(R (R Z7641 u30 30) u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z866 65),Z4584,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1813 u67 67),(R (R Z6126 u30 30) u94 94),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2626,(R (R Z7125 u30 30) u94 94),Z2626,Z2626⟩,⟨Z3460,(R (R Z7746 u98 98) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3756,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1134,Z5156,Z1134,Z1134⟩,⟨(R u44 Z2119 44),(R (R Z6538 u98 98) u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u120 Z2887 120),Z7314,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,⟨Z1357,Z5496,Z1357,Z1357⟩,⟨Z2332,(R Z6936 u98 98),Z2332,Z2332⟩,⟨Z3052,Z7477,Z3052,Z3052⟩⟩,⟨⟨Z759,Z4376,Z759,Z759⟩,⟨(R u91 Z1591 91),Z5829,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2451,Z7030,Z2451,Z2451⟩,⟨Z3277,Z7673,Z3277,Z3277⟩⟩,⟨⟨Z922,Z4648,Z922,Z922⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6224,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2661,Z7162,Z2661,Z2661⟩,⟨Z3540,(R Z7803 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1002,Z5013,Z1002,Z1002⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6344,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2693,Z7209,Z2693,Z2693⟩⟩,⟨⟨Z462,Z3816,Z462,Z462⟩,⟨(R u85 Z1186 85),Z5205,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2219 u108 108),Z6696,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2931 121),(R Z7373 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z675,Z4180,Z675,Z675⟩,⟨Z1394,Z5679,Z1394,Z1394⟩,⟨Z2379,(R (R Z6971 u30 30) u94 94),Z2379,Z2379⟩,⟨(R u121 Z3150 121),(R (R Z7518 u30 30) u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4464,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1652,Z6054,Z1652,Z1652⟩,⟨Z2544,(R Z7074 u104 104),Z2544,Z2544⟩,⟨(R u120 Z3308 120),(R (R Z7703 u30 30) u94 94),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z3649,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R u68 Z1032 68),Z5067,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1958,Z6460,Z1958,Z1958⟩,⟨Z2771,(R (R Z7245 u30 30) u94 94),Z2771,Z2771⟩⟩,⟨⟨Z504,Z3860,Z504,Z504⟩,⟨(R u8 Z1215 8),Z5354,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2236 44),Z6901,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2947 57),Z7429,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z704,Z4252,Z704,Z704⟩,⟨(R u91 Z1426 91),Z5759,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R (R Z6990 u30 30) u94 94),Z2414,Z2414⟩,⟨Z3198,Z7552,Z3198,Z3198⟩⟩,⟨⟨Z815,Z4532,Z815,Z815⟩,⟨Z1733,Z6088,Z1733,Z1733⟩,⟨(R Z2588 u98 98),(R Z7110 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3384,(R (R Z7729 u30 30) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3726,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1108,Z5100,Z1108,Z1108⟩,⟨(R u101 Z2000 101),(R (R (R Z6501 u30 30) u94 94) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2827 u56 56),Z7287,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z565,Z3891,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5458,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z6920,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2980 121),(R Z7449 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z737,Z4320,Z737,Z737⟩,⟨(R u27 Z1560 27),Z5793,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2439,(R Z7011 u104 104),Z2439,Z2439⟩,⟨Z3259,(R Z7646 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z894,Z4596,Z894,Z894⟩,⟨Z1818,Z6136,Z1818,Z1818⟩,⟨Z2641,(R (R Z7129 u98 98) u104 104),Z2641,Z2641⟩,⟨Z3465,(R Z7759 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3775,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨(R u44 Z2132 44),(R Z6560 u98 98),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u120 Z2894 120),Z7334,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z642,Z4116,Z642,Z642⟩,⟨(R u27 Z1372 27),Z5507,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2348,Z6941,Z2348,Z2348⟩,⟨(R Z3099 u108 108),Z7483,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z764,Z4392,Z764,Z764⟩,⟨(R u91 Z1598 91),Z5851,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2465,Z7034,Z2465,Z2465⟩,⟨(R Z3288 u56 56),Z7679,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z932 u66 66),Z4668,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1878 37),Z6296,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2668 u56 56),(R (R Z7177 u30 30) u94 94),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3566,(R Z7808 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1013 u4 4),Z5021,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1908 37),(R Z6361 u98 98),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u37 Z2706 37),(R Z7228 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨(R u85 Z1190 85),Z5278,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2224 44),Z6887,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2935 121),(R Z7401 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z682,Z4200,Z682,Z682⟩,⟨(R u27 Z1398 27),Z5688,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2383,Z6976,Z2383,Z2383⟩,⟨Z3172,(R (R Z7523 u98 98) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z791 8),Z4480,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R Z1656 u94 94),(R (R Z6059 u30 30) u94 94),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2557,Z7080,Z2557,Z2557⟩,⟨Z3317,(R (R (R Z7708 u30 30) u94 94) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3666,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u85 Z1070 85),Z5079,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1962 37),Z6474,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2777 u56 56),(R Z7251 u98 98),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R Z510 u66 66),Z3866,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1232,Z5381,Z1232,Z1232⟩,⟨(R u44 Z2240 44),(R (R Z6906 u30 30) u94 94),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 Z2951 57),(R (R Z7435 u30 30) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z712,Z4268,Z712,Z712⟩,⟨(R u91 Z1430 91),Z5765,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2426,(R Z6995 u98 98),Z2426,Z2426⟩,⟨(R Z3207 u94 94),Z7559,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z824 u72 72),Z4552,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1737,Z6096,Z1737,Z1737⟩,⟨(R Z2592 u98 98),Z7115,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3420,(R Z7735 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z326,Z3743,Z326,Z326⟩,⟨(R (R Z1119 u21 21) u30 30),Z5109,(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,⟨(R u57 Z2067 57),(R (R Z6512 u30 30) u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2837 120),(R (R Z7296 u30 30) u94 94),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z592,Z4056,Z592,Z592⟩,⟨(R Z1329 u30 30),Z5467,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2310 101),(R Z6924 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7457,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z749,Z4340,Z749,Z749⟩,⟨(R u27 Z1570 27),Z5801,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2443,(R Z7015 u104 104),Z2443,Z2443⟩,⟨Z3264,(R Z7652 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z906,Z4616,Z906,Z906⟩,⟨(R u44 Z1823 44),Z6154,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2646,(R Z7134 u98 98),Z2646,Z2646⟩,⟨Z3509,(R Z7765 u98 98),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3783,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1169 u21 21),Z5172,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6572 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2903 120),Z7340,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z647,Z4129,Z647,Z647⟩,⟨(R u91 Z1379 91),Z5550,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2354,Z6945,Z2354,Z2354⟩,⟨(R Z3103 u108 108),(R Z7502 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z771,Z4412,Z771,Z771⟩,⟨(R Z1627 u30 30),Z5856,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7038,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3294,(R (R (R Z7688 u30 30) u94 94) u98 98),Z3294,Z3294⟩⟩,⟨⟨Z936,Z4688,Z936,Z936⟩,⟨(R u37 Z1885 37),(R (R Z6308 u30 30) u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2676,(R (R Z7191 u30 30) u94 94),Z2676,Z2676⟩,⟨Z3572,(R Z7812 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u68 Z1018 68),Z5029,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1912 37),(R Z6372 u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7234,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z485,Z3830,Z485,Z485⟩,⟨Z1202,Z5292,Z1202,Z1202⟩,⟨(R u44 Z2228 44),Z6892,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2939 121),Z7407,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z692 u30 30),Z4216,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u27 Z1402 27),Z5695,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,Z6980,Z2401,Z2401⟩,⟨(R Z3182 u30 30),(R Z7531 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u8 Z795 8),Z4496,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6066,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2564,Z7086,Z2564,Z2564⟩,⟨Z3341,(R (R Z7718 u30 30) u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z247,Z3690,Z247,Z247⟩,⟨(R u85 Z1077 85),Z5085,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1972 37),Z6482,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2792 120),(R Z7257 u104 104),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u120 Z1240 120),Z5406,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u44 Z2244 44),Z6911,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u57 Z2956 57),(R (R Z7440 u30 30) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4284,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1470 u30 30),Z5774,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,(R Z6999 u98 98),Z2431,Z2431⟩,⟨Z3211,(R (R Z7637 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z829 u72 72),Z4565,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨Z2600,(R (R (R Z7120 u30 30) u94 94) u104 104),Z2600,Z2600⟩,⟨Z3445,(R Z7740 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z3750,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u85 Z1127 85),Z5135,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2102 121),(R (R Z6530 u30 30) u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2841 120),Z7305,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z603,Z4080,Z603,Z603⟩,⟨Z1353,Z5474,Z1353,Z1353⟩,⟨(R u101 Z2320 101),Z6931,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7464 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z754,Z4360,Z754,Z754⟩,⟨(R u91 Z1584 91),Z5820,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2447 44),Z7026,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3270,(R Z7662 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z911,Z4628,Z911,Z911⟩,⟨Z1830,Z6186,Z1830,Z1830⟩,⟨Z2651,(R Z7148 u104 104),Z2651,Z2651⟩,⟨Z3531,(R Z7772 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3789,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1174 u21 21),Z5178,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2168 u98 98),(R Z6616 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7348 u30 30) u94 94),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R Z665 u69 69),Z4144,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),Z5574,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,Z6950,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7507,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z775,Z4428,Z775,Z775⟩,⟨Z1631,Z6030,Z1631,Z1631⟩,⟨Z2488,(R Z7045 u104 104),Z2488,Z2488⟩,⟨(R u120 Z3299 120),(R (R (R Z7693 u30 30) u94 94) u98 98),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u91 Z964 91),Z4708,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),Z6316,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2684 120),Z7196,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3578,Z7835,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7846,(R u1 Z8 1)⟩,⟨(R u91 Z980 91),Z4914,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),Z6338,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2690 120),(R (R Z7204 u30 30) u94 94),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3810,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,Z5191,Z1180,Z1180⟩,⟨Z2196,Z6662,Z2196,Z2196⟩,⟨(R u57 Z2924 57),(R Z7356 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,⟨(R u91 Z1390 91),Z5674,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,Z6956,Z2376,Z2376⟩,⟨(R u121 Z3138 121),(R (R (R Z7514 u30 30) u94 94) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z780,Z4448,Z780,Z780⟩,⟨Z1649,Z6044,Z1649,Z1649⟩,⟨(R u121 Z2523 121),Z7070,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3305 120),(R (R Z7699 u30 30) u94 94),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1028,Z5064,Z1028,Z1028⟩,⟨(R u101 Z1940 101),(R Z6454 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2760,(R (R Z7242 u30 30) u94 94),Z2760,Z2760⟩⟩,⟨⟨Z497,Z3854,Z497,Z497⟩,⟨(R u8 Z1209 8),Z5320,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2233 44),Z6898,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2944 121),(R Z7424 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z699,Z4236,Z699,Z699⟩,⟨(R u91 Z1423 91),Z5754,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,(R (R Z6987 u30 30) u94 94),Z2409,Z2409⟩,⟨Z3192,(R Z7542 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z809,Z4520,Z809,Z809⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6082,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2580,(R (R Z7107 u30 30) u94 94),Z2580,Z2580⟩,⟨Z3378,(R (R Z7724 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3713,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5096,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1997 101),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,Z7279,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5421,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),Z6916,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2977 121),(R (R Z7445 u98 98) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z726,Z4308,Z726,Z726⟩,⟨(R u27 Z1554 27),Z5788,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2436 44),Z7005,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3245,(R (R Z7642 u30 30) u94 94),Z3245,Z3245⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4588,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1814 u67 67),(R (R Z6128 u30 30) u94 94),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2627,(R (R Z7126 u30 30) u94 94),Z2627,Z2627⟩,⟨Z3462,(R Z7754 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3757,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1137,Z5158,Z1137,Z1137⟩,⟨Z2124,(R (R Z6540 u98 98) u104 104),Z2124,Z2124⟩,⟨(R u120 Z2889 120),Z7315,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,⟨(R u27 Z1363 27),Z5497,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,Z6937,Z2341,Z2341⟩,⟨(R u44 Z3069 44),Z7479,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z760,Z4380,Z760,Z760⟩,⟨(R u91 Z1592 91),Z5841,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2452 44),Z7031,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3280,Z7675,Z3280,Z3280⟩⟩,⟨⟨Z924,Z4652,Z924,Z924⟩,⟨(R u37 Z1873 37),(R (R Z6252 u30 30) u94 94),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2662,Z7163,Z2662,Z2662⟩,⟨Z3542,(R Z7804 u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1010 u4 4),Z5014,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1905,Z6354,Z1905,Z1905⟩,⟨Z2697,Z7210,Z2697,Z2697⟩⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,⟨(R u85 Z1187 85),Z5249,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2220 u108 108),Z6884,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2932 121),(R Z7374 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z676,Z4184,Z676,Z676⟩,⟨(R u27 Z1395 27),Z5680,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,(R Z6972 u98 98),Z2380,Z2380⟩,⟨Z3155,(R (R Z7519 u30 30) u94 94),Z3155,Z3155⟩⟩,⟨⟨Z787,Z4468,Z787,Z787⟩,⟨(R Z1653 u94 94),Z6056,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2552,Z7076,Z2552,Z2552⟩,⟨Z3309,(R (R Z7704 u30 30) u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z3661,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨(R u68 Z1034 68),Z5070,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1959 37),(R Z6462 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2774 u56 56),(R (R Z7247 u30 30) u94 94),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z506 u66 66),Z3861,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u8 Z1218 8),Z5356,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2237 44),Z6902,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 Z2948 57),Z7430,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,Z4256,Z706,Z706⟩,⟨(R u91 Z1427 91),Z5760,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R (R Z6991 u30 30) u94 94),Z2415,Z2415⟩,⟨Z3201,Z7554,Z3201,Z3201⟩⟩,⟨⟨Z816,Z4536,Z816,Z816⟩,⟨Z1734,Z6090,Z1734,Z1734⟩,⟨Z2589,Z7112,Z2589,Z2589⟩,⟨Z3412,(R (R Z7731 u30 30) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z300,Z3727,Z300,Z300⟩,⟨Z1111,Z5101,Z1111,Z1111⟩,⟨(R Z2009 u104 104),(R (R (R Z6502 u30 30) u94 94) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2829 u56 56),Z7290,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u44 Z569 44),Z3930,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5461,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2294 37),(R (R Z6921 u30 30) u94 94),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2981 121),(R Z7450 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z739,Z4328,Z739,Z739⟩,⟨(R u27 Z1564 27),Z5796,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2440 44),(R Z7012 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3260,(R Z7647 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z896,Z4600,Z896,Z896⟩,⟨Z1819,(R Z6138 u104 104),Z1819,Z1819⟩,⟨Z2642,(R Z7131 u98 98),Z2642,Z2642⟩,⟨Z3495,(R Z7761 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3776,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1154,Z5164,Z1154,Z1154⟩,⟨Z2135,(R Z6562 u98 98),Z2135,Z2135⟩,⟨(R u120 Z2896 120),(R Z7335 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z643,Z4120,Z643,Z643⟩,⟨(R u27 Z1374 27),Z5508,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2350,Z6942,Z2350,Z2350⟩,⟨Z3100,Z7486,Z3100,Z3100⟩⟩,⟨⟨Z765,Z4396,Z765,Z765⟩,⟨Z1606,Z5852,Z1606,Z1606⟩,⟨Z2471,Z7035,Z2471,Z2471⟩,⟨Z3291,Z7680,Z3291,Z3291⟩⟩,⟨⟨(R Z933 u66 66),Z4672,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1879 37),Z6302,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2670 u56 56),(R Z7178 u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3568,(R Z7809 u104 104),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1014 u4 4),Z5022,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1909 37),(R Z6362 u98 98),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u37 Z2708 37),Z7229,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z481,Z3822,Z481,Z481⟩,⟨Z1193,Z5279,Z1193,Z1193⟩,⟨(R u44 Z2225 44),Z6889,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2936 121),Z7402,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z684,Z4204,Z684,Z684⟩,⟨(R u27 Z1399 27),Z5690,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,Z6977,Z2388,Z2388⟩,⟨Z3175,(R Z7525 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u8 Z792 8),Z4484,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1657,(R (R Z6060 u30 30) u94 94),Z1657,Z1657⟩,⟨Z2560,Z7083,Z2560,Z2560⟩,⟨Z3326,(R (R (R Z7709 u30 30) u94 94) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3668,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1072 85),Z5081,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1969 37),Z6476,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2779 u56 56),(R Z7253 u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R u120 Z1234 120),Z5383,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 Z2241 44),(R Z6907 u98 98),(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 Z2952 57),(R (R (R Z7436 u30 30) u94 94) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z715,Z4272,Z715,Z715⟩,⟨Z1447,Z5767,Z1447,Z1447⟩,⟨Z2427,(R Z6996 u98 98),Z2427,Z2427⟩,⟨(R Z3208 u94 94),(R (R (R Z7633 u30 30) u94 94) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z825 u72 72),Z4556,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1765,Z6102,Z1765,Z1765⟩,⟨(R Z2593 u98 98),Z7116,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3437,(R Z7737 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z346,Z3745,Z346,Z346⟩,⟨(R u85 Z1122 85),Z5112,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u57 Z2070 57),(R (R Z6522 u30 30) u94 94),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2838 120),(R Z7297 u98 98),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R u68 Z593 68),Z4060,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1330 u30 30),Z5468,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2311 101),Z6927,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7458,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z4344,Z751,Z751⟩,⟨(R u27 Z1571 27),Z5805,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2444,Z7022,Z2444,Z2444⟩,⟨Z3265,Z7655,Z3265,Z3265⟩⟩,⟨⟨Z907,Z4620,Z907,Z907⟩,⟨Z1824,Z6158,Z1824,Z1824⟩,⟨Z2647,(R Z7135 u98 98),Z2647,Z2647⟩,⟨Z3510,(R Z7766 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z406,Z3784,Z406,Z406⟩,⟨(R Z1170 u21 21),Z5175,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6588,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R (R Z7343 u30 30) u94 94) u98 98),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z650,Z4132,Z650,Z650⟩,⟨(R u91 Z1380 91),Z5553,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2355,Z6947,Z2355,Z2355⟩,⟨Z3105,Z7503,Z3105,Z3105⟩⟩,⟨⟨Z772,Z4416,Z772,Z772⟩,⟨(R Z1628 u30 30),Z5860,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2484 u108 108),Z7041,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u120 Z3295 120),(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u27 Z941 27),Z4692,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1888 37),(R Z6310 u98 98),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2678 120),(R Z7192 u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3574,(R Z7813 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1021 68),Z5033,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1913 37),Z6388,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7235,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z486,Z3833,Z486,Z486⟩,⟨Z1203,Z5296,Z1203,Z1203⟩,⟨(R u44 Z2229 44),(R Z6893 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2940 121),Z7408,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z694 u30 30),Z4220,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u27 Z1403 27),Z5705,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,(R (R (R Z6982 u30 30) u94 94) u98 98),Z2403,Z2403⟩,⟨(R Z3183 u30 30),Z7533,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u8 Z797 8),Z4504,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6068,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2565,(R Z7087 u104 104),Z2565,Z2565⟩,⟨Z3372,(R (R Z7719 u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3691,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5086,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6484,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2793 120),Z7259,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3876,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u120 Z1242 120),Z5407,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u44 Z2245 44),Z6912,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2973 121),(R (R Z7441 u30 30) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z722 u94 94),Z4288,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u85 Z1487 85),Z5777,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2432,(R Z7000 u98 98),Z2432,Z2432⟩,⟨Z3213,(R (R Z7638 u30 30) u94 94),Z3213,Z3213⟩⟩,⟨⟨Z830,Z4568,Z830,Z830⟩,⟨Z1788,Z6121,Z1788,Z1788⟩,⟨Z2606,(R (R Z7122 u30 30) u94 94),Z2606,Z2606⟩,⟨Z3446,(R (R Z7742 u98 98) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3752,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1128 85),Z5148,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2106 121),(R (R Z6532 u30 30) u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2850,Z7308,Z2850,Z2850⟩⟩,⟨⟨(R u68 Z605 68),Z4084,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1354 u94 94),Z5479,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2322 101),Z6932,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7465 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z755,Z4364,Z755,Z755⟩,⟨(R u91 Z1585 91),Z5821,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2448 44),Z7027,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3271,(R Z7663 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z914,Z4632,Z914,Z914⟩,⟨(R u44 Z1832 44),Z6188,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2655,(R Z7149 u104 104),Z2655,Z2655⟩,⟨Z3536,(R Z7773 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3792,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1175 85),Z5180,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6618 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7349 u30 30) u94 94),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R Z666 u69 69),Z4148,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1384 91),Z5575,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,(R Z6951 u104 104),Z2368,Z2368⟩,⟨(R u57 Z3118 57),Z7508,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z776,Z4432,Z776,Z776⟩,⟨(R Z1632 u30 30),Z6032,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u57 Z2490 57),Z7047,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3301 120),(R (R (R Z7694 u30 30) u94 94) u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u91 Z967 91),Z4724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R Z6318 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2685 120),Z7198,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3579,Z7836,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33751 ok33751)
