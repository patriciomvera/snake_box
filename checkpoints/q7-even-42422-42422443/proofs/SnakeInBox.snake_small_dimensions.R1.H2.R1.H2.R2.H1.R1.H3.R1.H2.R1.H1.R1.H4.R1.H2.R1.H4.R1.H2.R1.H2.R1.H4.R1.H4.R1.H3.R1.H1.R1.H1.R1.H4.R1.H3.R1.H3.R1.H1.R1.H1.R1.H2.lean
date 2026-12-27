import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 138551552344148) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 1112477078286237708) (lf 4362592303) (lf 4362592303)) (node (lf 16712081639) (lf 6936696424625011425292) (lf 16712081639) (lf 16712081639))) (node (node (lf 122891) (lf 3162463) (lf 122891) (lf 122891)) (node (lf 12684992653) (lf 139654084034686) (lf 12684992653) (lf 12684992653)) (node (lf 12027736542807803314182) (lf 1112496870838009888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1648386740300070958) (lf 9530114062) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10671562903) (lf 13087408212) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827497320616) (lf 1080966176693501996) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12618104419007622332438) (lf 1112497972765573188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 107762877497376) (lf 2040055) (lf 2040055))) (node (node (lf 10805813389) (lf 878307491996762156) (lf 10805813389) (lf 10805813389)) (node (lf 11585104751533025091634) (lf 1135039060378615872) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12913288357932669026334) (lf 8191075019440519381000) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70926889590849) (lf 130856782774366) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 1306097771362959395) (lf 1117018065000661092) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 12819226783) (lf 1071933684510515212) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664420122792) (lf 7231916387398939181068) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1215988393071165446) (lf 3506535) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11142112670088899641358) (lf 7084360458003596869660) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1646791) (lf 12013928496) (lf 1646791) (lf 1646791)) (node (lf 132507192107185) (lf 8707745986390446866446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805780631) (lf 107212584943640) (lf 10805780631) (lf 10805780631)) (node (lf 11363716799950966136882) (lf 9372080991117006307372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101141145) (lf 108863664685126) (lf 15101141145) (lf 15101141145)) (node (lf 8523833435) (lf 882793493264105504) (lf 8523833435) (lf 8523833435))) (node (node (lf 52228882915343) (lf 131954482987054) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 1144046261780856928) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329681) (lf 8191147077034557440008) (lf 70925010329681) (lf 70925010329681)) (node (lf 3424519) (lf 891809491833110576) (lf 3424519) (lf 3424519)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 864776900026302492) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 98415820800014) (lf 106115691421873) (lf 106115691421873)) (node (lf 1958123) (lf 8191246158425383026700) (lf 1958123) (lf 1958123))) (node (node (lf 97316511015053) (lf 3506547) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040452239) (lf 131951865004060) (lf 16040452239) (lf 16040452239)) (node (lf 1794243) (lf 14898937907) (lf 1794243) (lf 1794243)) (node (lf 2007219) (lf 10335420442) (lf 2007219) (lf 2007219))) (node (node (lf 50029859676187) (lf 1026927927893983260) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515671) (lf 9371846808334429126708) (lf 1515671) (lf 1515671)) (node (lf 1827035) (lf 76974940848136) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227553852) (lf 1071944680835235872) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 122608365592731) (lf 107214866645050) (lf 122608365592731) (lf 122608365592731)) (node (lf 95507501207548606221221916) (lf 720650710592782344) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 64328745918533) (lf 999873890375827464) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293455) (lf 8191246189211708604484) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205143286557491204) (lf 3244369) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550774947) (lf 131953073455150) (lf 12550774947) (lf 12550774947)) (node (lf 1630403) (lf 1062947928685772826) (lf 1630403) (lf 1630403)) (node (lf 139104396091565) (lf 6936669404126758780942) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269907) (lf 3473789) (lf 1269907) (lf 1269907)) (node (lf 97318524493969) (lf 9150449838557864919070) (lf 97318524493969) (lf 97318524493969)) (node (lf 184724396580936) (lf 891809491229130800) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389566517) (lf 8191237158922709663770) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 878296496611885096) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 8265042170506912530496) (lf 4362543145) (lf 4362543145)) (node (lf 138553499271372) (lf 8707502788712033533960) (lf 138553499271372) (lf 138553499271372)) (node (lf 115457138711704186634616894) (lf 108864805060676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53328528777241) (lf 1144021520621748288) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138589) (lf 74772159815688) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029808136231) (lf 639588118269378572) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440927) (lf 8707863110767084290118) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 155655) (lf 155655)) (node (lf 123705863938193) (lf 131955758227542) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341791) (lf 16577036300) (lf 4228341791) (lf 4228341791)) (node (lf 16711999657) (lf 8707583855704349605900) (lf 16711999657) (lf 16711999657))) (node (node (lf 1206988890263601156) (lf 3342687) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812916909) (lf 8264925054926368129048) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489772093634) (lf 87966299349024) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203907735759) (lf 9530507278) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 126456924602470) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827363070096) (lf 9150449846254446313516) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038151) (lf 1062957276212330564) (lf 14967038151) (lf 14967038151)) (node (lf 2039929) (lf 129753110380576) (lf 2039929) (lf 2039929))) (node (node (lf 10805813389) (lf 1026927928967725100) (lf 10805813389) (lf 10805813389)) (node (lf 138001528627387) (lf 1080987069293789256) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025162911) (lf 96766150443016) (lf 123710025162911) (lf 123710025162911)) (node (lf 14167680482238421270592) (lf 15972958318) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 2751782947) (lf 1117019164512288870) (lf 2751782947) (lf 2751782947)) (node (lf 70922862583857) (lf 98415686975500) (lf 70922862583857) (lf 70922862583857)) (node (lf 1117024664285675688) (lf 8707655913298387664908) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 87420906365063) (lf 3309933) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243183) (lf 9150422815860589019164) (lf 12819243183) (lf 12819243183)) (node (lf 13490495625) (lf 12617441340) (lf 13490495625) (lf 13490495625)) (node (lf 1007733) (lf 1062927584633421838) (lf 1007733) (lf 1007733))) (node (node (lf 10805780617) (lf 1116999920173121560) (lf 10805780617) (lf 10805780617)) (node (lf 16443220149) (lf 1080969475362652206) (lf 16443220149) (lf 16443220149)) (node (lf 123159665246360) (lf 122057803939920) (lf 123159665246360) (lf 123159665246360)) (node (lf 16980598971) (lf 882793496485330976) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615255) (lf 878304193998700596) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 1144050660901109880) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401457250336) (lf 8781496930589865377800) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260681) (lf 8707863098672456384560) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 1333091880732508168) (lf 774706006990356510) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 106115557171361) (lf 720660606197432346) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930565189677) (lf 999876089399083020) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 88520417976457) (lf 3408249) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 1679557) (lf 16577822828) (lf 1679557) (lf 1679557)) (node (lf 2056419) (lf 10335813658) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 1144021518205829148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466519) (lf 8265006138411358617658) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 630578719991365640) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180221) (lf 11811815472) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191075032088930599054) (lf 1116999922454822970) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899516968988) (lf 9127780360) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1603345245797105732) (lf 8707863076682223829000) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408153) (lf 999906875724660804) (lf 3408153) (lf 3408153)))) (node (node (node (lf 84122371432583) (lf 3375445) (lf 84122371432583) (lf 84122371432583)) (node (lf 128655344124076) (lf 131953878761530) (lf 128655344124076) (lf 128655344124076)) (node (lf 55531042054213) (lf 10737836064) (lf 55531042054213) (lf 55531042054213)) (node (lf 9298240007368016167116) (lf 87970459942926) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147957907) (lf 3441023) (lf 12147957907) (lf 12147957907)) (node (lf 132503030849681) (lf 9371954882630858309662) (lf 132503030849681) (lf 132503030849681)) (node (lf 184724396580936) (lf 999897535378866224) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980582645) (lf 891797393983979546) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 900827139132686376) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 1008911876090396736) (lf 8120639529) (lf 8120639529)) (node (lf 138553096503452) (lf 6936669400828223897608) (lf 138553096503452) (lf 138553096503452)) (node (lf 1148555360443678942) (lf 130855037943876) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10625756950164884652056) (lf 1026930679290298440) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472861) (lf 999873890375589896) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911075) (lf 639588121490604044) (lf 16040911075) (lf 16040911075)) (node (lf 3244321) (lf 122054381387856) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 1026943873429831776) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 891811141905858572) (lf 8523341855) (lf 8523341855)) (node (lf 16711983305) (lf 103363488743436) (lf 16711983305) (lf 16711983305))) (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 8486466157489704943750) (lf 1112511164489383968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773452463) (lf 8707655914397899292686) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 139651064135806) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 1080973873275011116) (lf 417827) (lf 417827)) (node (lf 118211661586583) (lf 135802840416324) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693423836756623416) (lf 7305703374689027883040) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1548445) (lf 1144021519279570988) (lf 1548445) (lf 1548445)) (node (lf 12819325083) (lf 9372081006510169096264) (lf 12819325083) (lf 12819325083)) (node (lf 140202699514015) (lf 9127460872) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227907) (lf 882802289357127728) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 13221568645) (lf 13221568645)) (node (lf 11745435815) (lf 138554572824700) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 9529876494) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449960547) (lf 8707709956493916209164) (lf 7449960547) (lf 7449960547))) (node (node (lf 96217938911367) (lf 3260783) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 8412580074508629049372) (lf 131403519221927) (lf 131403519221927)) (node (lf 1486246157188874250) (lf 13154312260) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 1007667) (lf 7231844337501482516506) (lf 1007667) (lf 1007667))) (node (node (lf 1253513) (lf 878294296783290396) (lf 1253513) (lf 1253513)) (node (lf 466967) (lf 7084387492795500675124) (lf 466967) (lf 466967)) (node (lf 136354475868312) (lf 12013535312) (lf 136354475868312) (lf 136354475868312)) (node (lf 16846119099) (lf 999887084515360800) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357582479) (lf 1008913530995081268) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 1466487) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321377) (lf 8707745983091911983112) (lf 15101321377) (lf 15101321377)) (node (lf 3244301) (lf 7305793462074738245692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 11879653543) (lf 131951999713310) (lf 11879653543) (lf 11879653543)) (node (lf 869299194305118384) (lf 792718200235491354) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1639378441399517228) (lf 8707863078881247084556) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 720655664502898824) (lf 3506553) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737416605737) (lf 1135039057962696732) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679501) (lf 1048627) (lf 1679501) (lf 1679501)) (node (lf 9224480056518695862450) (lf 8191147086930162090010) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008792731) (lf 107212987596830) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 9150449853951027707962) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 630578723212591112) (lf 16846119067) (lf 16846119067)) (node (lf 16980549821) (lf 11812208688) (lf 16980549821) (lf 16980549821))) (node (node (lf 8191210140077751713934) (lf 107215269298240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472891) (lf 846751500763291656) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681093) (lf 1062924287440945160) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162395) (lf 8781650085962545086532) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261177481) (lf 3539285) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538393350157) (lf 1144019868133081152) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026932878649893058) (lf 792721498770374688) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9298226494919463764140) (lf 720654011073822734) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85772108710020) (lf 107212988088350) (lf 85772108710020) (lf 85772108710020)) (node (lf 106114751766673) (lf 8265006128515753967656) (lf 106114751766673) (lf 106114751766673)) (node (lf 981902380672499858) (lf 882808893070671932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549813) (lf 1062934181703188506) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521223397517) (lf 1026927928699289640) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 9371909865326282195008) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 8191047997842755108872) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 129755660517446) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521357631641) (lf 1135017070347386952) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 1071955126732570632) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 7305604284502109274124) (lf 16040911015) (lf 16040911015)) (node (lf 3457315) (lf 1062971566440939614) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773784) (lf 1135030264486920288) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 999897532962947084) (lf 17114341567) (lf 17114341567)) (node (lf 16712081577) (lf 122055186694156) (lf 16712081577) (lf 16712081577))) (node (node (lf 918828891648401540) (lf 3539301) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61027123601455) (lf 9371657643955939688476) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120453641) (lf 87969520574496) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762365821102) (lf 8781496933888400261134) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1261038684137005078) (lf 878297595049787416) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466531) (lf 1135039059036438572) (lf 1466531) (lf 1466531)) (node (lf 15101255833) (lf 999907980940656710) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 8781442900588476366880) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165851) (lf 107214061338670) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026805) (lf 1135039061855010902) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 9127854088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3514795) (lf 891809488611885104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 11745419399) (lf 1144052856904466556) (lf 11745419399) (lf 11745419399)) (node (lf 96716463925156082222497824) (lf 846775145766289422) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846266603) (lf 8191237151226128269324) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837191354318991) (lf 3482023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11745419407) (lf 8265042150715703230492) (lf 11745419407) (lf 11745419407)) (node (lf 1925325) (lf 655411) (lf 1925325) (lf 1925325)) (node (lf 2023669) (lf 96767358402586) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 900827138327379996) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 8265006135112823734324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 135805658988654) (lf 6376087579) (lf 6376087579)) (node (lf 68727732019261) (lf 8707863089876363362336) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365609119) (lf 1135014320561684532) (lf 122608365609119) (lf 122608365609119)) (node (lf 33538661785629) (lf 1112466082901360648) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 8191246156226359771144) (lf 15504023779) (lf 15504023779)) (node (lf 3162383) (lf 8781541995173441486908) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (node (lf 11879653513) (lf 783720902826508332) (lf 11879653513) (lf 11879653513)) (node (lf 869298094524989600) (lf 891797393312735258) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 139104127639781) (lf 1062926486464200716) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 792721505079361672) (lf 3375485) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783085) (lf 7084360459103108497438) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893165199) (lf 882803945067020336) (lf 13893165199) (lf 13893165199)) (node (lf 8121131093) (lf 8707709964190497603610) (lf 8121131093) (lf 8121131093))) (node (node (lf 981871590655615122) (lf 131954482855966) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 1135039059975962682) (lf 4362543157) (lf 4362543157)) (node (lf 16980385997) (lf 6936615357632695353352) (lf 16980385997) (lf 16980385997)) (node (lf 70927023825007) (lf 122058407919676) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 53328528793629) (lf 1035935129564659776) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399599773) (lf 882803942382665736) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079493) (lf 6493893502061884063756) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293467) (lf 999907975236288582) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454317793297612932) (lf 3473751) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1351139265865973805) (lf 131955757809750) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1026932878448541828) (lf 1112492472791433248) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438291503) (lf 96766553096206) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 98966516727940) (lf 107214464483380) (lf 98966516727940) (lf 98966516727940)) (node (lf 132504104607913) (lf 1080962878158569516) (lf 132504104607913) (lf 132504104607913)) (node (lf 186924762046532) (lf 999902477677985843) (lf 186924762046532) (lf 186924762046532)) (node (lf 991351) (lf 8781713113267584204826) (lf 991351) (lf 991351))) (node (node (lf 12684861595) (lf 1135014319756378152) (lf 12684861595) (lf 12684861595)) (node (lf 16711688377) (lf 9371954901322555981888) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 6936696422425988169736) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808609) (lf 15838576720) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677910169) (lf 125357412614228) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 806222408020246540) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16175128805) (lf 8781343810401557757964) (lf 16175128805) (lf 16175128805)) (lf 3506473))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 139651063988308) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592287) (lf 9395658764) (lf 4362592287) (lf 4362592287)) (node (lf 16175128777) (lf 7231844329804901122060) (lf 16175128777) (lf 16175128777))) (node (node (lf 221195) (lf 3211615) (lf 221195) (lf 221195)) (node (lf 15906349229) (lf 8264898033328603856920) (lf 15906349229) (lf 15906349229)) (node (lf 98531217821732469624815622) (lf 891800691847618592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203907735787) (lf 122055320911886) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429659287) (lf 117660831580246) (lf 14429659287) (lf 14429659287)) (node (lf 8855234388183685070992) (lf 9150422824656682041388) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104422856248573974) (lf 107764152664132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089207) (lf 108862389141536) (lf 2089207) (lf 2089207))) (node (node (lf 12684894365) (lf 900827139401121836) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124558541550665754) (lf 1144046259633373248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12913288357932668993566) (lf 8707583853505326350344) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70926889394241) (lf 14899216478) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368227) (lf 1135032463510175844) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 1071955127001006092) (lf 17114325167) (lf 17114325167)) (node (lf 1080990369708572840) (lf 7305703363693911605260) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1215997189164187654) (lf 3539303) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 11142328850567662002214) (lf 8264952078723155656732) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490512009) (lf 16577331248) (lf 13490512009) (lf 13490512009)) (node (lf 16175194289) (lf 8781532962685419290638) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893321) (lf 1008913529116033048) (lf 10268893321) (lf 10268893321)) (node (lf 1387172460663054386) (lf 7084387489496965791790) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16711950489) (lf 108860242059334) (lf 16711950489) (lf 16711950489)) (node (lf 17114833147) (lf 8191237162221244547104) (lf 17114833147) (lf 17114833147))) (node (node (lf 52228882882575) (lf 1116999921649516590) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504349) (lf 1117024664285020260) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332689952801) (lf 7231970428395444469768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178761) (lf 999895880608383024) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663433) (lf 1008892088102420508) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 135799216144398) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925347) (lf 8707754992490189996044) (lf 1925347) (lf 1925347))) (node (node (lf 88520417992841) (lf 3539315) (lf 88520417992841) (lf 88520417992841)) (node (lf 131403384938639) (lf 8265105201110486532124) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 15838576691) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 122056126218266) (lf 2056439) (lf 2056439))) (node (node (lf 50029725442067) (lf 131954482839580) (lf 50029725442067) (lf 50029725442067)) (node (lf 2023609) (lf 1080987067951611956) (lf 2023609) (lf 2023609)) (node (lf 1794259) (lf 6936606350433440595976) (lf 1794259) (lf 1794259)) (node (lf 14020088513050675347516) (lf 103365904662576) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122606218043535) (lf 1008913531397734458) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919687724) (lf 806232303356608520) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13134604257418382426180) (lf 1062924286098538504) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326223) (lf 8707755023276515573828) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205152082650513412) (lf 3260753) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772115117) (lf 864790094165835828) (lf 15772115117) (lf 15772115117)) (node (lf 1728707) (lf 1071955127940530202) (lf 1728707) (lf 1728707)) (node (lf 132507057627309) (lf 7231817309306648477710) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1728659) (lf 3539325) (lf 1728659) (lf 1728659)) (node (lf 132503030849705) (lf 9371810767442782191646) (lf 132503030849705) (lf 132503030849705)) (node (lf 184724396580936) (lf 96762392371248) (lf 184724396580936) (lf 184724396580936)) (node (lf 7852564565) (lf 8707745992987516633114) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 878300894658461736) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543129) (lf 1080973874617188416) (lf 4362543129) (lf 4362543129)) (node (lf 123159933714588) (lf 8781289765007005958152) (lf 123159933714588) (lf 123159933714588)) (node (lf 140204578824415) (lf 13153992772) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53330676293661) (lf 109964249694280) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472885) (lf 98415418146824) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208400242012121219110) (lf 8190993956846249820172) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490079) (lf 999907977518104646) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3309873) (lf 548871) (lf 548871)) (node (lf 123708011454621) (lf 1117010368419266646) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341883) (lf 846753699786547212) (lf 8523341883) (lf 8523341883)) (node (lf 16712081637) (lf 8781370831999322030092) (lf 16712081637) (lf 16712081637))) (node (node (lf 1206988891270258698) (lf 3375457) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304007577741) (lf 8264952076524132401176) (lf 130304007577741) (lf 130304007577741)) (node (lf 7896134315035445444742) (lf 98417028759584) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203907735727) (lf 7231916388498450808846) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429708439) (lf 16107724944) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 9298023798844391161900) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1071964475467087940) (lf 14967038103) (lf 14967038103)) (node (lf 1693423836756623476) (lf 130852622024736) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12684894365) (lf 131954482970668) (lf 12684894365) (lf 12684894365)) (node (lf 12685107355) (lf 9371954905720602493000) (lf 12685107355) (lf 12685107355)) (node (lf 140202833862815) (lf 103363220307976) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680482238152835136) (lf 7231970450385677025328) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (node (lf 3154452519) (lf 1135033563021803622) (lf 3154452519) (lf 3154452519)) (node (lf 70922862583841) (lf 135799082319884) (lf 70922862583841) (lf 70922862583841)) (node (lf 1925227) (lf 8781442889593360089100) (lf 1925227) (lf 1925227))) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702671) (lf 7379562406379015110684) (lf 11879702671) (lf 11879702671)) (node (lf 13490495625) (lf 16577429564) (lf 13490495625) (lf 13490495625)) (node (lf 958563) (lf 78073916162062) (lf 958563) (lf 958563))) (node (node (lf 12416458905) (lf 1135014318682636312) (lf 12416458905) (lf 12416458905)) (node (lf 1098981675520925874) (lf 9371846805035894243374) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 136354475983000) (lf 129754385449040) (lf 136354475983000) (lf 136354475983000)) (node (lf 17114816747) (lf 891800692518862880) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 878307492533633076) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 1144052859924365436) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922144) (lf 7305793433487435923464) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326217) (lf 8781650074967428808752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 1333096278779019272) (lf 864777999537930270) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 106115557105825) (lf 806232304564568090) (lf 106115557105825) (lf 106115557105825)) (node (lf 68726792429613) (lf 1062926485121794060) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316510998665) (lf 3424633) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189365801) (lf 9371954881531346681884) (lf 26941189365801) (lf 26941189365801)) (node (lf 15906480325) (lf 15972810803) (lf 15906480325) (lf 15906480325)) (node (lf 2056403) (lf 7231916395095520575514) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 878294296917508126) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564839) (lf 8412580091001303466042) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 8190984947447971807240) (lf 16846151899) (lf 16846151899)) (node (lf 16980598973) (lf 122057602613296) (lf 16980598973) (lf 16980598973))) (node (node (lf 8191210140627843104918) (lf 1135014320964337722) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 16577003528) (lf 106115557187765) (lf 106115557187765)) (node (lf 1603345246266892356) (lf 8781650052977196253192) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3473689) (lf 1062957271447371844) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 110510650499207) (lf 110510650499207)) (node (lf 128655344107682) (lf 1008911879311720512) (lf 128655344107682) (lf 128655344107682)) (node (lf 11953868501719538221060) (lf 12013797408) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368016167084) (lf 6493974567954688507918) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147990681) (lf 3309953) (lf 12147990681) (lf 12147990681)) (node (lf 106114751766697) (lf 1135039058096914462) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 1112511165563125808) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 8707755000186771390490) (lf 16712114405) (lf 16712114405))) (node (node (lf 1279055281669775386) (lf 107213658685480) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 8120639513) (lf 131954280923200) (lf 8120639513) (lf 8120639513)) (node (lf 138553499156636) (lf 7231817306008113594376) (lf 138553499156636) (lf 138553499156636)) (node (lf 1148555360443678910) (lf 13154385988) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10625756967207516225564) (lf 1035937878545055816) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103915996946589) (lf 999897532694511624) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007367) (lf 84671790792716) (lf 15504007367) (lf 15504007367)) (node (lf 3277089) (lf 1071986461069115472) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1035951072684589152) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 1112497969007476748) (lf 12953575611) (lf 12953575611)) (node (lf 16711983273) (lf 107761535320076) (lf 16711983273) (lf 16711983273))) (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 1144046256949018648) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 1062947929088426016) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017742) (lf 8781442890692871716878) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18143619768329) (lf 878287699444989976) (lf 18143619768329) (lf 18143619768329)) (node (lf 417811) (lf 9371846803936382615596) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 108863664291910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 792721500716531744) (lf 2040053) (lf 2040053))) (node (node (lf 12684861581) (lf 878300895061114926) (lf 12684861581) (lf 12684861581)) (node (lf 16845856923) (lf 131956428505172) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194702) (lf 122054918258696) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3252619) (lf 8191237171017337569328) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155205) (lf 3309885) (lf 1155205) (lf 1155205)) (node (lf 15503532199) (lf 139654084452478) (lf 15503532199) (lf 15503532199)) (node (lf 70922862534705) (lf 12013649934) (lf 70922862534705) (lf 70922862534705)) (node (lf 8255299691) (lf 8781496932788888633356) (lf 8255299691) (lf 8255299691))) (node (node (lf 783713206245908614) (lf 3285391) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015240155279) (lf 1080969474154692636) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695949) (lf 16577495108) (lf 1695949) (lf 1695949)) (node (lf 811091) (lf 720660608143589402) (lf 811091) (lf 811091))) (node (node (lf 1515673) (lf 878300893853155356) (lf 1515673) (lf 1515673)) (node (lf 516147) (lf 8264979113515059462196) (lf 516147) (lf 516147)) (node (lf 1794139) (lf 16576938064) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 1062937480238071840) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606352326807) (lf 1026927929504596020) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221912093) (lf 135801497608240) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843361) (lf 8781532959386884407304) (lf 1843361) (lf 1843361)) (node (lf 3260685) (lf 8707746011679214305340) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 1134993977180651550) (lf 11342766217) (lf 11342766217)) (node (lf 869299194305118368) (lf 792718204798894106) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429788191944845590572) (lf 8781650055176219508748) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 792713258540826760) (lf 3539321) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1369121227842879528) (lf 1144046257217454108) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15906480269) (lf 1466496) (lf 15906480269) (lf 15906480269)) (node (lf 2007157) (lf 8707655920994969059354) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 963877533244899358) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023575) (lf 9371810782835944980538) (lf 2023575) (lf 2023575)) (node (lf 16980386011) (lf 5682236760618164142088) (lf 16980386011) (lf 16980386011)) (node (lf 16980484285) (lf 107764756545596) (lf 16980484285) (lf 16980484285))) (node (node (lf 1318945) (lf 963877535526600768) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 846775145363636232) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443613413) (lf 1071931486695702536) (lf 16443613413) (lf 16443613413)) (node (lf 3195163) (lf 999906878006476868) (lf 3195163) (lf 3195163)))) (node (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477755949) (lf 1008916277358231624) (lf 59927477755949) (lf 59927477755949)) (node (lf 918844288368394372) (lf 792721503333777440) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9298240007367613317292) (lf 8191075022739054264334) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 98966516727954) (lf 107213659177000) (lf 98966516727954) (lf 98966516727954)) (node (lf 132504104607917) (lf 9371846801737359360040) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531287650685304900) (lf 882808889044140092) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547829) (lf 1071941381092147226) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638235) (lf 1035935127954047016) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 8412724209487914467392) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 8707556831907562078216) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 130855172161606) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357631633) (lf 1144024269602144328) (lf 88521357631633) (lf 88521357631633)) (node (lf 7084401006900703232156) (lf 74775381041160) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15503777959) (lf 693631313797922828) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 1071978765695696990) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1144037463741677664) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 1112511163147206668) (lf 12819325103) (lf 12819325103)) (node (lf 16174882985) (lf 129751768203276) (lf 16174882985) (lf 16174882985))) (node (node (lf 918828892453732493) (lf 3359079) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026184060943) (lf 7379454319987958022172) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 98417029152800) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762097385646) (lf 7305793436785970806798) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1261038683667218440) (lf 878300893584719896) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466515) (lf 1144046258291195948) (lf 1466515) (lf 1466515)) (node (lf 14430052505) (lf 1062958375723958342) (lf 14430052505) (lf 14430052505)) (node (lf 8523849851) (lf 7231970441589584003104) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022421519) (lf 1008913530592428078) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026797) (lf 1144046261109768278) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 7231916385199915925512) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3547567) (lf 8191246178216592326704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 711654512695427100) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241696) (lf 1112492471583473678) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941739) (lf 8707745985290935238668) (lf 1941739) (lf 1941739))) (node (node (lf 927837191354310790) (lf 3359091) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040452263) (lf 1080973872201269276) (lf 16040452263) (lf 16040452263)) (node (lf 1695939) (lf 1466448) (lf 1695939) (lf 1695939)) (node (lf 2056437) (lf 103364428267546) (lf 2056437) (lf 2056437))) (node (node (lf 12416393353) (lf 107212853379100) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 1080969475765305396) (lf 1515699) (lf 1515699)) (node (lf 6107586587) (lf 5239505895649074839560) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492541) (lf 8781650066171335786528) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 806222407751811080) (lf 68723570810925) (lf 68723570810925)) (node (lf 8634112179769926238370) (lf 8707754990291166740488) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211535) (lf 1062952873400860732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 864785696119324716) (lf 12416524425) (lf 12416524425)) (node (lf 565315) (lf 891811142845382682) (lf 565315) (lf 565315)) (node (lf 139104127639725) (lf 1071933685718958092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 7084387480700872769566) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845519) (lf 1112496871911751728) (lf 16040845519) (lf 16040845519)) (node (lf 8121131061) (lf 8781496940485470027802) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952629915) (lf 1116999920575774750) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 1144046259230720058) (lf 3825639465) (lf 3825639465)) (node (lf 15101173917) (lf 7305550239107557474312) (lf 15101173917) (lf 15101173917)) (node (lf 70927023726687) (lf 129754989428796) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342749209) (lf 131954483134528) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 891787497708085256) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008066820260036) (lf 6936615359831718608908) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391773) (lf 1062958370958999622) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793767399558) (lf 3490135) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12685025453) (lf 131956428898400) (lf 12685025453) (lf 12685025453)) (node (lf 1630279) (lf 882793492458659872) (lf 1630279) (lf 1630279)) (node (lf 1648386740300103782) (lf 103363622961166) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 2080579607) (lf 107214867136570) (lf 2080579607) (lf 2080579607)) (node (lf 132503030800529) (lf 9150395803058917769260) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761367) (lf 1112518862949941308) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 1062934183045595162) (lf 1040503) (lf 1040503))) (node (node (lf 1286299) (lf 1144021519011135528) (lf 1286299) (lf 1286299)) (node (lf 12416524441) (lf 1080989267780206656) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 7231844327605877866504) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 15972810832) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863954585) (lf 126456924258388) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808193998979228) (lf 806229005090111500) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16711999717) (lf 693631317019148300) (lf 16711999717) (lf 16711999717)) (lf 3522857))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 1008923977362178134) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 12013633548) (lf 8523358271) (lf 8523358271)) (node (lf 16175128745) (lf 720652911562194956) (lf 16175128745) (lf 16175128745))) (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 8264916047727113371672) (lf 15906218125) (lf 15906218125)) (node (lf 12027736550504384708614) (lf 891811143248035872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203907735783) (lf 129751902421006) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546515) (lf 123158389719136) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320592) (lf 7379562415175108132908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967038163) (lf 999906881429028932) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 10738073632) (lf 2023655) (lf 2023655))) (node (node (lf 1319069) (lf 107213927120940) (lf 1319069) (lf 1319069)) (node (lf 12819341499) (lf 9372062987713613070400) (lf 12819341499) (lf 12819341499)) (node (lf 12913288357382577635358) (lf 8781370829800298774536) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 70926620958785) (lf 130857722298476) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 1859747) (lf 1144039662764933220) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 1071933685114978316) (lf 17114325151) (lf 17114325151)) (node (lf 1117019166727536808) (lf 792710505600253964) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1215997190170861578) (lf 3178861) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 91277957943850287122137102) (lf 1080962877084827676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512009) (lf 12616958003) (lf 13490512009) (lf 13490512009)) (node (lf 16175177905) (lf 882783600880680974) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253527) (lf 1026927927625547800) (lf 1253527) (lf 1253527)) (node (lf 12685090997) (lf 9150422825756193669166) (lf 12685090997) (lf 12685090997)) (node (lf 16711753881) (lf 135802974634054) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 8707745996286051516448) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614550798358) (lf 1135014320159031342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 1144046262049292388) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 7305757404690416893960) (lf 70925010329633) (lf 70925010329633)) (node (lf 3211529) (lf 1062946276331094064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061833) (lf 131951865495580) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691323553) (lf 999897533097164814) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056427) (lf 8781541968785162420236) (lf 2056427) (lf 2056427))) (node (node (lf 97316511015049) (lf 3252619) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458745999) (lf 8412724189696705167388) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925339) (lf 15839158380) (lf 1925339) (lf 1925339)) (node (lf 2023651) (lf 129752707727386) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 1116999920441557020) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564851) (lf 1117024661063794740) (lf 1564851) (lf 1564851)) (node (lf 2056411) (lf 7231754255613330292744) (lf 2056411) (lf 2056411)) (node (lf 14020102025498824900668) (lf 107763951239216) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 122608365592719) (lf 1026927929907249210) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919687708) (lf 9127223304) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1603345246266892386) (lf 1071931485487497224) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3358995) (lf 8781541999571487998020) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9740205152083657170950) (lf 3293521) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 102266259734690) (lf 131953476108340) (lf 102266259734690) (lf 102266259734690)) (node (lf 1859779) (lf 1112519960179884058) (lf 1859779) (lf 1859779)) (node (lf 139104127590573) (lf 693632413309550606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783057) (lf 9371846796239801221150) (lf 106114751783057) (lf 106114751783057)) (node (lf 22549241928) (lf 98418102501424) (lf 22549241928) (lf 22549241928)) (node (lf 7852564533) (lf 8781532969282489057306) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 878304193193394216) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120705081) (lf 9150485886046581620800) (lf 8120705081) (lf 8120705081)) (node (lf 138553499271324) (lf 639585922467348488) (lf 138553499271324) (lf 138553499271324)) (node (lf 140204578824383) (lf 122058944790596) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 53330676293657) (lf 963880284506996808) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557073053) (lf 74774777298952) (lf 106115557073053) (lf 106115557073053)) (node (lf 13208400238163494748198) (lf 8707502790911056789516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178785) (lf 1062958372301406278) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 1135024766928781398) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228243487) (lf 882803942651101196) (lf 4228243487) (lf 4228243487)) (node (lf 16175112393) (lf 720652914783420428) (lf 16175112393) (lf 16175112393))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812884109) (lf 8265006119719660945432) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486430125394151096454) (lf 999887084515123232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507191861423) (lf 7305703364793423233038) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429642887) (lf 136352529252472) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 9371810775139363586092) (lf 434227) (lf 434227)) (node (lf 14430036119) (lf 1112519962998456388) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 10738466848) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12684861581) (lf 1116999921515298860) (lf 12684861581) (lf 12684861581)) (node (lf 16845873339) (lf 1144046260170244168) (lf 16845873339) (lf 16845873339)) (node (lf 140202699612319) (lf 107761266884616) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162371) (lf 8707709976285125509168) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 9463472261) (lf 9463472261)) (node (lf 6912548903) (lf 1144040762276560998) (lf 6912548903) (lf 6912548903)) (node (lf 35738221944865) (lf 806232303759261710) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976939) (lf 7231970430594467725324) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 3162479) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040468655) (lf 864776895999770652) (lf 16040468655) (lf 16040468655)) (node (lf 1646729) (lf 13153894451) (lf 1646729) (lf 1646729)) (node (lf 958547) (lf 999877191192526862) (lf 958547) (lf 958547))) (node (node (lf 1319065) (lf 1144021517937393688) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 1080987067548958766) (lf 516153) (lf 516153)) (node (lf 136353804779672) (lf 135805524607056) (lf 136353804779672) (lf 136353804779672)) (node (lf 17114816731) (lf 8707755003485306273824) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282395) (lf 900827139937992756) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977645) (lf 135800423866400) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843423) (lf 882780299124572168) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 999895882890199088) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 900806796556959774) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115288670369) (lf 10335182874) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517284) (lf 1071933684510752780) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 97317584773261) (lf 3449251) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622125) (lf 1080989265364287516) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758931085) (lf 15973376110) (lf 13758931085) (lf 13758931085)) (node (lf 2056371) (lf 7305703371390492999706) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957988797898440714) (lf 878296495940796446) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564823) (lf 8486367067296275890234) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 8707493781512778776584) (lf 14967070875) (lf 14967070875)) (node (lf 16980549869) (lf 129754184122416) (lf 16980549869) (lf 16980549869))) (node (node (lf 8191210140627843104910) (lf 1144021520219095098) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187757) (lf 792708304630841352) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676963) (lf 999873892657643528) (lf 15906676963) (lf 15906676963)) (node (lf 3490073) (lf 107760730112068) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 128655344124066) (lf 131954281414720) (lf 128655344124066) (lf 128655344124066)) (node (lf 11953940559313576148996) (lf 10738393120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855504637150434525356) (lf 6936696425724523053070) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147957893) (lf 107212585435160) (lf 12147957893) (lf 12147957893)) (node (lf 97318390276241) (lf 1144046257351671838) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107603027) (lf 96765613596720) (lf 6107603027) (lf 6107603027)) (node (lf 16712114357) (lf 8781541976481743814682) (lf 16712114357) (lf 16712114357))) (node (node (lf 1279055281669775372) (lf 963877533915988008) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 12953526453) (lf 1144019866924777536) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 7305604282303086018568) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 13288210502) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10625756967207516225560) (lf 131954818703432) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905971885) (lf 1112511162878771208) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007335) (lf 6493947545257412608012) (lf 15504007335) (lf 15504007335)) (node (lf 3326241) (lf 129750962896976) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 7084274890716363292816) (lf 131956429316192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575599) (lf 98415686582284) (lf 12953575599) (lf 12953575599)) (node (lf 15369576617) (lf 108861046964236) (lf 15369576617) (lf 15369576617))) (node (node (lf 774704907479523460) (lf 3424613) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453701) (lf 1112518861070893088) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762366017710) (lf 7231970431693979353102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31338296188937) (lf 878294296514854936) (lf 31338296188937) (lf 31338296188937)) (node (lf 1482931) (lf 1080987067414741036) (lf 1482931) (lf 1482931)) (node (lf 15101255881) (lf 135802974240838) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 8191147090228696973344) (lf 16712114361) (lf 16712114361))) (node (node (lf 1302559) (lf 878307492130979886) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1080987070233313366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 129751499767816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326211) (lf 8707746005082144538672) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 1135043458626453624) (lf 11745419427) (lf 11745419427)) (node (lf 70922862534689) (lf 9530433550) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394321764486) (lf 3309935) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131404458762415) (lf 9150449837458353291292) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679555) (lf 13288128563) (lf 1679555) (lf 1679555)) (node (lf 679987) (lf 8707583863400931000346) (lf 679987) (lf 679987))) (node (node (lf 101715631349897) (lf 878304192388087836) (lf 101715631349897) (lf 101715631349897)) (node (lf 417831) (lf 9150422829054728552500) (lf 417831) (lf 417831)) (node (lf 6376087635) (lf 1062971569863491678) (lf 6376087635) (lf 6376087635)) (node (lf 2072701) (lf 1071944679627030560) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282383) (lf 131954483036212) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311917) (lf 135802974158899) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 882780302345797640) (lf 6913040483) (lf 6913040483)) (node (lf 3293453) (lf 8781532987974186729532) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222793) (lf 1144001176435408926) (lf 101716705222793) (lf 101716705222793)) (node (lf 869299194305052832) (lf 846761396367941658) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1639378441399468076) (lf 999876091680899084) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 792721505079378060) (lf 3187075) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1369129474381430828) (lf 7084324430306089467934) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966972615) (lf 2023552) (lf 14966972615) (lf 14966972615)) (node (lf 8389599349) (lf 8781442897289941483546) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073901723) (lf 1008913529518686238) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 9371846811632964010042) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101288605) (lf 5903597689503081414664) (lf 15101288605) (lf 15101288605)) (node (lf 1139548161054703804) (lf 108864268189756) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18144022470681) (lf 1008913531800387648) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665309) (lf 1112492471180820488) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676933) (lf 5903597691702104670220) (lf 15906676933) (lf 15906676933)) (node (lf 3244315) (lf 1062957272789778500) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 131954818285640) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 846764694902824992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 8707583856803861233678) (lf 1957999) (lf 1957999))) (node (node (lf 98966248243332) (lf 107213927612460) (lf 98966248243332) (lf 98966248243332)) (node (lf 132503030833297) (lf 1144046258022760488) (lf 132503030833297) (lf 132503030833297)) (node (lf 186922681647172) (lf 1112496872717058108) (lf 186922681647172) (lf 186922681647172)) (node (lf 1135043461982748852) (lf 84670985928730) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805813403) (lf 131954482937896) (lf 10805813403) (lf 10805813403)) (node (lf 12953526441) (lf 1080987068756918336) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 8781343808202534502408) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 13288603718) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954589) (lf 117660831105108) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697964) (lf 98415418540040) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 8191048000041778364428) (lf 131407143297191) (lf 131407143297191)) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 1035953271707844708) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 1062947927746248716) (lf 12819325087) (lf 12819325087)) (node (lf 16711753897) (lf 130851279847436) (lf 16711753897) (lf 16711753897))) (node (node (lf 918828892453707908) (lf 3408231) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026049777679) (lf 1080958479038251036) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 87969521131552) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 882783597659455502) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10330428900450345598984) (lf 878307490654584856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 9298276000423524368428) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 1112519963132674118) (lf 16711868569) (lf 16711868569)) (node (lf 8389615707) (lf 8707709967489032486944) (lf 8389615707) (lf 8389615707))) (node (node (lf 52229017165839) (lf 1026927929101942830) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026781) (lf 1117024664016584800) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 7305703361494888349704) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3358983) (lf 8707755012281399296048) (lf 3358983) (lf 3358983)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 15503515783) (lf 810733704497758236) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288176160) (lf 882803942785318926) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943843) (lf 8781532961585907662860) (lf 16040943843) (lf 16040943843))) (node (node (lf 79724190736521) (lf 3391859) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819226767) (lf 9371846795140289593372) (lf 12819226767) (lf 12819226767)) (node (lf 1794255) (lf 974928) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 107762474844186) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 9150449850652492824628) (lf 1564857) (lf 1564857)) (node (lf 8255135771) (lf 5682227753418909384712) (lf 8255135771) (lf 8255135771)) (node (lf 14020102025499227619436) (lf 8781713116566119088160) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 105014032031887) (lf 878307492936286266) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 693629112828510216) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 8781541966586139164680) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 8707863105269526151228) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 828759099802173576) (lf 1008900884195442732) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 581699) (lf 98416626106394) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 84671925010446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10109185075051814371347) (lf 3416479) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 132503030849709) (lf 8265006123018195828766) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972559) (lf 891809487940640816) (lf 14966972559) (lf 14966972559)) (node (lf 8389566565) (lf 7305793443383040573466) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983818403986) (lf 1135014319085289502) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 900825484228100160) (lf 3825639449) (lf 3825639449)) (node (lf 16980385949) (lf 639585919246123016) (lf 16980385949) (lf 16980385949)) (node (lf 69827243663455) (lf 130854501072956) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 53328528793625) (lf 1116999922857476160) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 891811141637423112) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 7231763265011608305676) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1071965570347958342) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793767399556) (lf 3539287) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686285) (lf 136355549151352) (lf 11879686285) (lf 11879686285)) (node (lf 56630687899719) (lf 882803943993278496) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648378493627318318) (lf 107761669537806) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5838675991) (lf 107215269789760) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607889) (lf 7084387488397454164012) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 1071960073394044988) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 96767761055776) (lf 974951) (lf 974951))) (node (node (lf 10537361549) (lf 878300894926897196) (lf 10537361549) (lf 10537361549)) (node (lf 9150449853405299277976) (lf 9371972915721065496640) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12913288357932669026390) (lf 7305631303900850290696) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 70927023611969) (lf 1048656) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677910161) (lf 16107724884) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564735) (lf 1112473779751305228) (lf 1564735) (lf 1564735)) (node (lf 15504023753) (lf 87970325725196) (lf 15504023753) (lf 15504023753)) (lf 3440941))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 90119) (lf 90119)) (node (lf 106113677893777) (lf 1026938375871692886) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341807) (lf 9396215820) (lf 4228341807) (lf 4228341807)) (node (lf 16711999689) (lf 8191075021639542636556) (lf 16711999689) (lf 16711999689))) (node (node (lf 1206980094170578948) (lf 3318163) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915728511117) (lf 1080958478769815576) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 1112497970349654048) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058031) (lf 130851414065166) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642899) (lf 125357412974692) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497287824) (lf 1080969475228434476) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430134471) (lf 1112511166905303108) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 122056528871456) (lf 2023639) (lf 2023639))) (node (node (lf 103914654638221) (lf 1008913530458210348) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559963) (lf 9372081002112122585152) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 720650715760164872) (lf 140202833862871) (lf 140202833862871)) (node (lf 14167680482238421467232) (lf 15838740588) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 131956831969382) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1112519959240359948) (lf 1581121) (lf 1581121)) (node (lf 1117024664419893416) (lf 8191147079233580695564) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 9961448981879698046982) (lf 3195245) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879702695) (lf 9150395794262824747036) (lf 11879702695) (lf 11879702695)) (node (lf 1646789) (lf 12617932860) (lf 1646789) (lf 1646789)) (node (lf 132507124990128) (lf 891790800135438350) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 88520954929289) (lf 131954482806808) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702859493557) (lf 8265006131814288850990) (lf 134702859493557) (lf 134702859493557)) (node (lf 136354475983048) (lf 122052099571763) (lf 136354475983048) (lf 136354475983048)) (node (lf 16980599003) (lf 8781532972581023940640) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550765582) (lf 1144021519413788718) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064438813) (lf 1135043461646352504) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010214945) (lf 8707709954294892953608) (lf 70925010214945) (lf 70925010214945)) (node (lf 3227913) (lf 1071953475720052784) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79187223900077411688054791) (lf 3227973) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1333096279248805926) (lf 1144000076923781148) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115557171377) (lf 98415821193230) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 891789700623810572) (lf 1941613) (lf 1941613))) (node (node (lf 97317584773263) (lf 3375481) (lf 97317584773263) (lf 97317584773263)) (node (lf 8781505959783715618958) (lf 1080987066340999196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053962173398220994) (lf 15838666860) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2023603) (lf 130852219371546) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 1135014318951071772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466535) (lf 1144046258828066868) (lf 1466535) (lf 1466535)) (node (lf 1794203) (lf 7305541231908302716936) (lf 1794203) (lf 1794203)) (node (lf 16980599021) (lf 108863462883376) (lf 16980599021) (lf 16980599021))) (node (node (lf 7010483411371519295630) (lf 131954483085370) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714816837451367415836) (lf 12013600776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1603340847750594628) (lf 74775381278728) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3375385) (lf 891820486949388356) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152083657170948) (lf 3342673) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128654538801314) (lf 864793392700719162) (lf 128654538801314) (lf 128654538801314)) (node (lf 1613893) (lf 84670985691162) (lf 1613893) (lf 1613893)) (node (lf 139104127393965) (lf 8781343811501069385742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 1080987066475216926) (lf 132504104607919) (lf 132504104607919)) (node (lf 22549364817) (lf 999895880608145456) (lf 22549364817) (lf 22549364817)) (node (lf 7852433461) (lf 882790197950447642) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025421) (lf 878307491728326696) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 9371846814931498893376) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266031079580) (lf 84671522357256) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 140203773386943) (lf 129755526299716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625612834976808796184) (lf 1008916280780783688) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472877) (lf 135798813491208) (lf 139101174472877) (lf 139101174472877)) (node (lf 13208400242012120989734) (lf 8781289767206029213708) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211553) (lf 1062971565098647632) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 1144031966183538774) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341871) (lf 1112496869495832588) (lf 8523341871) (lf 8523341871)) (node (lf 16175112361) (lf 96766418878476) (lf 16175112361) (lf 16175112361))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877965025420) (lf 1080987066072563736) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8486466154191170060422) (lf 999897534305124384) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773485287) (lf 8191147080333092323342) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7895918115861830975622) (lf 138551552508028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 8265042159511796252716) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 107764153057348) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264583224) (lf 7231916398394055458848) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1286285) (lf 1135014320024813612) (lf 1286285) (lf 1286285)) (node (lf 138001394393243) (lf 9372062992111659581512) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 108860778528776) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195139) (lf 7305793455477668479024) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 6912598055) (lf 136355549569144) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 1112477078420455438) (lf 70922862567473) (lf 70922862567473)) (node (lf 8255283307) (lf 7305757406889440149516) (lf 8255283307) (lf 8255283307))) (node (node (lf 113810124972175) (lf 3211631) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 8265006121918684200988) (lf 97318524477583) (lf 97318524477583)) (node (lf 876635) (lf 13154803780) (lf 876635) (lf 876635)) (node (lf 958515) (lf 87971265249306) (lf 958515) (lf 958515))) (node (node (lf 12416393353) (lf 878288799225069596) (lf 12416393353) (lf 12416393353)) (node (lf 466983) (lf 1144046258425413678) (lf 466983) (lf 466983)) (node (lf 1117015867253129368) (lf 135805658841168) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816699) (lf 891800695740088352) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326811) (lf 107214463991860) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977629) (lf 2023475) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321377) (lf 8191237149027105013768) (lf 15101321377) (lf 15101321377)) (node (lf 3195149) (lf 1062946277673500720) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 1008893187614048286) (lf 97318121824393) (lf 97318121824393)) (node (lf 7121298999747529801888) (lf 12013748250) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1639370194860933164) (lf 76974404534284) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 97317584773257) (lf 3473785) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416622121) (lf 1117024659453181980) (lf 35737416622121) (lf 35737416622121)) (node (lf 1941709) (lf 15972884590) (lf 1941709) (lf 1941709)) (node (lf 1859795) (lf 792718202181648410) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 878307491057238046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023615) (lf 1080969476167958586) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 8781280757807751200776) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527037) (lf 130853695766576) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843072142) (lf 900827140743299136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187741) (lf 806241099449761800) (lf 106115557187741) (lf 106115557187741)) (node (lf 15369789637) (lf 8781713103371979554824) (lf 15369789637) (lf 15369789637)) (node (lf 3522841) (lf 8707863109667572662340) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3490133) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 1135012668878323776) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 16577200160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007368015970476) (lf 7231844330904412749838) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810733705035399300) (lf 107212853870620) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132503030833321) (lf 7379535391378320605224) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 882808885621522483) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 999883785980477466) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805813403) (lf 1008913530189774888) (lf 10805813403) (lf 10805813403)) (node (lf 12416622761) (lf 8265105220901695832128) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 693629114774667272) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148553160883421374) (lf 122059079008326) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10625756967207516209176) (lf 1117002671837872200) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971869) (lf 1062947927477813256) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911047) (lf 7231817308207136849932) (lf 16040911047) (lf 16040911047)) (node (lf 3391779) (lf 130850474541136) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 8264866511433774596240) (lf 1117015865977405536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 135799081926668) (lf 12953575583) (lf 12953575583)) (node (lf 16712081609) (lf 9395896332) (lf 16712081609) (lf 16712081609))) (node (node (lf 918820095555379332) (lf 3457381) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 34637904994319) (lf 8264852999531353325596) (lf 34637904994319) (lf 34637904994319)) (node (lf 40136939708425) (lf 1112519960582537248) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 8707709957593427836942) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1261025489527685128) (lf 878296495538143256) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1532083) (lf 1117024660526923820) (lf 1532083) (lf 1532083)) (node (lf 16711950551) (lf 999907975236206643) (lf 16711950551) (lf 16711950551)) (node (lf 2039993) (lf 8707655924293503942688) (lf 2039993) (lf 2039993))) (node (node (lf 18144022454287) (lf 900827139535339566) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 9150621006130030886998) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 130851011411976) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3416479) (lf 8781532981377116962864) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 1144050657881211000) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 16577052686) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906726115) (lf 882782498147827724) (lf 15906726115) (lf 15906726115))) (node (node (lf 927837190414786694) (lf 3342703) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131403519221903) (lf 9371810766343270563868) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 13289021510) (lf 1794253) (lf 1794253)) (node (lf 111830139851395718072385586) (lf 720660611364814874) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780617) (lf 878307490923020316) (lf 10805780617) (lf 10805780617)) (node (lf 417815) (lf 7379562419573154644020) (lf 417815) (lf 417815)) (node (lf 8255168603) (lf 130853897240686) (lf 8255168603) (lf 8255168603)) (node (lf 70926889607277) (lf 87969520812064) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 122606352326799) (lf 1116999922052169780) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311901) (lf 806221308240166920) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778806307) (lf 891787498379329544) (lf 6778806307) (lf 6778806307)) (node (lf 3326221) (lf 8707755018878469062716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 13355901063) (lf 13355901063)) (node (lf 12416589993) (lf 1144006673993547816) (lf 12416589993) (lf 12416589993)) (node (lf 869299194036617376) (lf 882803943590625306) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104396091627) (lf 8781713105571002810380) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 792721505079378056) (lf 3219847) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1369129474381414440) (lf 1080958479172468766) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040714439) (lf 846773490995847216) (lf 16040714439) (lf 16040714439)) (node (lf 8121131109) (lf 7231970438291049119770) (lf 8121131109) (lf 8121131109))) (node (node (lf 837756402579759250) (lf 1026927928028200990) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 1080987068354265146) (lf 1515577) (lf 1515577)) (node (lf 16980336797) (lf 78074452492296) (lf 16980336797) (lf 16980336797)) (node (lf 2089087) (lf 12617121852) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749213) (lf 1026927930309902400) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021045) (lf 882780298319126536) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547845) (lf 78074720927756) (lf 16443547845) (lf 16443547845)) (node (lf 3277083) (lf 1071964472044535876) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454313395251101828) (lf 3424599) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723149) (lf 1144024266179592264) (lf 59927477723149) (lf 59927477723149)) (node (lf 1026930679425286276) (lf 846775146974248992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076833839) (lf 720654014295048206) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 98966516678788) (lf 107214061830190) (lf 98966516678788) (lf 98966516678788)) (node (lf 106114751733905) (lf 8264952087519248678956) (lf 106114751733905) (lf 106114751733905)) (node (lf 186924762046546) (lf 891816085010481203) (lf 186924762046546) (lf 186924762046546)) (node (lf 2023543) (lf 8781650062872800903194) (lf 2023543) (lf 2023543))) (node (node (lf 10537361549) (lf 1116999921246863400) (lf 10537361549) (lf 10537361549)) (node (lf 12953526425) (lf 9150593972437638709312) (lf 12953526425) (lf 12953526425)) (node (lf 52232909938719) (lf 87970057289736) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841345) (lf 14898937936) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88521357598865) (lf 123158389325908) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401632412) (lf 135798813884424) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870067985174806694) (lf 8707556834106585333772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 131956697751652) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 1112518859728715788) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664420122824) (lf 9396289548) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1171471) (lf 3457383) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 9150359765465805717532) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490512069) (lf 11811577904) (lf 13490512069) (lf 13490512069)) (node (lf 16175194349) (lf 8191237152325639897102) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261038684137005064) (lf 900827138058944536) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 11363716799950966136882) (lf 9372062976718496792620) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711950537) (lf 108860241657907) (lf 16711950537) (lf 16711950537)) (node (lf 8389615675) (lf 8781496943784004911136) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915351) (lf 1035935128356700206) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311931) (lf 1135039062526099552) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 792708306576998408) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 8781541988576371720240) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 837755302262030364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228420168508112928) (lf 891811142040076302) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16846282987) (lf 882782501369053196) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520417992845) (lf 3473779) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040583343) (lf 1008892084881096732) (lf 16040583343) (lf 16040583343)) (node (lf 1925327) (lf 2023504) (lf 1925327) (lf 1925327)) (node (lf 2007251) (lf 108861986488346) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 1008913529384468508) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 9371810779537410097204) (lf 1515687) (lf 1515687)) (node (lf 12765696389844703002650) (lf 5903588682303826657288) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619388) (lf 1062937481580478496) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 122606218076303) (lf 900827140340645946) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570745373) (lf 806229004821676040) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930162520133) (lf 891787501600555016) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260687) (lf 891820483728162884) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550791341) (lf 131952939237420) (lf 12550791341) (lf 12550791341)) (node (lf 1614019) (lf 135800021450778) (lf 1614019) (lf 1614019)) (node (lf 132507057823917) (lf 6493947546356924235790) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237139) (lf 3441021) (lf 1237139) (lf 1237139)) (node (lf 106114751783081) (lf 1080969474288910366) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714383) (lf 891811144321777712) (lf 16040714383) (lf 16040714383)) (node (lf 8389566549) (lf 882790194729222170) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983952621714) (lf 1144021518340046878) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 7896107289032050409536) (lf 8120639541) (lf 8120639541)) (node (lf 16980222109) (lf 8190993954647226564616) (lf 16980222109) (lf 16980222109)) (node (lf 69827243532351) (lf 12617515068) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 53330676293663) (lf 1135014321366990912) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 1112497968739041288) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029808365639) (lf 7305550241306580729868) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359007) (lf 108860241739846) (lf 3359007) (lf 3359007)))) (node (node (node (lf 106507) (lf 3391835) (lf 106507) (lf 106507)) (node (lf 15906250925) (lf 138554572406908) (lf 15906250925) (lf 15906250925)) (node (lf 12027664485213765386246) (lf 882793495881351200) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1648386740300103726) (lf 108861181181966) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 5838725143) (lf 109964250185800) (lf 5838725143) (lf 5838725143)) (node (lf 7084346957107568115856) (lf 8264979109117012951084) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248672278) (lf 891820490371940420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 103364830920736) (lf 974935) (lf 974935))) (node (node (lf 12684861595) (lf 878304193461829676) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 1117024661869101120) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756520478) (lf 720650712538939400) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70926889590881) (lf 129757271130206) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123705863954577) (lf 136352529055828) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592315) (lf 806232303625043980) (lf 4362592315) (lf 4362592315)) (node (lf 15504023721) (lf 6493974566855176880140) (lf 15504023721) (lf 15504023721)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p35874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38140b38eb2904b0ce442088248fa7235c3e951378c8644da8c0c6290c4e16e42fb517f8dd21d528bec43716c545ee3d287af91ae1eba8bcc463098d45de1369003862e400a8bac9d513c21de44ee5173802e02d28b8c1ab222945be396876c8fa3009c3e8516da0720b528b5c2bd06a945a6024802f00e50e5618b841d0729459e1609000a2cb024447e5163862e0e528b0c2c10c82099a8afc42d05a944662d79118a27b060489e515d8c8209a2406c8351019456e10d821706ee11428acc5ad0ac522f645e86b6a2af00cc0bb915581c203da8a9c01702bd44fe1608641227d45462178f368fc722343f1514f82ca37ca255c45f09564352887c1bf221d229e45388d710bd019e14882d480cb019c000806490ef233443b514d8c8a190c368514b803209928a4c049017a02da8a3c2c1225543262a090c8a28b02f4820514390ce1fb641a87ec8c7f18fc31e86d0a28310b40f5513f84da006405d513d825a085a89dc1850ac544e608880f082b715340ad5137844a09b289ac7670b3144ce263913188ca1b42897c54d02bd20c645988308f6f20d43db47eb91661faa896c641051e09a2895c6410d3144a6320826d0042131a893c0bf2216003c05a51258c82131a891c5410b31448605c911f8176447602480d8a23716bc2688189223315042b15117809202f405a511581c21162889c049018602d2888c64104d9443e070910d8a9a0562885c4d1017e44260c48096a20f009c044510590162192881c5ad0b31440638387030b3943fe38387030b2543f60e2842301751f4604387ad0f5e235446b87d10f4a05240048062a1f7031c87cc2b7016d43de0138062a1eb0e2c0ad50f381e20f8407a47d791661f5a878c1910ac943be8738088a1db04b407850eb896a43a618d83190045439e8058650a1cb17bc24f848ca1c71cd432850e1858202da405c8871015437e0db8594a14f00ac85350dd8022436e269809ca1b3435c1298354a1af096c0978078a1ab00dc2648472a063133c81850d3836206d41aa4ff5845a3fd2454c8871151166e266809c8b2f166c25e8596a1a312fc2628594a19f1a2434184c6a0df1c0c20f906e8edb1c0c3b650cd8e521d52865c031095211da3dcc7b911aa1e8a0e8c341067a0742864c5af0acd216e42d84b0a18f211442f50c58056430e04490c189c642fe3db883510cd42f620c8450a17700ec04487b100c61e9e46287a6a1731eec85bc8d7114d0e0e187813f070542d6187838291cb239c47250b38a7206840a450b1869a115a857c20b08a942b61038454a1574294044484591ae2112854d00f0f59429e043846b214b1edc41a8848a147220446a885c91c71bf47fa483f907e210447150a1826201d2409c8cd1025209e4738826a0e341c4190509f8b9a1b4284ec0ff09d6140284dc88f0641426638185870eda0d3428948bb91760c8284bc13700e91f861878409027e1be41b580fb0fc142562848594863f1be41af831ea12704b4077508b88461a5a81fc37508320be4228501b8df21b64803870f10e7422c4394819848e0ce480d87f28fc3069419c903f0fc11e6e3cd881886430c3419050918e061c8c3b4508f89ee4236464886b91ba21aa40dc3390e1e206c845c8e7118d1e5e3cb88290701420e1b486f921051fde45c87f6a1130db4228483b9076232e46688caa10f0eb483f48d18f322342842c7230ea9420e126870f21031fdc45c88cea0ff0da483ec6f9061a1b6c18fc70f063e223e40888c88b5310940e341cd8f9e16a43cd888e839307241a681cca0f71ebc46b87e6a0f31e6c41f50778832115a83ac879113f22e444f48bba0e204623cfc79f11761ada839d0570f8d41c63e4881191ba2042837c72f0ed941b63cf881b0671226e473889aa0d70ce480d87c6a0d31b341aa47cb86ce093408e87f711721f2a41bc8370871419e09b80788f9b12545ee47998f321f32832cd91092a3632831c3170e061cbc368432b862a0caa830c13100f1417e203905d8e3e0e061878380a0b712b403c50599136239c3f9505791ce21ca82ac7230ed535166a48d45092a351a829c5b3025a061410f44598a8e056222ac459067a1152828cb7f174e1ddc5d4504f835e41360708158a097062401a8096a09310643b650478066025a822c5090915211e4628846a0870d2c22845038dfe140a820c4d100663ffe0c78096900700d47ff42a5854a0ce4401903f919a207a246c461091940f601a84cd0131201645c8804a0770b4c81cc7af11ae202281bc0b5016e01dc03a810b08420dec1195035855a1a5a3c9c0890f621e4c423846ca0671bbc36850318c76131a817c635098d40b6142866ca05704a407750298a921b421c3c387035a055a813c045204b0a6c05150238a9a131a044c07f0111028e04080a2a0430aac05b501f86ee115a80ec8dd1179212e46a884aa037239c40d5019804200642f7848ca02f01140515015884a1c8c80250138f5a404646a87b8824f049c1aa500f91aa1f42806c7d311ae1eea805c8a9110e1ed2804c3ff061e0e6c1c0500789d613fa802c7030b161db2119c70504660d52801c41f0e5e0e52800c4df01753ffe26684749ffb1c0c3488ffb847617da081c513020614c27fcc359061a0eb418f4ff784ae09441aa4b978dfa1bfc5cb4b2587fe10045924ff58b6a178a385c6f90e15) (ReplayFast.packedGroup 6 0x1edc42d5247a30a1b4431c84c6a48b0b0413652438b7a11b2920c81f110504e62d981388aa315441c9815ca47f0904031523d806e03c291dc27f0cd945c631a84d70d3e45c28eac50701c613c207cc63523a903ce07c801101e548e62a2854722c548de31d827f04cd04e602a84d9018e239c05b82af21a6113409c821ea46b09bc0445233818e44d415b918d036a06c48698ff7089a0c1a918c89d10b21712917c4cf0cd245e63a68747230a45e436851eb835647aa916c4cf0ba617348c28562a45348a4043522b8b8a04643e78898a1db00dc87652298f621e9c030522783420282912c2850131488e26f9116a443135c475521f84fe09643528302a41718ec13f920a849f093c039521d8f761ebc045521ba13e19c290cc41f0e5e1dc284fc5d3213d485e2e288871041485625984bf0cd9484e44f87eea42302d40288354826b18d434f866c824f04d4093520f8f5a021a906c41b22c547e601891f8a417132c35285d50cd948263988394821304140848022a40f404405052058b66159a901c01700e9480613e9190a3ff41bc34e51fd8bde1222811c4db204547ee05187c110160b4a8fcc4a908e547de0278022a3eb142424451dba3b611b28f9c49708d547c601d9024a3df0ab434c51ed910222728f5c16f209947a62ee848589f612128f3c2ab017147960b790a6a3c7004c13341a3834620928f0c8b50cf946e622291b8a3bf009c04351dd899246b601b8478a2e317bc34b514780760282095c275220d0486090812b06a944fe26b848aa26b031c15b84df0171439601d80a2a1b312fc13350d789b20154870483f907e1cfa859c4d900aa02ea853c0e101e142762f8823e916f22bc45b87af0f8642560448001014522e60d088b9208b002405050378c5a0a6c33f50078b5e150426d85989feb128424648eb8bde123212ac0551081093e127825506a9239e26c80550169237601d87ad2022028a46bc4d511ad236e26f913e91af150484a48d5804e46b2466c02f21b123160249036918701fc853479380561e4a081c70702051f860ea87e0863f1b6c18f48c1805e435a45fc4db226922f637f909c9173020c85948ad8dfa3fd244bc4d52089179637e85e48bcf1bf42f345e38dfa178a235c45b08d511be22d846e88db116c23644ff8dfe13fa44ac6ff200d1c4637c87108e1b1be4386470f8df21c3a280c6ff0a011d8637d8760890b1174242414f8106053a0a3c083028d0536041814c8297020c0a5448388ba120a240c45d090105260418148814b02040524323861a0c8a053c081014d028604080a088ff117423f408780fe021a045c07f0115023603f808c912705bc8b8488d89be451a420c4d721c91fee42087fa8f9f21043e747c5919a1f123c7c8cd0f1d20d646688948f2b20d43ca47c3906a1f0a40fc8d7103d003646b800c90f7223443d486f911a21ba3eec88d0fb9088645c8220910f22e444b488191ba22f229fc8dd0a7d1e7646e879c90ff237446d485991ba224a414c8dd10511f6e46e87da81bb239c06e404791ce011a3ffc8e70ffd1f7e47387de90af221c4754833910e20ca3c8c8c50f21213e462884e8fe323543f8478d91aa1e3242ac8d51159214e46a88808d6f230c35b482391821ada410c8bf0d6d14fe43f853e8963215c258481f90aa12c240ec85909611fc642984b08673208c19c47ef90420ce23e2c81f06711e8640e833884431fc4110479d8fde088206ec7c501b9011e3ce80468f1f1e84023400d8f1e00323cac79500191e463c8800c8f1b1e3400650178102405a23ac03108e9432e22f90caa0ab1c0c82a50498e064122248c4610921122623084888ed31c0c3b447718e061dc23b5c7030ed513c623184f088e7117c239476f8e061dba7fdc7051ff517de38285f69ff31b947fc448f88c2123a245c461091516ee23285ba88e3117c238447788be11da23ac45f08e9406626b90188a271c1c289518d89be46325cbc6f9172d200e22f88029167031c02a84d9204122c6458888591662212130c01d04c205728edc8450f4947662f586d0a3af16cc8e851d589ae131a8c2c54523094356230849d21a9474e12c8072a3a313242b1407d819e128c03e51cf89aa425210bc0c70b66414c096844d042e434c02982af016e473625984bd0ac5472e06381ab08b2086c00b80e5088a113405991c9855e0d5245ac8871169471e2e785d70da111e622f8478a38b1d6c33f51c389ba150486fc5af21bd470626f91bf856e1a5a8dec45f094e435287cc4df21f146ee148867ca34f04a48d351b9889a46ba8dbc0cf236b12b403e51b38e5209aa8d7c04b235d46c606684d1031209f404d51a5819e01f28d0c07f2341032606491a4a35f01341aa51a7a34e03c2884c4d1221146b687b806106ce20628d5c7350b7a1952825c4c9019a412a8d4c4db0a8216bc2ca51a7802e01ca82cd059048d46962688189234700b404b5199892a00ac8cc84e4a343009c8d047ab906a1eaa8d0d199232d467e264904aa33b117c86a519b82ea11628ccc85f0f5e021a8cbc49909c946562d084e680fb04dc12c807b80f6003c03e51938dde1d528c8c641055a099a8c7c03f21ed407619c86b7203a20728c6c053058602da8c5c36d01dd46261bb80eea30f06ec1aa51858a861b428c1c4ad00e9453e12d83549d673acc0b4914e9d67)) (q (ReplayFast.packedGroup 6 0xafc1aa53dd8b9e17a493553db90ba13929ecc85d09cd22e6807901111714f5e3eb8862a7ab1ebc42f84e4a5f31c7c20492f9118d4f4e2e69184a7a31c1c380852aa4f300ac93c4107820e008a9e7c319044a46129e6c2771e854f2e7a682711eb5029e01d80a6a793108420e91109117239444553c7805e00cc06953c5a18e13929e1c27504e63842977c6db25dd42ae01590ab08d54f0626284bd277f1c143818692a77b00ec03153bb82ce022a9dcc03b26b51e4e22d8792a76f0b54405900aa76b404480b53b3a35e01e2243c513090e14c29d8c62d0fe14ebe01d9207a40e1eb29d6c19509f6160a9d5c2750ca14ea60ca8594a74f015444b53a58f5e217c27193a38b3e15923ffc24705461ffc3f9456b808a12022b2c565096e15aa9d0c16304ea022a9c6c7af20224e34043539f80ea01dc11892908bb300b42ec539d8eb616029cdc193050e026a873d0e701194e66022847ea72f0a149cac63b04d54e4e85f84e6a723009c01d90e5014243dc030840d01f60b2c11588d4a71f04bc19280ee849f033c127538d800202829c5c4b9096e4e261c5815d003a09aa9c3c03f08fd4e16863846aa70700ac0435381801e005c2a3817d098e0574131809ca6ff03849bec38b02b9176626985d88ce708b4125466b8cd612e433947c780be420a393c0fd06ba04643e387c920ae204427f86ad064108d601190e9046a0d52392c7250e4e131a9bdc037254312749505379894a013c9105377892a138a9bac45f0992131a9b9c4d10312158a9b8c6db0e1d4dbe2099162a6db082c1f08452a6d7015426c80b687630ec4190536988461a2c82a53678de21ca48b1833d06554d963bb9363880a10ea9b0c6850edd4d7e201843aa6bb03ec08c535b89ca4cac05153598c6a19ba9abc7230ed9216e04081a10a72216c050534d8f621ebc423934d08d94d562a084db098d4d4e9929196a6a313c4927534f8ac615ac29987350fe2229432850d1a1a2164c212876aa69b00fc3d2884d00c2018c24092a786ce4a9a942c635250a131a9a5c7f710294b9e973904ca69316d408a933f848e4cfc2e25347807e00a422d87a5109a217c030847f09c6044c2d181e1010e230c3d892a5108e1b8c236421d818e06dc10e52338d4648ca10bc185042d472e0ba91caa64315049905345898a19b29a1c1752683151c2b1533f90b21fd299ec4c50ac54cee019818f01394ce699384e2a66f481c3d1504f82de413a99ac7010c414936339866d0e4a4932999c5d523b94cc63c887b0a65f13740db80b4a65b481c42e532b8f86219a994c7f110b94c9e3d58866a64b213c4305323a17e021a990c4dd0b29402e43284e48c9f009c327900b01114c7e85f8088a26b06dc89a531d90c2138298dd011100d4c662f98354a62f404497e5315802e01e2989c54d039d4c4626691f8a61f18d434c485b8f86216a986c4bd015e4132985c6f3065547863209244903b478440e5309832a079a8c1c13123054c1e3949162a60b1754401c4a7100548962699224a607453c03952ff81824bfa152c40705494bfe13e92fea603070c05a52ff8556026405b84b90032099a972c54b25c94bf602280a0a5f714342455139805244e403052f9904e0e0297bc4ad00f545662a0818f22b14bd688b842122914bce14d80a4918b128c26c804f091a231424552f1809e11842518896a5af00b496b52ef86be1c32976c4a124414bae02a92e988c2128444b441f8e5e107c3b552e7883a057296fd2df01391766065828b013117462e885d90da14b9632284c6a5c719f4970c8b50f814b7e13e80d6a5bb065c8a352db893a11ca96cc27d01394b5e06592d584fa0262969c035099a4b462538472a59f16b42b052cd899e19b2810c0492041453e129914ea52304ec948521f818a487a899c747249e44ca90fc2ab243d4b2e2a09030a39302d48e480b6a59311a44eb42c385860b141aa52c78a8245628b5c2b922d54b1605d92c3838607141aa51c988424722960c62d10b540860629020a57f05ec070815ca57b1ebc8ef450f8a1e13c295dc3550e2e18a295cc0db22714ade316864ea56b066429c8148a5670b1489052b180a2014c1aa5187837a461a957c4d908c240c2956c53b0a7a4aae27b882390de208a954c4eb0b6a13dc2e2888710d94a9e116905911594a9627584ff09ee21ac43a52a3899647e2950c4cb08e541168228148a53f41b43f9824ca53b0e441c9876aa5371a642fc869ca53304cc0928354a4fb008c288c54701c2057422c841d24fa11848188551044a135436881cf0a2213c207cc46101f14a5e3f587bea52b04c4853529384b241860179060a523048c1aa528f80b20d52946c19d01414a2e0709289805e4a1e09880f0a50b119491752838a0a13c2940c045032e058c93fc0a12026021a93ec4cf0e9a15a293dc03b00c149e68528086a0471904811527788360b1a938c4d324e149d6019809ca4e717bc3115271850a0272937c285013549b62f9848ea4d708942dd526989f614b2933d251202d086e869821aa4cb0a9c133526383420292930c7290729497e83687c70239497610a925b882a114292cc1b709ba444a92bc0c309be46348699112a4ab030c02490e189be438287dc4df21f5494e04490a5a14a11b2928c7bb0f5e0222927c639249b18dc368524b89020a442ee8696a493) (ReplayFast.packedGroup 6 0x2a7a0f7c6e90ea21bbc3a686f128022ab4032819f0da607bc1dc82ed08aa2ce45bb835d15550bb637487510dde1d343789401155a01940cf83b90da607bc1648a8528060bb416d8b3916ee2bc4593835d15052a163a886ef0e9a500455680650aae0ee4784816123ba063c0bd8e1b1d8a3d9c9c187b30fd607ac0ca8199032e3dfc74284dd0556166405d900322952a0e11587e9848e420438743b988623c220f7ca91151607bc5468ab9075a2a3c17a8a8483df0d7c85682e505ee0b245448a83045648d20cfc17b031e2a841dc8111033e058455281ef08623ce475a8e0927061eb43d788b910be2a5a0f7c1610fd24e0c3d687b30f5e1fac42f81ef1e723ad445c8a979cea031454b8f328fd305847048e511bee07bc3f387e50fd21f4c45c87a7256a379400480c515464fa46a64aa588aa2ae45b48b7308d22d8403780d8954347747b343b98222067c0b08aa1077207bc3f387eb0f5e218c9c18aa309c6124c24d8495031e390c6a68461009e225a551c18f1c950ee60b083b89543058421883b9831e38249c187af10be0ee254bd4071b050ee62738f32833f058478e91dd031e05ec7d98e311db24e0c3d987af0fd6217c0f781e9203a065c74b80c51b4e501c7ab4065955a5004378874d0dde1d44079811100ca158c2a0854723ba2a5c0cf8f1d1f7a3b642d281991546058c7188033013a500c1dc81ed16d22dcc3f5846910c62a7e2718f5687733c7480e80cb1b4e2ac47ab419f8de21bbc35d8a9f033e0ee45508b3928064dbc57b83a716652a86218842f07663c5c5a182f515ed0ee635d86d3075e0e8c1dc8aa116d22dcc5a48469241241bc5b08add16f2146c59b8b6e9543500c9b78afe833f1bc437486bb033e2a845528b3d03c610bc1d98b451e2e0bd457d4aa5a8064dbc57d83a716692a861d783a307722a84a01936f16052a865a8920920de2b845c281d90aea3ce20cfc6f10dde1aec3c2877915420c341d183b906be2a9422a819f16da2df45a9846924122d9c571851b03b22dc42b98f38833f1be49ab906f21220ff42118425169e2d2c5918adb0cea1a140ec8b4d1e723ad411788e3033e484a552caa5154e41bc5a782f515f92a9e5c182f516192a96a09936f05fa10645ad4aa195421154a0982fd08322d1a550cb3f26ae41bc2128b3115b204fc0ec8eb4953f1bc43748aa3153e2a9c3c28aa1157e2a9254fc6e915521e14218842f075a2b3c78b82f5153d2aa637486bb0da62b0c55a940326de2a7c1d08aa895870d7c555c32310222aaa55fc2fd08a92ae6218908c955f13ac27b4aa38de21bbc37486d315922b1455f8aa306be11a455c851b158613ac8474aab91924dc254bcfb31e4a3f3c7718b65086216940cc8aaf152e105ca0940658e9a13247b387510dde1d343789401155a1ba407984d1097212dc25981110da604c406c80d1059243048aa941115561f9c3f487af0f4e4e0c6a68e4b27d2169c24d803d281e0192555c431022207bc0f385a50b4e06547f39321209a166428d8aab0832504aa08cd831e66382424d93830f621e9c03293e9007200fc01e8f2d281e16849748f38a81f2b24551835f246b091c9a58322a2ab03448aa8d831e663824014849b02ce3ad482680e1221e02b407b8f390026168491a5155886205940b48d4d1c9637dc2d3849b209a06540f687eb10c6138a860c0d11e3a369c7ab8e310052169c24d90c102c6455476c8013209a02b491ac4e310be099c3d79234a183169c8609382955710c4555816502d237daa05c41703960d042294aad8de2157455680f2a11b10bc78b501d9e3a10dc7c64fbb8486206a558c43703ae3e340608e970f7300ec8a387b927d12ab62ac855d28021bc43a686ef0ea21ba4369820f02625044a078ab11f6610c42908fbb16ca2ab27ddc45505ee502a556caa1156a2ab41af9371211a13e25b2c16902ca38ec8ab8ee2956314845584b5f8b6a4072582c16327052ac637487510dde1d3437894010ab21cd4098820f2822503c2cf85ad0a322ac40888b051f76370c7f3802916be2d943f287e920221e9c94680611d52125c7ed8b5d80aa2d725b2c1ed03de06640b48ef122ae392a5afc039007600fc7548b5d1fb52c160888b051b4e126c27188610f4e4fa401c803b007e3a5c7db8b5d89b2122a582c1110da62d94a0a84e910ca219c42b87ed0f1207b40f78b0508aa2d7c5ae8b378af603fc9524b0585fa0bd459b83b91609505624d84951b763724273886510ae1e243ad8dcf23fb135c8fe4b658d761b4c5b2849b092a36ec6e486290c3e17bc3b48dcf0eb62e0c17b845496cb2d9422a82f70c512d965af8b65166e2d74275835f211f423c9b84ab188623d6a555caab155a11a4558541386ee114aa07c20f1e4a503c79954118a4211c2a07c20f1b0614841078111281a21843d393e9007200ec01f8e751e5a136428c848aa81b167c273515582c6455476c540b85fa18a2a04c70f10b22322a03c49b09c53fc62d18ff0a80b16cc9b9540385e21152a00c74d1f0d4ffe0d09146a7fb132423853fb89a2062404d53f9832203ca9fbc58b084a1dba9fac4d1032602729f9c6f906d603ec3e253f180764cdc03153ef862a0c6c07b53ed8ae64a929f5d0030d314fa624d802900c14f9e0158088a7cb00ec01f8c3ea7c730cc01d8bc6a7c34d6c5dd53df8576))) (q (q (ReplayFast.packedGroup 6 0xf14a3884cf1a4e50349c187ad06260c3c807814d0a6644ea1e2c313061e4e0c3d6900f029a14cc0a3819511721ed4419808108b64cc401d804519060c3467b8bdb1a2e133c2d78129030a08642b384270e6a0f12854c5af061e4b2c2cc9003030a24d2641c313061e32346418197270642a40a34c8399063222646c16302ce31d2641d3ed06260c3c9c187ad201e22e40a38197191a320ca38c4d508c24b2a0d6c1ad211951be2a385b30ac551b621b82d4a8d7105416354698c761d4c33853ed862200ac040845b06260114006884d0f221ef43c6885d10860cdc357849525fa11ac27193ed08fd519631d866e870f18b433e41a981020c4c188946482df03841c3844b02de42041c5827b098a504413583f304d206a400c8013064a08d2a33cbc501020c4c188803b23e21e443de54658f221ef48125183805e460aa28c27128a1518e1568304912f118444b5461855a2b6aa2fc02f02524792998c313062200ac9989382a117422c349545d891600bc23080e10a8e11640ae80230216107411b88c106a9516e2d78562a09b0584945424f81c20574826841d005e04a4581824ea8b3128c8304a97952e4e0aa2bc45b01020c4c188803b093600a4272879510cd166e01a859aa8ab05ec88a5451861e0c340b49450a8a715142e85451885a0f02a27c03f27d1513624c8aa2a59f1504967544b8a8e05fc2b4438782e60e1aa24c27b070a0aa413254478c760e141345097805e425a242c5dd090a1652a22d29100f1478e09891e2a88706d48a750cd8de243328acc4d122b1232e465882aa8830084133543f89aa131aa1ec4cf0ac550ee07480228aa7154c26354398c764b32a1bc509094247f2a1ac05525d950ce01d928ca863131c898c463226150be268818f006603842a3915701e215a4a16c6f128570dc41955429818243e298ec8472639509e02a86aca84b19043519034a84740648c8542181121ebc42f9196a09f153482751ad899646b2a0fc54702ea475aa0ec63b04cd482626492da950b1344542415582aa4822a0dc26f04cd50662d184e2a82f03840af54158a1214a234dc5bd23b907e60fc94128d2b1a6c25f8694a82303840ab540f8a161652a04c76f20de10641fb473f8e3e1cfaa00c6e506414e9e2b9811e8e1b1b5c1b4870ca73f0eec190537f81fa04629bec05f04994d163708320a6830db499cc6f106554cde38f90b4a653108c3b753218eee1c6c3b0531ba75e477a97fc5af043142fe27290bf01154bd62de9278a53f010402187c4a51f105c229526d86e61bb4195524b87da15a2418c8310f65239647287f2a46b1d4c337483b907610e2910c905004542f61bc90bca42f00bc85051ff85ae40e404548b18d0222c42be48898f8622228fac3e508a9478e0179315250d455698d82d4a20b441416a514b85a60d8416a50f585024fd286cc17d013901d603a861b00e543062a3937ca11f1d44368508d8a8e05fc87a508182f24dfa80ed4090b853b8e464870e9c6301540114b8582ee411a5bed1ff22212dde140809a96e7064c268803316e30a0404e4b6f89861a725b6c68b0d4d2cce01f849916652da626c805511ce122c0ca84fb0afd2cce599919696cb000c95a4b618c821a725adc25b00f52bf602a886515fa22d4257867a96a713548fa4b37966e028a5a8c5090b252d3625c826a9697130c0114b49a6521382561c27d15852d1e23093a6968b08ac1b08401253d2d0e020819b01412cfe098807a967b4cdc0304b398076009c272885f10ba21843d790110f4e477c050806102c206540888218966f1f0445a867e966b00ec2728b33a64e018a598c499232e4c9c8c74b2789a205f48d14b23832e07ac3f2901101492c0e07281a902b12bfe02a922095fb1364432885d116a214c2c0857d032a13ec05d8491052217743404afb836e142405d84910b2e0a442ee87570d012bde25b934495e30d7c1914ae3861e10244124ae1845a17962da85e495b70e2c1344ad98c5a18cc90b4ac98c6a133c9aa916f098d23a64748760958b0114808884b2496028a561c0c105562b0c04c800f0026436405b4ac3855612cc25c91e325fd2ae6269828d01352ad621682d6956305a40464aad8052126c2354aaba2924bd49cf4aa9805611aa317c5b50c5e47b44714aa7909640440229399014213ec9d44aa5899e131432b8568954700fc2404aa18e6a193254fc27501112a5e0b085628d5b118424e889689f342a404344f589f21ab427a433186ba046208fc0ff1129045e08f8331022d2a469e481ce951b01649364a8b80ae4a3a544c42502bd2a160be9340950715048eb45938a8213542c9406580ca061437882ed825a03ca0f7d33900c1067e99584e680cb50043a68065033e07bc0c78e090b4e2a8a0f7c6ef0e9a50040cf81ef1506169c1764a83a3ba3c92176d1dd1f9507be04287510e9a50045568065033e07bc0b0802b27061ec43d987a70fd60bb40888a83086216942d381e71fce06540988dc301a24c8428483b91fb52a0e0888f33026216846c18f3927d200e401f92e91e590ee601f849700c10bb603286e90e9a5004556819f02c24e0c3d6884b0a62124c29584fb05da12b42508d83270e3cb2176c5a71ef107be78e85a71ead067e0328aad28021d3437787510dd2067c0f791dd031e3ecc718816127061ebc42f85310926) (ReplayFast.packedGroup 6 0x2bf48b4c75b1c3d454e26c8aab15fe3872854c8c122d5425e8b5912082a710740a981ca9557012405e802d15553cee2b285630ea2461267cc16903d533de2a392be99cf10c40f54ce3856602e420b830499af01449804c8d837e454c8004c759b7e16846dc4c55896e13143374c49818e015447381b123912ef6382870700aa124246fc4cf0cd62a9433848d988963d7a3efc12922d11e463a9866a8f1f00ac39ed31f09c91ac631d923a824b162c2c7852a821f01440e1850b01be049408746af9e82168479d43c78e0a12421e1c2890a210f062679246849f12cc12743378f225062199c5390fe1052e29c819902950c4e31d82ab04d10c4618a831707f106a618d831702b9051e0d48c3118ea237c65c804704de00ac04487b51066051c6528735061e0c34a288c55078610bc4498c98828f011c137802b01120c4c3d6900f0f6a20cc26781a9066e1ac419986af061e0c34323878f03a60c4465283c7078210bc39e88d90fbe2ef40a38c4c829b12542724147829a051c29c81a6977b05d462443118f1e00ac22d807f06220c4c023826f01121eb43c68039099e0584652816718924e94249833509362ef23c7c04704de00ac04487b510661e3a46fc04718ea323413f88de991b011c63a8c8d008e09fc9c74c8d84fe338a644c63b0cd131d614180469893151c90240478352011c618483182ea06ac8b984588f1f312465246b58a8e4202023ccb9106216f40158bad0926126c0238bc508df012419ac0c3212d011e3c78831197216f40d486b5066e0c4c19a86af062200ac22d807f18ce31d43d687b10f1a211c237846d09361254023886909ed31d60158087189a058c6344c678ea6133ca254c49a8a231a2418d21f26da20c446f84cf00563124652827101121ed4419936718ab09c4187830d0e6a0f1c1e18167085e319a628c26b241a099a624c8931061237e189830f0056335c46f8c5102ce021c3d6900f028e05340ca85330a72339c26e90a891bf04f42a391ea90634db43c7d21f00561e3c6718f57106232223c7d21f03520cdc18986b1066a1abc1878311061a191c015845b00fe4e3c9cd8c5504e202243da87ad0f5e20cc3c6885f28a2312464683c1078e10bc39e84e52332237c24d878e98ab00ac22d807f18ea315464692cd010e4cc40cc87af007233e442f84e52332124c44b8cf6a737151c90f938f099e00ac0bd8ca504e202243d7885f09ce167c2b1538f8056116c03f8cd718e205a404393310f5e00e442f938119ce13948cc8493112e33729c4c1bf28a94e062d184e6a6e34c74235536d899e51a29b3c63b0ce14d7625b84c50ce14d062498896a677169c27351eba3d63142418c27128a220c4044521f8352487c6185335a726021a990c5070da14b6e26e81b701714b36189830f0056058c27c8146a423434c90843fb8e0e042c1aa415187ea05441fd527d8e0a4cd290fc63b0556099c00c82690d4a487c05980b706060c1420b84b304ae49f4337872926de06ac229521f8d4a0aac31d921f018e4b6c5e28cb918d2329424d816924f216f496652db8c76487c56d92cd0b7a32e45e28c69189a126c0b19278a50f17fc18050c9899e1d4c0c590c8a50700ac24a8baca43f487c0d48c30a4fb18ec155866f04d20f44182526ba122502291ac4d1270144561ae935ca1fb1b749cf500d8dae1c3a558c0271561349e13b93ba9a2f09d49e64ced805e4e3a665c36d26d9037618980dc84430c44110479d86221e7218fc30d063d3306141944683f3105c0fc4cb5880a4c82578c6db15e1327e32193dc990713449cd4c5987ae4d9a5f9c35f26e12f462a49282979b00dc96d4bb389ba43f25d7c4d126751f5e1f193408617190c935424f897e19ba0d4c1a9049e0a0c31d802b08b61f5c26787530cde1a7c6659467179a515c67141a98fae093c141863b00560c4c18784cf0ea619bc338860d0d3e16f42fc8ccb175e06a465a804f091a1354185829b1982068429c9263201a053a185c313061e338c6768ce7034214e42d0814f27ae139a0d4c02b0fae093c141863b099e1d4c33786710b7a1a7c6658baf0bf2174c2e6860d08b62ecc0d48039061612340c88bb5897a15a2185c30b176a31648c2817f27112ece127830b176631448c29080975f116c0408313062201143c681a91086338c24a846c975b1e4427247d7849e1ef6141863b0d4a14462679234878b033c2258308849f14443de84cf049e32941e2802b08b602041898311196a1f5c04487b50f5a202c3c6803b179a2ef42a380f919960a6c16a842f17e51ef6288824f194a0f14015845b0102027c18983110f7a1f5c04487ad0f1a00e465a802f175a061409480f101c231325d6c46106162eb4624817b01c249f23ebc271193d1ef60b493830f6a20cca288c9e8f23431c2364511878a00ac22d808106260c44022879126621ef40b080a1032a4454626424f849e32e4a2b8bc4849f09fc3eb84cf0d4a0f1404f830b0c7619b433785cd0ba61d1c6268cb5175e1b44073804f005e05ec23085470046093c28847d7a7da32e23eac17b251512c60279458878b00ac22d808106260c3c18883c502c2059c6418cf9034214e40a787d50fae1e443d987bf096200ec3158bd1005e0224931826f0522099c00e928699070f1426781612232320a1e2cc8327061eb43d788b910be)) (q (ReplayFast.packedGroup 6 0x19ec3ad8f0c914300a478584e510be2114236885d216e16f4425862d09a231ac6378b33154609042ee830b28a21a9c31087130a3e46142b085630e6a064c32882731dfd1d7e3af94351e051d7e33a8c6918da00a48cb8b3310be219442e8861048a090c422885710961e9c556846d270e2a8ca2785c10b7e13ac07e88ad113a2284451889b110221ec41288c709fe1d7c3878f0d0b4210a43c54ff1815a3c22668c0e317a132ae44a9075115931368b58266815b02b4272475d975e32ac39cc26f21c502b67f8885d10be211443288b5015a48c4014846d0b7e2ab4371885325d6136402a84a125da122c24684fb0bba1ce4316867b0cfa1bec14890b3032a31342d1875d0eb615fc27684f710d233443cf4c4d975e0a0422a86a722fa3e0a39ccf8122ae168c9238ec6815b48c443387ed1fe245640568f6f175e455c2d182811d7e50247aa40ad8052217c422846d0b7e2ab437188610f4e217442590b708b602b49c3944f0c5a1bfc55784eb022621a495291eb175e455c1378c4d0ca20a043cf87390e6e3d7a7f8d23127d245647f89406a7d3219c3f68baf22ae0a047628f5b27d251de8ac8f7ea8eb1d6c7c3547389f6491a199c03f06654fa62d194089fe3169c7f852319aee48c443387ed175e45646c991570b46359c0cc91530502362a918c4e90b4e366284bc4370eb61e22411c4eb10462aba67dc62d0ca132ae268818f0ad1227e2da92310bc50ae660482b91c1d0cce014885f10ba2184422884b0f4e2ab42368aa3270e018c371822d09d618ba15ccdfd1c36025406c90a108b633ec70e862d09ca217415c84bd09ba38648f58deb21020a3c9e186a714bd0ae68508e1b012a350467d8e1d09ca21843d3885d0c5a301406c845b0572005c007803900a2014c9f4811101ea227c1999096913f0c941b6828f278638442168a5a85733874272885f10ca22d4014884508da16f442e862d08b602dc05a829105720ccc33e85dd19563fd470a470d8e1a227c4674cab805232aa67dc0952142350406c84df058219049b580b71c2a005c00780190072465c888826710c20a3c3d383d9227132ae59982410e2e1a9c3104ca3910222744564b279136231c38740ad8052465c599885f10ba090c422884b08d611b455193870dc6238c557886f114102560568cbf015a4284a398ca318de025401684e510ca202c593829122be43d46554b27817a0d3c1a98049229202cc26e8b270395025601680bd16c233ec140809499f732541a7834319f6113c21686a714d951ce60480ac96c3137c381870505822d82056d145015951a604185392482491a056c0ad1c2d519e98f84e0a567039401152919e963d3c75c94190c5a4aca881c31b16230c5407a40ada28a02b2555c6a714e902560c68094815b02b470d4123805e048c06f80f0857b01248b3412f825e0c949fc40ad815a383a09dc63f0d3102b66fe8aab029a219442e880b116a04ec148915f1c220b0470e862d0cfe1d5c1608e1d0c5a0af415c8c0508b612b494880ad0c5a42346f5808323d64ec470c853309ba440a056c0ad16b60cca09dd0a11556053409d8e1d0c5a217422d84ad28ce448426e8e1923d637ac846828f27861a9c5885467895a053470e862d10ba012422d90611182094c199cc050666461c0418dea82770124800819521422aac0a6885f108a1904602885d10ca202c3e9845b095a04ec6f5808320c223041208253066612bca3382d704de1924134846d06fe000c0a75467886e387a199cc05230e37ac19992c31c31516631691eaa8a31a9c311544782020d52a22c04928192aae5558e14a2bf09cc8af5417895a5112a06c4ad20c1054e0828152a81306648a9523ba30e5152555c4a524762aaa9f6c10b03954c6625288c1263212329eec1bf2119454e0b29140a143454c8508bbd27ae2f9c24b8d14a7af126c24a8bde977b13645de50a1a2a6124c02493d72142305a9ebc7070e0a124c024848f092a304c05e9182a6631cec328413b89be0b048908049266206f40dd828f229e0e2c1368013044604ea9e6c4e7271f169c6df5153a2a64e3c60a93cd17c6125c689846100aa00cc87453cd89260124850c0bd005a42829c7c49b092a2f1c65b923b80921184874802d1809454e8a9923b271e492a9ddc4971ed9492e2338f6d092e41928abd15702ee13442a38baf249650ba9d2c01709a205f422c80a9012d436626890d8a71f45149c7539f844642729cdc4370b4a07aa9c7d23b1c2d4d9e0099110a663012426f82c10c82400413381bb037a004c111914f027704ec03c531fa762217291dc4950936454c91d8d8ea603151c2b4523ba28a48ea966c04923054ace8f5885ca47712548a98e14827704ec94891872565454e02a91531c2e4ba47bc923b1eed2076041881ca48f066429c857ea47713642498055091a17ac24584fb15fe11842838f7b24763c1492392bf84de2eba923c62d08b63b0404181990a7247ac40f88a5110619442bf87350b3e063c2b2523b89a205f42a384c70c8a1b442b486f122ad487e41487a0903b14e440e520d82fa50428f5c083066545ce2a69416a2a7454c24d849300aa4ba457f805509b212346cb85dd22e6364a8e4c5a71b9945ce6bb85a327022bf43ad8d98a2a7124c555c05525d213645558e1922a613645558055091a17746fe85a32702) (q (ReplayFast.packedGroup 6 0x2a7c3da87af116a217c92380d9211a015426c848d26d650d42ee8291070e36149c08afaa48f00240158aa9153e1ebc42f87b5116a1eb4384849300fe116c024908d09b24bc424685dd254e3c1c2739247286a4bc435752a780562a7c3d7885f27024bc427385a71f05491e31693b1222715bc33d508d801200ac5548a9f0f5e217c38484951e06444c2734b69826214c23afc4370ebd2aa60048709092a126c24980851552423406c8dbb1b06373c9b5805509b24bac24682911b9217742d1938110ca217445a88530cfa12bc5b4508d80121c2424a8493005601247b884d9177a4bc4245848d09f633147bf8f090b464e0442f885d0f5e214c043816128ba491c7624f8d8a8e01240bf838b211a05748c381bd0022096ca0b4aa98e121254a1a8f708ebf0b5c120940c8e1300243848f8d1e9a1d7c554878f254e4bac25085b31e961a9c7a885a117114a9e015807f08b651d42724aa98cea1e3c42494351e8d212603f845b250613942e088490c92217c42e88611552207c42587a709da1fe23afc75f0e123622424c8431092212c3d5944d231e4a9ca274f8d80121d7c384808501b24d247c688a128f551f62ee867ca8f700ac03f845b1b1213943c7947590be2174430884510961e9c554846d0b82192440f84ed1e8e1fe6598944d289e0d9c116824709ee21bc3fc4f8d9e2e00ac272885f0f5e021c0b481631f1a1ad47695349a1ae4d22348c6910b254d2633a8d891dfa3d1c9a491969f43169c7d04709801200ac9818708a1a7062c2b24afba5d6372a384c75f21a61c2426c805528f63e14272886510ba22d44298afb1efe3fd425085dd091613eca3a86810cf60a4425790b3032a1612a3dd4350e13074c6ca8f710e121392869c00900564f540438f0902c6434a419c36d06a91d7e056875f10664bc4a1a84a309b2012424685dd1e9e3d2c77e85a328322bf4a3cc75b1ea120ce004802b260600243af84a309b201242468bbd0056139442f87af010e05847848cc502c65174762475f801220cc3af8f470f1e01fc22d928309ca4664324885d0fe214cc68b8efd02c6420475c475f9e2e1d7ca28c16102c64a2c769475f9e2e00ac04387af10be1d7c2714833801200ac4199303a7aa2a7a889c5a71ee920ce7b880091066434e01584e510be1ebc0448ec50d6a4f2a5adc5a709d12bfe38b852e906701fc8cc81631e1120c62d78541117d0ae645492b680130ae4019800922160ae240ec4dd036e02ea15cc2b91c2d049e09393028573002415c80332215165e38387030b2d0f2605f82c125b50ae600482b90926126c24a88330936125457f849308ce0f245ad84d900aa12342ee848b0a1a2ef422d91131a9e18b4869936b10620a4440e8d3ca1a718b426c8055091a17cc2ee8bbd21a642cc148867d116a21949f4d16b09cd434e5db85b303ee434c95cc7170a61444e0618137222601ec0da8c05229d2d6e233849308de35121e4c4932572015426c848d112e352c0618137222617cc03d825b07912bfe249846715fe124c6a28c131822030c09b8b5aa573351492c8e409067307c60e8d4d1c86030c09b807b11ce4dac12d883285730ae47074b5b96b6495a915c18501e12bee26c85b115f537ee3e78118995700fc65547098052217c422846d155a1b8c43087a710ba212c01f93870902513c03180fd0b6a09149154333807e139442f885d10c2211442587a7155a11b424086e3257216d443c88870b890ae615c80091c360ccc00b90a100aa00e42d9802909ca217c42e8861108a212c3d38aad08da018c3718243180e300c70a8deb270e020c6fd84eb1c3214e4317862d0e11438e31f908a995700a465543338b66116c272885f10ba42dc4258dfb1c320ccc70e862d23d637ac0d58175211a15949e190e28667139442e884b1bf638646018c070b66116c33a94351c2a0ccc8f58deb05824fa26fdd1c325d613ec9c38e148e13116c272885d23d637c422d84e510ba47ac43087a71096219442b88b500522ccc9c3944f09f6044429587091bf616848e2875b059e1e2a9f4c1ab02ea473405d4ff589b23fd29d1c71706a94ae69c3944f01fa2252655cb33270e1204a2780fd19552b663188ad885730ae46a0516b8b423542850c1ab233520ce0d8916a8fb3094c256914f07f61ea6380852e8793306c60c90d285730024056c0c32599025699c80f28013428404a80ad05723d240048f0482930654a2a40099b2245640148f791eee2dcc7ab82731eae10b4019818f285e3b0400487a50f521f4c3f5814883cf50d47b641498332059495c92b4801310b40cc853902ca002408880f301e20c7406d81490fb2403c41987e50792450439a93a28013066403081e700121f9c3e992b48f2f1e5c3d052b9a572079a317c45b10961fc43178480a52318b440f523194da2a04555c4190edd22862508aaa8573385c056c09521420ae405688a12462456477e845b22ae4a4239cc4d102fa151c04e87390ad148c6056923122b250d477e86752692501ca0c8fad8b4e3eb29a4cf470052217c422846d10c21e9c42e884b007e2a8ca27806320b322b4116811520b1443e8878ecca46302b46c4517d8eb63fc60cc85390b013ebe2f09348914302b47a6475f8b4e3eba056d2311fe202b43af8f0b0c5a139443288b511423c0c02a84d925d21284783848d0bba) (ReplayFast.packedGroup 6 0x4636351918d1e223db2923c5b321a533f62cf84e2814f029c92391b7245609dc7ab8cfd1b15494e18a831707e5029e92382c900561cf40539121236e3642925c27b05fd42ee0ca862e814f00ac923873d0d4646dc096924b1eae112c0c18215032a029c12090bb1b21029e183829124a6441c80980a6a4a700ac39e8d90a4970e5c829844d012b04b40c280950b5547b613d91eca48f46ec13b8e7b2457112c82951ed8d46518a8ddc78f1d01463625092729f4342046b34cfd80563e8413b826f00564ee4148830305fe1a8c22584e528ae217c432885d10c2211445a90110f4e11b49c8864911ca33f2890c02b220e32e465e88d51ef5444e46a9106a21f1cec0b390e682e716f4929415b835e05cc1c5815a91ab00ec3d687b120221e9c05080a311aa0182870ca8b112d435e39091eca1534e14272508d8c4617742b54f8d9f1a1bbc314504d84de00ac7d6d3b905220c047d0c24116693e3631486270b72176a46ac0fb081a0a7446a4f1180564d32674ce7f196b135c2f79424991b1ebc54b4b1180aa122a52dc16303324e6a472c6fb0dfa19ea436c54702fe159a40ec17b26011c264498eb8866b4de47b641c38a9a323208ac1910ac902c643681150fee091a004c3351e9202c402a800900561c2454f87b5116a20743168ff50bba46ec05892eb001200ac3848a9f103a19d43d681c3066a116c85981ab0c663dda40ec0b1066a50d47bd462f82ea50420e1c0b103860cd4004802b010a03649b582911ef22a7c3da88b50c5e18b402a947d1fe918be004802b066a070c058808501b23de454f87b5101609d49b582910c5e3cd4a368fee8c5f00240e180b1010a036486b45ab8b661592058c00900561c2454f87ad10961ed445480b104ea070c19a807f08b636449258793215617042df8f6d197232f47bd93870c5a4ec49d584eb0e3a4aaa058c0b109be19d4384833511ca04b416086411eda00240158a9f0f621e9c3d68275010a01fc22d8497007e04cc3c990ab197232f4121862f103a005c007801901ea16ac89c462f8b8200fc24b884b095e4e1c275862e94b304b42d981850aca08643eb80f2903b207405d8f77035647ac76048e583860cd46c845ab8b56099a27cc71706f90dee096922a8267125c8c740b18012070c04280d9231a02c412e837b06de0b0432090e1002e003c00c80ef2222099c1ec828e8163002419a81c30e12021406c84f90032014409993bb1e0a014401c800f002e00240158a9f0f621e9c8c68275010a43dc0309139197632fc08880f50b56239405882c514920d540ed836d14b5239652c82cf14b60f8422a413380120cd40e1808501b2463426f8be717c60b04320911104ce448420e828f06aa0c941e6871702660df227cc0090386021406c90e0838702b40e18335001213e4384475fa30e42ca27cc4a309b2012424685f3286a122c28692f1177a32ec27c802b153e3ddc3d6845b288a096c8c386339ef6516476044f9a15242ca15ec16309f215ba0e1c1c3066a3c120e1c709038618cc0048335057a00ac54f87ad08b63dec31691eb28aa3b02319c131038600240158709153e1ecc3f587ad0f6a215c40588a904ea012419a807f0c66239495b875f1fdd23960ca845b0b8216fc7bd8cb9197a4ec429b853511023df446485a5086e1d6c3c581ed0cff0dac3874633838600240158709066a19fc31988cd82c63b0233fc049095a06f40dd8b61005e50340708b11119918ce54f87b30fd606549cd8f7c8387002419a87090386017404282bd1eee137489082911ef618cc7b641c3866a3ddc0e181c5288a32ec65f914e8c6700ac54f87b5116a202c45482750c5a19fc9d5914b05aa19f41698cb50bc2239412545378c6614dc3f84afb8e261b423b0c54702bd1c2619a8f788b570fac147456f82c64ad219ac709093615bc6c487090926012419a80090e12124c2b785ab0ec2116c0158afb19d23c443d7885f0f6a22d43d684d9009212342ee807f1f1a444c78c4f8d80121c242b7802b09261d8457d8ce911163c4677e802b0112021c26c8049091a17cc5de81631942345c7c68eb899d31364249804925e22ef478a8ce90f5e217c7d684e699d333a4246802b010e05840b1945d1da12bee9788fa91e2e5144554c08711171ebc42f93808ec316ac024856f0e12125424980091f3a3e7c19a862d092a00ac22d8f110ec24e0442f885d0f5e47ac043904d1d991d8624a8f1100563e6c3b087af10be3e842734761810e05840b1910e8b5750d438484950ade3d1a2c2c6ef0bb515be0048709092a126c249802b00fe116c55481d3211a491c02a84d9091a17749538275153e1ed43d687af115222d442f88eb09ce16ac2d085850b42214c26c8055091a177424584fb08b615ba2c2c291070e374a2b7d0b3032a06ac2c2856f2762374a2c2c585095e14e433d8d748b572bec31693b1070e194433d871d05321dd43b0888b0b55444e31693b12226139a475c4d90926015447552a789261254846849b1b29491e004870909261254554908d0936363a846c02b0092030c09b807b0482423426c8bbd0916239c9b5850d036a0a449238275207740ec54f5247998a453a846c241026e030c024802b1ee209d454f87b50f5e202c42f82d3052202cc0da81b109ce167c12d8cb70fb12aa600487090936124c01580851552))))) (q (q (q (ReplayFast.packedGroup 6 0x46440b085dd003a004ca2688510f5644e2110c03f005601fc22d931f09ca4684941885f10ba21842e085bf108a1e9c110846a81bb09dc09c809f059211ec410803d01ba32d47ae40dd996a0b2409c809f08f6208401e80dd0f5e217c5ad8f8881bb477c0b186b51d8d00f6015807f08b64c7c272885f10ca217443087af108a22d43d391df08da11ac0b185c109da037401e840f10d613da06ec06300c2044c27b886910d6037420782290f19208623d8277013e029c164802b00fe116c6348c6d1dfe32d4785931f09ca217c432885d10c21ebc42288b50f4e477c236846b0b8216fc2768221007a103c440853d0a6e3abc9ee8f06881f18b444e88010bca0e1c33d840f05410886276853318da31a403190811d5e050c29e82210f1904e609c8d9102723a04410802b0076441c3d887a700c609043c985bd059232e465e912122264632270c845248504e6015813909c21cf4053802b08b609dc1378d771b1633a46cb8641196a51846c792811acd33a603f8c318c5a139442f87af103e021c29981631f4113866ab813980561cf409c80a7005613845e2c4e51077217c42e88610f5e40443d391df228e075493d44e198d231b49a441398f1e04e4053845b1cd22f1465a8e87263e1394299885f0f5e477c0b190811cb904e6053802b08b63a247348bc51cfe169c9418ce926e217042df8c31263d029e8db80a7018e13849b5883b0272236646c8fdf092e371a46cc495093636fa41dd1b710750e5615b9111111a09ec3978394907720ec46c4cd7862e0c6413648d982721e3c7be483b84ee09bc09c80a7018e13849b588d905fe09046cc8f7d16623dd2270c2ab014d086e39d8cfa827346dc05384e10272086c66b8497116620ea66bcdc517c62f9c919483b9fba34546899232843704e427091b7014e22cc24d84951b7a4f5c5ee923282731384053821b027220ea10ecd13092e2f8a10bc0c725b60acc2d881b70b2e4cbc02984dd234904e631691b7014e00ac24a849b042e08743d6808d02c2363c5e58bc70271087624d8495018e116c42a91eb238a0a449b593d717ba4c046b64217893646dc05385b3043a2fac5f68216843b126c24a91b7018e4cbc97584dd25b6335c02993d717ba0acc1aa81210439086e27091b7014e09bc13b821b092a126c4598d8e8fd30da43f453018b66472a8d2c12124220876226821ca0170e1c632c8b52015138663284e1234a029c3c7945098cb13848d2802b18c946969dc80a705924c047bd8f7310924e12632c73d1ef5138605384e10f1e20ee65d8cbf042d13869dc94590c5a46dc05381d3059200ac1378277234a1d6c10d84e10b42217c4328845116a215c23691c50b82192c3c4878708020d9441d870e8437031c65d8f57197e31942d9844b0316094412b821a98cb031c6328f56a34b3dbc7bb8d93234a51761208b30a8b3508c0535451997e32ec9195423818e0aac96d53b99166029a270c5a109c14c0613790fb003246428d2c0c71eb2319622582ab05fd318e6318c6506a92f26156827b0601029e8db9301234a029c6c8849717914c8613d9190a603029c24d8495234a46dc65a8d8ea54f32d46ad51a5814e4694990827b26024a9c9c2d1b71b2d4a9e990827b014e469498091a500564ee48db80891b324a9c3da530189363d5c7bd849b005618b49808f7ca6434e148db8d91270a029c24a91a5092600ac04487b5115246dc6c78d971796366495b8cfb0b7a1cec185932127714eee2ed862485730ae43da52a78c5a4a9a9c2c0a7234a125c24d8493005602243da88a91d023dec7be8cbf1eda00ec3168cfb270a1cec9908f56a34b09bc05391a52776124c23391b720ca508c6c753bb892e126c24994231ed9469613b91a51eae4694053849b04ee4ee68db8d8aa643112c0c5925326414e2e027848ea70b17ac112864316a6099c7bb829127091d463a58751230a1b4428391cd09e2005c24553858eb62cda8d2c0a7270a029c24991a5271609bc249846720ca2f1c5e58d8f025a060c2d5932127f2089432193a387ae09aa990c12d030616cc2d587510e964c84294430b8bd60c2a9c5c49308b6126c01d84971ef632fc65d8f6d0c5a05bc0968ec110b63ddc97485b10a12006402b80590a5e51249d153859d02126c8db8d56a37706142d54b3d80762cf261ac7030d2905be84084c102dd2f1613b8e7a814f00ac22d80a7019e46ec13b8bc51aae3a0473d8ce909ca4c7c42f884508da11ac2e085bf186314cc61a8c3121024ab472e4ce985923a1c4248ce8a63f01fc667d31f09c932962ee8386978b46ec05380cf00562f144108ccf04ee32a46529349a69213925e4ccb51ed9208613b8f57197a32e4015807f08b649cc3d78845010e11b423585c10b7e192440f84ed10412f1613b826f005601fc22d8d91178a2f246c584e510be1ebc422808708da11ac0b085c10b7e192440f85330b66158c9c592ad1acd4136090852f0e2e2a2a667c44b209a1a8c272945710be219442e8861108a22d480887a708da4e4432488e5199d4d2642e8861266340443d39390a4e71e943dd9390904300ec65e8cb9103e14cc8408ec10282050c29e93f1001a08864108229044146ee93991baa60302243da92a791524cc2939c0a7005602243d887a70f2616f406782c90e7a364465c8cbd007643dc89088d50482) (ReplayFast.packedGroup 6 0x1e8c13785bd0f220514784844b028a3324164816f23da00347c247a38b7a09bc3c88145245639d20a1c5bd04de0514015808501a2050c29e87a30ffa2f2604387af11ab331c66192731b291ff613785bd0a7a16f4137814505921ff40068bc88f4709bc2de853d0c630514742453d8d4a48520a1c631010a034422581830b7a09bc3fe853d1b8a050c3d1453d84de16f404280d10ffa00ac04387af10be060c29e814500560b2446a81438d4a050c33548d5998e330c46a8d94906b404487246318c6220d23d1c1450f452f2613781830896494c0a2802b1b2a3de47c286a31f0e2f24180824127e23c460ca8a5897933324225818305220ac415a90e502424044079885d064a501c319859f0b4208640d98f7e906b09bc2de8791010a034422581451d0a1e8e6ca8f850d4632d43208bc91ee22b1412087a3231d1ff60b7840f0e0a1c0417082e90c41050e096863b01e63164135801d028518c62de826f028a0b2435a8791001a37122dbc53903424e7213cc0f30652494c8c285b707ee15a41c684b90da209e413345b781e60ca43a583d70da2099413cc0e30287004c078400d8056116c03f8279198e330c7628d950ffa00ec9398835108a11ac37185c50b6e18c40068143103d371604280d1028a371275dc4e51d511e4635287909b8b09bc0c185bd1d0a32e63a988de967f067497e48cda02223323c9c56b27324bf480b822f11c641d49d3459d895a2cfa19ac41d039d051601e80c5007a12b40a286a31972167401e8259005602243c987ad0b7a0cd4740884b211905160a2859d197200ac04487b5115233a67bd8f5704363df265cc59d0f1d30c693680f48c670ac4319459d814e051413b803d1eae09dc77f859d02c2058c9458eba95df135498c4145807a0514062c0c525992b6e22091ae952f1c143808626828b2a5c13d8145005602243d6901115b63a045778f6d2502405c7608b5b8522103a577ca9b00792b6e0a2878e953709642584a97807a029c1244145807a051402480c504de029c81082ab097e13740598adb04ce09a40098385039604048e948cda8aa21260ca92fc8feb190481a4633856a0d522cec02b10d1092612c8c6f18d650340988019009a012ca248355064a111c27c4145807a09641648191028a09240b184f7032200f412c826f00561ad42ce8633096612f44248ec709ca217c432885d0f5e211442b901110962a5c236859f0c963b243d28ebf202e4bf42b581d70cf21e22124c02b010e1ebc42f82490a7a139427b8f7b25020cd229ec4e51d0114ee9bc8e7e849300ac04387af10be1eb480892790b7e1704324805d08b601fc2728e81197a32e427b9281032e1fc47b680a50a7614f4252829d11022a6c3fa82488c671ad40b1859d09ee23343198ec70d4619045628ec910ba2d6a466c1630d6a00f401584e510be219442e884510ae4044425846d0c96233475f901725fa15ac0ec81d70cf21e2476448cd832209643d2c4a523c505160c8826f007a029c0158f051cd21ad4757814510923c2c3d28868909306448c8801d25111e9622d807f0c5a139442e87a523d6011478384d51e05051601e8259014e00ac16488491e160514434d32309c9212635193790c823c0c56293da828b31a46368c6b18de0174015845b00fe18b4272885f10ba211440f87a508da14ec29e81450072011402185c10b7e220478181230fea129498c8249070a2bba419c17f218120861e584528ff33fdc18147d184f6103a3d2d0110c5a02840a087f08f1b3fdc95d4645862a20ca319cec7196a3afa2cec1630d6a397227bc2771eae1ad476044e1855a44aa1cac4e110bd08868c88019200104e61e780ee807b00f46c88139007a088427b82ab005602243d887a70f5a42ac3c985c10b3a42cc7b6803f00c2044c1ca86451eed0376194832501ba0d521cac03d044200ac2ce845b0c6651541ca4645a1663db42b6884b254a4e1a319c02b09ee022401e8139059219d478881e68b3b00f401584f7011204e4164859d1ef64d340f3459d844200f401584f7011232e465e87ad0f2616fc2e090ab0272116c316859d0c663dda2cec07f0fe214dc29a92aa89ef088401e8139005609bc13b8f5709ee09041288257055616748598f6d02661e943d7840f119a021a2ceccbf197601fc0ca918725863b047bb81630a721f4227bc03d0272088413b8f5704de32ec65f82ab09ee137c35194250c8246444468bc90be209a400c8447258a41ba27bc2ab04ee3d5c137802b1ef613dc26e8633216602ec7b680192892099c13284c50c8a0e2c3b58ec10b3a058c27d8087270e212c3d64633997a32e4015807f08b606fc760816324f2021c46185c10b7e1eb495693b089ef09dc7ab826f0056116c7bb8395081f42042628ada872b3b043198163241d088601e80a71e0904ee15590b2807b00f4110813b0f1d08a61ca9190827704ec114827704de01fc6c58d8f0c8251846b38163233108a6114813a844300f41108cb500561cf4114c02b08b609dc03f8d8b1862365a110c03d0277029c6bb40dd8ece334409d403d8f1e09dc09c809f05920374110803d10923dcc7aa826f0c82518475f816327aa477a01ec02b08b64c7c272885f10ba2184422884b0f4e11b423585c109da1fe401e422184ee09bc05382c91e063bfc01f82211e223c2c8ef84df284a)) (q (ReplayFast.packedGroup 6 0x1940628dfd007a3c02832c0270e793b667828065958646f40324215832215a2032c065018a419406280651db243dc26786a5226608543de8da3099e1ac42de9282842b05a410a8d8ca31f174c9e950f7a1ee03146ca51638056125439e50f7818a419406290f6a26703146a050f79a8205146c64fb3892a051276cc06522c52cf604687b51152086c6e3406595860192550c62d09ca4c7c42f8533216e2a842b448c389ba44ca032d1bd00c902c6155827b0c29019605888c3167a1ef446180b1167a384c35286470162133c1898f2d04fe18ec76c8317004208943378065234205840b4816319ea3b5c8c2930d20612cf67098b3d2342058c7d7c6b51d792cf659e8fb302d2468259ec02709323ef439e48c3a37a02c47b14615806e06448ce91dd099218342e785d70c2a4614180856907c633f407180f681632b0c05888c31c2e125c062803d1679230e46180b1859200a424b84e51666217c42e8861108a212c3d38aad08da51340589386918700a424b803f08ba03141648f571c2e00f40b488c3270649e43d687b10dc6212c3d38aa321ee3ebc03051338a8216b487f8541099e3344967874d22654636014849701121ebc9a35163818a3642073c0e709e143460df80ba8bc312fc2d6850521a102c6a2786e30bc202c455747878b421e1a5e8c0e717a121b6267886ca27716f4550513982c64682895c54328a544860088bd0a227137496550c78d4a133c24b8f2d04fe18ec358801d044a19bc2de85d30e8e11b49e786d1108613c442584fb270d43060df91729db31a94155831304fe18ec18284130606095c76c508f95024fdc528508d8556103a83ac45f006243a2189c27f062541a60b18aa8a04312a490b4fbd84ee3d4a7dbc8a7256d2ff65fe8bfb06a93cb615592369e3b12bc2c04ed98a22114a762c2ab24953aee29585430a253ad62d98ba09d2f0644944486980561ebc422808708da05844344da7899e4b1a62cc72918b2458c1ee80ee90db1d4c4364cfd8e96423a676c7010e0a1ae436293ba997b09ec13346c38d8641a261cd393011130de07180f097ab133c89d4bcb83061d4c2d54bc9a62605725d8c3eb01e91fd62ee87f495df19049aa48d588da21a62de88de8f4b46cc6284791851232e213cc4a104f11bde13f866e8c6300bc098940d002e03d41f780f0878b15040c2945a84f316c4a0a404783323992006c02b001a02243d8884708da16f475d804683b317ac9174047801a011a0a1c22304d9011e01581450e7a3de2006c143001a011c12c86a504de07641e286a5211a1a941cb826f005605840b382791e0a31ac6378eaf0f22431c810427984b209e20eccc33186e076473483c582d242320ecc02f019e04a40ec404782860f1402386a52119011e0b0826f008e00ac75d85bd0b9a174c2368847108a218465e863124e62f2c5e388d48c631bdc5d888d4878b1a94740908d186e30cc3529074828700340a2802b08b60f140a181690c62230c93c80870dc61eb43d78f792022212c42f8b4328324a949cc8f7f25e23dc20a1c14302ce0514784945f1d890f1600687a502d20f123d2c631028a00ac5e443c5801a05140b38e851b2a051401d8f091d8a3de482794551efe0654050901110ba138c2d08f86872b007400980ee861316f435842ff820203c210ad2f50d6100360068309042a051412c82ff1eae0f141ca479181c200bc23685bd0cd603dca1680f0878b00ac26786a50d6216f4236884710c22f521cac02b072a05840bd80871db21eb494088b91f6e4bc47de439580564a2c76c92810f4a3eda17fc1910493096425691e2842b0c2400682151eae0924352908d04de0964352827902c231dc63c86a500560e5213cc02f0056033c094830300e60a4401c80a30f761ebc0438161234d09260a291b71e39085612c826f028a092410a86a5078a3c1210ac02f1e6634ac6968183019e04a422582ff00e6085400b804d009610846768354849309e413782590d4a0f1412446438072503213cc02b10d209642ce8161028a033c64a8c9304b209bc13c86430882111c8d7940c8c871ad475a825906020a4415484e5192a324c42e9011202e498c0518f2d1e7200e40918aee84f305140678c95005e09bc17482fd026203c413c801d0c86099a184ccfd18723d5a0f0d31d08d9076603991b90611003600687911eae00ac61c81e103b2021c3d7885f17ab138c2d38f5e83b31a94015816103b22f4c5ea839483b300ac41d81d9280d07867ab814503c2369a61cc1451d2e1a9461c908da4f230ee2de8dc49873051474b86a5187230ec83ac02b02c20e562679021072a1ac23c8c14519fa1e4459ec7bd1ef11e461378b3d20ea1e4493c507584de058435290358ea6133c7d0cc550ad11e462de8790967b051401581e1167a021c3d7885f09c6169c6e84b3d82c61ad46b941e180562f120ecc1d903c22cf267ec1450f7a3a12006c00d1eae3e8467e50218d4a133c35885cd0ba623527d0c02b175a16f475dc6a51b8b133c3584cfd828a3d6a46ac4cf230a33f42b147a38ea6133c338400d801a00ac23687a30f7a235265ecd91197a49ca46ac845028a23523d1c7bd0f45332631d83c2998f1a94661c18307861d4c26787fd898a15a23d1c02b08da211c43081451d75003613785bd001a1e440a1c145005621a47bc400d8286) (q (ReplayFast.packedGroup 6 0x1b40cb8bfb02c61eb480880a100724bf445c931b17ba4ba45f5406d97f601b45df8045178a313a5e9c49500192f16846816101161eb48088bd301412efe5fd8cc504ee313c653817921191d860138499178901b6627806d17f60d141a4908d02c22efc3d6901118ae2f7462d80390ec24ba40e74c5b862e0c6c6314c57a6362f4e0ca8760977f05848ef808b17de05e413b8bd280db316c5fd91f70ec201b462b8bbf00191d8618b831b0ec147de1a2834925e2073a62dc31719ee316a5e6c4cd17992fee52091f7062e33dc5fd51a7805a469a8fbca4123ed483e13e8baea3ef065c8f692dd25fa2edc8998c10a3db40449ec85a71851474e6308ca0a25f065418b831b17f22fec0ce815f0a9a3062846c34506920c5c18d8157262606a25dfc31719ee124c8ce8c57093628fc5df4d35a62e1eb2649c317063606540cb819d18ae44bc6824c63a51a02848468bea98c30c6418b827f2729308e148911089ef126c00644e39942138c27b8ac317fd13de0628bc3184631f424d8319028a13da611cac3018a2f0c18a831b17fe009c611800f0072015464284991a6a440a611c45f0ee30c6418d8c2289ef3cb464944e3994213dc63184e308be0c6418d877100aa308e01b80228ee31dc4249919c8ee31dc48f6922a8ee3318422f803721d200e4860831900ca1dc461150c1806e0c5418d802701ea34d607b811102c248a2630c45f006e43a401c83171822346401390c118b6058c8ef87b10f4e01840889102983b1f345ec849919fd1f3624d87cc89c7318c27b8ca1018a0c5c67b8c1d17b2303462b816323be1ebc42f84e319fe4bac68244e3818a2f6424c84e30b4e343a60ec31719ee307460280c51a6a474c6304d3594861f340a24c619a362fbc630849502c64af49a34c1d983a47dc69a40f9899e03e269ac31925d63cb469a51f7818a02c4521814511d62fc260ec319062e474c60e80b123ed474e18c8f2c98c72b0c65044f79942474c5618345069215b40e585a3018a0c6418d8c6309ee47b4915923b08c201540128022a3db0c643b8c31723d913de0cc8319062e222c907856d0d9a0d1427b90b3056e1dc46118c290eb62bb2445c1631116477a631c0c5177e2fec1a3834506760d249218c63056e137c85980bb18b6003c24c84e327de217c0b092bca4870c640588f2d18c148ee8348bb6a45703145f8806517b9485615b84df0c6a1a8434b520f982201948fbcc2323db0adc88851d3862e33da8d3c319063611848fb516982fa34a2899c46106320c6c01791f6a08f02f4823510f809241d2846c195225d2906019818f27dd28fe0178131220501b6027907480d701ac03690e89027204c1904a3d862e0c5451f8a3d073229027f4c0091dbb0a3486d4d298a8e06a2188c1930ea60a341884ce981220a3a64ac4cf249a1d34335464d82aa42ca1c4c5d3078102c601e80b10712193470a91bd018a32546d5802b018a4e246b681631db2021a64aca4327123b740b18c9523bd19361c480b1007a193470a481d9be2066429c85810eb6391a326c0c51b1e33a4316919d23ba132424985bd09ca217c3d790b723be19340b18735103a3afa674ca43004e3f049c0906910be3b743d791df011205a4137908d1f612cf619f834b08a52b1e5508fbc8713435402a92e901620e2489980b107122b1a003c00700164ec2563cac710ca22d402a8ff50bba18b433d91691c312b1e9c084e5093638e21c4c05525d22b1c1c480c51b1a364c0158b11a0d22a846b34ac787122b1c42f87af018a2c440158d8c9623031404482771b152b1e06291d287132b1c521838910be1ebc8ef816315423af2563ca43004e0e2442f87af1f7a0222521c49b02890e26272933b2702126c7e940b1807a3db406283891a924bac5218ac7018a2f8c5de80b0958f015426c80c51b5a0514249848d0be617ac588845b148618b40c884fb1b822f8c5de850719fa15942cf851928d203cc6b783252475290e7ab90d5018a09dc0b48dad00562cf21c4c3891c2d194e13b865289ef469c4734389a5d643541c4816902c63d5c5508ec0871313dc013808719d21ed445487ad00aa13645de862d1fea12842f985eb162214342838a430a323fa410d8f5703224fe418a8325065233f41aa86d1230a15a41598389097242cc2128732948701547fa85eb09421ed44548bbd0c5a290c7ab821b241d290e0c88ac7148615943a882fd05ea494a10dc277043533a604387b30fd61ed4454867502f651540ca81e9022203cc5de8cf7062e01547fa85f324760c947ab827719d113de013862d0b3e34a40b081630aca1cd427b90ee9a5318b4013859f010e485426c84a11622141c02a8ff50bd6167c5de862d23da34a4777920f221e3d5c0c88cfd0ac9443e13b910ea3db1eb42d291eca42b04f40bd85650e6a13dc8734fe9a3da3fa2907cfe90f5a47b67e68ef508b647aa87bc4c921ee4b3a8e9d33b23734e046e651a785d242ca87bd13b27f9431e37986d09db31ebc42f93cc992b1ebc42f933b1f8d2a8615587d08c2b141c073403d958601940628d77007a019422e90c71db212648d2826f23ba13242de85d5055643dc0c88aa11926325430a50f79e1209dc77f50c780ca37f201ec03d00ca43dc7808c6f004e31ac8638f08a34b009ca1050f797fe30047048e030052431a01eced90932) (ReplayFast.packedGroup 6 0x2efc462406583a60192110c2c1044148d622e91ea85770aec9cf4c49977a312268dc01b24691b9e07092e68c2b1b9c68d40e78a86039a2a7c54f0c2920c60dc88309feb01547fa52f5801e4e923efc0c30fbd322e0358c8a9a57138c6954fbb8df23eea942c4cf25094b7639584c6a5b72cb49948ba0a59b41ec9c152c78356031c47351e5825a47923c9d01110961e4a962c02b25014af62519216a57706749c0932b25e54ab601d932d280d4aae2b98f58a2e707041c89172871317341c452a1850a19c293dc035254149ce060800899c71394993927a8ff343e402882b70d46338c3fc5263850a18ec04c84c70026055413541ef893207ba929d2b72172409a926c4371ebd492e31693aa81cb015c072848b02161162901c0112405490e1e7826aa4771a2c211876aa457345c9e55229a3c23d9a8fbd05123ee47b63bd91eca3ef1dcc5c051ed8f022eaa8f0c2751e89087e224821ea3a7151c0bd8562a34f0a042cd519f817e467a829d30b0cd116ae829818505da1f5c2d5519b95860022899cc550acd44be14d82d4a23b002406950f7993618ac87b51058a9a1184a1f5103851a4fd2874c03324e1434e019818124e12dde0c98b76a18306bc8cd50958d5a41d60079208a05702640098c50a003065c97e4e31818a0032694c3212696092a68dc35d0645328e37e85b5194534267a282711ea5331612786989937117c2649354992702dc21080b4991f060406b4c4989b23122642c16704e2023263ec06b1a0531ae9a9944c98c7104c3994c5b80aa136424642ed830a0bb2616c033030230b2271c4e3006e32ba616c3150636424a5ffc02f20551dc6250877097fb1d4c86947718bde189a271c771198a2f1c24d802909c63014627873c97df061c55c4bc38936139499591f0977f0c6418d84611c611dc6017877094cf05d46944a638c6a133c9aa477180d604a488146cd895a14a2360d1b700d51a460628008806f00dc035812d2205155e0458161205501b61638cd680d701b4164806b0aae00243608d0908be1dc403586c10aae01b416480091a12443c5f786910072015468d849921811b0603682c900d6155c00486c1221e32ba360c06d0d2209d418a831b0d82217c3d7808b0112058401280f68d831394360806d0592036434882750aae124c366846100aa4dac26c848d21d20a442ee802501121ed445a83870cce3332366ccb7232e2f1a348c6c11809199e18c831723c1155e6198557052201b418c8317177d155e03682c914de09bc36080d500d60d1c1a286670d9a30b42ab82d30482202452684e714c6321434882c70d4e2982531ca4d232e16745e14a4d90be21743d79011212920269ad80010e791a46249859f06320c5c88886cd1936168464785090d222d4a366c06d059229bc137866718661b3484a80a50f6a1ebc405885f05aa077c27346cd8f761f0480887af1016217404582d503c6139a333c6c117fe2fe433391ed0149199e5fc8197225d155e403901110121ebc3608bff212a30b2035cc4b00d5113e26f844f200111d68a181ea889f447405c40ab9ffa189a035cca70d9a1b041a3834506760d2418b806b02d2059467b8bfc80d7155c03686cd085a0c6431d831704da0a4416483450676113c62786c100d6293406c80d5015641d423a8c0d220a053223acc4f147a01b2035c55700da1b3421683190c760c5c136829117f60b241a2833b089e313c33286610cce28f4360806d059229b44ed80d900d611d45b184951819155e2ab806d0d9a10b418c863b062e09b41488c4f0d8230440b48a3da2da022a2abc06d0d9a10b45fd863b05920d1419d844f0d8228f42ab913301b1155e26c8461062e0c545268a6314ce199c1d18557098d28f62308bfb063218ec18b826d068a0cec2278347062a03541638a4d14c6299c26b8667074644942abc5571479313e1378bfa8d9b1b34625c28317f70c6418b93948d9b31dc03686cd085e326a366c6c117fe01b463b82710d9a022c3da880b06320c5c31d806704d91b3618b816719ee312a360c4e30d82469c969806d05922fec63e8d0919fe1b3461e8a6f1926011414080a119e21f04405915f06320c5c148829b2222342a366cc7d005a0b241a2833b009202f487590e901320a043664bfb80da0b240048c3300da1b048d38cb7092a011418c831726b60a445dfc29b22223332366c44f19e210b447e46c18d820a0436646c18d821b3603682c9177e29ba360c06d17f60b241a2833b089e1b343608285194e31ac216875514992fee03682c901ae2efe2718bbe978b10b44c04bbf80da0b249698009195d29be1a3834506320c5c132826b0c820b1a526c317062a298c53383a514dd138e18c8317272d01b665084e318d6474c036494d88be00d4874406d98662fec036819702c64c6c4a68a4d09262f146278bbf270646745ec4c4f84de0c6418b8cb7009e099483a8291195e02948099382978b2fec0368197068a0d2409e81c7010a2f12526cbfb00da065c0b18c5726360d141a4813d038e02140068a4d178b11ec9408025147e0d1c1a480d100b62f12526cc4f01a22f745ec849d1499315e42f938d10b9313ea0c84ab19fe4bc4682494d97f601b40b1808b177e065c3d69011014200e41a28349027a071c0178319063625345e282f512b2008a5e2c8f121d125364a690e8977f)))) (q (q (ReplayFast.packedGroup 6 0xec2d084e710ba404436341f19a56199c0f88c1517c63104883803b0f5a404411a41f183e230a45fc8bb7007608d4808885d09ce168460c9197286e304211ac319062e1b1a0f8c235179e07c49d38cd90d1b41d4420423586320c5c3468235220e4f943d687af2022217c8cb8c3f0d8f308c0514235868e0d2402d834506760c64363831706362f748b18bd90c82444422f8291046a31140128a9e8d1b0c6418b911105221a345dd8bf51012293427384930b4247f42848bea8d1b441c3d6901121ca30ca0f8ccdf234a2f3a011c69f0d46008c016868d0d220124911910f017a31f4875807503e2468a346c8a70d1a3392453d37906320c5c8888a6f05220a043468d131a6231047ab9017085e4552346c0c900d5155e45384e6804700bc9bc8319062e1904888866705221a343458cbb004630445fc804526b612542558c0c8047155c3d7885f0f5a404418c831b188e348461f80a3014a139c01c81950b3e168401185991a31311e8b18c448aaf01ac18a831b0aad31163d687af2022217c80b84e7188e30f42d08c9b1889232e2c7842502161db436585128883126c014803b09ca4d6c6718b3510ba08ac1b3901108821d12322c4990b7300ec272935b19c62ccc42e822b06ce4044123844181421fcc175c40d01f641b211cc49b19c508de5cf8773174108ce465870e81d303a49dd40ed8e6644c2074c13101d20dc410893cb04a20dc407482eb046608449e5844105be03b41ef83cb0a4208dc37986450d8a4f7211bc2eb07c60f841ef823301d2183c9eb40e986e20bac1ef821101d24eac11b83cb18a108de07682eb07be0dc410880e9275608cc37983cb0a4244dc9ee40e98a4208cc37982390b7203a48ce85da81d30dc410882eb152e330417580e9062a0f8c1ef82330de6110428c8645273e08dc11c53dd84d2176c25c8472847308e431353d7874e14429eac8c726a14f4e20a82e508ad4eae20a82e708ad4d461b4870e9577101c1c0423984720bac1ef823301d21474076852507962aec1f186f30c161c041ef83cb062a4d4423991370bb508e618a82eb07c60f7c11986f30e02182c074851d273e03b41b88415047208d29cfc45f08ca12d49a885da998b18d46624ced81b21a4406a4bc9892e0512359c8cf1192221c43585c90d6613ca2f6c0091f29008e260802284670bac1ef93bb0422148429183cb07c60f841d382330bda2f2431245ed86e209642f64bc9979209a22f6c5ed08ad18a601693f48bdb1054134423385d60f8c1f093bb04220e9c9d583cb06e20c5429080e90652148c28c82330bda115c1a7841919da18a431285e90d4d33b68c2939e8bdb0c541b882eb277608441f183e10a4203a48ee85230a3216b41e5823306520e9c9d584410c52189467693610c8a08dc2f684c1273d08ce9e5844105f208cc30f53cb84ba115a9ddc2eb07c20f8c2b253b9805a436a9d8c41508ad01a606a806901754eae17583df26d9330622b841519814ea625a84c30ce14e9e24d878ea72f084422b438388120e0a758c94100452eae49c802296df12ec5b74ba5809202ca5d1c3690e892e6616584f496b33d5c6d184991f612d2e00e826c95d7084422a4ad189a619a2567c4b317692b3693980d685d70bac096845495833d7c7ac85a11ead08e620a82390c890bae3eb80eb05d50a9e1538223169609b255dc4b904d11ff60b481671d611c2e25a84c10ac50bae17585210ac913d611587e885d70dc419586f105d60b9c179939701d609a41d3c4b90ff90bae9cb831528561ae436986f10dda1bcc075856504220bac5678abb15822b34568846909ea21ac464870b0ee6504c20c8ad285d7159431493a505d6105c20c85ad0a322e9457583a7077e0eac58043a796320e9c5ac4aeb8cd63d6c7ac8f5f17462bac2bd8b9897471dcc58b864b17452e963358bab174a2c6c32583bf1eb53ace7598f56a74b3fdc31453518cde31549a8539f89e21ccc3684bc9882a1c1411d8644847b071c0abcbc902ad08de11b823ca73b130c9cac02104d908f611e9394a72f104c0969412a6df1ca49b7539581da50ea400c829100120ee013883a95df117c2688aeea09b142444b904d239d4ce625085b3267141360dc904ca71b020480887f1014214cc9d45251805649449465385a1164d5a852c029214a441a900c01324014136546904ca6e3048457f5353805a02f404c534d833a4bca297c1110a5d4d268378694a2bb0ab48ae53478e561da2817c16124e116a626f902e8b2716b42a08509112e473c2c980570b514cf615c808aa67304dc176926d0a614cb625c933c820b41bc21281c9039e45bc082815c98a318ec13447318e623142364c6bb0d92176a993c1010b16072a828c18d20a109761a5833d04b94c7e1428baea63b04b413c531980fe4662462d2fd26564dda32bc7470cae1d34a184335806602f446240e5a8aa33dc0bd80e506694c360b1930ca62f00ac8345313a7624f62986c8b90f5a2c12980c28d012249b407946cd830a16cc0918c370a261b327dbcfb709cd07be01f81eea5a312dc968527584da00740af51ed89724b42828c4d3051a49d23a2c22b0596091a3a0c36f267110fe3a086a90e8910f620b8201039d0cb621f832d08792efe5df905123da2e0a973d41926564a32931c4d324c547de946932b27012efe3ab91f6918b) (ReplayFast.packedGroup 6 0x7dc63c5133876644ae0758abc8e232d9c5c5878506ca1c42341cb8f16ce2e2c3c292ef0d062322887c3ed0e81433e6118b5504be2caa806c213280505ae0b59336905f2a2c24847dd8dfe0ce443d85028e5b04fc0b583828b230dac80641a5827e06922c6d14f095a4eca2a6d2b10175050e0a18354872b0e5417e84190cc60f9487580f282d720bc3ee816a847b0d749a240a9827e1532049c39505020bf4049839501aa407c345844e81270e541f283cd08320bf40fe845706821644054823d185a007c2c690cf01260352054c5910d1607f420c82fd08ae0d04331839507ca0f34875870301521cb43b6858d2256443c867512b812603649b38375067e008ca0b472d8d161cb43b1912a8b23106417e8663072a0f94875876b221e1642895c1cb02ba445600e91108b231cac39682fd1556164488a501f85061a9a344c6fd045e0baa331c20d203d153607d81a4872b0bf420c83950e5a1c8c856940303fa153410986890cc6159a894c3a30e4d443e00f801501dd1a26396868b0d12443c8945115898e198e33186a6913b22b444e868390222bc21cac2fd083242b4a01820d24761dac0fe854d0d061064875839504d9443e04986632259426e84d8bf2a21b1b6c08c87c910220c8a2a6c72f20de400c3b5910d0a9a007c86780930cc60a3a875c36d07be114211dc70504760d52874c6350d3e1a4a58fd1f105364b8a15dc2bb282d172e216816923fd171e2e386ab0b952c265848b1e8f531c1c3d450a3994216a22c9cb470b25428639a9464876308c41d8507580562a7a839c5450e4a15a2838c1b704314136352866a973f2e745cf878116e9412e2d08d1ba7262a7a68cc1b128851fc634f93588017404431687f10016409210fd2110242087a682c63b19cb0a0c2884cdf8e0e1c142444ccda2564d72660c2830c7640c465087a288e313242a18545238e11c2653c5b30a824132590c85f04de21a258ec6a126b12c2e1a0833d039d2c2658e8b0b0ee62c2258ec77b0eee2c7258fcb21161a1e0458f4bb1976203c2650c543097a0e2264dd2430139321e2618021082631de20a826c98df1d243374c4787aa09aa3a7c66113b51d263a4874f22613116142863b09be0b04a0e82690032008405d81550d9d310605f8bee970b134c0198177170a229406b4c3f8b4a16da0b9c02b0ea61444334826f02e530ce24f93fc985f08bc33c88e2834b102485a81a50fc71f8c4174c2d882e073a611c22b059e091a60ec0c7214206ac00b80b28d031d6c8e28681095e17742be84fb271522ae2c992e909aa346a452c28b21b51ede13a92b7114a22ac80887b7204a000454f4c1989364f12608c7a50cdd2ffe0bb90e88d9f18ec26984c68d7f1c7c1c144f189e209d478445d58a0e2d72278c27104de2ffc2ea82c91e023bfc78284f10d7e05846378bfb0c76174c2e686d1071a1d2413483f907ee0db49d846bf8b7a4e0c93c87af0936125442f8d771e064bc478384e70b423c32278cbfb0b7a1afc2789279093635da278c5bd01c61afc93c84f1092a013c78146bf8d9e1afc6378161099e1d4c8c2856889e349e424984951e06141c24584bd09e130166178bbd190d2ffe13782710c761e8c77f4bf99926072a5f5c02923b64ef22fac0590bea12325ecc28528392036995814c800f0a6c45288ab1152001c42a880d10ca40dc16a877d09cd1fe626f87f8979f0964065859c8aa715642a94bc783ae4d7a5ddc3650db2076c8389114910310648b7406980d2036241fc1e3107e4d92210c6d909d622021d8c421288d047637083b0821b03f408e4107821a041a40ac6e30c2a17244438814823703f4275850120e6046a5a6c3dd260d2ae69a390910cdd1b1e14681930ea644ca360c1931571193e18a82ec8633125c006426584ca2f1c6504317892e2a8a132ccbb194209945618ca10c9e01aa132cca100d6029c60286c119420c6418b827d0d8e0992360cca106320c5c360827d16991b066508c61179e34ac36080a717751b0660a86c119412f3e01b8cae978f31846954bb78316475a1f9c163032e28ea01bc0371975016e10080b480470fcc5db802304de016c3534bb7989e008a1f9cc611a56008c1378a41176e0fcc5ddc06b19752d365a692d6976f301413b8ca687e7112c18b831503160fca59ac4dd0b5e06dc89148dd89b201545ae86030921202646e9106804732ec0118c2d00d5008e404802309c601ac657864f814e3012011cb350046138c3168809178e2edc602869b0c9d2ede825806a966b01ac8db88088047008c666494d8ee62782099c027011245ec09948e98cc21dcc4ef440589362cd2003c62d114a215447288ab101a404414d9037204a029416a914b080a001c2bc929f0e4223a2453c5b5113a21642e448099976008c4044841862a0c6c5ff480989c6191c3534349853647ea11ac42f086e31da0f8c77b1219016e3338a6e80471a8c34f802303e232ec333823500b6119c4538c3310122f1a02dc6a30d3e008c0f88cbb0cce08d41a383491082016c453d437183921063338319062e21045ec894d0072308c9f048418cce0d1c1a4880900b630f2404c319062e00ec611935a80b72534a1b805a846b0c6418b823522221b1e14886c709362f1a363d3e326b630ca11ad2d3046915fe2d084e7214615fa11ac319062e30f45ec8d0f1a0a)) (q (ReplayFast.packedGroup 6 0x3d444288065031a2d5413a80d911e921462308f75031a2d5422f8f7d10a23d7c5898b8f1c7e12545d880c51ea211542169078976306345c78f7d1bd2117c71f8495162601149738e5510a2019426184b500421f543d292ce909f2b944274b8f88be3dac58988511ebe05a403f91991ef92c4e4288f5f031a2d547068b1302ce1f5475b4b13831a2d54706807f1efa117c8cc8f2890a3007c74b484f9ea201945aa8f5f08aa2f123c7c1691ebd085601080150036007c910406580ca0644032846508c6063410a8c2b185233f416dc4c1096a15a210acc6f005609bc9f387b10f4e085400a801f00ca2ec408883b9098212d423284630f1e2fdc5fa82da8f1f005400f806502622ec210ac06508ca118c2308d211a4a33f426084b504290b6e67e821483cb1304589406788be063471f8b551e5212d40b18ee7171e512a032c26f00ce2d540c6806503ca11843c78ea708be3f1c72393e70f5a40445a18f5f02d2347c6918d311ea2005400d90bf274e124c46c825900ee500c17a82db13b625d45a289a08f1f0634033826f0f1e458c70f478f80ce01945aa818d04de07946988f511ebe117c00a801b1c7e3a940b490bf0ec2022c2498db50f5a1ebc808885f04b24bf4273807703be500c17a89da83cb06345aa845f1c1a3ca4858878e80cb2d54033826f08be11840f280651e5e458c79447ab96aa118479784c30976031401e8d871e822144a264065831a2d5403381e51ebe05a403284551ea210b447e80d904de022c3d7885f0f661fac3da880b002a006c25d84e5156a0b542498241052201e405d811126110196137808b0f5a212c261845f09761184062884f0f563f1c6da8065289a3f5c428c5dd237d1eae04587b1108e118401588d908da05143d5484f803612ec16e82f5016d1eae2de8b5500d6213c8c68bf70f55213e261846509761184692922f1fc91eae2618465097648bc6e841e596aa063403384c308be006c25d84611c7e383472384951a6603140328d511cb600a487c82b728060bd405d91bf0d321774465944d109a214442788450f562184556846d289e4ddca0c86e30226079495289d29a67117c0c68e3f00ce1184723849516aa38347af8f5108aa10b447e89cf095a0362033c18d1c9e117c7e68b551e6e019c6988f51001a2d5479b80671a623d4422f8fcd08c2006c249929311b134c67af818d16aa0b24216845501aa23f2033cb5504de0634727845f1f9a00ac7af8f3702d202343d888471a6211547a8842d0f6a202c0338b551e6e09bc0c68e4f08be3f340158169011a1ec44238d311ea210b400487b30fd6130425a801b097602ec0ca8cf913b6167c33085609a63117c7e6818d1c9e00ac6988d3308c23f7c5aa84c1003612ec062803d11b23fbc236814521f216f47f682f5250906360c68f7c978f1d041b7930b15a125f696489d08e1b0a2c5d7418d831a3d445e380cb1ffe130c22f802108c225f47d68fc71b6a3a9424c803f0e193eb6230818d1ea22f1c06588d912fa3ffc261802104ce0ba41728e891b3200a47d6497d831a09f47a843a192fa26041d089aa92fb0e6c1cc897c9657130c59550cfa19e25fc1dd89caa19f0e841d2898e978f06345e34fff896a00540608ffe8e1b099c148935a831b2d54786845f1ed611847ba82c9031a433c3538675002a125438690f51ebd44ae25a801501320f9404b470d85922d541cb842d08aa273c306861b0c06185c4eb896713b2277438688aca19f00549388d39031a2d54164905108aa3d7c21688fd0122433c47e8091098600840bb87a4a19f12544e784c3096a1834338418d96aa3c34867818d16e312d400a8b70a19f0b245aa8f5f08aa10b44ed50b196aa117c2308f2f092a3ca283cc4ad139d32ae336866f2366427a5c8d09f0e8e19ba235c4c309762e420d1c243048a00a460c846b08da01148cb945718d64d6c42e88610dfa22b414b901110961e9c65588a30346451a81dc2eb0fe6091a69cc4611ee931be22f8f6a983b130c25a828918dd2f1e7a884b5002a4b52039c241022201ca5c8d3bf1a712e3e232845f08c6343c6888cfc96cf00ac138920701112d5600f801506f52d2e49b89bd0756277a5a0c341216103e62a380f8965700841354b13803e05641ec815e95e701140ce80a1252e4502293c7010a4d2b967af82711ea12af65a5815c91770aac60e438584ea0d2414d800120750afe15f864104da099c1c2828e90ff35040a28d9490df1c8c8bf42f986ea0be483b481787c60db4173925a8fb726943c089a28e7f012c9594711820210942c581cb0d0741bc67b443f8db21c3a21dc0fb080641b216fc41505be115a1e9c6e106424d2c3a2416b827e05aa1d8c35d0dc20ef445d43318642205c4378aae865b03f419841e3a48216020b6cb8f16ce1a0c5a08711119e1fdc298816d1626078c1968b91076e44aa196c36501d6443c55e8af3073a433a0f1c16d16261a0c5a08b8f16ce2e2c3c281e307da3d7a0f1c16d16262e3c3418b410e22232443f8b6717161e145c886d51ebe0f4c39f8b5482db14c45c7868316821c444699079119221fc3ed88c7104e2d9c5c5878506ca44cc1d88b911ebe05b455e83d516aa0ffc82e416d83c60cb421f827502d90ec68998371062a03ac55e81e3178e10ec1968ae508020ffc1688b2b16aa2bcc53b83b107ae) (q (ReplayFast.packedGroup 6 0x3d4a3f0c065086e10bc167842708ca11846158ffd24764ca45fb87190e5e15b411688150fc236d43c08f8b0b0e24344e4895b1416082407f81a512891f8651a890f1396286410481ff041e251c4ae87e1125520563c1878514691d066da8a350f0a2862281c77b1d6e2642197c3ed274508c6118845f195e32cc3a4423188be3d4c2358d0d00c9047e2358065023e08c419785030e821c0418a874924d91d0638088150dd2117c3a086190c3a182442788e122621c8c51989ed144e1df423e8a150a2e2822470ccd9085e33c2427cc4b0e91205622f846119fe1d246874741802a007c3a0896f0e87148c07a47418efa25d49b4897a8a070cbc118811f00ca140c9b4842326ae15b451783650f0a285480a858712b2282407f901b13f9140e281832f0462047c235864700ca1194230874300461a7c7fd884f12ee28845148a370c3616d43be89ef142e23843a48d0f08fa282c28c892913fe20543a089b691c3117c23087071a0211f4505484f86ca1dec5128a2d0dae16d480e4743898612d43368eb7145d140e197823100ca197442782310cca174c26184650042118c831826a865f08c408f874300ca130c25a846312ce140c470832f0e064da4391866d17f6427a197c9dd0c8e27844ed87790cba186c30289d513ae273c4ec86d70b6a170c44888591136232436b870f065e0dac2f2891d08fa14644e945038e861d3c118c11f0e86191c03289731a063cbc5aa869f0c1e186c3028bc517ee08c44ee88e913ae277c7a093290dba16d43bf894f0ada170c4ea88910b0e415c4e9847d01fe140a118c06512e63cbc68182311d6e366e51b8777146908c6235811f12e608c468180650e863cbc5aa869f0c1e008c22f801b0e06108c99482c7050a334c6878f53190e4cbc643842f01863e446cd8b311c41343e22f84611f1e10bc7d84973823e1d0c323806508ca11844b389791852343c3c18ffd12ea25bc4b9869f0c2e182c9fb932912d225c44a5856d0b0e1b742da896d0b8611f407f889120ae140a08fc743023e259c261802104ce09b4690903f0cc225d281fc0651a1e400c4ba8fff8d3e4a7266bc701098612d423284bb22f1047e26184650976335c08f87010c32184c917411f9a42130c010826d04ce1d0c032811f11d2400c94e869f13b523a64ee89e111d2276a08fc4c30042099c032811f1d6e28dc51787770cc228d275bc7810ef628e43308a32823f3484261802104da0194801906f253a15b434f8eb70e8226d451789fd0f0a28545f990150b0e231c4ac8a0920ae047a7d6c42520a93e2e0328db50f021ddc9fb8a369e8301944ef89dd0ee61dfc4f093f713a93cbe26184b50c32184c3344ee7990e3e2c21b8f1a990f10bc2188f0e8e8711ac26180210e860dd46988743190e0a0c6814eb7898612d425d869f0d2e17fc3344d03898612d4337860f2751321e3a1837508d6130c0108c8708a225961e8896187ce09aa470c4c3096a1864309866c8e8711ac22f874311c225d40118cb30e9234ca498c4e31a0523863a1846b00ca0d0c19d833d06f21d244bb845512ea12d422f80150d3e198482a896112f631f43bc8099042625ba3a1c46b00ca25e44ba869f0e8625dc3b9877f12f625bc20c876b0ede4fdc38c872f0ada161c4a5896512da03fc470836d12c60e9497c8bf291c3106483b845103a6082c1cb81a512611d0e235897512f2191c26184b50c02182c1bc89730ce225c42da86dd0b86221c4708d33072e0f344b2871f0e853a9e4ba837513b5371e104890c9b6b1e043c18a169a7324a43c0891c9a67130c0108d31a4b6347c2284d2585061142691c01b097602dc0fe80ba9a43130c010828304cd347e209826c9a230cfc8214d0f92f21ddc4bd4d0d88be10bc7a24d078e061c8c898411d86b20472669c4c3096a1d2414186709957130c25d82f906ea4eac34e43f9a07e0be410383f898fb34247094c6f93de27c43b989f298571f6c4ca4c29985225e25fbcbf7145530a64b3878112ed2fde514878113b12f164e789ef0f0227c2235c0650d4a11ac5e28c4b18392f1626184b5051219bc3808703178a2fd65198a2f0ef6276a5e2c3d10f1d11ae35280650986130422f84bb08d60d0c1a787010e064efc6868a33145e1d6c3bc877b1a0e28544ed91010402114a5c7c2f112152d565188a2f0f02276a428c851142911ae35284c3096a11ac37b4b13921e082450c485194621dfc517446b88be1eac235484f94661dec517484393621df44dd47ab8c9e31f2235c46b0f1f130c010827f04d511ae35284b508c61ca484f86b0831b28cc3bb8a3080cf017c4954065898612d422f802108c60194589846b1a1e34447ea80670d4a32aa033c45f031a11ac71f88511b6a2d547948d39109e019c8d08fcc88d72c4c7c38b8f00562144032818d16aa130c230846b0d4a236406c8bc511fe18343d1446b971e00ac4288065098612d4230866d0b7a11ac3d8884711b211b2235cb8f08d6130c03284b50cde00ac0448cd319aa1d24572446b8986019425a866d0b7a19bc5c7802b1a722d54164826517ea125493c846d001a210c01e884b08d61eac3a4878e97eb2e3c69c802117ee125c5fa4bf790a2371a5facf2d00192f165aa8ae5109e1cf479b4b1388be3dac5c78b1310a2118446c81449763067493f4b8f831a387a589c18d1c3e) (ReplayFast.packedGroup 6 0x1a74140925a80ef005400d8077041a01e2160c075023e016c1bc82f31a660f3426180210c320f7c13683e7072e180430b86a70b860b0406988f28b87047c35382c101a6170a03ac4c300420e3408f805b0e0201d401083790986496c1334075812e008c25a846508960ef447a820704263cea02dc11f004601d404b805b08960ef43f0821311e90ef622f83bc8fc301942328463131a261c3bc877f1322263c3818cfc80b701d404b811f00ca117c3f08d2300b60b9c20a83bd131a261c3bc87ef0d1626423f0c075098600841c687e08fdf1de43bf899120aa263a3f0c075012e047c032845f1a221f84a35868b077a23d44c6899104261de44c347e180ea1f5e2619440812f12d400a87e080eb01d400a801f012e081c10687d701dd025e179811f0fde0054884828e80eb1fbc179826f023e019426184b500420054353807504620e54345828f012e05c48bb407588be3d9c25a8015003611841098aeb0416025c03a890f0e7638b47ab8da316b241923f7c3df07ca1fba42cc68b04d91fbe00a801f21251d3e00a801f121a243c3b989110caf03bc1bb90768b8f162c837446b802a007c07b43bda452384a1d8c2f3098600841c6c2e704cd0d469e9826686470194261802104ce09ac9e9868b07a20de4118411f877a11ac231832300461a7c32b811f07621d3c20a82c70506171c1a8838d27511d3e690811e8763047c32b83b10646008c1de846b00ca1194231874f079a104c9d485d320c608c402d845706860e361c6909e8e9f047c2e3c4c30042140e141826a846308c42818a1b0ee62862281c7790efe28e2118ca35146e1dd450b405b803612ec109805a824f0f2c13540a992aa24fc4e180a91245047e1de846b0986008408f836d1a61047e23583bd1a22195c191869f0046130c010811f0cbe049c11884c30982118c1a7841908261ccc84f4231858e099a093c11f0ba60c8c306865f08d60ef468884550cae0ec401180650986119401084631a46105492d8341068609ac093906318de117c2308f611ec612646c6411f864611ac1de8d110762047c1208657098612d433884550046191c010801500360a141188d2304da104c2288343282e034c48688f9120e2fcc46788870b8d08c6191869f08ca118423583bd1a2217dc1d8811f048218942498657098612d4338826f0a0608c4148874e824f005400d80c3024d1d3e22f93b71ec5195e1918023098212d422f84bb1966195a1d8c3230046335c191870100460ec438991308b87243c47c88ff121208b42e143b186460ef430584c3096a19c423582830fdd0c8e323845f1262130c25a83230cd2174c3a783bd0e0219bc23591310fde0f942b283df0a460ec23f7c3790986130485e8c6308a10ec61bc84c309820f941e6873320ee074c1098201121e23e447688ef076223c23a7c4c3096a0c8c33485d30cde0ef423584630fde23843a7909f069e34923a7c06510a2216422a832b04221d3a470c64708be24c242cc4c3096a19bc1e683e507be019442884c10e66106422b81d30422080451889b5124e250c4ac83b181f60ec23f7c4c3096a19bc1de846b002a007c1bb836d0e9e0f94077474f80ca214400a801f215e03ba191c3bd08d612d422f801506461d3c1a1833b0e92262c22a8c7d0fc3027410380988e9f0ef4281811f08d6117c4c582cb134232bc659874924b50c8e1de846b098600841f3832306f234c2191c46b077a0f9c688811f04821994323846509761184310874f0bee4c3c20a925b21d60d5c4da8323143d1d3e08f82410cca49f41de83e708d6130c25a846509761064228833b22f1170e22f846106b61b847b08f63093234a21dec3bd05060ef4118806513b6008c261845f004209ac2e18cb319a50ef625a83bd08be11ac118898118fa276c03284c3004209ac2e1867117fe1e922e1c46508c6182c32e85d313ba277c831894c877b0ef43a7926d10b208c403289df13ba1dfc4ea86d5023e0da437c87e113ae23a45aa864704be1a1c211868b137a27643b78f41061e08b42da8587129e170c4e98409110e03fc3f74859846201943a783bd24da23a45aa84c3004209b47ff90028d0f119423086871ff51d3e118874e877b08c408f864713560d6c1de866513ae0c8e37285c711321e6c19143bd846226ac11889df023e0d6c14285030c8e130c25a845f08c21f844eb86691ec23d4c70985c70d3e0e941de88991ed23d8c4de91a10ff6097c125829513291f86118865f13b5140e23585028c23273c3f0861116a9213e3f08b550c2227b23f0c60d0c162f12281c45f1e8908c622f846b04623d12214c5a71871019e03389f08463019422f84371e02047c16882310c8e01943f0818d0a06366c30b86010c1610a43d0c7a114721df450c47a18f061ddc50d44298f4207fc21447a1921e1ddc4884429885210dc1b0824108be005400d87a1121e28e44f88a2b12ba083c37d822d125601e402f80fb17ae497a3d0c42906c2090422f801500361ddc48889f3145a28944af820f0dfa08b436e85b5125a01e42e1805f01f621645eb87a08fc3047c11884270482019426184c1096a119422f801508c6006c00f87e10cd22d54518890b0ba618443c1906313da28544e3820903fe083c4a1815912b2249c03c813f00be35aa3f0c231023e1a7c3f0860b27520194217845f0506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108c99482e30ada0b1c04f81a70fc60e021a5c06516aa119423086fd0dfe2fdc50586850bee161c1a5876e83eb01943c081d712b60e7c201882b20b9075e03282ef0e82109c5aa84251f16162c9b0868b17ee30ac212858b00ca1e042e389c91f161a2c592846111964d845cb8a0b03ea1c440328781045e0e7c187892906c603f442c416b802a007c0b080f102c201943c188710e820bbc1cc878103f6256c0eb83b702c2005400f80f707ae27241ff816a90e321c429185250fb71f6c4f3487182c2238242cc7c51056417a0fdc42503f64c9a421c4252009205629180788fb7016c03283f513ee182c3d0c46914211d0e02d86130deb1864364ca1f08d227f2359c7a113c2277c3ba89d48b9317244ed44f38a46158a1faca310f06285208ec6c922e9016e02d811d02c20b6a1f5c4c3004221621ebc46508c6400c19490628733130400f815d0b8e0562177cd9b0f021dec51c411f8e061c8c0119130823b016c0b08015003e03dc02d811f041e058400a801f023a03c2107c6f10e520f5c3aa411d86e21bc419584c300420fb4135405b841e047402d819124d9016e08e86b3041e016c08f80650986008417787810ef60e645aa8935130228e21ccc0650aba0fbc1f542ef823a1acc107811f00ca0e64177855d07d71bc484286c88733130c01083ea85df019408f845f00b62d543598741041e130c010890d0412253477382e904cd0476107811f00ca117c27982ef1ece04745898a34823b13cc08e85bd05de083c03286b30dea016c23284630f021dec4dc8a3920c6272c1cc89d9102a0fd2177c4f30d66083c032855d05de1b9650a8785145d0bbe03286b309e6083c2ae86c90e0604742328463004633f41778785136e1b2425a845f1ea610c41cc8f0113924d0c80142ef8046019436487030e4644c436993691362285c4cd82ef12de0b3c27a42efa6d2266c01187030e4644c4369811f0c0a284c117860514260d6438788c71192226c40888e31ff219d417789868d931b2450d877b142d1b263c2877d146d1726519877d142913ce279820f0aba1acc08f806508be32bc374870108ca117c2318cfd226221bc39488431ea60e644e1877d139913ce08e86b300ca28644dc83590dca24bc4bc8a310c0228ac11685b50b9222643cd87fb064210bc123411d8d66083c02d811f00ca005400f84f3023a1b244748a230f061d0c50846c996aa30a43078a230f022882279c46508be1574279858514221e1451044f388ca118c38088e914221df450f88871449047635980650d92288c4d987810f061b845108a110a2e27e450384eb09e621c43cd811c8d931acc1b0820f00b6047c03284c1096a117c36488e916aa15847b38967146a366c4db873b24761f6c1e9898d121a2536104894c92cf019408f86b311d2083c3c089b9102a421c4c746b380b6047c032846508be1acc2ed88e90dde1bcc4ee89df16aa26ac7b3860f0e7641fc4b342ef85de1a9a359c05b13ae28644ef845f132a008c23284630d6632cc67e46b380b6083c50c89df13a21b8c2ae89d516da26ac5c786b313b92e3e22f805b1432277c107855d13aa2db47a98995023e130c01086e90eaa1ca44de83a104da0b748b2828e96db016c08f80650de249b43aa89dd0e461de44f04b138e7606447a94a19823e117c7b380650e76083c0c889d988be3d4a359c6b317e5265602d89da87d70fac623498184ce130c010923b0e5e09aa4b9c01b097602d405b868b27ed2536261802112992056032805b16aa047c2618021102a243c4a6c09105ea0a3c06a86a707b2491240ac815162524d640a8a1916aa0fac4a689350412243a4a6c437086224cc7a1493588be3c6c643893385ea243a474c46508be23a2497c6191461244e3058a3091d31bac2ed48e1803e1fbe00a80f0841f016c49b80650982119422f8463003612ec00f82db0fde25143c2877b127e25244a1870326d240543918023127602ec0ac892f19fa44c480186f1126a24cc1cc8ed71d2a2eec0cb891311de083c78d47ef80b624dc16d811f00ca119423187010fde24fc3be89431292221e0118cfd10dd1fbe00a801f0a4603c203bca2f14661dcc518405b80ee061402d47e192b2249c51789b501f60d7c886405b80b6242c03b85c3802a007c1efc20d01e10ef63bc8a2e80ef130c01083bd04ce016c03b82e512150ef603b805b171d0b06010919080ef005400f845500ee47d41ef83cd0582462422b42c18986008463b40778986008403b8457082a099a03bc45506da0ddc2618021002a007c09c826a80b7130c25a8021002a016c160807705fa115464d805b058201dc17e828108a90b0602d8015003e0ec42e193ab06ee0db416091f501dd0b0602d85c327560db41bb811f05820ec422a8065077a26343f0898f0ee62db44c847e1802a007c3f745c380b60ec400d84bb0b8602dc05d841708ae0d0c19f83750fc11fbe1f480ee8fc3008c00a801b282e03623a7c3cd04d9170e02d82c10762115403287d723ea0f7c1f380d50e9d0e36179838c8583016c261802106f24eac16082f304cd0b0602d83792756130c0108d1f08ad01de25a80152256026403ac2f308a9016e08f805b06f2185c300861900ea0bcc03b82c10b8644ac85e925b16de1a9a2e1c05b0c2e186403b82c100ea0bcc3008379023e130c25d83950d4e) (ReplayFast.packedGroup 6 0x19e03280750eae01dc118806913be019c16d83e1215e0bf448740ed898613041a7841301d9019e5008075146a26e436d835f00d2277c032875700ee08c402d816b14561c3c463889b049a25e411682a30c1a31bc08d849700ce243c2f3837704224f4c33c89a4854728d41af86db0e1e232440886250a421854495424d80ca01d43ab807700b6183c30d8a2308d231ba0b5c07500ca1d5c03b805b0bf205aa0d3c21308ad05ae51184690c0627c208dc075146a1b6c9a888cf0fee0d7c33940758eae01940d3807502d6046c18a824c8237019403a816b13fa016c4da85170a3e148c50489ed124e1b241ae86130bf625d4513805f08fa046a0b5ca310eea285203ac6170c1601d4511816b00b501d63058023034e1d5c032877500ea2844126852303af005400f80f480eb185c032877500ea278c4fb85230a2e27d40eb861912d5075e490801500361184120805f00f2363c23e860113f501d603287750046069c1bc875700b611a44f386010c3227ac4b4824d135a01d428b89e480eb0d6c11680650eea016c23489e70dba1c6c27581d70f361fec03a8321048e247c1cb82c915d5093638084c30982005400f85230dda44c43998413199603c20ebc5b50df6228c35b8c2f061a0c3c4cb89ad137e0b9c1e5925a80eb0d7402d84690f361f3c87e823d065a260c1cb81d300e9069e3ab806900b6019435989db13a2182c28f89d7031b11a44e7406980b6019421380690eae1ddc35982ef031a147c30580bb93e228042348a2280d301a451c8065034e109c51a836503ae288c36b80bb164e081205dc069147201940d38741084e28d41b281d7144602ec5e28515141a1b5c37c93f7083e25744e58403061e03fc40d806516aa089c30d8c28817702ec02d420596aa19d4345868518562fdc11788e283af09340328427034e01a451c8b550bf22fdc3a08a3506ca075c1028c29044e2f14211868b24761dbc9fb872f0ada161c4ae89cb141a100c187847d01fe1f72126c065084e069c0348a3916aa17e45fb8a3506ca075c1028c29044e2f1402d8c2b059e0b344c782dd049a0b8c33a82a285c71fec46987f31136178c355870e85bb118424d8497121e0bd47cc42cd86ca308c1b287f30ff6209c469870f08ca118c35486d32012418c4e542a38cbe24cc353422796aa08b41158bf70d0e30aa102c0650c1e2d520ebc1a700ca109c3068b54834f01a4489806900b6019451181a707ea147c0b541a780d2288c02d861702d727c405dc469140101a6032878302d601a410280bb02d601a402d81d7034e147c34382a10a2e108c345923b27ee1dbc38c872f0ada148c30c822703ea100c166896b13f624844fa82a313810b362348971143a249450389c505470d8411680fd08fa0c3c3ee422792d2278c4f4891f13ca26fc4f58361045a1b7c07e86ff09d60c3c1ff8b5e834f075c02d86c9034d075e032842708ca118c30986eb0bf6148c305818d13fa25d44938a270a2e418c1b086fd045a28244e384eb01fa0c3c1ff833910f6140423e884e817705ac034806500b602ec11382a303ae063428f860b0541075e02d84c30976145c2e393f710861c64291851f03ae17ec305869683af19d40eb89ed12d2278c4f489e5137e1a1436f84eb061e0b1e65189ea83af1b2434282c708d226744b88a1d124a281c0eb89c4858f26644b589fb124227d44e081d7859e1bf402f80fd03ad0a8e28f86190e8627b2150c9f3144a11a4501422780ca1e0c11340bb82d601a403287830176089e032820587ea185c3ed41d7861e2d1205dc16b00d2075c30c816b00d2075c05d860b0a3e016c300820513f226744ab89e912e2287428b82cd06c208ac50380ff09d611f4280852310f224943fb937c840b1b74325820508d2089a102c969132e08144f54227933225ac4fd8205859a0d8411585b5267d075e034806508ca118c0c689a112b2145c20089fd14121bfc0eb8a1f0c261bac4ba852320c60d8411582cf124e271c0ed830f073e10ec41b41d780b611a40d3c51f13d902ee0b5806900b6008400a801b003e147c05d89390c163ac4234893a817705ac034851f003612ec05d81d7034e186410241a79306069c47f420580b6081448084690c16241a102c51f00b6081417a860b131211a44c24205802a006c40a80d683eb255c234895083af082447b820911e205ac034851f040a08240e988ff11da03ec30c88f300be08ac16787ca833727ac302896880d301943c08427003612ec4a28b550e820bbc0eb806913921cbc91d80bb033626346e3890d034f0bd404880d48337130c010941a80d3075c03284270f021c7c1cf81f51a7201a41ac80eb136d01a603282a30e820c3c1bf842705de0d2c4ad840316aa01a49948587141603fc0cd898d05ba0e0441587c5034e10dc80f8f428337130c010826f04d501a61518741040a0c3c4ad8403084e2d5423284bb08c230ac4868069131a0b3455d882b105a20a440288390872066c113822f0bee2fda0cdc7c503360a82151c741040a256c20182ef084e2d5425d86750d0a1a2c5fb8c2b045e2434034898d059a2aec40082a280d30bd4048806883eb0e7c38f830f084e01943c0874105de0d2c0eb895b08062d541b181db01f607d43e281a70d0a1a2c5fb822f1855069e113806516aa119423085f717ee08bc1168c2b1852)) (q (ReplayFast.packedGroup 6 0x1154100836d072e268c4db83d30e9e263210ac015003601e436a8369042a08ac113907708aa0db4119870f11922044151839527ea0362151c397047a23e2119c39706da246c1e98917012623b2113c2c905fa1f1c47642158daa085416482e71232267c11687c6842b0da436a907708aa0db41cb82011326082c48c4201a0ee0cfc261802124761a2c397946b04d6024c4b940ed83f6069407580a900ce019451b8c6f12f61b541b480ed137608044d382e7275611541bb8397125a082e38782059192204411e420180ce07ec03281a518de25ec07689bb146e0da436a80eb0152016c115820106ee081422b845305e60e5c1e98990840b0da437c84170826257c4e68519141e4d4407f8ae311a508064bd822b002a006c49680790f8e0b2416589111322036432f8acc81db019c0d28a370daa008c07580a9098613041b6816b0de64eac39980ed134e44c422b822b06a60b2407487c7125907ee033805b0542080400a801b01d602a40d281fb06ee01e402d8205072a03649d48acc840b11541cb81fb06da243418f88f884030ec407541fba75641dc17982fd121a23cc47a88f70daa2e620d9c90711fe11a448041a5834a06cc4f680a901d60de40338a3320ee1c0420c845300b60b241328c1d11d21b2402d41d78f4227da0d9c52501d60de40548067034a28cc20c8453002a007c0d989b507c203c20d9c31d03ad06960758379034a185c30580670542016a0d2c0eb01524eac2618021083241dc65e8452831b0bf4479413d845608b44cf40eb80d204f44ed81b301d6075a09ec06901d626ac370830d00ce2784032846308c22d544ee877f06be27540c6906f137a0e9409e89d31196144c28c894f069a24743b7936106421a2c5fb880f0d1230aa09ec06500d2019c4f080eb13561b845aa89dd06be1dfc4ea818d20de26f41d2871f040206947a081fb0d1604f46158407046642d20d2c06913ba019403389e101d626ac3708b5506be1dfc4ea818d20de26f41d281a5178a016c4a789d108d2275c2fc8bf708fa22f4439870e84030194034806713c203ac4d586e113ba0d7c3bf89d5031a41bc4de83a5034a49a20ffc1a11d5d069628a89d3066227420c6c06900ce278403289dd0efe27542c389d30b16253c07f856d01d626ac1af901b13a103ae034818d13ba1b54032877f13aa0b6c034806500ce27844e880eb178a14544e981a50d761bcc42189d7129e03fc03489dd00ca2d5403389e10c3630a41b4870f2036231c2b6889b040a1da20d2c9dd178a14544e986f916aa0c54381846508c644c48318719137a0c3c308861b0c06275c6148bf70b6a0da42108ee281d701a44e8806913ba01945aa805b08d2275c3078c2926a2233c3fb81a501d624720d2c06516aa183c614822700d227741b4805f0495046e08d89d6831b01a44ed8617139e01a402d860b12f9046e0c689d0815301a4054811b034906ce30589d700b627442348525139d06964ed860b13ae016c4e884690c2e273a08dc11b0416007c00a821101e1046e05480670982118c25d846102360d341a28419082e104c0768443143627344af85990dda144c4dd8a0f074a4aaa093c18b0acd046e08d80a906f211442618021034a09ac1e784c30042049c23541a5823602a41bc845107ca43ac235411b8236019c1d88a33088a02a41bc80150036007c0d2876b0ede06cc15386c28367130425d81b3281d069626182c105b24e5408dc067076228cc225801f2006430483740a980ca02a40ff820102361dfc03381a50429080617e821310a107fe054806500d22d540ff86a31e8107fe034811b00ca1dfc4ea820100ce01a415189e08153019408d877f00ce01a405489e113aa07fc151c5b120dd07fe032811b0efe01a405489d5054607fc47e42a380d202a4032811b0efe2754100c1d30402082447e420180d2253c4de871f126e2d2c39640a980ca046c3bf81d300ce130401080150036007c1518161034a08c4428922108320e540fe8663130e25540ac8923077e01dc4e1830f0e3e102435f80a9105615b49f98aab26c21a2c509822f13350696032877f054605840e984c1003e0804109821102b2242c478891111da069403b88fa834b03ec20c890b061e1c7c1d5840907060694415856d27e62aac9b0868b121208bc47b42a38546082c10988ee8547008400a801b003e24fc103922080ef01dc801415d88260db41e584508237019c03484c30042277451b841902360db40ae90eb024e11420aec06913ba019412682a310a1046e03489dd08d6081c48640778986008439783cd00eb48ec133406780d201943ab8075046201dc033877313ba046c0ae82a3842624320aec0650ee609340ae8413002a007c22a8457079e46220aec0650ee626dc38d86fb09861304010801f1392102c126845516560f944a2815d054625dc1ba93ab04d90a8e5a083a50dc20d6c16689a304560a8c22b841712b60e0c409882a85470c3419e837712524d1440782eb054641b2166c35b074a0c3420a8687275628a41bb822d12524d14407882720da0e0c151c0fd12b6282c2c481ca823701d4034806500ce1dcc4ee875700ee08c4261802106da046c9d5816b04d9093617e890c82d70db4209882082370db40328773098600840e982010416256c4a2811b1392104c1e5838d08a1046e38d83ab0e59) (q (ReplayFast.packedGroup 6 0x13ac3748d070da227cc38c8729137e0c3c20581b3139e07c417482f5132e260c115921f201107c603b89f10e02008c23284630dd21b4439489bf03e219843a4898305a20e6c7a141f180ee27c4380802308ca118c37486d10e5226fc18787190c1627a435386750c020b1a0d9c093096a005417e821308aa03641f483e70139066e0cd861913dd066e302809305f6008c03b89f1031a27a40cd89cf04260dd422a8cab08ae1a9c1a7874883371b5c03b89f100ca09040cd809305f6008c1b2877b0e1e27cc46388c926d2341c44d8811132e1bc411789ad11c63fe433a89830cc21a9a0c6c6ef05d5047e08f89fe8127024c480411f93de11a4510409380b608fc0c680930a46047c0d94093847e063417185170126047c179805b00ca241c15084690ef627ba049c18d0126118c23087232131047e179806503e2242c04986ef023d0b8e11f890b031a0b8c296423f85e6063428f85150a4208fc1b18365125108fe049823f06621bbc483433185e6242c03283310ef6183451043319216008c0498d070c1a289217cc6ef0de226ca11fc90b0046024c11f890d06620be4683433180ca0bcc3bd8910847f243437182f3031a024c38788c9102221aca0083af047e157449e432d88fa36da191c3150de21b42190c3ad12fd0bbe3c28064831b063403242eb88ca117c32e85da831b063417788fd05d62412186c6e513b50bbe04986e905de241217cc6f111f10bce0c688fc85df063447e80930efa242c08fc11f12210bae3c2890c85bf002471b42dd93a615c44f042db85b625ea125c96508a908f61de8a1484231ba46834201892e37020c6c90105ba024c100818d121619d404987230e06119423180230d0a1b4448486ef0dd21bc4483890d113a23e2100c91112160b7c482805b05ba0b8c4868369047a18342fc88ff1212080411688c7119e226c3fb824b092e017c2f388ed0cf20ddc10893ab11ed08f616f890500b6241c0d9823d11ee0bac617860312110bae11e88f705c6243416e80931146226c3fd88c71746085447a88ed05e60f9c575423d85c6243436c809305ce105440b823d11f223b430a888f0cfd0b8e02d860b0a3e06ca16fc05b00ca1de4486890b0c16185c0d942dd91e6242c307805b0c3606ca16dc2db0aea252a16dc56d0ae20a944b642d9892e12546cf42cd88ca118c18a90c6858348ac70d42a780123f2a152c46308c2042c289406980d201dc4ef406780ee019c51c42a38ae6283a082c5430209093601483b8847f1b64557423d86ee4e5a119c36b26fd08c6015846c844f13445bb421586d610fa102c37920ed080636c935083cb16b446b41d584ca1eaa0d2c4d70be9063620c905480ef1cd403b416b8026489206ec31501b904fe12d87d8827b09147dd41398a8615a2082c6cb0bc103ae54b91808163074c05840ab88ba4a42054ca672395024e487807781d601940d2807710a2024c17e80aa8127024c03281a500ee214411880eb0152130c0108455020a0c8c20f826a820b01940d280770157008400a801b003e24343bf9220812703ac03281a500ee08c420c88510152005400f82f323ea43ac32b40778156148408280eb0152019c00a801f012604f422a807702d604e203bc067015203ac03b8093125a041409e8b2b08aa06548fa83cd03ca252409f89cc812701dc0ca8105034a03ac054818d08aa07548fa8093079a079447688fb027e23ba0eac0a901d604140d2818d04021f5a0c6c2f905920bf4173890d11e623dc36a84f480ef04140d280eb015201dc0c6841905f20e6466581d505e60bf448688f311ea23e41dd907e83ab0e6422a8201079e4e720c6c105034a03ac0548067146e257c09e841708aa115c1cb836d063e26ea03bc10501d602a4033805b002a007c03b895f082e04f45a08457038e00248c580eb0152115c1a18455020a008c26184c1096a118c8fa83cf0e66486a09ec2fd122101de08280eb015204f403b8201273904f617e88f10d464fda082c0ab01d602a4033801b1466106428a82050df228240c682c9027a26d40b58ccb138e250c1cc830f0a42249c1b580fd027e25649fb858b0cea041404f90f9056e0bdc4d0897504560a9209fc1d5027e3aba09ec0ab027a1484493413d840a019c51980eb0152106410a8453072e04f210ac205031a03ac054837706da111c49389b517e62324408823d0776262ca01890a8417002406b40ed898600840fd40ab81da02ac102c1a5145d07ee1788266815703ac03381a501da28cc20c80a900d2119423086d513da063416481fb08a60e5c102897506d21c3c4638827041602ac4d0420b92160bc44c583d320be26d40b589c6840b03ac05480671466106403486d513da063416481fb08a6130c01082df197907ee232846106ee3a9c49387c7045608b44d08ffd144d0636075806714661064054845508ae0e5c1bb836d124e26d409ec20517e503b607580a900ce016c07682f90c1e0a82076c1a501d602a40fd80ed027a25dc0c686d520ee11541ab837706da0e5c48a820b12c504f609e89ef06d223fc17e839520ee1154100898306da0e5c4cb83d3135904f62fc84190e06008c02d8021003608541bb8519275641dc11f82c905fa0d54080890d0daa04f4113905727a9089e8418497120623c445e8900842b17e410a892906ce0934261802120ee) (ReplayFast.packedGroup 6 0x844037c10d0126130c26084b5004201bc9b482f50d4e03bc0cd81b3023e158a0d9c09305ea03bc5b8419b81260bd41f583db051d03be04983f119d101be086801b00de21bc1f8851f0e1501be086801b0126066c0d9806f00e2075c1f8801f002a1c0c391811b01dd075e39180930986119401084610eaa1bbc310828f1ffa0244136870b0732400a0d9c10d0336002404980d301221c0c391811b08d5066e03287030e46046c00d8093002a007c178830d031b148407a411f873245da086c4b5021a0b243528265058e1ac2086c01b098212ec08685250a36148408f869f21223eb42ca411f8126019418684190cc5043600f87030e46046c00a80f480db215c3c4405f89c632ea00dc1b300ea006c291801f03e21fba00dc01f00ea1ba4380806d22621ca4230819b003607c446c818d0126005408f805f07be172202fc19b08c2080446c81f1031a01d404986190c16180402f81fd03ea0a842ba81d680bf017c10c851d0495017e0e9809303ee0a941028923140a270c509896f1436017c1b386ff01fa0434187840b045a41aa102c4610b420b6c16e877d125a283c516805f0659047e03a819b0126130425d859903fa1724305811e803701d400a801b040a01e430c86130599081609b818c80db063403a819b01261184132821d018604dc1648023068e0d142618015003612ec03c86090d2601b20d9c1f100ea06cc374818d0e02066c049846508c611843918d0720c6046c1a28265043a4d5c16480c3026e15b42d88a6f040a0f9c85e4205804601940e984610432232c1028937123a26ac4de912913a508162178a09124e1c9c4da41f180ea06cc374818d0336024c00a801b08c2081c101820900ca07c4309860b00f2172410e8d0683e301940c680930412080c103807503661ba40cd8015003611840f88079043a341c08fc1d7023e25f20f8c0750dea066a0d9c069031a024c10385c2831b01d40498077031a019c034820505fa28c20c6c18d00ea024c2618021046a06cc1bc83508367063411a8075098612d418f81b303e219b418e41b3863e06cc0c6431f831a08d403a860b06460c7c3748d0717f621ba191c70111d22fec3a4431f863e019211ac06500ea024c1f89403046a1994305886f063f15742e4423581260fc4a0180750dd201940cd897d046a341c0d9c55d036508d611a82648403080424a849b1b7108061008fd8863b01d40cd81f111d21b220d9c06700ca066c04982a103ae1df4364897d07d22afa0d4c64700ca130400a82650366138c64581a918ba10dc49b816502c63d5c76e8c1485f71c04374846508c61b4439487490f1e11520c6c015003e03c403a84c1096a13ca08fc77d054101d608f80750126119422f806500ce1bbc0c68bf5047a084c0d9831d05ee0dd40d38455069e0bea18ec07500ca06345fa823d0126084c0d9811f00ca08f40498bf50426019c26184bb08c22a5c18e845505ca4a6c59e80ea863b1bbc232845f05f71d242ed41b386760d140d9418d823e01d40c6806685f30a6c179c02b24cd0bbe022827524a10a8e049801500ca08f417e80d901ae3fa422a423d847a28ca125c24b14360a8c4af424b849625542b88952849715d42bd8a04823f01d4033819b059a01d4150811f0126130c01082ef12fa0bf4032877903ae084c12542ef8ef6019210ec7cd04390bae1758497092a370a175cdbb09363f6a174c30d00c9046e2328463064501d608d8075059b1b240cd411b80ea1c0c08d8723058e0b3419d834504ca0b2417489b506be0bac4ed8451072e41f2175c11b00ea109c1638265068a1c8c032876d061a10dc2d88c8a85d301d451742e39ffa099a170c2e104cd05764288064823701dc51880758e06024c011811b08320bf403b82e3058e28d403a89b906da0574166907708a2272c38c81d303fa081c1cb895d0e5a251a03ac09300460b1c1ca84c300420ba4397807485d30c74049839500ee433c1fc907f12f10b8e08d807701260bf420c866305c624ac51a8a230b22232440882e915e226e2174c093072a0bf4261802102ba09aa171c09302360e54108c4c300424da4133411b8046066c08d80691a0e0b1c378811f12fa0844171831f135d0b8e0cd821106ca1b4c234909b05f1084637882e308d208444d742e385f208461d7855d127611a44a0411b8046046c16380688237046c011819b0422075c0328741058f1bbc6834211804601943a087851a0e1bbc08f41f1804608420cdc9ed004607c40cd82c705c60846108806885c7066c0f889cf13ce0bbc4f742c7939e279c4f9877d00c907c60cd809303e203b416384190cc627b40118d070dd214c2163c0ed03e2066c4f3846508c627cc4f6802300ca1de44f7870106f21ba430086d10e520b1c1f1926c858f26fc2618021135a25844f589f30126008400a801b003e42b492d8bab132e2dbc1d186791eb908fe04e8cec81db03b404941fb85ca07ea076c2e501da024a0cdc19b13d907c603b89f08367099416484568337066c4b481b313de0da4049806500ee27c40c689e90dae1c3c46787f703e208fc33086a70c4a1a144f9877b139e0f9c806423f93de25a44c18ba3132e1a1c31241f181260ba417a89970e8a260a0d9c9690126008c232801508c6006c38085230c16145c4f18077123e01e44f489e50dc627c41b380fd0dfe)))) (q (q (ReplayFast.packedGroup 6 0x90412d825305a64b0c148807701690c8626d82d8858712a4098920324790a9616182a4802b0054660431f802a41ca18ec0150aa5041e00a8106861b00543674307802a16a217dc01524c50ba600a911285c700541c442e1802a0f0216ec01525950b6e00a8ac885b3005489242cd802a408a163c0150e490a8e00a935484bb0054972422f802a40c205cc015098d018603080b9095635da05cc25d01720a8c11742a580d64b0c22742a39f663c02130c7530541097678480b904ba09843a98f0105430a841379162854321a442f814c8533096497b41cf802a1a7c31a84cf0b52073c65086bd0bd24f3c2dd425d845e097479280611af6320403586a50c7603ae13f80ea84bb018405c8d771dfe4c640b3825c84db005453140b9817237f2075c259095a418400c804d04ce464415480eb0e2e46ba130c4951e0108be05c8efd1bfa08bc7804247803a037c626422f89e2458a05cd0410172032c11740b981723bf20fac29b26b502e605c80d7095607d211cc73b0b42155c32a41f59e06005426880b901ae00b40358239048e09b4640864126aa07d40be854721b2098439f8a91002a00b40be90d90a8e098439f920d08b20e4400b914f057507d679180451d5e489c808885d03ea139a136c0150172035c11c824709a219049aa80451e0e053442e9011244e09763ea8eae849716844624247817239a211fc02d02ee4a5211cc0b9047108f6398826a847339a47858f01046b203481341a789be069a05cc0b9208108be0308d76845316f440140b980c202f46bb4051856e137c05c90f900324f24320826d00a21a8c7fb84e104520c1c39781bf209108762ee91c0842718ec6084211802a18d426985a90d3e137c53181cf194217a4568938521d108363828c34813350a400784df01821a8c3fc809909724efa104c6350d4a137c90a93bf0bd2073a102c01d0f4903f673985a11ced018607e8dfd1e0631b46348061059208147348207804e1912102c0611e06063478586a309be1fd463540fda5a603f20f9cc6b045e12645998ce306ce40ea0d1d2c30a9903f60f980611e063c24780802918da31a41648499232e31ac5d690a91666219442e8861045a17042df885710961e9c3f49387049a3c34275836701fa091c3f9889b20ae1e7c45688950eb21cdc3c3419b89322eb4854814d18d62ccc2da86e310c208b43d3933f06ce0932030cefd1e06066c0308dfc83371264013819a80c33c0c03092d30345080e29b882283f714a430b852a83eb168479440619dfa01840fa80271bf907d678180610932066c6fe40619e064c140fa849918d6191c599824303f631ac2ef8499232e21744259387007e21843d3806101fa2ccc122824310ca22d437e8c691e02075c5d690a909fa1b8c56c85c51e1a22448e2829920d907ee3238f0103ef2eb485486e3113d068e0fb81f50cea2ccc24c8f010012068c73441f7a32e21748088f011e1600248138e6883e300a40f841f383e607d60148f0083e73c04781864703e312640a68b33175a42a4635885d10c21b8c2da884b0f4e17149c3824d113203f41b38dfa83af126419941cf802a18d426f84cf214648ba0d9c49b175906a61848bac834f005426691250a8a150c8e38802833713c439e418d807a3c0a0aec0c31749056627893e68213063c5d785470211047e140903c823b00247474109802a038401981590dce073c130810882370b647cc849b1b3904363168b1e81df0fb49fc40eda6564d3205dd323267502762a3943c812f29a452283a314c9024e1b7930a80ef447c06a4075802a45bc96e876c80e3058c90e900080df01549b584d905223294248406982d209dc0454067954e4f6a02dc7070a4d005600a805a803701148fb4015803600540344065a6ee4c942404021876e20fa00fc02904710056213801b0126007c20c8065002a03b40108213034e115403b836d1d4e0e5c51a907f1371008600a801b00ca057200ac01f0126130c01081fb0832024c85e86630029019600f801b01260e5417e807700ca182c30b80ba80cb01dc00d84c3096a01d451a861b0c1a19c4353868b12f228044d2898f0db22e6200fc01b00cd005600a801f21e5006e00d806f012e01c404e806480e301c41f48093040e03b422a407180e2025c037801b002a007c032823d0a4a03c2038c01b0c2e0434077809700de024c25a801500ca047403882fd047d0436086801b01de025c0378065023a12b4151410d8036185c077809700de043403281a905f61722086c09700de08f403240ef812e01bc00d809300ca23841068525023902762e486170239025e00f855d003614843f7407187ce500a037c72300de1c0c08d801b002a007c0c6406f81de01bc08687030e46046c00d8093096a005408f80710c3a025c1648009223a035c04e81d3040607cc3f040978336005403787030e46046c00d811f012601c408684b503ae00247a1911d01ae097404e8171012e2d340d941d78126130c01082e083670e844de83211351066e00d811f0c3a024c03880ef00de04340cd82f705d1066e04984b5002a002488e80d7030e027208fc06f021a006c04980150366047c3748d0704ca4fd416484ad2239047e037810d023e03bc2618465004211840cd41b380de043408f80ef09861194010846110de066e1718620823f119422f858481df) (ReplayFast.packedGroup 6 0x18d434f840b1ed612ac63e856d0b42100c61c407987e212ac7a2841902860fc425591e10c8e027c108847b00f20c8c06a8f650a8216b47b585a7086e2974535828f07ce43c203cc14308320fc425685b3026e1ea432384ab042232bc7b28641106204fc54f87ad2022102497e819500f110660a183f109563d14022847b23ee0c8c2b684ab0c82100c68d84158b423daa0a1c14307e1102e26785b30ea6062c916866884cf07f452c4143842212ac70940799062136c2a086410b6604dc2569007281e1a2c8a7814304ce00640098078828720c4320828f03164bfc22483cd27be050a204c4db008a404442580a325fa0a440ca869723d246a209fc5b3026e12b4012837b14b2037c09f8346880f168471f4403804a0dec0c291bb05da0074197838c87ff09b47b243f187fe0fc4200d1bd1e890fc68de83f11b19056e0ba815b22b50ffe23d80630422027c1fcc0d30b550fd61478a5e87e3009c24c8b31232e1cf442e82cb27690fb6268920125b10fae3b38698843f16cc10f43e98bda3a421f2c0bf27f5084e31d85110425061e0c391a68423455c108803322160f6a1f0c73523750f7e17683ed23750f6e268803321ea0f5a108c47b04210f5e1e281d194b202560e8809487a70a1431d816b18210f3e156915d20061a52198c03324e206041984073a08e4d4c0b0826f00e507c60e981f08797495c12d87de873f152c05c41f3805200fc24c84e526b62eb485481f310ba1e4c46242d985b231aa1b5c4dd21a10cde26e839e80e7219c3f688651016137c039433380520cda16cc02909322ccc11681f680cb137c16c406386460844032806306e9073e26f81ce80c70ccc03185a71c3d018e32384950cea4ddc42e884b00c6375c02292e7118a4e6470c819509f6150426d85ad0b29018e9bb88610f4e2174425885f108a1a440048d410592018a199c06b0665073e31a869f277e073a199c4951c36302431a869f1c3e169c9bb885d039e0cca032c211064601941b58375a37a384a1b5c49506d6139442e901120024bf40ca83bc86d7191c70e83751bad0196032821106d646f471d436b842201941b543b9a31e08ba032c06504220ee419143c1a8aa37b21ded4551bd50ee61dc8e1a87770bd458743b9808a12549738e19092a027c70e82350b5a383c70f86a50b4e29ec5c484ad01a10ec63a9801503222b3a1d6c547045d0196191821100c90eae2d385a31ca90e8e31d82830f450e869998ddc873f16b42a090ff099e0e6608280b880cb386c70e8dd705d2386470d806506d74ccc70940658b460534032885d1a82214c3ea8deb22fa387a082c4cf06ca0412108c21106d50e0e0f48d8c842308441c1809f00d600cc820818f175e0e6414380d7095a04c4091836f186e03bc28983a7159e14b41cdc7010c321824845914e8733063c8208033013e134496f838d895a04c409180f3186e144c936852c84230c8c1c68210872b4bd4a14438d871a4b4c73e83951eca168c0199041228a455c0608d8d1d7a3d148cb88670fda502487a8f52872b137c268854105b10e3624a838d008a4b9c1c1809f02123b0c0cb835f11890e3624a8647006641045d7915922ae49cc7418e5d0b46506443387ed04fa43d473c94091cf50db681781ea84230844191838d072a4c7c1b684ab1ecd0e568ac8045064612549738f7f22b22ebc0c790410066027c45280d70262048c61b93010a2612b4296438da2b22ebc820809f00ba035c1458499008a4b9c7bf438389a21904151421180d64b4c1c683831cfa32cc10841d78052075a1c6d2d32082063c5d78395071a0d5c25681310c6a1a7c828836f178e03ca1cac28b01823a121c6c06b0416035c31a869f0422137c9df4389846a18b424a84e510ca22d4472802928ae16e21b5c36b07120c8c1c6839501020e621cac04525a645648fb8fd0871b0e541c64399975e09bc0c7862d09a211749a7859f09ce217c85b80ab0a661d721cad2d31cfa0e548a28d8c872b18b422e919710ba45648ab8f6523d63af21c6d2d31ed10e261b58323092a0e24040804525ce0e3431684e510be217485b80ab2022212c8008b43273213bc27f88750a7e1c7495f8650871b125402292e722b23e021c4c4950c8e11741c4862d09ca2174820915922ae49cc74191eb1cb90e26323919b1d0d0dae98f836b07050a06140862887074b4c7b3436b86d60c8c24a804525ce51da1c0c0d720810dd601e800886d74c7c1b5436f831e478a1b6d2d31b610dae7428f8525a600f40048f6686730ce47a884311e850d4e2d38d64838f0d4c1a781c70b2d0da62d385a31fe50d963a692ce820b041492743618ea60a348818193004a23521afc5a70b463e0a032c03f093200a49bb806510be2174422884b155a11b423f86e325510d767b4803d1cf9057e88a815e83d339f40628f4480e700b405e80492292445c148819505a601cc0f4435b9eca1a4474143599cba1a4475e43579d0a1a447b34351856e08321a5cac31ac507be26d93c121fd018e24a803f005207bca26806320b211b21a3c01126290a9626d82c705490d161458098867f16f419dc4d30c7640b219cc42d24990a9626d93bf205202e2129c049095a5034460825305490cce6eb804525ce2b1426d8e18854b01ac08782a48663035c912432da6763d42191c0611e0501de26e804900d6)) (q (ReplayFast.packedGroup 6 0x138466281330a79075601b81d482674dbc943408f8266023c98f80031bc230540e7408f8006023c099931f1c49023e267808f013e0aec168817d05b2035c93742d98d3e000c2d9817d22d20cec65f922c85a304cc16842bb8faa023e04f84cf0266000c31a869f04da023c15d826f0fe214443a38e170426323c81542bb84da000c7bb809f026609b431a869f05b20aea1c1c18904250b6616882d906bb0a3428842d9813e133c1eb4213899e0a14938801304250b460018e16811f1a7c001863500f2023c13785111eae3c147bb8ec11efa05942d28af2811f04cc03c800308f60b4404f8f311dde39240cb802d2206023a168c09f00f20aee0e4800303fe0aea047c1c904c211545258ad501aa023c048838c85771a7c31a8ce504c211545258ad5050a03520ffc19d03fd099625e88810d3104ce099807904c90a9676092271eed0a86267856084cb0aec15082a50266133c001863509563a7402284ab1e423f341518fc904ca1efc3f587d514b63b7a15dc1330542191c2558931039d0a86015813300060a8478281cf1d024a043ea8ec0854b000c7a4413380063d240018d91054a125c26780030c6a191c33a869f02e63d5c13893e70266429485587ad04861b8c425889f15450a9600193331ec50a86323805e84cb3c849468fc884c33d5c19c91511e25092e3ea8ed6846b09d485f421184de16f4a1c4209832a0f02103c639073d01d684580750d2507de6ee92591c7107ce6a780c51bcd07c62558e208337059c7ac40679b52031474c4063899e474c1eb401b855a45741529348800707cc108801b0336387426d800308f6018c0f894231bae12642a085af00cd066e108801b000611ec03181f103e6081ca118dd700520b241c4819a83e7000c108801b03ee081c0f882091bae300c60382c903e507de108801b0412375c0fb8e188413084400d847b00c6000c164864f181248cc70e8e1903e21264103802908ba16cc0548deb010614e4667819a840f084400d83748407133c1e241f783e2020424c845d18d6465c42e90111096405c97e93870cee15cc2bb8b4883e311ec00d8063000608448db8d4083571a94059c27f0165006e00182c900363ecc015819b0006006c24a800d1f6638c416482651b2a06ac01e82091b2d06ae001801b092a008400640eba1023d6a00dc003035646f40e9806b003612643b0835d1cfa08247b380eb1eca4e2489c8ebc81d7009c2d1888b21862b1c75e401b9b1a0b241c18cb303a601ac23d801b1ece1a940f88f6504da041407541f1967e1eec3e987d51d7a058c5b292808037363412c801b1eca15042d681f100d23d4c31890f083e31ebc42f933b1ed5006e164801b070506ae8de800308f60c8c0d58cb1195a000c16481f1040e36320f8d1b7000506ae164847b064639f41c191a504de06ac7b386a5016506ae06381ab1f79075e24286968357112ca2e8ec4829b0964352827f055a48dc8ae83010032004c20982ba816f02ec75240b3818e0c4c79682ab00320c1405b80b30896093c0d5926082830ee4a1c4135a6763f4a010c0c70b55000e10880210006383a08cc7c90231000e01080030282053473c931908f604d47a18f5102d2059c1918eb9209e51547a58195049505360a08021000611ec09a8f43263205a40b387090645050600180211e9a002473c91631a2e09bc98c804500fe125422e9283029a4d6c324885f10ba0a4440f9011081e4bf40a08eb8826b12541304021800600840eb8211026a3504323847b03e2018a0ebc021000608440048dd7042208d470e847b00c612540a6885d10964e6427d901125fa065402282112352386491383bc826b11ec03c8062804304d4010800322c609c4137849500564c0c98c928305b205842de8d8b197236520a1c50b0a5104d60108003092a050c26782a10ea6458c941826f04e216f409a8f5c82871254015930308ce0d5c24a814d10ba404442590170ad60a4c0fb4079895a02aa010c003092a00ac9818235029a1cf41378271004201dc0a3885d1096125401590a925061b8c2de931902c201fc22e8cb91b1632a4635938703ae177c101407780123a12010c003046a1254015930308ce1cf41ab814d10ca215c94185bd26320584138826f0cea11ec1508cb90e6a2b9473d82e928723d6484885a10eb6425c3c4832305a2030c52b861b14ed000e8de8f45028601e48de8cb3195e084423d80031ece00846c684ad00ee1f5475e80ab0646058c04583b118f902ae3ea84cf179611bc1eb40779ed232bc23d87ad0f5e404442f902709ce39f403b83370646168c7b24077a4b210547b24021996632bc1088499004e468439e816118fa1d4c567801480073da4659821108f6191c8f083e70042363473e84ad009202ac19180031eca1f54a06835900ee40e49d040ab88de39f2010c62d04ea01fc02290270536494c3dd87c1166e29343d790b70156202c273808b19f61c8416a914b0eea1b7401042538f463d0a03cd1bd028601e47a2821108f639f41ff832307e201ac0e78cb31ece000c129835a8007168c9c08d1b10be000c3e9856f08071f541ac43ffa4aa0fc66c68caf07ce073c7b343e78932009c981414384220dd209fc4090f5901e61f8814300f204fc25583ff1ecd04fe022847b027e47dc191413f89c612b4255821108f604dc2d987a91ece) (q (ReplayFast.packedGroup 6 0x2cc78c9335187205a4137840b1e8502ce01585a1003602cc273933510be21740b0816902c61ebc80893e704de40d474c8edb28661f5409441739e4e3a8c27391f7033a315c000816918723ed40aec26f081504a66b18da901ff0f040b492cc8187035453d40b389ee0c8c54d8d84811f023c7bb84511126023c05983831c3102ce04784511a0a3d64059842f04e23d9401593e70f6a202c16b82d504820a4439e93a7092603fc061815d14da07e403d40ff8926191c271820117da18ec26c8b5d18b6141c17181d881673d6432384e302e603fc05980c519d604a2059c0b31b4103fe24d84e510be03fc3d7816723bd05ce0598f9281ff02cc768408f88c603fc047801b1a0a3d5c0b98f57085e1d6c5c18267150106d6848833d20a60e920b9c76f24322aac3b49091067a1aec19583a481ff023c2308f48811f118c3ad84510036168404781730ede48643b49329069a0ff40da86cb0e3242cc28985b301fd085626c80550b421d6c432885d15fa22d442985dd238a1244257839e81ff113c5ab8b2d15ce2e542178433061e0a5437f80ff0f2d05ce11984630b421d6c2288215077e1d6c2d08ba102e611c60018d8e82e705cc27342158052126c10a90a88467114400d82330ede4ca40da90b308df000c7b0423388c611442d0875b1742000c27381731ec108560e98ba1171a148428f851515262ea45cd821511a208ca235c0031f1d05ce57e85dd02e511a60618468877f030c540408f877e1144230808f1c1d0efe23185a10eb6114400d8d05077e02cc6c480c31d6a11a63b79329036a2e921dfc02709ce4cd442f88650f5e215c044826f08d23d0c1d9c3bf07661e22234c0c715022aac994830488c7006c7bd846308a2006c6828f690b4211a40478e1c88d3139c42f87af27ce096e1388f5c8253030c3ef81850252096c68c925d02b9119624d90c488c7006c7a7846181661142047c0bf011d117e138845e833f067c8f8433f8052126c19f8bac88bf45b49f344519a0a018a227cba115562dd2224ccc300c511169d79106828309fc0a0406d89ce4cd461c8865077e0ecc036444384d23dca21fd3ff111216da21dcb7b08d22daa03cc07908761e143be8ba8887701e45c1877916fd03e625080f903cd0fae2838488858b137c16283ea884714142114439977a1d7a132c4c504c90cce24d833280a32d8402843f189420fc2214c3690d5d108e26e90de811f2fbc047423d898a08f2210c49b17d5107e2a4850e82e713640b94365899e0d92030c47b00c10f461e8936e88331c1c2c640dd89b6037220ac4cf22f1103e37f882280170204005413d8dae04f2205c19120690ffe2508ca687f709c42e543f1968e22aa00acc4b00290f9e24f847087bb020496043d7a0de106c34a43d386463caa1e3cf990b423e6a1d2c42f039d041e083851285bb013c2519066808f07fc0238e70854b0a9474f8f23032e3b82152c1ff1cde06647314237846e2e72136ca7d15021dcc53f41e795164bec1aa41cf969e2cec1d28b8080bf069402f41339f9a4f9c72740f98e0e0f1a03ccba1173a1dec5ba405f87f62a2c89f401b8036414402f80f9003601e419840f981f204ca0bbc03b25cd03e600d828b01f105ce02a8c5b0a2a124207cc03302ee436a02fcc45003701e400d81731eda385c6c884d7004e03e476081e71d0200ec02f875304da0f4c65f808d27063d8c0e7822e84db1eb480882dd0549017e03c81731b22079c740803b00be385c7a4801b1eda03e476080271eae32143d6901104da0a921e9c16317963c121e7c42526ad079e0b9801b03cd017e0b98cbf00363db4323805f0d4245c415a83888787006497642db807212420e7c26f189e33320b9c079003618d432384e305b638546c7869f039e05cc9998f6082e7009c267849b09ee05cc156873c80c716cc03143c1833a05a416c42db89ae18d434f85ef21d2422c16d43bd89f615fa1d8c58f09210e7e27d857c87134bb402b8388871b17448d6438995163fdc38b877080f34de41c480790036344c0e740b597f202d21c4c0790c8e138c0e74079a6f201e21a2c7e70fca1f4c808904484d3013c95e4079803601e47b6414d96164a3a03cc01b1cfe053401685d909a601e4191801b0c6a09b47a38f6f033a168c0cf80a505220a1493882690fe205841ee8f5522821fac43184e68123024454a414d803601e4191864709c61a7c31a8e15029a33949518f6100560ab42148f748677169c2d18fe2860f39ec1388e7885a306842bf42bba2ba400c27042ad9e8e09c47aa417191724f62047c4d3050a023c0b8809a811f134c1e9401b8036414400d808f059207541a285d9055a2e1409942a3864a13e200dc08f0c6a1a841e1801a829b1a8412c84ad152e053200dc003099e0aec2a3830705a237840228635054639247ab808f0d42006c702928d033a1efc3f58e4f0b4a10c416c81ed02c204446e2945516164c2c07942d98b4a339a168c2bb05a24ccc2678547060e000c621808f0592075474e800d092e05346ae42d1855a000c7ab82d102d23c12168c08f241601141568635099e0a8c0018f771ec63c140158bb0855b0aec00dc08f059207542a381751606133c3508635055a09fca1c9237157a2c742e985cd04460e4400d87050bfe0d5422683008577023c099c6a1055a09fc1e7915d2006) (ReplayFast.packedGroup 6 0x2ae454c855d28c906d613f81b4842b13ec2ee848e836b006c6828f5704221d6c21884cf0b4a2ae45bc8215046e06d46f042378b4a05a40bd8aca842b011c0e48ae8842310c42d28e4d02d24e0c3d987eb19f206540cc94551de5078e29c819903c5080662f8ee905c612842ea41b5833a0534574417380ce3d8a094c4a116b902f65c1876f24324d1c0da40b3811e3c14033c08f003601ac03382c90166134c05e843702521d6c0b9835d02724d1c1a1834f08ae2e0a0b9c45502e504a603380bd000602cc16485a1011e01ac00d8129039e080409c938110ce1fb41088fb9281250bc776421189b2134c31d8285063a19ba100cbbd1a39073e108815c8253019c05e843701660b242d0808f00360a3422a8a6d01ae00b49c088670fda0db40cc819d0212399a05ec5a1011e0c8c05e8215017a1d6c04783230166019c16485a100d6006c094828d039e10bc736829b178635e425181f389ce076e432885d116a214c34041cf85921154269817397060a1455c41298592023c00d8e6f19020a6c09c84551dce2e0c9948b28817b023c0598067059201ac00d8f27192e04a409c84551e3e10bc53680bd067e3612094c01b192e134c16485a100d604e422a8f1f085e2dd453680d7005a18ec14292710187157433740b380ce0b242d0808f003602cc21b8003018604a49c0885f10ca1ebc42b817303f2425c39a8e15099e4f9c9c1826f02c23e820b9d38110ce1fb442f87af059210dc0618003099e168400d81731c8a13640e78d0508aa38cc536940901b237e4251854716ba2d8c05c851708764d1c32c8bbe839f113c0ae8b750eae1d4c43682371bf20de40cc8457082e2b9a0b9d3e71a0a096a094c08f00ce0b2400d80b3086e030c7b48003270207e47b040c38b42006c06180d514da2d0422a8aab087a1d4c1368a8114a2145c2bd8a788167168419180b30252056410a8e0a82b34e4c0ac41298646168410a8f2681670b242d080d50166139c42f87af02b2382c6ea875b05362a049948a608167380c7378f2709e20a6c52684e680cf023c03380b3263e006c7158dff0eb604a40b985a10006139c0fc8e2282e737fc6ec80d502e502ce0ed8ac303b602cc2678067011e006c1008cc903e61d6c01e824b0862093c133876f24324d1c5559091067a414c0e742679706500c540424f811e019c05981db040233240f9803d0496006c2678ab90eb610c45c180c50b42139c540885f10ca07e417b82e5108a215c6a38af5165e2ab43c4878b04561b7c3f4424b8b42085471742018036099c70541db8e1a019c047801b03b63414127827f0401073e21881ce825316840944201899e1d6c2d0801b1572139c43288570402376c21890a10f1108063ad819d0402092c2188c0a849f09fc00d81db1a0a38042678ab90eb616845d08b1b18023754191806b09ce219442e885710a60ecc2db8ad31d5e15742a7866b049e0b8a0edc5a11c16379c27391f7033a219c01d87ed1a9e3324719843105b207b40b08165022237e401790a68167019c2d0808f00d6006c0ed875b061238847878cdb061e02cc09c845506722e0c90c93f715be48340cc8eca861f3c3c00d8e8b033a0a3422a833902ba2b7c9fb824a851b1b040c9828d2772035a184c01b011e019c0ed8309007a2b0c2d082151c690c2600d808f00ce076c386875b0b423774701819d1a0a38b4218844f04962aac145d3f715bd092e576814d170504e6267835d0ea6064c14684bf02720b8c33541f3813e133c00d81f306120cca108c4cf0d8d076e71e870d1f2d057622a833916e902ce2d080b31c423c3c7cb84d30eb62e842278ab9051a0ce2059c5a102ba02cc3ad81299742113c3b7921915561da48488431085610945ab8719173e04a457340b3816638f20aecf271c061d6c269828b15722e82094c19903b642d40018a8f1056147443b8b95117a2e4a059c0c114f5019e2d0808f003602cc094802b00ce084413380bb02ba139a119c26f27cd08460158f1909ce4cd40aec85f02d21ebc7a1815d27cd019e015809f0b42006c0628067007a099c05d84e703b205a40fc82111b49085627381f989b201543ad85a10495019e01581f903b24cd40b48067042330ec19941f98056361424d846504222eb2094c0b30b42006c0948f970eb6000c2738f8f10ba015426c823282531684047801b018a04a43ad803d04ce139c42f885d0f5e214c664830f00aa136410a81f915f90c3e7d88dab02d2477a133c75b0b420c8c02a84d909ce092e42e8233842a2bf442981f98522177485993ad092104a67938db3004e4cd40b48cc91f6902ce26780850b42023c00d80b30eb604a40a3802b03f24c5c05d84e702d2217c3d793e704de2ae454080d501a2076410087d51cc108062d084e710ba214c80880030eb647dc0ce8b4300862bb405285810b062c2c947829f0a6a1bfc2808b8310fa10d441241f980561d6c26780850b42006c0fc80d5150230e41378ab883f316840ec832300561d6c2d0806b09ce4cd442f886510ba1ebc42b885327ce09bc1d98e6d03f216dc2a78eae83f331e464a82e3213e1d1c12741d9851200ac99a8161206904a60478129016505ce0ce908e825316840478d051e02139c42e88672022214c3f681291d2a05a416c819528aa0a92094d4330b6e0f041258da28167168400d81730056))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc492c8f511fda3f7c7278eab04ea12ac09f8132867f19049f5912c86530ca4079432b8006391218ec075063a128c055431d9efa0c460018f74861f34d404542f79f4a168c1f482f71f290c360018f4680eb01d47a8417782ee3762184c85d2022362444594330d6a397a17bc19d25590b960018e2285bb1c1424742c189be01542f790b309221a5421293ec8083202c45a901100810a965de8d00846f022c11b81630ffa3b5a11bce030ffa3c6a03ac075046d0a8613a8e1284c70b041fa425f8052101203ac0751f0d02566aa81991aa501d612f80951efa098c00184d11eea01d46cc8bc31f110a369ff8ec684c700241318e88851709cc55a82410961098e7be8003012a03247c18f0d0b4603b47ba93791f1102567be8f8300120254131828b1bd23e0c7be809504c60a2c6a88e0d007647da145c2750056346c9d385a31b0d098e7be8009012a000c7c1828b1c1a391c6f485a301da098a145c2750056022468d87b50f5a168c07e880b116a40441918c99193a01049bc8428812b025412fc0091d1107f60018dde812b3df47c18009012a06b688e85aa812b06b41468095072e017409b8f110516297c5438ad703fa2c1c1b181d32376045c1e7879904be2c6a145c095026e03be07791ba812b0a3c9e1828b012a2b5a145c1a11d9106b60d6828a851b09d470f41ad835a05d42a38b0314ce000c419801119aa3dd48a782dc851705d414793c3153a297c1458ad703fa2c1c7af83b7073a0ebc58c8b01219a2be2145c1950c5e41bc58d85750b662c52144c62b10b503b607684e684db00e48c14267866a4de475140ff88b603fc9a64263a6f2396a11bc2371ed5093e06a82688017093c005425f907a4d8a11bcf8725a608da12dc80323561592127d0370af24bca125c0031c2908de2558e1f1efa000c7ba8f7d1b32127413a812b004e1ed468d88a90b3e13249048c33001e016c2de92ed256e195469b873507ce1582116c18321d9084e13a8e168423065c8a9420184c6097c32680b883c712842f787710c3e09042de842083b306d474141cf80063dba0dac38504820a6c13a87b70b7a188c2ee88b7070d01d62f784d70c8201d20d9c29b070d066e7b2817d8936364a0aed14d26e9010613a862d05361edc1c29025206e409c979914b0cfa08b457080410822484a0a4d2f301ff1f0c1ee40c38e0a1c0430f40b3a666011a033cb190ee62c5a023c0471eee03fc059808f017a019c2d381cf285e134c31d82850186084a05ec0b3008e023c05e8f311c923e8c6828f5907f609047988fa3086e115453680d9288a035205ec0b3008e023c05e800302ba151c6828f5908aa0ce40a4814b14da390495780d482bb011c05980bd0006169c0478d051eb2115419c815d14da03547b2814b1bea39040b284d915661554117414b82d204e205ec08f00d602cc023801b1c0e3c547918c91064613c40ac859f099e34147ac8455085e29b458380bd01aa1d5c3ba84d91fea01e45c085eb0bf6196c91740b38e1a011c7bb8047016603fc6338f590292052c0b0816901c23714a2a81950b7a3d6421885a72676219c3f681ed022205cc6a5802f01e105ce01481b28297011c07f80b318ce3d640a481391836133c16481d5000639042a7863b04fe2e44a1c41498862169c71c933b10ce1fb40a440ff808e023c78340b385920754023808f016634147ac80ff029605a40b28df482973d6421881391bea05346f180c51a9609fc0a5414d8b4e065c23a933a8297306c014849b00062eb472085bd15ee475464a4139805602ea07fc4310b4e38e43fe80bb2676009c4338daf0fda03141528cf88167381c79183231d5e02cc2cf80ff1eb2059c9c187af10be139424d8a9b1b0103fe2678753051231542b040b3805607640cd9334815f2a6c1914047a63e011a04dc285011b05f42a384cf2772026c86e80d708b202bc18640678ea60c4409c870101fd011e0b98047099e02cc2d28067011e006c0a6875b011a34147ab8455067202f47128f5702d20ce422a8547003606d40a5845502f62ada0dac01b036903fe1a1834f0e06115c5df408d811e019c059804702e605343ad85a50036341422a8339011a37cc0cc844f05162e0a046c067011e02cc0238173029a078c6828eb306723d5c137875b0b4a006c01580ff011a1eb44298ff11d9e399491883fb01b20904a2241e3829a1d6c267801b1572341422a83391705053600d814d1c9906d65bc90910541053600d8fa7029a3bcc21b85a5036a09bc9f387b30fd6319c7ab8149829233e20dac43718ce3d5c22a8271160d053652d907b1609052e90c934726524fdc93a40478e1a023c03380b302e6011c0a5801b1a0a3d5c108803d0a8e08bc26c8f6c829709fc6828eb300363d5c108803d0eb610c426785a5157205340da8df30a7206642c082371106502c3e98ab7161a052c2ae83a9170d06d601e875b1a0a3d5c218845b059207542d2801b00fe06d42678ab90332078c11b862b281619bc2ae8ab6836b317c77484d900aa128424582010a0e32520a6c01b15722de4a058ae9033204ec774404780ce02cc0b9808f04fe06d4023801b1a0a3d5c108875b0862133c55c824b1bc206743ea80d114e2053452a424b80363d5c108875b02d21f540bd80d1148d011e00d8d051eae08443ad8eb3008e072413f8237899e) (ReplayFast.packedGroup 6 0xd7c191436d800643547114225815208921a7c18b22310b7e9998f9c844b000c0ea80111e8d02a68de80a91b19081e84a8dca83b334ec16f8d4e8153483c05491bd03b1071626480b78a8e0192054c1d5237a02a405b415589b204ec1898155045d06be26784d903ca097410381c50ed505b65508f5a8153000c01080a91f8a0c8c0588fc30d4a0cdc0b640a9815200840d78f27004e4bac7e8888b0b463b9499a816915423ed20d7c1af00060a9426c81418d4a05020d7c0a900424bac0d78f251f9e0c747ea41af82760654013862d01623c8c2508b5d09f606bc78d8aa11d5e14e42bf8f28835f09dc877873b1e5105b605e8fc6815338f40548e03016238ec01e81af1c6902a60d58e3d1c76031c60782170b6638e40548def0a7205b424984991c6a4dac7fa8b5d052238fc2ee84fb0eb61684458416d842e38e429c80831c7a05b471a845d080e519a0b6c2171c72031c71e8c4926d612842268717265238fc3ad816c816f46f40ea8e13044a02dc10dc0031d463f14793821b263605a40b18fb50d6a3b9210dc195033a07947e840b79c2602dc10d8027065f000c74d84a11cde0c0c74f90690d6a398a10dc0b70436384a082c5ad21fe041210dc21b1e02124c01d91f71eca11bc181d2e906da164a12ec5ad16a1086e013873d09ca0de442e886118fe31ec99840b79c26009c05b8e1301a2086c01d825d06063c6c5ac8cf5099e47dc7ac854109aa0e62181c6a51e0205a48ef87ad20224394148827f060631441828257069d0976352837914ea1284191421b804e086c05bce6f1d2a05a405b421b9ea600ec001821b04ee3f0c792816923ee4c6c7e7819503c9086e88387b50f5a22a4808803b0142065412e81e504363c94a198fce8437086c79494331fa509760018fc304363f1a112c1d5237a0894352825d017a3daa112c2251cf902ae3d7885f0156139a112c2251c25079e0f383fe84bb11bc65983fe844b3d9c2d9812d27a246ec0c2932d05da0974249820f19ee11bc1ff81d10ea20894197425d84ba009c39e84e504ee21744308cf319de4cc20d7c6a528e206ba1cec0031c8501be5ae849318ca01ba1c8c1d509b22ef41f39375093e2d741c2cc330a0e175c8a643838d360ae21bcc83b09c90db600b883284bb112c59c401189aa127c66f849f0992135412e847327fa004420f91c686c751c46f2435f8b66000c25391dd00b616f42e785d7057246145db82771ea90ae615c910686bb13248ee913b0ad10b7638382dc869f104c229434386be3c342d08f06867f0eac70385a11c190c760fc933a862338ac0fc8e2685f3000c6de42f39d5e02c46b942df9a9a02c469f409583fe0252102c16f040a420215ac63b0ded081625e8cde83cf1c145a941b9893e135435685090b62337c02c820503724dc40f342a780324c82109c0031ee508162d886ad239e003c96841f3a86e07ca0fbc4d900aa143428480b4819b033464141f389ae076c2508cde83b71a8c2f784d725da0e2400b82b507ae422c34a84c51511076665a846e839b0adc859805509be1a8c2f783b10d2906d62d891ce835f011c71f417584e209d47ad40ab8b423a92047c4ad035e02ac047409d8b6605d404e41af835e19042d981151d2e0bb400e832e835f032400d828f0c8200bc3ea837b040a46ea0adc5a103e504fe13a8041011104de80992f2811f1a9c047413384e21cf2020c7b500821eb2056c2711479023e05692a3011d03be2d781af0c5e0e440ad408f826602b4101808e815b12ac06480ad1e9a02b47a280ad1c1e03bc09980ad000600ac09b8c39266a09bc68b81611e8e4bc49bc926b1e9606d47a74137800616847a592f11e8d02b605680ef026612b408b937906ae4bc409f84e71efe04dc7c2413f8b423dfa08bc0031ee102b608b80ad181e30340778133027e37740fb92590b420f2c71e8469036b1d6c75a413f800638d497884a31c72168427393791c7a04de14d81da815b03bc08b8137015a39f209bc4ad036a11bc9bc8f68822f045c0778133095a04dc9bc86911bae4bc470c8e1d0b420a6c0f94137822e092c0774117826603bc015904b0d2212b408b92f126f207647c0411781de000c3488e7f095a04dc13a80ef005604cc61c859f0f5206d48258003196e3dbc7b98831068503be7a480c901de045c1538ea8822f03bc0e68117031616cc09b91bb05da04fc1f1831120e23a020e6c2df1bc1045e99c8f5704e603bc7ab8311030a1f5492c8e6502ce0a3c54e40ef81de045c09fc183108204dc258802f094616cc1bd91bb16d230dc3d4801d19fa4cb430986090b75045ea2f92f1013e0742077c0ef1c9604fc0778e4b1f963f6c1888cd11a5634b409b904f022e060c194914d27ce0be43d684091fd5045e7258f5704e20bcc17c82911fd6136c19f40ef862216c42b6813703a6017418e80ef04262a1c58a81cd022d0c7609985b1078a46ec17684b30de21d543919123037242249368078862300bc09b86cc826704cc18e92f106210d0e29885290e2e142c20c93df235e0d548a78013213904ce0648f511c9e04cc18e834f21920d0c7ab434f8266006c18e92591d563fbc1a792a31f990d3e9c187ad2022409c9788fde8687059c8278ef482673d447278133063a4bc492c8fed1fde3f7c755827509560be47e6413f84ea3de2099c641063a)) (q (ReplayFast.packedGroup 6 0x5560bb80bb016a02a413e800302aa0c8c6b68d47262e36e20aac09f08b605540ec82f7043e35d46e78dcb160a05142d187ad0926214ca398b5c85ef01fc6c28d791d5e360c6c0862d0a72492469342f39ad2350c16dd3171eb109f60018177017602d417492eb04fa0c8a160c4930b250a7e2ee82da853b02940f58291084e0c1213ec2f9016236ea129c01b1a7e360c191814500aa4d02115c0d1039228ec04a8d811ae2065c6af421f85e602c498b8dc8829b10c40a6417782ee083e04e8cf72376083c17642099a96029c6e44177817646c40bb41ab82ce359a0bbc0bb016a02a410480b51b2a05dc05d81ab03a105de05d91b1015202ec0bb80b50413029c6a0420388ce124c0f38d4482ef02ec8d880bb016a02a40ea82031a9a085c5e9800d02ee029c98e8d4682ef4c74175411da78a0d8205dcd89016b02ec054849b016a002410f820901ae04748208176823b02a423380bb016a087c24d820904fa139400493a705ee345c1bc83090239082605480bb016a087c7a880090936082412984e510ba404473c803b053a08aa129c18909a2119c1f48fa90b424ab40d0946f1da5082605480bb016a087c24d911d041219d4272885d2022094c01d822b84be007c8a3935b04560d9c20687fe84a7002473c42099ea200a424d86a70412139439e885f10ba218413787af20221e9c9c181611e9a345c9358a810df6094ca2b939084a7002408e875b1d25087e05d80a9016a150410f825309a20c8414f4253815202ec05a8009043e0b042a094370012126c10493a709ca217c3d7938304a60bdc1bc81632102397a17bc00918e231cc2208e6a843f446c05480b50176087c00494370583000c014849b1c463a346708cdd08821cf210fc5af0a8202ec05480b50936087c272885f22361ebc104938302c215948e78fad04b90a7e1f8821e84fb3c5c17b8fa884a73d0c68b81691e2d087e00480031f3a3a3414e8f9e841300247158e29053a376205ad31f0176087c0548029093602d4104817709ca05cc39e885f0b7a09bc3d7936d27063d0c0b48efc82ef389c0bb8dfe8413126c272885d2022094c7138dd927fe08248a342538936139443087a710ba404442f87af02e616f401484cf028e1cf49c1826f26da3d0c0b38253268651542cf8195255a0c1a129ce5f18a64e4205ac0bb043e000c054849b016a388c7cd8253064650642d1885f08ca1ebc137938310d205a43a98f4284a7000c014818511263b347a883c704f902d605d821f0152094c06c88e700aa13642338f51017a237408583ad0169094e05d821f0036094c7d58e2b015200a40c288931daa3d442d0827d88ca4cd40b9826f02ce16f465c8f4284a702ec00d821f0152126c233818511263d4405e84e502e607e442f83110b7a3b443d7938327ce2a940b3826f04a5087e05d821f22360ba41c0421f840602ec05482e928e2000c24d8e2306463a3441d832c83fb133c12e836303c906a605f8c4109b20bec473416d8342059c93f40bb83522b0c0d480a90052126c23381d501760ba40fe800302da0ceca03885f053e09f410f429f8006119c723827d8d4a02f210fc7af108a4e0c236816102d216f43c88f5e83fb05b40d5832282db13645de8140817706a4054849b017607f4001821f06da3f84721888b28323bac42f87af270605a40b6421f815206a405d81fd043e09f424d8f7f2832217c3d7938302d23d6c4458cb5053e0c745508ef8853f2a8477d427d9ca232d472b831d1cb1087e65a80b1148638720fec1fd00420c8a0fec1fd04f9062e0c584d9177a087a13ec49b116650d479e8f3909ca07e479f41fd9486126c13e92c703f909f602a827d053e0adc87d86a305810a7e4598e0a84fb116c272862d10ba38648f58dea817709f40d480a9053e000c1b68e4300064e247758163005202ec7f2436d9486092a14fd2eb035109f60d481d5042e0c8c02a838483fb290c6fe41a9835209f45d781a98152126c00681a883c7168c07e41a99bae06a405481fd0076126c0f1829f0d4a119c05e803b093639549738e0c83c700ec24d81d5053a0db49738e0b03c60c8a1b6c0031c82078c729429f9ca24b9c70441fd83fa1a9422441fd800606a405481fd1c2a02a424d81d50b66078c2508c211ca6309472d85a114e62e2422083ba83fb126c33a829d073a39442d984a11cb21d6c2d0843f17164ab46fb9219217506a6054849b001a0a7c0d481fc86c73eb496741fd86c607f20d4c29f015207540d4947106d9041626784d50a82128408291050b250db660f839083530e7435284cf0052126c0d4429f81520a7c1b64399984e39141c8c25d0b5a07949748509094210940ca8a8b0f721c5c297436d8006290c1b68e1c853f02a45218dd7053b18b424d84e510ca22d4472885d202200ec12f801f28ae4d6c8a380fb06ce0a7c14e881883c717bc26b86a30942078c66f83eb0e26438c1c44385a5d20c8a1b6ccb51c2909e635280bd1bd1089600f811104f102a605482251b1108ee2d988e70362015426c8c9326d63fd425085f30476048495c430d863a3d42112c0a91e8a0894054830c86bf07e48ca430d80060e447a342df870a4dd2112d2d30449057624f8cdf07ce0572112c0a9044a1a341864225815239e411280a900060d7c86a82de86bf00ec00181d506da43547cd8f9f23ee) (q (ReplayFast.packedGroup 6 0x2b4036802b01d609d43168a9f1a361ed43d6880b116a404447281330536010497982d503be2f02099c3531aa903ae03180cd05920024056806d1b06358414d80ef1ae6151c0758105885a117a077cb05032e04da066c003015a02546c740ad80da19d4031849b016a2f0c164800301b2002405680cc80db018c03680ed859206b2066c8a11bbd02b6014849b059200249818e8480c7006c066806305f202b463380ad20a2033400180631ada351c076821f064503b65e580ad815a2ffc056806900c6000c0668da51a8e09c49f387af10be139c076822b064503b603482c90c8e138c00d8c75066e034c07740ad80c6000c06680ad263e351a056c0cd0006018c0348da5005606ac99a8dbf18ea10bc17480ad0536356a031c06301da440c012800f03261d4c26983a31a0a16f42fc8bad09262ed424640ed80c603b403482c9070213645de816f00c503b6031818909a618ec1429271002609ac5ec841b247202743d2920480c7033400d806301da353c6c281331b5204146e581731ac64c346338d748267006c06680ed00c636146a7809504e24f9c3d7885f020a4e046e5410580c6006c32384e3020903b604a8063019a04cc5dc8d3f02ee05546a194711a96168c076816b1a7505de0668063026634fc32384e309ca4e0424981771a95055604a88670fda51c46a585a301da502469d8d3d09b20eb2099c09500c6191c27181330ea60554249817700560334633817d03164cd40b18d668317168c8e4417d82fa05620bbc1eb0b2504ce04a8063019a51c4099817704e24f9c3d7885f09ce05f40b49381085a02b414d8d5e82fb03346c085a11b0d05de6bc8f5925763562099c0950592018c06c84d90266124c5ae822f0a8e07da02cc28300b1018e00d80cd1b2e2f2c0314173977a05ae26c801482ab00ac2728b210e79018e03180cd02aa0ba46a5835f1aa1055603180950266124c62d8b5d05d2136411785430a1a16cc176812d24da121a099c0cd0265016631d801900b209ac93b941c8267362c0158132819b4c7c066411d85920cc2066c003023a033470a411d8936055408e815502e602d41648029093605dc06b8c1908da16f4267863b050a05ac0be808d0f4905f631d92a082ef434c0aa417382aa13645de816f8c8e138c1dc817682ab03340aa931f02de02d45e180cd1bad05be0b7864709c605cc2de817789b22ef4267863b050a19c4185841482df126c27280cd05d2387c0fc8e1882ab006c70e40a5814a4e9a066c0cd016a4e9c13780030592126c272885f10d21d4c15640cd816a006c0aa80cd059200a424d84e517861cf442f826f10d21d4c1834155816a006c26c8155274e09c40d78f8102ee05bc278417784e2006c2d98bfd1eb905be199888b0b7a0e8c11785471db5055605a82c90052126c272873d10be09bc13888690ea62b940fc94711eb103369d38e87014b126c272825f10ba0b2c41a4095819a01a405d80b50152116c0ea81550f7a02540b78d3b196a34fc6a5819d0b46094c273885d2022029414887d0812b1ef40c580d1001a124c6bb817702fa135c66f81db0d46072404a8a5082fb124c26b8cdf1abe076c3518d710392065c528417782fa365c2d1802b072e4c5c0bb862d09ce217c4328d670f5e22d4044826f1b322d6c8e2417782ee35ca0bec17d0019062e01587bd1aee2c446e480b1286a372a0bbc54701d505be04f81d911d621fa0aac0cd00d202ec05a80a9286e51c412e87570b5a142422d92eb02aa34fc6a68d4f03b218b40b7933b1aa105be26a886510ba22d49c6829f0cf5055600684930605033603480bb019a01b60368069017602d40548cc70006351c0538dba80db01a405d80cd00d202ec05a80a900da0554249820482ab05545dc816e82ab4b1c006406d80d202ec05a80a903aa32d422d8cc702aa01b41018d3d1a9e353410480830a7245ac989406d82aa124c0368cc7014e35846b985b303ce082429c81a1025a37441de852882ab331c43f40c78b42374a036c0c709b201549b58c93055e062a034c0bb241e000c0bb80b500da006c0aa83231a8e36946dd8ed900d105560368155017607540f9406d800605dc05a80a904fa02d46c580b51a8202a405a829d02ee01b40b493830f5e217c0a591b880db34fc6c0802b1b0a35e46c385a10eb601b214ec15502f603848b985510ed609720f5c4cf220a18dc26a825d0a9e0d9438182e0839b000c95341558176483c0aa4167a676450c16c414d82ca05320aac00302ee02ec05a80a902aa07340b38cb5064635b46a38d5b261a36e20b3c17702aa000c05a81eb064635b46a38d5b1b4a059c0cb8c57279907360018177016a02a40e6827d8646351c6d2822b829636fa0e6c17702aa02ec05a80a908b607340f5825305ee08ac16d8d6884a734f469f8d4f1a96353404185390b464c4a115c45b05ee06ac9c187af10be094c9c08d7083d702a405a80bb02ee05546a082c100190736a3881cd05e635e20e6c27f039203440e68d3d1a7e352c69d81650a7206642d1822b068a293c52481eb0aba0ed452941cd83564e0c3d687b320221fac0e682531ae2354c0ff85a30d4a0a72129d317029637320e6cd551d5e22e46c04155800605dc05d80b5015205540e68cb5064635b46a38db91b4a059c0158aa8839b000c12981cd1ada351c10fced91609) (ReplayFast.packedGroup 6 0x217427385a106f63ca2014c059003e4b4c00080430151008e0008e7c803f4b4c00080031ec250d4000800325a60a9402c84d1003e02fc1f28189044e08ec01483150046025c678405980b2025404192eb0082127c00080a90022026409b8dd68133016404a8083286e387204ac083000202a40088095094250dc5a992eb07e2079c2ee8d0b021a30f204ad095010701640018e150002000c9698f6080b3009c042804100b2020c25380010152004413a80890f5e217c3da88a9010a000c164864723ba16f432a873509ce025419d83d2812b13242398013283e16cc9238561051e08f2041c085000202a4008804100b2020c253812b0f6a22a487b82128107004400080a904ea0e0c0204059802200040548041013a0164346809880b3027400080a90592004409587af10be1ed445a88a904ea000c32386750c5a0ae492584e70dba025414a808300b1027684a80408133009c7c0904b1f11025613a82b902561ed4454924b0dba22d44058003070e0b4c1218083914e179202cc67b0eea01b2020c00100063d8402080010152004415080591c2639f47b4802702561cf43d684932022018ea1b806280b3010400094351ed1010600080a90022000c164808301b23d8402082a126d60a4402c84e50926316c2ee8387115e1ebc0958e1281070044316800101520a84709802707c243ba036c6a700e901067098e7d196232b4020812a8023004408b93330002000c7b08011802236549bd80011b19016642f87af220e384a014c4d9040100460088bcd010600440148001023a02a2021ce7d1eca3da47b585a1033d00a600881a924f64bac00d801f80023d947b48f01063a3daa008c0010152004400f90d51ecd007e271937b0086007c00d82c9013e01641d18d0518ce133c3a9860d0bf20b74247918f09f601b47e88ee500523f5a036c19f0b3e049c1a1401f80360b2404f801e8087006ca3880431c7a38e4203819e8087006c01d809f004e010c7da8fd1043605b404e8ee4808700ec812819f0f761ebc883827115810046008806d1d0a025424f8b5d09b22ef42718042812b0044036808380023d9a036d37b000205cc6ee802717960cba00fc05925d10046000801100361a347b34011800202a41648011003e124c03680d30d4e098a036c06d16b901de2eb815c80db13645de800109c63d9c021c3e705bd007e0218e1a8023004400080a9003e01b41d0800101524ccc74a8e9f04e202ac883406d892618ec00080a909c60b245de84d926f6316c2f58c7d082a384c00091070f5e217c2738069270216848dd8f2880d300047b2401f85924dec63e90651c250046271801128e2007a021c02702ea1cf200fc00125d63a82000c003003e00046c740298a720b42000c00125da00e400780170942010c014801f00c6404442e84e700d237348fb837b1b0d01a6021801f0b42364a021c0430001018e26b864125da17bc80c803901460a445be4001803e00046cb40438006007ca1b8d8e8053018c01482c90012007c6ab4029803e02ec03481d50052010c0e682870131010e01480bb003e00041a54029803e0254238401f8002018c05a82c9008601b41059041014a00ec001801f00520cfc03b832323ee390203bc4d70bde128405684888053382c8fb8e52803f0294014849b183211b401d800326b6515c12f801f09ca0a5c167886510ba215c8089147032a03ec03b84db0b5a079409e91230646391c3ab81dd0f1501de0358003073101b6021803b09360004036801f09ca044442e90110146451c148819500ee062406685b304322a149b9932d239a020c2a285432092099434e860103f6180c08140cd8312126c272885d2022451c0ca803b01460a4400f81110b660864542856507a2020c1e191108107126c272885d20220a347c04077816a018c076406d8b6202d40218c190052126c236803b0102018c164800900ee4c0c9ad85bf04be007c2728293048a21744339011228e065407d8225049601b489e407780064c747b8406d8222074c014845b278e060407880db0f2a1e7408c404380c602d41648009000600a424d80770416010c041806d0012126c2508a750d4e4bb42f791fd007202b407e81e30b4e3ab2056c029093613a40f08a7310c216f428b87a7247e1892041c0b500860b24031807704160024014849b0002020c001806da08201b2041d4371d0d01de00080b500c60b240048e87000639fc9768017001e0dea036d3031bbd010e031804301690006031806d015a0b2404180ad0b660554000829b019a0b2403b806308ce066c0998d98800302b414d8081019a03ac03b845b09ca333c805886510ba1bf445a9011000240dc979857917d10336066800300ee01b41f88d8e82ab02b403182c9001201dc6ab4137912e2d4c01c85dd204a4b840d940eb80c602b4164800900ee35840758dc9026e4aec6c1413780c601dc0758dc9015a0b240048d61053616cc6e881338cea16843ad86a725b503ae03b8063000636ec03683f1019b446c03640ad80d201b405d8287175d01be0fb806e80ef01b405a82c900c601dc041c20b208101de24d82c900122f0c02194050a66151c22d8ccf01063972021c2c900ed000614d80810006116c27281f5199e402c4328001008622d45d690a9206e17042df85e509da435a036c0ad1a82018c06682c90012)))) (q (q (ReplayFast.packedGroup 6 0x7a020d271033a05840204035800e383c95d8e18804b009401a805900024bc4015800703a60d0c99a8161049101660038003000a3dd409c814b02c6011e7aa8c671d7d00d60008a9b000a133c13f80010bb2001c001864709c646f46098e470d4a50e468282b5008e174c2e68e110e8e1b440a6850501ce37c2012c005003646f47b48023800e000c8de80011ec2013c97884a31eca168c0ce9381003e1d6c7b5401f90ca217445a88531e3a01da003c035000e01bc1918001009e129404f808501aa485a003c007263e0012003c059006a0c8c00084a3000e001400d8e0b1c0e37fc14d80251c19001e02c8035000200142ec91bd0d4a02f47064005800a00048de8357000201ac0039379003e0014000802325763e12003c001003e0b240478005000e0c8c3488e75094a4de479e829b009e0e1479c80251e7d01a60cb927e803f007c0e98001000e00140348085000601b467682691f3901b60008a9b00d7001408b4069800200140418e29005a43d400f8083000a000400386911d22000c7ce92f11f52168c7148f5b047e3b4c0b281708083059c7a8402582b6000200fc001003e02bc00091b7003f0014000808f1e2d001e8de8f67000b46f4000801f000a0094020800720ea1ebc42f938100d24bc41ad4007800a01a4003808a80d3000c01280010d22001473f40418002007c01280410d22001473440418002029c0474025804a00048de804125e201a43d7885f270204d2034c025003e01cc00291bd00024e842014025a37a000403982c9011e3c02002c09f003e021400282c90002023c06a8269003e001403490750f5a40443da880b0056346c04f80850592000404780d504ea0c8c8c1859d007209040124069813e007c04280050592000404780d504d20102002c01f00d601cc034806d005600147a5930d0b463ae461c86b51a2d01ce200806b800e01a60018f47003e01a4191804100060514249800104b201ac09c8f7480d700040b091e28083000c8de8f6080533abc29c8148803f007c0208083000201cc2688089012a000c03580290d2214ec7434029800646f40008267012e3f1474d85a3005101ae02080730106007c0448095000200b48de862d00d6116c04c938110be217485b91eb0e720d6204cc0010082007c8de835a80d7000c0008097228a000c000802d237a3a6c87a806b1d29025e8de80011d3e0cd47e040958106007c045d1bd000207a43488e78811300040478323066a39a200fc01f00020a04039406d8002010e0478efc803f000400f9379008201cc0418089013e023c02185a3033a139c43387ed00da3d3c7ae915302123b1a036c083008602242d184e710ba214c43288b5033a000400f84a5009e18b495d947900ed010e000801f26f2020c0478f0b01060224000808f00da3bf402184e680db000400f93790082020c04485a100d9007e0008083011e0c8c044819d0b46139c43387ed10ca202c8fb8039000601cc016801f067207b40888f4705ae090482d408980e60224140800081130104041800101124de47ac80970116139c7c08865101602547a540978082020c000808926f2022c2d3806c812b0a6c8af408b8002023c78340898082073a041c073179e0002039c00106ea1a446eb804106ea01cc000808f19da3864041808904da47da044c00106464de4705408381064aec70740838002023c6fe407380020dd43488dd70002096403780730002190c8fb40778cf608542c14073808200040018a9b1c8101be03480af000101ae9c0886510160a2c0004069a36e0002031c6b90d8a176c93e4059806a000497883228083456400092f1049500d6000808f019e00048da808e805301cc9c0402585ae077c0504023a5e23dfa00fcf4704e63d52008c44715b5001e000804f04b250340004005a5e200060028001003e3632002c0050006007c6c740058d1a000c00f8d8f000a0094003801f002200040548c330b7a1edc6ab4005800a007c5f880291b0a06e40114029800a007c2d18206804b0014001801f006a009486a802918ea05845414029800202a4003801104ea08d499e84930b7a4ff2012c0050b3e000405480070006004413a801f008235f42d18db90992150401491d1004a05842398493046901060358007010a000405482c901b200d400884d900de153c03b8c32806b007c0018dbd000a509c011c0c71b95001600080a9000e004413a84e710be1ebc85b808b006a007c00880010152139c13a807f10be1ebc0448005004500d60b084af0a660d72011d3131b2d001e020801f0006351c00f80030022000405480351b72001c0118da504e636fc34d8238800f007c001800717be2f740d3403595de001a011c00101520b240114007803e000c5ed8011000202a46de80350b3e0164191919f0312356c2cd826f000e096a02cc035003e000c9c74035803e000c6de8011006a000405490f51b4a09cc1148fb680831a340209095179a007c6a58d3b000202a40088d4f27d2010e432885d116a002e808800a8047061c0114041893a095462d801f0022000405482c90c8e509c5e68d4f1a960d7c03a85f927f900a626484dd0a8216b496791d126ea1cd40b0862b21cd008e06b811e803f007c8de8040803f4b4c00f800108dd007e25092d3003e0164000802925da005c0078039004601a48fb80632022) (ReplayFast.packedGroup 6 0xd1c01780dd01e906ae083809f001a06ac0208497011106ae083802b04b2503401c82a70faa069a0d4c0a705d600320d3c085019a056493f4107820e00b404f81a183420f6a0d1c08f0081068601991e48123115419c8090820f018408391590059041e00d81068247169421b8adc820f00b4820818f07da082c256818f251200740198131186e03cc0918a41175e0dbc8878acf074e4de41cd81070a59064e2a090111092064a0cfcd2b001a07cc175419b8002292a0c9c4db0b5a064c45f940f1fed064e26d85410b5a2a9c24986a320224bf40ca8a9709b615042d68599032616543b1863d0d1e141436887130c4d065e25c84b7096616b40c9418b94a2062c5364193808a404442592fd202e065414881d683172d04616409181222b520adc19d273503360ad80cc8313023c03640b988b6216a054c547017101c6054807101790606a2a8195026a02fc082804516ce06020c3c0272501060635a813880d7049c015806a82fb05a4187417984820d22005c8550015056e0cb815a82af09ec1c59081098a09ac00980e10fa205e41c582a902ae0bfca08414184fe14f40a04177820a4a0405241758272319c050415d82ba049a0a0cc6102810146333805082e7088c93241718a92108a06ec20d01b905be351838882ab0c6c123413f89ba068a035c06d00d6055409f811082db013c8f8804082d732344264167832a51540ff40cd83fe03320aec111014e031a067c0cf0069056e0ce809c80030004130415980023aca0aac00117c105360008be2829700047f5414980022f9a09ec0011a5904e60008f56826f000472641358002392a099c0011e69049e0008d48823f0004702411d800237ca08cc0011c9d045e0008d2e822300046e1410d80023de2082c0011fb5040e0008fe681fb00047f640fb80023cca077c0011f4903b60008f9081d700047d340e780023922066c0011e61031e0008dac817f00047e540bd80023efa05dc0011f9102d60008f20815f00047f740ad80023c4a055c0011e6d02a60008ede814b000477840a380023bca050c0011d8102760008eee8137000477a4099800235ba04bc0011dd102560008ece811b00047ee408b800236da044c0011ed9020e0008f9880ef000468a407380023f7a037c0011afd01b60008d9e80d700045f2406180023d8a02cc0011eed013e0008f48808f00047be40418002364201ac0011e0900b60008e16804b00047bd4023800232ea00fc001197d00560008e36800f000471240058002305a001ce810003001432384e3000600d400080050036084a001c001000e001400d8e86800300040118049003e001432384e3002a00ac012802d0b4612b400182dd09b2316c5ae85eb0a0e0b8c17093810e9a4cd442f81610f5e08cc46f4003803e009400a802b005a41a42d18003000a4cd40b48046805b001432384e3004600b401ac4d9000212b402482dd18b617ac5ae850705c618ec9178605096100b601180050036191c2718337039d00960128015003e000401180c5011e05642cf8323094a316c2f584d900c2001c6028005099e191c271863b045e10548c78c890c022da2012c023000203140214015805a15b400f80250006008c8de8f6109b20052016c023000a46f41748f64804b000401180c5011e46f47804023800a007c0038023004a168c016802b262e4cd472e816918ce39ea016c007237a39f2012c0230002001c012808f1cd100962b68005000e000435280b3236e39da011c005000e008ca388e828047000c0038e7e803f001498f8001095a001432384e30046013c16e801f09b2316c5ae85eb0a0e0b8c31d922f0c0a503200fc001003e0b24047824f0047000400f82c9011e001c002864709c6006c19180031bbe0cdc72085a32702217442987d51039007e000801f004603140478dff1c4e000c1868e228047001400391bd04f2376200fc01f000a191c271801b00024bc42d68337000212b400380051bb2377c6f486a5236e125403085a7171100568de8003054a0004062808f010a00147b29381045e005442f85471a121ebc11b401fa37a000400f80c503e20cd4235401f800e00148de80011d1617646ee4007803e009400381d3013e008c04280d50006001400d84430001008e011801f004a001c01a804100b2139c42e88670fda01ac0ce8005000200b488181d300360a14938808d02c222e48a08eda80d70004002802d2206074c00d8f590422026c77b4059800a006c1b44041803e009400381d3013e001400d800101aa09a419540358046007c0128007000a006c0008fab1c56168c0ce802d2206139c7a188670fda3d4416c816517fe3b52011c01f0006001400d800125e23dca00fc01f0046027c012800703a6021406a8003000a000401a829b01de4aec082804725e23b0c6338f58806b000c00082691e8d007e003801f25760a6c0128005000200d4016910300823d642168005000200b4012800703a60a14938808d02c20d0c5918ec2808300140008025006a00b488180070006074c9788f550082026c75f404180024bc40038003029a3dd201ac00104964bc401a401f804a001c000805922b2010402784a3003e0014000802d22063d0c0e98285011a3b440a68f5080830014000802d22063d0c00180411f35016600082e5009e4bc42518e27003f168c0ce938128f2)) (q (ReplayFast.packedGroup 6 0x18b43ea91b70956047408f80150a72116c40f8883008d002e00682c9001600a425581268053027c98881a10701002e00582c9007200440068137024e00543ea808f023a015c08f400b8592027c005806b0701002e164808f00c2059c3ea802916e6027c2b682c9011e072401c8011027209cc00580a32082059404840298072116c164808f002204cc140942f0051002e01c842d001501be06491b100d901ae16481a280d34b4c076405f807209cc01c8011004a05b485c8cfa80b718b405c4045801a047c0088137008a046202bc53901fd002e1398039225e002c403404d8c7602a2025cc3f1ea101169a6829b0089011e61f8118808b1efc44287c1116a1d6c2d2819d1e3a471201cc10d001a00c698f802c805f0d041a6805701f1007e016800d801a037433a802f003e334401c8149029a15040fe84cf0b5a2f54967808b23a601bc3a3804501320e3401880c6807300e4013800d01ba19d4017801f03fa133c2d683c51b4e474c0b080870f5a40448f8808300be02b201cc00d05920754017801f19a2027c26785ad078a474c96781c70e8e427c0a0400d8096011c017801f013e03bc088800d237a02fa006cd2b063200340828493007100c60b18030809746f4023802f009601b40ea801f010a027c063815d0056003403784930072022c940809902ae515409c819504ee05f2025c02f003e03743168027009601842d68541099247748e892cf0b7a05840c88735010e04e406687b48097011c0258493028a013a025c02f003e011c0ea809f0072012c18c804e809700ec023802f013e020c0d483d300964c6c018819528aa025a025c3d302d2058c0268138807316b402d8541263a473c2c981c10071011e08680dd053609d440487b70b7a0b24017808523ba01ac06340398a122a34870929915fd00be0178a9b00721f54255802f019e018404492c5014100e60988299005d00c60158068805f023c042809f01aa00bc3ea8131005612b48c1920300723a5c02581a6805f01840178059013e023c04280d5006212a409882c323f2334403d9203147e432c07a84b70972184c04983d507de14c429687070b0e1ccc8e3402f810a027c008808f01aa013c01780b509e204cc81084a9026200e40bc807a805f013c04f8085011e03540308131005e15b48fc902109520b0c23b84cb007201ec0b080bd0c1e01d200fc085013e007c0698059008203849ff87bb0f5e037c013804f0b5632140e48035027206441f9401f80b2010407093ff0f7e1fac06f80dd013e007c09c81d1006a0f04023401f803e0b240ea93ff0f7e22140238c3f006a2f2c08680d1014e0182070c0a101bf0164020820f01c2059c4198139263605a401a40d1825a08b413d81830652007407180df01e64534a24832501a10376008802481a305cc1aa40cd9152194a05ec15b252e4a3205dc365249d02760a5803d0209026e08f8135016204da03ec18d0265004e5de84d904fe0c4c796813b02a6004c20e81cb068204040858c5916ba20bc2fe904c80e309c455840638182320a01bc037094e1a8c64f91c715f64e9202fc095030e01b2008d1bd00c20044a1b805f00c6017400d8107010a06b408380630076017400d845b00be004426b809f014e193c09e81030d4617bc0cf816f014a0a2484540638036017c0088107010a018c04781ac80c701f40ae405f802250dc083805f00c602d405d819d263605a40b18faf0271018e03180c700bf041c00880710942006c02f94370205017e00d80fb013e4c3402f80a480e30044250807100c600440838593019a037404d806f017a02b204dc0110b26033404f81c900c6041c04280d125da47f400b800f00ae026c0c884550335026e1f980f101ee027404d80950a3203a409140dd996a0042038c09f0022128402fc17b0a8e1b9c846945509ae337c0d280e500be4a6412e812506e603ca031d3790023041c0088085013e018c03886a307f101c603180110d46023a031c063020e02d4008801b1ece1a8c076827500e2515435a87d5032a04e406e80c680c70224083808500221a8c031808f003606b2031c0110036041c351806309b6041c008801b0d46018c042809f01aa04ac08a85410b5a050c55387ad20ea013a0a1c02b092e046c0378a9f25021eb44668098825704c4256920300973a5c025406380c6045206ec169263502f613a8444809b055c04b40118036041c0428011013e013404783f8809b004408380dd009a02d405f80ed017a09d403882cd032e1f543d6812b018d013606e8011020e045402685ad0a8206442b1804f20ea1eb40cb8088822b00ac04280fb01de06040bb40dd8022041c042809f01aa01d406e80b501da02ec21b819d031503760868063809e00d404482ef00b10136042809f01aa11540008a6c8023041c04f8011236e06a4030401180c2041c04f800d092606ac00882eb009a04e413b93e70f5a0b240ea85ad03de064c044404d820e027c006849303560b240ea806304ae094466884db0a8216b40c8811521fe4cb467e85e90d2e422c0264063820e027c006849303560b240ea806319a2136c2d68191022a4cb47c68cfd0e2e17a434b908b0562013631992990285004616481d5026209641a38011009704c401785ad18622da2008c259281a012c0318131002201341518632809b5034025804d0262) (q (ReplayFast.packedGroup 6 0x2424b81470036009400987ad0f62212c3d38847062e4e1c12691f3046216d408986e3001d004e004800700e22c140ba400fa54a14dc207400b88f646f40308009099e061400785b3025a0bb452c8bcb0ac6004c9368eba800b00240304003800a000a004c0030016002200ccff50005005e00580d8802b002c02740138362000a008c4d90005002e0018021001500360068002801700d4008800b01410046009801b0021004e0018011286a000c00880170026040c00a80c5008204148de8061160a1eb442592350d4600e418b40138006004400a94350112010c00f4011804a004c86a80108027000c00a808501620b240ea800b003201840098103014a2c143d68853003a03f2009c2c903aa006400880030016004a00ec75b0b4a3fc2008c6750021006600192eb000600540308017010a01f44618048802f1a8c001802b0592075415b80170c820b148e085f1027d005e0018257056e005c180826f0e2e4bac01582c903aa006c2b68015018a010400c806127ce1eb43d8884b0f4e211c00e8493028a08c485580fb020a16f4371803f049a188408985dd254a120a00ec00304ae0adc00b830104de005403093e70f62211c38b833d06824bac16481d50056006c0628041004e189c9d285e90b7a11b446c85ad0b0a016a00cc0030e2e0cf41a084dd094e4e942eb801923de47b4890863e80330cf41a0876319a200da00bc003088e137402882f100160aea00ad20f005900460018025007a0222005c0031176004400a80170d4a002a00bc011002a005c16481d50032002e011800b011a007400fd1bd00c100760018043003a026a005c0030022005403e803d00160076031942e8033000c19b80b2802f000c02b80ae802b000c00880290592075426c854f1fea12842f98053005e00749b580c1002a00cc35282e3003d0056001801d26d6030416481d51fea17cc02a84d900a603e438b92eb00221dbc01784a116ba17ac2a78029002e007c171803b0136111c1bb82f1008a121c00a80671635005e00182c903aa3fd42f9805509b2014c07c8717002200a40178ff7002e0064023929906f9011e001854f1fea1c5c26c85f3005e12845ae92eb06e21bc424380470aba156418f40198006004400e936b01821a9404d82f5002e42cc16481d51fea17cc02a84d900a603e438b92eb0ede00a4584804500320542022c13904ee043200cc3270032011a01dcbbf00f200562ac80148067000c055804b015d00660bf838f0e960fda00bc00305ce0bf49b54011800650d400186a3056e151c0088017111a41bc1e7815e802f000c00882c903aa0adc351820d09be00ec2a38019002e00cc25c8699238241bc2f885fb0c0e057c0de801e806702dc001401980060e5400d8059038a018200bc0030a8e01940018011002e0adc351820d09be151c25c869920de41240af803311960ddc295800309720adc2a3855b1579005e3518683177d004600182b70d4608341ca801b09be151c16481d5037e00642d6912317a200441b588bf0ec6011403080170a9a1c5402c8459059a08842af82f100b72e7c02d87830efe2dfa02dcb810f0a2e9a008c011000500a6014800280b301cc07e804302310146028800280af00f4039405380060b240ea833d056610e2019c0030e560b240ea84df23821d942f88032809702c407e400b8006002c01140498006008c05880430119011e001854f23b23fd2022c0030da218fc2f491c08087000c0628bc9008100ee0018341069a06ec2a640398c560872019c003230e1532015c003000a00f41a881168053001401e811680470274001401f81861e3200ec2ab0005006600181bf09ba479a00ac2c72065003e0018b350e06006426e80150a824dd4395876b1766003c264854109ba4dd40118171259e02ec23c834f2325005600e81b709ba449c00a94230051007659a8019036e007402a8bb30ed6152c0da401d803e00ac92c85410b5e470c27d9423010603b4004811b003900ae01182170311007e92c801f008100a61748008803f0b242a085af238613ec03080890012125c00ec4cf02d64e1a00cc3c9003644d40db85b10b2e459c46d86670032014c8b082bf051e0f341ec812120e1001e0008040800b2ef403b4001803a00140b0801f000e12ac00180c5011e00a405a811f09e24e0c3da880b000603140478049281a090400082d68053001c016801d003e04e40018049281a09041fd401d83220016255806100060314047803500061a44062808f000e4a2c94480db05d20074014800501ce0474015900f0fca00cc09c81590332001c16c8118806718ec141812f02a900ae0cc85390c764ad40a7815906fe140a014d28b2512036c0158029057a0282014c0030d220ba402c401f800603140274007a28a000e003800280232d84155810f19a2070c8b98393006d00360fb8128801702c40464007803e456402c800d00160b24003805d013e41045d780d707be46ec09c873500bd0036003800b0592017401c8647001a44742d58044801b00341ba400b803e001c01d80390022455c907806901d6016c04a40078016001c01980432622063c0144043800e00cc005856d00720044040809f031e410403781090052032c02180eb012a03b4316853908b6207c441804a8053134496c806c800f002c01c8011001a020409b8127000e) (ReplayFast.packedGroup 2 0x2001c0444001800643540308009099e00440008005002e01340064005a1aa018498f80088007435400281850022001c00180190b660bb48dd85eb265a0c5420a400780164b4c003802c801701840048031000f002c01a8015003e001c013807f08ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35874 : (runProg 6 (evenMask 217) (s35874,get4 s35874 0) p35874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h39 h46 h56 h74 h82 h85 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u110 (R u108 (R u74 Z2156 74) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,(R Z4616 u106 106),Z813,Z813⟩,⟨(R u27 Z1558 27),Z6044,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2678 116),Z6935,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3750,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1129 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1788 u39 39),Z6312,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R (R Z7087 u18 18) u82 82) u104 104),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4016 u8 8) u106 106),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1249,(R Z5450 u56 56),Z1249,Z1249⟩,⟨(R Z2194 u44 44),Z6536,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7401 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4328,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1469 u21 21),(R Z5748 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2406 u39 39),Z6788,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3277,(R (R Z7559 u18 18) u82 82),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z852 u18 18) u21 21),Z4684,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u91 Z1596 91),Z6093,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2695 116),Z6972,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3791,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1169 u21 21),Z5116,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6354 u18 18) u82 82),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2889,Z7134,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z592 74),(R Z4088 u106 106),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1330 u10 10),Z5508,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2267 108),(R Z6598 u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3117 57),(R Z7445 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z739,(R Z4408 u56 56),Z739,Z739⟩,⟨Z1505,(R Z5849 u56 56),Z1505,Z1505⟩,⟨Z2443,Z6824,Z2443,Z2443⟩,⟨Z3343,(R Z7659 u128 128),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R Z4757 u8 8),Z989,Z989⟩,⟨Z1634,(R Z6138 u104 104),Z1634,Z1634⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7004,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z382,Z3840,Z382,Z382⟩,⟨(R u85 Z1190 85),(R (R Z5161 u56 56) u106 106),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1898 101),(R (R Z6381 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2934 121),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z622,Z4168,Z622,Z622⟩,⟨(R u91 Z1381 91),Z5616,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z6717 u18 18) u82 82),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R Z3182 u46 46),(R Z7488 u128 128),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z766,(R Z4480 u106 106),Z766,Z766⟩,⟨Z1521,Z5969,Z1521,Z1521⟩,⟨Z2558,(R Z6858 u104 104),Z2558,Z2558⟩,⟨Z3388,Z7736,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3691,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1073 85),(R (R Z4822 u8 8) u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6282,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2794,Z7057,Z2794,Z2794⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3877,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1233,Z5265,Z1233,Z1233⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z6459,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2953 57),Z7357,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,Z4256,Z671,Z671⟩,⟨(R u27 Z1399 27),Z5710,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 (R Z2376 u106 106) 110),Z6745,(R u110 (R Z2376 u106 106) 110),(R u110 (R Z2376 u106 106) 110)⟩,⟨Z3234,(R (R Z7522 u18 18) u82 82),Z3234,Z3234⟩⟩,⟨⟨Z790,Z4552,Z790,Z790⟩,⟨Z1538,(R Z5997 u104 104),Z1538,Z1538⟩,⟨Z2613,(R Z6893 u104 104),Z2613,Z2613⟩,⟨Z3463,Z7788,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z818,(R Z4636 u56 56),Z818,Z818⟩,⟨(R u27 Z1565 27),(R (R Z6048 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2682 116),Z6943,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3757,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1136,Z4972,Z1136,Z1136⟩,⟨Z1812,(R Z6317 u104 104),Z1812,Z1812⟩,⟨Z2840,(R (R (R Z7094 u18 18) u82 82) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z555 91),(R Z4032 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1253,Z5461,Z1253,Z1253⟩,⟨(R u108 Z2201 108),Z6558,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3052,(R (R Z7408 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u110 Z712 110),Z4348,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1477,(R Z5770 u56 56),Z1477,Z1477⟩,⟨Z2415,(R (R Z6794 u18 18) u82 82),Z2415,Z2415⟩,⟨(R Z3288 u56 56),(R (R (R Z7566 u18 18) u82 82) u128 128),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z938 27),Z4700,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1615,(R Z6098 u128 128),Z1615,Z1615⟩,⟨(R u116 Z2699 116),Z6979,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z331,Z3816,Z331,Z331⟩,⟨(R u85 Z1176 85),Z5135,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z1859 108),(R (R Z6359 u18 18) u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2915 57),(R Z7149 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4112,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1352 74),(R Z5538 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 (R Z2271 u106 106) 108),(R Z6610 u104 104),(R u108 (R Z2271 u106 106) 108),(R u108 (R Z2271 u106 106) 108)⟩,⟨(R u121 Z3138 121),(R Z7452 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z751,Z4424,Z751,Z751⟩,⟨Z1509,(R Z5870 u56 56),Z1509,Z1509⟩,⟨(R (R Z2457 u44 44) u46 46),Z6837,(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,⟨Z3355,Z7679,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z4769 u8 8),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1644,Z6233,Z1644,Z1644⟩,⟨Z2760,(R Z7011 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z390,Z3859,Z390,Z390⟩,⟨Z1201,Z5175,Z1201,Z1201⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z6392 u18 18) u82 82),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z2939 121),(R (R (R Z7319 u18 18) u82 82) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z640,Z4188,Z640,Z640⟩,⟨(R u91 Z1385 91),Z5656,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R Z6723 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3193,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3193,Z3193⟩⟩,⟨⟨Z772,Z4504,Z772,Z772⟩,⟨Z1526,(R (R Z5975 u18 18) u82 82),Z1526,Z1526⟩,⟨(R (R Z2565 u18 18) u52 52),Z6875,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,⟨Z3433,(R Z7743 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z172,Z3707,Z172,Z172⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4845 u8 8) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1726,(R (R Z6293 u18 18) u82 82),Z1726,Z1726⟩,⟨Z2800,(R (R Z7068 u18 18) u82 82),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z488 74),Z3883,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1237,Z5297,Z1237,Z1237⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6474,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),(R Z7362 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z685,Z4276,Z685,Z685⟩,⟨(R u27 Z1403 27),(R Z5718 u106 106),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 (R Z2380 u106 106) 110),Z6768,(R u110 (R Z2380 u106 106) 110),(R u110 (R Z2380 u106 106) 110)⟩,⟨(R Z3258 u128 128),(R (R Z7529 u18 18) u82 82),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4568,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1542,Z6009,Z1542,Z1542⟩,⟨(R u116 Z2621 116),(R Z6900 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3471,(R (R Z7811 u104 104) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z822,Z4652,Z822,Z822⟩,⟨(R u27 Z1572 27),Z6066,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2687 116),(R (R Z6948 u18 18) u82 82),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z287,Z3775,Z287,Z287⟩,⟨Z1148,Z5039,Z1148,Z1148⟩,⟨Z1817,Z6332,Z1817,Z1817⟩,⟨Z2850,Z7115,Z2850,Z2850⟩⟩,⟨⟨Z565,(R Z4048 u8 8),Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5469 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2211,(R Z6568 u128 128),Z2211,Z2211⟩,⟨(R (R Z3077 u44 44) u52 52),Z7425,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z4368,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u85 Z1487 85),Z5788,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2428,(R (R (R Z6798 u18 18) u82 82) u104 104),Z2428,Z2428⟩,⟨Z3321,(R Z7644 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z967 91),(R Z4716 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,(R (R Z6113 u18 18) u82 82),Z1622,Z1622⟩,⟨(R u37 Z2712 37),Z6989,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z343,Z3822,Z343,Z343⟩,⟨Z1181,Z5142,Z1181,Z1181⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R Z6363 u18 18) u82 82),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u57 Z2925 57),Z7297,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4128,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1365 27),Z5587,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R Z2275 u106 106) 108),(R (R Z6626 u104 104) u128 128),(R u108 (R Z2275 u106 106) 108),(R u108 (R Z2275 u106 106) 108)⟩,⟨(R u121 Z3150 121),(R Z7463 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z755,Z4444,Z755,Z755⟩,⟨Z1513,(R (R Z5899 u18 18) u82 82),Z1513,Z1513⟩,⟨(R u108 Z2468 108),Z6845,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3375,Z7688,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1022 116),(R (R Z4780 u8 8) u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1654 u128 128),Z6245,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7028,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z401 u104 104),Z3863,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1212,(R Z5188 u56 56),Z1212,Z1212⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R (R Z6397 u18 18) u82 82) u128 128),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2945 121),Z7338,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z647,(R Z4220 u106 106),Z647,Z647⟩,⟨(R u91 Z1391 91),Z5660,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),(R Z6730 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u110 Z3203 110),(R (R (R Z7511 u18 18) u82 82) u128 128),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z776,(R Z4520 u106 106),Z776,Z776⟩,⟨Z1530,Z5985,Z1530,Z1530⟩,⟨Z2573,(R Z6882 u128 128),Z2573,Z2573⟩,⟨Z3441,Z7761,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z186,Z3715,Z186,Z186⟩,⟨Z1109,(R Z4858 u8 8),Z1109,Z1109⟩,⟨(R Z1759 u106 106),Z6301,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2804,(R Z7074 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R (R u74 Z507 74) u106 106),(R Z3984 u8 8),(R (R u74 Z507 74) u106 106),(R (R u74 Z507 74) u106 106)⟩,⟨Z1241,Z5366,Z1241,Z1241⟩,⟨(R Z2112 u106 106),Z6494,(R Z2112 u106 106),(R Z2112 u106 106)⟩,⟨(R u121 Z2979 121),(R Z7374 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z699,Z4292,Z699,Z699⟩,⟨(R u91 Z1423 91),Z5731,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,Z6774,Z2388,Z2388⟩,⟨Z3263,(R (R Z7536 u18 18) u82 82),Z3263,Z3263⟩⟩,⟨⟨Z804,Z4584,Z804,Z804⟩,⟨Z1546,Z6022,Z1546,Z1546⟩,⟨(R u116 Z2627 116),Z6923,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3483,(R Z7847 u128 128),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z826,Z4668,Z826,Z826⟩,⟨(R u91 Z1586 91),Z6082,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2691 116),(R (R Z6954 u18 18) u82 82),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3783,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1157,Z5072,Z1157,Z1157⟩,⟨Z1825,(R Z6345 u128 128),Z1825,Z1825⟩,⟨Z2856,Z7126,Z2856,Z2856⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4068,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5504 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2256 108),Z6582,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,Z7432,Z3105,Z3105⟩⟩,⟨⟨Z728,(R Z4388 u106 106),Z728,Z728⟩,⟨Z1501,(R Z5833 u56 56),Z1501,Z1501⟩,⟨Z2432,(R (R (R Z6805 u18 18) u82 82) u128 128),Z2432,Z2432⟩,⟨Z3337,(R Z7652 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u91 Z979 91),Z4732,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1627,Z6126,Z1627,Z1627⟩,⟨(R u101 Z2734 101),Z6996,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z350 u69 69),Z3830,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1186 85),Z5150,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1892 101),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2930 121),(R (R Z7308 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4152,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),Z5601,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),(R Z6712 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3167,Z7480,Z3167,Z3167⟩⟩,⟨⟨Z760,Z4464,Z760,Z760⟩,⟨Z1517,Z5956,Z1517,Z1517⟩,⟨(R u121 Z2516 121),Z6851,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3382,Z7703,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1034 116),(R Z4799 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1658 u128 128),Z6257,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2784,(R Z7035 u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z405 u104 104),Z3873,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1229,Z5236,Z1229,Z1229⟩,⟨(R u101 Z1997 101),Z6454,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2949 57),Z7350,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4240 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),(R Z5703 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2369 110),Z6737,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨Z3213,(R (R Z7517 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨Z781,Z4536,Z781,Z781⟩,⟨Z1534,Z5990,Z1534,Z1534⟩,⟨Z2584,Z6889,Z2584,Z2584⟩,⟨Z3447,(R Z7771 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z191,Z3721,Z191,Z191⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R Z4879 u8 8) u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R Z1763 u106 106),Z6308,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2824,(R (R Z7083 u18 18) u82 82),Z2824,Z2824⟩⟩,⟨⟨(R (R u74 Z511 74) u106 106),(R Z4000 u8 8),(R (R u74 Z511 74) u106 106),(R (R u74 Z511 74) u106 106)⟩,⟨Z1245,(R Z5439 u56 56),Z1245,Z1245⟩,⟨(R (R (R Z2143 u10 10) u44 44) u46 46),Z6513,(R (R (R Z2143 u10 10) u44 44) u46 46),(R (R (R Z2143 u10 10) u44 44) u46 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7395,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4308,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1427 91),Z5737,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2398,Z6782,Z2398,Z2398⟩,⟨Z3270,(R (R (R Z7543 u18 18) u82 82) u104 104),Z3270,Z3270⟩⟩,⟨⟨Z809,(R Z4600 u106 106),Z809,Z809⟩,⟨Z1551,Z6030,Z1551,Z1551⟩,⟨(R u116 Z2674 116),Z6930,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,(R Z4620 u106 106),Z814,Z814⟩,⟨(R u27 Z1559 27),(R (R Z6045 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2679 116),Z6936,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3752,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1130 85),Z4945,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1789,Z6313,Z1789,Z1789⟩,⟨Z2834,(R (R Z7090 u18 18) u82 82),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z548 91),(R Z4020 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1250,Z5451,Z1250,Z1250⟩,⟨(R Z2195 u44 44),(R Z6538 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7402 u18 18) u82 82),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4332,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1470,(R Z5749 u56 56),Z1470,Z1470⟩,⟨(R Z2407 u39 39),Z6790,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3280,(R (R (R Z7560 u18 18) u82 82) u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4688,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),Z6094,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2696 116),Z6973,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3792,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1170 u21 21),Z5120,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z1853 108),(R (R Z6356 u18 18) u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2892 116),Z7135,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u74 Z593 74),Z4096,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5521,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2268 108),(R Z6599 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3132 121),Z7448,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z742,Z4412,Z742,Z742⟩,⟨Z1506,(R Z5857 u56 56),Z1506,Z1506⟩,⟨Z2444,Z6829,Z2444,Z2444⟩,⟨Z3351,(R Z7662 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z995,(R Z4761 u8 8),Z995,Z995⟩,⟨Z1635,(R Z6140 u104 104),Z1635,Z1635⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7006,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z384,Z3841,Z384,Z384⟩,⟨Z1193,Z5165,Z1193,Z1193⟩,⟨(R u101 Z1899 101),(R (R Z6389 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2935 121),(R (R Z7315 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z625,(R Z4176 u56 56),Z625,Z625⟩,⟨(R u91 Z1382 91),(R Z5634 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6720,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R Z3183 u46 46),(R (R Z7501 u18 18) u82 82),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z768,Z4488,Z768,Z768⟩,⟨Z1522,Z5970,Z1522,Z1522⟩,⟨(R Z2562 u52 52),(R Z6860 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3390,Z7738,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3692,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1077 85),(R Z4827 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6286,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2795,Z7058,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3879,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1234,Z5267,Z1234,Z1234⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R Z6461 u104 104),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z2954 57),Z7359,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,Z4264,Z673,Z673⟩,⟨(R u27 Z1400 27),(R Z5713 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R Z2377 u106 106) 110),Z6746,(R u110 (R Z2377 u106 106) 110),(R u110 (R Z2377 u106 106) 110)⟩,⟨Z3251,(R (R (R Z7523 u18 18) u82 82) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z793,(R Z4556 u106 106),Z793,Z793⟩,⟨Z1539,(R Z5998 u104 104),Z1539,Z1539⟩,⟨(R Z2616 u52 52),Z6896,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3465,(R Z7790 u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z819,Z4640,Z819,Z819⟩,⟨(R u27 Z1566 27),Z6057,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2684 116),Z6944,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3758,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1137,Z4984,Z1137,Z1137⟩,⟨Z1813,(R Z6318 u104 104),Z1813,Z1813⟩,⟨Z2841,Z7108,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4036 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,Z5462,Z1254,Z1254⟩,⟨(R u108 Z2203 108),Z6562,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7409 u18 18) u82 82),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u110 Z713 110),(R Z4356 u56 56),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u85 Z1481 85),Z5773,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2418,(R (R Z6795 u18 18) u82 82),Z2418,Z2418⟩,⟨(R Z3289 u56 56),Z7633,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),Z4704,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1616,(R Z6100 u128 128),Z1616,Z1616⟩,⟨Z2700,Z6980,Z2700,Z2700⟩⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,⟨(R u85 Z1177 85),Z5138,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u116 Z1860 116),(R (R Z6360 u18 18) u82 82),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2916 57),(R (R Z7151 u104 104) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4116,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1355 u82 82),Z5550,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 (R Z2272 u106 106) 108),(R Z6618 u104 104),(R u108 (R Z2272 u106 106) 108),(R u108 (R Z2272 u106 106) 108)⟩,⟨(R u121 Z3142 121),(R Z7453 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z752,Z4428,Z752,Z752⟩,⟨Z1510,(R Z5871 u56 56),Z1510,Z1510⟩,⟨(R (R Z2458 u44 44) u46 46),Z6839,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3359,Z7680,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z4773 u8 8),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1646,Z6234,Z1646,Z1646⟩,⟨Z2771,(R Z7013 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z391,Z3860,Z391,Z391⟩,⟨Z1202,Z5177,Z1202,Z1202⟩,⟨(R u101 Z1937 101),(R (R Z6393 u18 18) u82 82),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2940 121),Z7333,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z642,Z4192,Z642,Z642⟩,⟨(R u91 Z1387 91),Z5657,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z6726,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u110 Z3194 110),(R (R Z7507 u18 18) u82 82),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z773,Z4508,Z773,Z773⟩,⟨Z1527,(R (R Z5976 u18 18) u82 82),Z1527,Z1527⟩,⟨(R (R Z2567 u18 18) u52 52),Z6876,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,⟨Z3436,(R Z7745 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z174,Z3708,Z174,Z174⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4852 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1734 u38 38),(R (R Z6294 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2801,Z7070,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z497 74),Z3891,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1238,(R Z5308 u56 56),Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z6476,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),Z7367,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z4280 u106 106),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u27 Z1404 27),(R (R Z5721 u56 56) u106 106),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 (R Z2381 u106 106) 110),Z6769,(R u110 (R Z2381 u106 106) 110),(R u110 (R Z2381 u106 106) 110)⟩,⟨(R Z3259 u128 128),(R (R (R Z7530 u18 18) u82 82) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z801 u8 8),Z4572,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1543,Z6010,Z1543,Z1543⟩,⟨(R u116 Z2623 116),(R (R Z6918 u18 18) u82 82),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3472,(R Z7815 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z823,Z4656,Z823,Z823⟩,⟨(R u91 Z1580 91),Z6068,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2688 116),(R (R Z6949 u18 18) u82 82),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z289,Z3776,Z289,Z289⟩,⟨Z1154,(R Z5053 u56 56),Z1154,Z1154⟩,⟨Z1818,Z6338,Z1818,Z1818⟩,⟨Z2853,Z7116,Z2853,Z2853⟩⟩,⟨⟨Z570,Z4052,Z570,Z570⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5472,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,(R Z6570 u104 104),Z2222,Z2222⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7426 u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u110 Z717 110),Z4372,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u85 Z1493 85),(R (R Z5798 u56 56) u106 106),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2429,(R (R Z6801 u18 18) u82 82),Z2429,Z2429⟩,⟨Z3322,Z7647,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3603,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z971 91),(R Z4720 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1624,(R (R Z6114 u18 18) u82 82),Z1624,Z1624⟩,⟨(R u37 Z2714 37),Z6990,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z347 u69 69),Z3823,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1182,(R Z5144 u56 56),Z1182,Z1182⟩,⟨(R u101 Z1889 101),(R (R Z6364 u18 18) u82 82),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2926 57),(R Z7299 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4140,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1367 27),Z5591,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2276,(R (R Z6628 u104 104) u128 128),Z2276,Z2276⟩,⟨Z3155,(R Z7465 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z757,Z4448,Z757,Z757⟩,⟨Z1514,Z5906,Z1514,Z1514⟩,⟨(R u110 (R u108 Z2474 108) 110),Z6846,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,⟨Z3376,Z7694,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1025 116),(R Z4782 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1655 u128 128),Z6247,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2778 u38 38),Z7029,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z402 u104 104),Z3864,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5189 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1941 101),(R (R (R Z6398 u18 18) u82 82) u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2946,Z7340,Z2946,Z2946⟩⟩,⟨⟨Z656,Z4224,Z656,Z656⟩,⟨(R u91 Z1392 91),Z5662,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2358 110),Z6732,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u110 Z3204 110),(R (R Z7512 u18 18) u82 82),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z777,Z4524,Z777,Z777⟩,⟨Z1531,Z5986,Z1531,Z1531⟩,⟨(R u116 Z2578 116),(R Z6883 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3443,(R Z7762 u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z188,Z3716,Z188,Z188⟩,⟨Z1110,(R Z4861 u8 8),Z1110,Z1110⟩,⟨(R Z1760 u106 106),Z6303,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2805,Z7077,Z2805,Z2805⟩⟩,⟨⟨(R (R u74 Z508 74) u106 106),(R Z3988 u8 8),(R (R u74 Z508 74) u106 106),(R (R u74 Z508 74) u106 106)⟩,⟨Z1242,Z5381,Z1242,Z1242⟩,⟨(R (R Z2138 u44 44) u46 46),Z6495,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2981 121),(R Z7375 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z700,Z4296,Z700,Z700⟩,⟨(R u91 Z1424 91),Z5732,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,Z6776,Z2389,Z2389⟩,⟨Z3265,(R (R Z7537 u18 18) u82 82),Z3265,Z3265⟩⟩,⟨⟨Z805,Z4588,Z805,Z805⟩,⟨Z1547,(R Z6025 u128 128),Z1547,Z1547⟩,⟨(R u116 Z2630 116),(R Z6924 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3508,(R Z7848 u128 128),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z827,Z4672,Z827,Z827⟩,⟨(R u91 Z1590 91),Z6084,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2692 116),(R (R Z6956 u18 18) u82 82),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3784,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1158,Z5078,Z1158,Z1158⟩,⟨Z1831,(R Z6346 u128 128),Z1831,Z1831⟩,⟨Z2857,Z7128,Z2857,Z2857⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4072,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5505 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2258 108),Z6590,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3106 57),Z7434,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z729,Z4396,Z729,Z729⟩,⟨Z1502,(R Z5834 u56 56),Z1502,Z1502⟩,⟨Z2433,Z6819,Z2433,Z2433⟩,⟨Z3339,Z7655,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R Z4751 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1629,Z6128,Z1629,Z1629⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6998,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3833,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1187 85),(R Z5153 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1894 101),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2931 121),(R (R Z7309 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4156 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),(R Z5604 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2294 37),Z6713,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3173,Z7481,Z3173,Z3173⟩⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨Z1518,Z5958,Z1518,Z1518⟩,⟨Z2537,Z6853,Z2537,Z2537⟩,⟨Z3384,(R Z7709 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,⟨(R u116 Z1035 116),(R Z4802 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6258,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2788,(R Z7036 u128 128),Z2788,Z2788⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1230,Z5247,Z1230,Z1230⟩,⟨(R u101 Z1998 101),Z6456,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2950 57),Z7351,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4244,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1396 27),(R Z5704 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2370 110),Z6739,(R u110 Z2370 110),(R u110 Z2370 110)⟩,⟨Z3219,(R (R Z7519 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨Z783,(R Z4540 u56 56),Z783,Z783⟩,⟨Z1535,Z5993,Z1535,Z1535⟩,⟨(R Z2592 u82 82),Z6890,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3452,(R Z7773 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z192,Z3722,Z192,Z192⟩,⟨(R u85 Z1123 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1765,Z6309,Z1765,Z1765⟩,⟨(R (R Z2827 u39 39) u56 56),(R (R Z7084 u18 18) u82 82),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4004 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1246,Z5440,Z1246,Z1246⟩,⟨Z2170,Z6524,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7396 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),Z4312,(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u91 Z1428 91),(R Z5739 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,⟨Z3271,(R (R (R Z7544 u18 18) u82 82) u104 104),Z3271,Z3271⟩⟩,⟨⟨Z810,(R Z4604 u106 106),Z810,Z810⟩,⟨Z1552,Z6038,Z1552,Z1552⟩,⟨(R u116 Z2675 116),(R Z6931 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z816,Z4624,Z816,Z816⟩,⟨(R u27 Z1560 27),(R (R Z6046 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2680 116),(R Z6938 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z247,Z3754,Z247,Z247⟩,⟨(R u85 Z1131 85),Z4959,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1791 u39 39),Z6314,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2837,(R (R Z7092 u18 18) u82 82),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z550 91),(R Z4024 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1251,Z5454,Z1251,Z1251⟩,⟨(R u108 Z2197 108),Z6550,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7403 u18 18) u82 82) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R Z4336 u106 106),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨(R u85 Z1475 85),Z5751,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2408 u39 39),Z6791,(R Z2408 u39 39),(R Z2408 u39 39)⟩,⟨Z3283,(R (R Z7564 u18 18) u82 82),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨(R u85 (R u65 Z875 65) 85),Z4692,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),Z6095,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2697 116),(R Z6974 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3810,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1173,(R Z5123 u56 56),Z1173,Z1173⟩,⟨(R u116 Z1854 116),(R (R Z6357 u18 18) u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2898 116),(R Z7136 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4100,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u74 Z1345 74),Z5529,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2269 108),(R Z6600 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3136 121),Z7450,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z747,Z4416,Z747,Z747⟩,⟨Z1507,(R Z5859 u56 56),Z1507,Z1507⟩,⟨Z2445,Z6830,Z2445,Z2445⟩,⟨Z3352,(R Z7664 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1006,(R (R Z4764 u8 8) u56 56),Z1006,Z1006⟩,⟨Z1640,Z6150,Z1640,Z1640⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7007,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z385,Z3854,Z385,Z385⟩,⟨Z1194,Z5172,Z1194,Z1194⟩,⟨(R u101 Z1901 101),(R (R Z6390 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2936 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z628,Z4180,Z628,Z628⟩,⟨(R u91 Z1383 91),(R Z5647 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6721,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R Z3184 u46 46),(R (R Z7502 u18 18) u82 82),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z770,Z4492,Z770,Z770⟩,⟨Z1523,(R (R Z5973 u18 18) u82 82),Z1523,Z1523⟩,⟨(R (R Z2563 u18 18) u52 52),(R Z6861 u104 104),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,⟨Z3401,Z7739,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3694,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4834 u8 8) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6288,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2797,(R Z7060 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R Z6462 u104 104),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2955 57),Z7360,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z674,Z4268,Z674,Z674⟩,⟨(R u27 Z1401 27),Z5714,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R Z2378 u106 106) 110),(R Z6747 u128 128),(R u110 (R Z2378 u106 106) 110),(R u110 (R Z2378 u106 106) 110)⟩,⟨Z3252,(R (R Z7526 u18 18) u82 82),Z3252,Z3252⟩⟩,⟨⟨Z796,Z4560,Z796,Z796⟩,⟨Z1540,(R Z5999 u104 104),Z1540,Z1540⟩,⟨(R Z2618 u52 52),Z6898,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3469,(R Z7795 u128 128),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z820,Z4644,Z820,Z820⟩,⟨(R u27 Z1570 27),Z6062,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2685 116),(R Z6945 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1141,Z5005,Z1141,Z1141⟩,⟨Z1814,Z6329,Z1814,Z1814⟩,⟨Z2842,Z7109,Z2842,Z2842⟩⟩,⟨⟨(R u91 Z558 91),(R Z4040 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5463,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2205 108),Z6564,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3074 u52 52),(R (R (R Z7410 u18 18) u82 82) u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u74 Z714 74),Z4360,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u85 Z1482 85),(R Z5785 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2424,(R (R Z6796 u18 18) u82 82),Z2424,Z2424⟩,⟨Z3317,Z7640,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z4708,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1620,Z6110,Z1620,Z1620⟩,⟨(R u37 Z2703 37),Z6982,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z334,Z3818,Z334,Z334⟩,⟨(R u85 Z1178 85),(R Z5139 u106 106),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6361 u18 18) u82 82),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2917 57),(R Z7166 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4120,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1363 27),(R Z5568 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 (R Z2273 u106 106) 108),(R Z6620 u104 104),(R u108 (R Z2273 u106 106) 108),(R u108 (R Z2273 u106 106) 108)⟩,⟨(R u121 Z3143 121),Z7458,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z753,Z4432,Z753,Z753⟩,⟨Z1511,Z5894,Z1511,Z1511⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z6840 u104 104),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3372,(R Z7681 u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1014 u52 52),(R Z4774 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1649,(R (R Z6237 u18 18) u82 82),Z1649,Z1649⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7014 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z393,Z3861,Z393,Z393⟩,⟨Z1203,(R Z5179 u56 56),Z1203,Z1203⟩,⟨(R u101 Z1938 101),(R (R Z6394 u18 18) u82 82),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2941 121),Z7334,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z643,Z4196,Z643,Z643⟩,⟨(R u91 Z1388 91),Z5658,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z6728,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u110 Z3201 110),(R (R Z7509 u18 18) u82 82),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z774,Z4512,Z774,Z774⟩,⟨Z1528,Z5981,Z1528,Z1528⟩,⟨(R u116 Z2568 116),(R Z6877 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3437,(R (R Z7747 u104 104) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z180,Z3712,Z180,Z180⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4855 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1735 u38 38),(R (R Z6295 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2802,Z7071,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z499 74),(R Z3976 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1239,(R Z5309 u56 56),Z1239,Z1239⟩,⟨(R u57 Z2070 57),(R Z6489 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2976 121),Z7368,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z4284,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨(R u91 Z1421 91),(R Z5724 u106 106),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z6770,Z2382,Z2382⟩,⟨(R Z3260 u128 128),(R (R (R Z7531 u18 18) u82 82) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4576 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1544,Z6012,Z1544,Z1544⟩,⟨(R u116 Z2624 116),Z6920,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3475,(R (R Z7816 u104 104) u128 128),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z824,(R Z4660 u56 56),Z824,Z824⟩,⟨(R u91 Z1584 91),(R Z6070 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2689 116),(R (R Z6950 u18 18) u82 82),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3778,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨Z1819,Z6340,Z1819,Z1819⟩,⟨Z2854,Z7118,Z2854,Z2854⟩⟩,⟨⟨Z582,Z4060,Z582,Z582⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5490 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2254 108),(R Z6572 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3094 108),Z7429,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z724,Z4380,Z724,Z724⟩,⟨Z1496,(R Z5819 u56 56),Z1496,Z1496⟩,⟨Z2430,(R (R Z6803 u18 18) u82 82),Z2430,Z2430⟩,⟨Z3327,Z7649,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z973 91),Z4724,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1625,(R (R Z6115 u18 18) u82 82),Z1625,Z1625⟩,⟨(R u101 Z2729 101),Z6992,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z348 u69 69),Z3824,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1183,Z5145,Z1183,Z1183⟩,⟨(R u101 Z1890 101),(R (R Z6365 u18 18) u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2928 57),Z7304,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z608,Z4144,Z608,Z608⟩,⟨(R u27 Z1368 27),Z5595,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2287 37),Z6678,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3158,(R Z7466 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z758,(R Z4456 u56 56),Z758,Z758⟩,⟨Z1515,Z5918,Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R Z6847 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3378,Z7695,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1032,(R Z4783 u8 8),Z1032,Z1032⟩,⟨(R Z1656 u128 128),Z6249,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7030 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z403 u104 104),Z3866,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5211,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1995 101),(R (R (R Z6400 u18 18) u82 82) u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2947 57),Z7341,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,Z4228,Z660,Z660⟩,⟨(R u91 Z1393 91),Z5671,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2359 110),Z6733,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R Z3206 u128 128),(R (R Z7513 u18 18) u82 82),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z778,Z4528,Z778,Z778⟩,⟨Z1532,Z5988,Z1532,Z1532⟩,⟨(R u116 Z2579 116),Z6886,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3445,(R Z7767 u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z189,Z3718,Z189,Z189⟩,⟨Z1111,(R (R Z4864 u8 8) u56 56),Z1111,Z1111⟩,⟨Z1761,Z6305,Z1761,Z1761⟩,⟨Z2806,Z7079,Z2806,Z2806⟩⟩,⟨⟨(R (R u74 Z509 74) u106 106),(R Z3992 u8 8),(R (R u74 Z509 74) u106 106),(R (R u74 Z509 74) u106 106)⟩,⟨Z1243,(R Z5414 u56 56),Z1243,Z1243⟩,⟨(R (R (R Z2139 u10 10) u44 44) u46 46),Z6496,(R (R (R Z2139 u10 10) u44 44) u46 46),(R (R (R Z2139 u10 10) u44 44) u46 46)⟩,⟨(R Z2998 u106 106),(R (R Z7376 u104 104) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u110 Z701 110),(R Z4300 u56 56),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1425 91),(R Z5734 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,Z6777,Z2392,Z2392⟩,⟨Z3267,(R (R (R Z7538 u18 18) u82 82) u128 128),Z3267,Z3267⟩⟩,⟨⟨Z807,(R Z4592 u106 106),Z807,Z807⟩,⟨Z1548,(R Z6026 u128 128),Z1548,Z1548⟩,⟨Z2639,Z6927,Z2639,Z2639⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z828,Z4676,Z828,Z828⟩,⟨(R u91 Z1591 91),Z6090,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2693 116),(R (R Z6957 u18 18) u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3786,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1167,(R Z5098 u56 56),Z1167,Z1167⟩,⟨(R u108 Z1846 108),(R Z6347 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2858,(R Z7129 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z590 u44 44),Z4080,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1307,Z5506,Z1307,Z1307⟩,⟨(R u108 Z2259 108),Z6596,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3111 57),Z7441,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z733,Z4400,Z733,Z733⟩,⟨Z1503,(R Z5847 u56 56),Z1503,Z1503⟩,⟨Z2434,Z6820,Z2434,Z2434⟩,⟨Z3340,Z7657,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z982 91),(R Z4755 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1630,Z6130,Z1630,Z1630⟩,⟨(R u101 Z2738 101),Z6999,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z380,Z3835,Z380,Z380⟩,⟨(R u85 Z1188 85),Z5156,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1895 101),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,⟨(R u91 Z1379 91),Z5605,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2296 37),Z6715,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3179 u46 46),Z7486,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z764,Z4472,Z764,Z764⟩,⟨Z1519,Z5965,Z1519,Z1519⟩,⟨Z2541,Z6854,Z2541,Z2541⟩,⟨Z3385,Z7724,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨(R Z1036 u82 82),(R Z4806 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6262 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2790,(R (R Z7054 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R Z429 u10 10),Z3875,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1231,Z5261,Z1231,Z1231⟩,⟨(R u101 Z1999 101),Z6457,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2951 57),Z7353,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4248,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5708 u106 106),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2371 110),(R Z6740 u104 104),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3225,(R (R Z7520 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨Z784,Z4544,Z784,Z784⟩,⟨Z1536,Z5994,Z1536,Z1536⟩,⟨Z2594,Z6891,Z2594,Z2594⟩,⟨Z3456,(R Z7774 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z193,Z3724,Z193,Z193⟩,⟨(R u85 Z1124 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1773,Z6310,Z1773,Z1773⟩,⟨(R (R Z2829 u39 39) u56 56),(R (R Z7085 u18 18) u82 82),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4008 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1247,Z5443,Z1247,Z1247⟩,⟨Z2181,Z6527,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7399 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u110 Z706 110),Z4320,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1446,Z5742,Z1446,Z1446⟩,⟨(R Z2403 u39 39),Z6784,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3274,(R (R (R (R Z7545 u18 18) u82 82) u104 104) u128 128),Z3274,Z3274⟩⟩,⟨⟨Z811,(R (R Z4608 u56 56) u106 106),Z811,Z811⟩,⟨Z1553,Z6040,Z1553,Z1553⟩,⟨(R u116 Z2676 116),(R (R Z6932 u18 18) u82 82),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z817,Z4628,Z817,Z817⟩,⟨(R u27 Z1564 27),(R (R Z6047 u18 18) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2681 116),Z6941,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3756,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1135,(R Z4962 u56 56),Z1135,Z1135⟩,⟨Z1799,Z6316,Z1799,Z1799⟩,⟨Z2839,(R (R Z7093 u18 18) u82 82),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z554 91),(R Z4028 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1252,(R Z5460 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2198 108),Z6552,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7406 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z711,Z4344,Z711,Z711⟩,⟨Z1476,Z5752,Z1476,Z1476⟩,⟨Z2414,(R Z6792 u128 128),Z2414,Z2414⟩,⟨(R Z3285 u56 56),(R (R (R Z7565 u18 18) u82 82) u128 128),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R Z4696 u56 56),Z936,Z936⟩,⟨Z1606,Z6096,Z1606,Z1606⟩,⟨(R u116 Z2698 116),Z6977,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z326 u39 39),Z3811,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u85 Z1175 85),Z5124,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6358 u18 18) u82 82),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7144 u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z596,(R Z4108 u56 56),Z596,Z596⟩,⟨Z1346,Z5535,Z1346,Z1346⟩,⟨(R u108 (R Z2270 u106 106) 108),(R Z6609 u104 104),(R u108 (R Z2270 u106 106) 108),(R u108 (R Z2270 u106 106) 108)⟩,⟨(R u121 Z3137 121),Z7451,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z749,Z4420,Z749,Z749⟩,⟨Z1508,(R Z5869 u56 56),Z1508,Z1508⟩,⟨Z2455,Z6836,Z2455,Z2455⟩,⟨Z3353,(R Z7665 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z113,Z3635,Z113,Z113⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4767 u8 8),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1643,(R Z6166 u128 128),Z1643,Z1643⟩,⟨Z2753,(R Z7008 u128 128),Z2753,Z2753⟩⟩,⟨⟨Z387,Z3858,Z387,Z387⟩,⟨Z1199,(R Z5174 u56 56),Z1199,Z1199⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6391 u18 18) u82 82),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2938 121),(R (R Z7318 u18 18) u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z639,Z4184,Z639,Z639⟩,⟨(R u91 Z1384 91),(R Z5649 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6722,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u110 Z3192 110),(R (R Z7503 u18 18) u82 82),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z771,(R Z4500 u56 56),Z771,Z771⟩,⟨Z1525,(R (R Z5974 u18 18) u82 82),Z1525,Z1525⟩,⟨(R (R Z2564 u18 18) u52 52),(R (R Z6862 u104 104) u128 128),(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,⟨Z3432,(R Z7740 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3696,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4838 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1712,(R Z6289 u128 128),Z1712,Z1712⟩,⟨Z2799,Z7066,Z2799,Z2799⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1236,(R Z5294 u56 56),Z1236,Z1236⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z6473,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2956 57),(R Z7361 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z679,Z4272,Z679,Z679⟩,⟨(R u27 Z1402 27),Z5716,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2379 110),(R (R Z6765 u18 18) u82 82),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3257,(R (R Z7528 u18 18) u82 82),Z3257,Z3257⟩⟩,⟨⟨(R Z798 u8 8),Z4564,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1541,(R Z6000 u104 104),Z1541,Z1541⟩,⟨(R Z2619 u52 52),Z6899,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3470,(R Z7809 u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z821,Z4648,Z821,Z821⟩,⟨(R u27 Z1571 27),Z6064,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2686 116),(R (R Z6947 u18 18) u82 82),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨(R Z1147 u82 82),(R Z5038 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1815,Z6330,Z1815,Z1815⟩,⟨Z2843,Z7113,Z2843,Z2843⟩⟩,⟨⟨Z560,(R Z4044 u8 8),Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5466,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,(R Z6566 u128 128),Z2207,Z2207⟩,⟨(R (R Z3076 u44 44) u52 52),Z7424,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),Z4364,(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨Z1483,Z5787,Z1483,Z1483⟩,⟨Z2427,(R (R Z6797 u18 18) u82 82),Z2427,Z2427⟩,⟨Z3319,Z7643,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3595,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z954 27),(R Z4712 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,Z6112,Z1621,Z1621⟩,⟨(R u37 Z2708 37),Z6983,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z335,Z3820,Z335,Z335⟩,⟨Z1180,Z5141,Z1180,Z1180⟩,⟨(R u37 Z1885 37),(R (R Z6362 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2918 57),(R (R Z7293 u18 18) u82 82),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4124,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1364 27),(R Z5583 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2274 108),(R Z6624 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3144 121),(R Z7460 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z754,(R Z4436 u106 106),Z754,Z754⟩,⟨Z1512,(R (R Z5898 u18 18) u82 82),Z1512,Z1512⟩,⟨(R u110 Z2465 110),Z6843,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3373,(R Z7686 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,(R Z4777 u8 8),Z1021,Z1021⟩,⟨Z1653,(R (R Z6238 u18 18) u82 82),Z1653,Z1653⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7015 u104 104) u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z396,Z3862,Z396,Z396⟩,⟨Z1206,(R Z5187 u56 56),Z1206,Z1206⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z6395 u18 18) u82 82),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2942 121),(R Z7335 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z644,Z4212,Z644,Z644⟩,⟨(R u91 Z1389 91),(R Z5659 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z6729,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3202,(R (R Z7510 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨Z775,Z4516,Z775,Z775⟩,⟨Z1529,Z5982,Z1529,Z1529⟩,⟨(R u116 Z2570 116),Z6881,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3439,Z7760,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3713,Z185,Z185⟩,⟨Z1095,(R Z4857 u8 8),Z1095,Z1095⟩,⟨(R Z1737 u38 38),(R (R Z6296 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2803,Z7072,Z2803,Z2803⟩⟩,⟨⟨(R u74 Z506 74),(R Z3980 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1240,Z5353,Z1240,Z1240⟩,⟨(R u57 Z2076 57),Z6493,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2977 121),(R Z7372 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4288,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1422 91),Z5725,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2385,(R Z6771 u104 104),Z2385,Z2385⟩,⟨(R Z3262 u128 128),(R (R Z7534 u18 18) u82 82),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z803 u8 8),Z4580,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1545,Z6018,Z1545,Z1545⟩,⟨(R u116 Z2626 116),Z6922,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3479,(R (R Z7817 u104 104) u128 128),Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z825,Z4664,Z825,Z825⟩,⟨(R u91 Z1585 91),(R Z6072 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2690 116),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3780,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1156,Z5066,Z1156,Z1156⟩,⟨Z1822,Z6344,Z1822,Z1822⟩,⟨Z2855,Z7125,Z2855,Z2855⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4064,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5503 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2255 108),Z6581,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7431,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z726,Z4384,Z726,Z726⟩,⟨Z1500,Z5829,Z1500,Z1500⟩,⟨Z2431,(R (R Z6804 u18 18) u82 82),Z2431,Z2431⟩,⟨Z3331,Z7650,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3614,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z977 91),Z4728,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,(R (R Z6116 u18 18) u82 82),Z1626,Z1626⟩,⟨(R u101 Z2732 101),(R Z6993 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z349 u69 69),Z3825,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1184,Z5147,Z1184,Z1184⟩,⟨(R u101 Z1891 101),(R (R Z6366 u18 18) u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2929 57),(R Z7306 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4148,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1369 27),Z5598,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2290 37),(R Z6710 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3160,(R (R Z7467 u104 104) u128 128),Z3160,Z3160⟩⟩,⟨⟨Z759,Z4460,Z759,Z759⟩,⟨Z1516,Z5954,Z1516,Z1516⟩,⟨(R u57 Z2497 57),(R Z6848 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3380,Z7702,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1033 116),(R Z4798 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1657 u128 128),Z6254,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2781,Z7034,Z2781,Z2781⟩⟩,⟨⟨(R Z404 u104 104),Z3868,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5218 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1996 101),Z6449,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2948 57),Z7343,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4232,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,(R Z5689 u56 56),Z1394,Z1394⟩,⟨(R u110 Z2365 110),(R (R Z6734 u18 18) u82 82),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3211,(R (R (R Z7514 u18 18) u82 82) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z780,Z4532,Z780,Z780⟩,⟨Z1533,Z5989,Z1533,Z1533⟩,⟨(R u116 Z2581 116),(R (R Z6887 u18 18) u82 82),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3446,(R Z7768 u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z190,Z3719,Z190,Z190⟩,⟨Z1115,(R Z4867 u8 8),Z1115,Z1115⟩,⟨(R Z1762 u106 106),Z6306,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2819,(R Z7081 u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R Z3996 u8 8),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1244,Z5436,Z1244,Z1244⟩,⟨(R (R (R Z2140 u10 10) u44 44) u46 46),Z6497,(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R (R Z2140 u10 10) u44 44) u46 46)⟩,⟨Z2999,Z7390,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z702 74),Z4304,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1426 91),Z5735,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2395,(R (R Z6779 u18 18) u82 82),Z2395,Z2395⟩,⟨Z3268,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3268,Z3268⟩⟩,⟨⟨Z808,(R Z4596 u106 106),Z808,Z808⟩,⟨Z1550,(R Z6028 u128 128),Z1550,Z1550⟩,⟨Z2646,Z6929,Z2646,Z2646⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z829,(R Z4680 u56 56),Z829,Z829⟩,⟨(R u91 Z1592 91),Z6092,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2694 116),(R (R (R Z6958 u18 18) u82 82) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z300,Z3789,Z300,Z300⟩,⟨Z1168,Z5099,Z1168,Z1168⟩,⟨(R u116 Z1847 116),(R (R Z6353 u18 18) u82 82),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2886 116),Z7132,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4084,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1329 u18 18),Z5507,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2266 108),(R Z6597 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3112 57),Z7442,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z737,Z4404,Z737,Z737⟩,⟨Z1504,(R Z5848 u56 56),Z1504,Z1504⟩,⟨Z2435,(R Z6821 u104 104),Z2435,Z2435⟩,⟨Z3341,Z7658,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,(R Z4756 u8 8),Z985,Z985⟩,⟨Z1632,Z6134,Z1632,Z1632⟩,⟨(R u101 Z2740 101),(R Z7000 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z381,Z3839,Z381,Z381⟩,⟨(R u85 Z1189 85),(R Z5158 u106 106),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1896 101),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2933 121),(R (R Z7311 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,⟨(R u91 Z1380 91),Z5607,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2299 u46 46),Z6716,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R Z3181 u46 46),(R Z7487 u128 128),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z765,Z4476,Z765,Z765⟩,⟨Z1520,Z5966,Z1520,Z1520⟩,⟨Z2547,(R Z6855 u128 128),Z2547,Z2547⟩,⟨Z3386,(R Z7733 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,⟨(R u85 Z1070 85),(R (R Z4809 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6264 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2792,Z7056,Z2792,Z2792⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3876,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1232,(R Z5264 u56 56),Z1232,Z1232⟩,⟨(R u101 Z2000 101),Z6458,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2952 57),(R Z7354 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4252,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),Z5709,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2375 110),Z6743,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3227,(R (R (R Z7521 u18 18) u82 82) u128 128),Z3227,Z3227⟩⟩,⟨⟨Z787,Z4548,Z787,Z787⟩,⟨Z1537,Z5996,Z1537,Z1537⟩,⟨Z2606,Z6892,Z2606,Z2606⟩,⟨Z3460,(R (R Z7775 u104 104) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3735,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1125 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1787 u39 39),Z6311,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7086 u18 18) u82 82),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4012 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1248,Z5447,Z1248,Z1248⟩,⟨(R Z2193 u44 44),Z6534,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7400 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4324,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1447,(R Z5747 u56 56),Z1447,Z1447⟩,⟨(R Z2404 u39 39),(R Z6785 u104 104),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3276,(R (R Z7558 u18 18) u82 82),Z3276,Z3276⟩⟩,⟨⟨Z812,(R Z4612 u106 106),Z812,Z812⟩,⟨(R u27 Z1554 27),Z6042,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2677 116),Z6934,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35874 ok35874)
