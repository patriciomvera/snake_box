import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s33274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 107763951239216) (lf 57349)) (node (lf 122606352326807) (lf 1008922877850550356) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697948) (lf 846775146168942612) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140752589652128) (lf 8117261023746805940236) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 1122313) (lf 3522881) (lf 8560289157077627813956) (lf 1122313)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 882808893070671932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846282987) (lf 8117261024846317568014) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403519221903) (lf 8264979100320919928860) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 17180917811) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 7305703368091958116372) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618172539877081226) (lf 878288799225069596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543129) (lf 806225706286743560) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861204) (lf 7305631303900850290696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138711704186634747966) (lf 10335420442) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1138823) (lf 3408153) (lf 127555160834096) (lf 1138823)) (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 882790197346467866) (lf 17114325179) (lf 17114325179)) (node (lf 15638241507) (lf 96766418878476) (lf 15638241507) (lf 15638241507))) (node (node (lf 900812294652502148) (lf 3293515) (lf 8560280150977884684358) (lf 900812294652502148)) (node (lf 1384489) (lf 17047289982) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 107764152664132) (lf 127007083520135) (lf 127007083520135)) (node (lf 909417) (lf 7305757407988951777294) (lf 909417) (lf 909417))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 12953460911) (lf 8265105201110486532124) (lf 12953460911) (lf 12953460911)) (node (lf 121510330785941) (lf 1071984262649856104) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 9932767252) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129505521677) (lf 1134992877333479452) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228358203) (lf 1112511162878771208) (lf 4228358203) (lf 4228358203)) (node (lf 9298167940976811278492) (lf 7305793433487435923464) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841377) (lf 8781695098869074690074) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630618117) (lf 3408169) (lf 108864268189756) (lf 4630618117)) (node (lf 106113677910169) (lf 136349643374616) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421873) (lf 1112519960179884058) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608413863) (lf 9445615748240659480588) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1216014783430770703) (lf 3359067) (lf 1071978764487606352) (lf 1216014783430770703)) (node (lf 15637881001) (lf 7084252369413516525592) (lf 15637881001) (lf 15637881001)) (node (lf 647235) (lf 16577511494) (lf 647235) (lf 647235)) (node (lf 13577380159482652917808) (lf 990869989521752078) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 31337759285257) (lf 11275427880) (lf 31337759285257) (lf 31337759285257)) (node (lf 11363716799950966136882) (lf 7822257249148155150376) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631447) (lf 5682236760618164142088) (lf 122609976631447) (lf 122609976631447)) (node (lf 8255135803) (lf 9445732846229017837588) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521223348365) (lf 878307491728326696) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 98415686582284) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 130851011411976) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926620958785) (lf 107762877497376) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 8191246189211708604484) (lf 4764803079)) (node (lf 1368227) (lf 95668115193886) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545760) (lf 882803945067020336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258153) (lf 8560280119092047478796) (lf 7047258153) (lf 7047258153))) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 9445732885811436437596) (lf 7748434236364146507923)) (node (lf 1548429) (lf 7895918118056491204636) (lf 1548429) (lf 1548429)) (node (lf 14832738445) (lf 135805256138832) (lf 14832738445) (lf 14832738445)) (node (lf 1728691) (lf 7305604288900155785236) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 9298276011418640646208) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 666607517010395144) (lf 14967087323) (lf 14967087323)) (node (lf 8389369917) (lf 8560081968405024210970) (lf 8389369917) (lf 8389369917))) (node (node (lf 1302559) (lf 1135009370007896122) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 891790796242968590) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329633) (lf 6493920523659648335884) (lf 70925010329633) (lf 70925010329633)) (node (lf 1157564758855778496) (lf 130852622024736) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 891809488611885104) (lf 155655)) (node (lf 87421577519247) (lf 1144030866671910996) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 81369229582356) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 6493974566855176880140) (lf 15504023779) (lf 15504023779))) (node (node (lf 1188972293469052934) (lf 3227973) (lf 9445777908613570691140) (lf 1188972293469052934)) (node (lf 6912598055) (lf 123157785346106) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172896167502018) (lf 12616958003) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 720654011073822734) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (node (lf 1071961176731410598) (lf 9371783744745506291740) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698602707) (lf 1044956066809086003) (lf 14698602707) (lf 14698602707)) (node (lf 16443416757) (lf 8191147083631627206676) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477275) (lf 878300893853155356) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 720650710592782344) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 8781370829800298774536) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358985951) (lf 1071941381092147226) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1204363) (lf 3522841) (lf 8560280138883256778800) (lf 1204363)) (node (lf 53328528793625) (lf 1144052856904466556) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 84667764465690) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 8781442889593360089100) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3244369) (lf 9445777909713082318918) (lf 1155085)) (node (lf 10920940896786848227366) (lf 139652339056726) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8486466154191170060422) (lf 16577495108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8657952873) (lf 8781496933888400261134) (lf 8657952873) (lf 8657952873))) (node (node (lf 10671562903) (lf 3473791) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 9298167905236374257692) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 1153057310265835630) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283625) (lf 1071938082557263892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 783713205909569566) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228341787) (lf 806225706555179020) (lf 4228341787) (lf 4228341787)) (node (lf 53332690034775) (lf 8781532959386884407304) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023808577) (lf 7231916398394055458848) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122437) (lf 3162411) (lf 12617121852) (lf 1122437)) (node (lf 123705863938201) (lf 92369446043676) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744801) (lf 87966299349024) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 8781541968785162420236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95667109314694) (lf 3244381) (lf 1153052355081388112) (lf 95667109314694)) (node (lf 128104984289417) (lf 900818891721572376) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679555) (lf 1112519963132674118) (lf 1679555) (lf 1679555)) (node (lf 2023669) (lf 122055320911886) (lf 2023669) (lf 2023669))) (node (node (lf 84122774184073) (lf 12080734260) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622741) (lf 8486529186987256873000) (lf 12416622741) (lf 12416622741)) (node (lf 1108007568553853078) (lf 7231763262812585050120) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 7305631313796454940698) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 1135014320159031342) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 16577036300) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 8560289124092278980616) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002305) (lf 8781532972581023940640) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 13153992772) (lf 4764917767)) (node (lf 1482915) (lf 117658348077086) (lf 1482915) (lf 1482915)) (node (lf 565315) (lf 12013928496) (lf 565315) (lf 565315)) (node (lf 128108608659625) (lf 9445732841830971326476) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46731190542357) (lf 3195245) (lf 9445804944504986124382) (lf 46731190542357)) (node (lf 7449485359) (lf 9371657643955939688476) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 140749501890640) (lf 7449747535) (lf 7449747535)) (node (lf 8121131109) (lf 8559982885914686996500) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437673615379) (lf 16644137080) (lf 32437673615379) (lf 32437673615379)) (node (lf 1466519) (lf 1117018065336205412) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 8559955857719852957704) (lf 14967070931) (lf 14967070931)) (node (lf 139105067049149) (lf 8117414153830718210074) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 34636831121423) (lf 1026927930309902400) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091067) (lf 78073312182286) (lf 16980091067) (lf 16980091067)) (node (lf 70925010214945) (lf 81373255860236) (lf 70925010214945) (lf 70925010214945)) (node (lf 3227907) (lf 8781641058972081029152) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3260687) (lf 8560181059691454447664) (lf 548883)) (node (lf 122606218043535) (lf 1135030264486920288) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 12013699092) (lf 4228243487) (lf 4228243487)) (node (lf 15772442787) (lf 87970325725196) (lf 15772442787) (lf 15772442787))) (node (node (lf 92919001325701) (lf 3162439) (lf 1044943972181082182) (lf 92919001325701)) (node (lf 11342766215) (lf 13423345728) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 990895284127760444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291503) (lf 7231916388498450808846) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (node (lf 1071961176664227982) (lf 1035937875927810076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 1071977669606621276) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 103364025614356) (lf 974951) (lf 974951))) (node (node (lf 51129237069845) (lf 109964250284060) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 74772159815688) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 8191147077034557440008) (lf 139103322218709) (lf 139103322218709)) (node (lf 140204578824415) (lf 127553684439066) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597587) (lf 3293467) (lf 8781695110963702595632) (lf 1597587)) (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567473) (lf 10335182874) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029942616135) (lf 8117414146134136815628) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 147336437276676) (lf 3391829) (lf 15570108496) (lf 147336437276676)) (node (lf 15637749927) (lf 138553498501216) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147913) (lf 1044942877702815812) (lf 128106595147913) (lf 128106595147913)) (node (lf 1056873) (lf 8560172033800502018062) (lf 1056873) (lf 1056873))) (node (node (lf 14429642899) (lf 10201686040) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 9298185919634883772444) (lf 417811) (lf 417811)) (node (lf 1098999269653364884) (lf 6493884492663606050824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284664) (lf 127553281785876) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638235) (lf 1008893187278503966) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001394393243) (lf 806241099718197260) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690001951) (lf 8191246156226359771144) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658067577) (lf 8191147090228696973344) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 130854501072956) (lf 13221601413)) (node (lf 1008894837821505688) (lf 13423050780) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197728433) (lf 12013797408) (lf 141300197728433) (lf 141300197728433)) (node (lf 1908841) (lf 1071933684510752780) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3162463) (lf 140752253354076) (lf 1812111379)) (node (lf 163831125229602) (lf 8265006119719660945432) (lf 163831125229602) (lf 163831125229602)) (node (lf 1794243) (lf 974928) (lf 1794243) (lf 1794243)) (node (lf 2007219) (lf 8560280120191559106574) (lf 2007219) (lf 2007219))) (node (node (lf 101715094446217) (lf 12886040640) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857885867424759956) (lf 8412670162993851039802) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241869907) (lf 8190993954647226564616) (lf 6241869907) (lf 6241869907)) (node (lf 16846250171) (lf 8560009910810986151962) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730837) (lf 1116999922052169780) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810909) (lf 1112516660705427468) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144037465621446814) (lf 9445804897225986129928) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224751841) (lf 990879885126402080) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208302727) (lf 3195197) (lf 120959433146436) (lf 11208302727)) (node (lf 1876137) (lf 139648580960286) (lf 1876137) (lf 1876137)) (node (lf 1614019) (lf 1112510066051481648) (lf 1614019) (lf 1614019)) (node (lf 128108474212521) (lf 6493920524759159963662) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 8264898035527627112476) (lf 7449600047) (lf 7449600047)) (node (lf 5302181903) (lf 14898937907) (lf 5302181903) (lf 5302181903)) (node (lf 8389566517) (lf 7305631310497920057364) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426366930962) (lf 17046790270) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1368215) (lf 9150621013826612281444) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 7305604282303086018568) (lf 16846119067) (lf 16846119067)) (node (lf 139104664395965) (lf 882790194729222170) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52228882882575) (lf 1135012668542779456) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 16577052686) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490653) (lf 9445399575458545303564) (lf 141302345490653) (lf 141302345490653)) (node (lf 3547567) (lf 9445777888822361391136) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 1044931877553176624) (lf 1138821)) (node (lf 8191210140627843104918) (lf 1117018065000661092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 1071955127537877012) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 6936768482219049484300) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803497552822404) (lf 3162443) (lf 122059079008326) (lf 900803497552822404)) (node (lf 11745419399) (lf 15034024032) (lf 11745419399) (lf 11745419399)) (node (lf 12027736546106338197510) (lf 1071960077420576828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139654017663206) (lf 8117360104038119899150) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362477615) (lf 8412670146501176623132) (lf 4362477615) (lf 4362477615)) (node (lf 51132995510293) (lf 1112516666208354398) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023655) (lf 107762072190996) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 1008892087766876188) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 12013600776) (lf 16711622825) (lf 16711622825)) (node (lf 139103053652125) (lf 7305757404690416893960) (lf 139103053652125) (lf 139103053652125)) (node (lf 9408965512754617893054) (lf 8560280126788628873242) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3211553) (lf 8117450201319434911804) (lf 872488965)) (node (lf 10625756967207516225564) (lf 116558433779736) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241696) (lf 990890334647713818) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777123) (lf 107761535320076) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 25840603750407) (lf 3408215) (lf 1044956066809086032) (lf 25840603750407)) (node (lf 12416589993) (lf 138553766936676) (lf 12416589993) (lf 12416589993)) (node (lf 1044945627757707400) (lf 108857020432435) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1056817) (lf 8560181040999756775438) (lf 1056817) (lf 1056817))) (node (node (lf 1253401) (lf 10469531676) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 9372062967922403770396) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 8190984947447971807240) (lf 1761367) (lf 1761367)) (node (lf 8523849851) (lf 8560280123490093989908) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230805) (lf 1116999920575774750) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126003273486450842) (lf 891789696731340812) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364418591) (lf 1152996279988125704) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658067521) (lf 103364830920736) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3178801) (lf 8560289152679581302844) (lf 1105927)) (node (lf 1008911880453062808) (lf 136349911810076) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695649) (lf 1071944680231256096) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121032807) (lf 127552744914956) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161191059) (lf 3490145) (lf 130857453863016) (lf 14161191059)) (node (lf 163831125229602) (lf 9298167903037351002136) (lf 163831125229602) (lf 163831125229602)) (node (lf 1925259) (lf 135804450734160) (lf 1925259) (lf 1925259)) (node (lf 2056403) (lf 9445777878926756741134) (lf 2056403) (lf 2056403))) (node (node (lf 828750302635278484) (lf 14228676692) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 1026930679088971840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 5682263782215928414216) (lf 6376087579) (lf 6376087579)) (node (lf 8389615709) (lf 7305703371390492999706) (lf 8389615709) (lf 8389615709))) (node (node (lf 8117414157133615939732) (lf 954865384912748602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11658900736126696718364) (lf 1112485874513608718) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 70925010329693) (lf 8117206980551277395980) (lf 70925010329693) (lf 70925010329693)) (node (lf 1157564759124410592) (lf 1153009474127659040) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 140750642741316) (lf 13355835527)) (node (lf 1482885) (lf 138549740404776) (lf 1482885) (lf 1482885)) (node (lf 1613893) (lf 1044933531652653104) (lf 1613893) (lf 1613893)) (node (lf 9150634525732254580904) (lf 6493947546356924235790) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 86321931657363) (lf 3359091) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524477583) (lf 9297915703657241051164) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223439) (lf 15570231400) (lf 6510223439) (lf 6510223439)) (node (lf 16712114405) (lf 8560009907512451268628) (lf 16712114405) (lf 16712114405))) (node (node (lf 6862900449933387776138) (lf 1008913529116033048) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515577) (lf 806221308240166920) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 8191047997842755108872) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606779068) (lf 8781532969282489057306) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 88521357615247) (lf 125357748936804) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685058205) (lf 1044913186862333966) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 7231817308207136849932) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227913) (lf 8117414165925346115632) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8117450194722365145136) (lf 155653)) (node (lf 105014166282383) (lf 1117009268907638868) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 882803943187972116) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 8191048000041778364428) (lf 1859683) (lf 1859683))) (node (node (lf 22541666164741) (lf 3547567) (lf 8781650085962545086532) (lf 22541666164741)) (node (lf 3154452519) (lf 126455917625396) (lf 3154452519) (lf 3154452519)) (node (lf 117111747322053) (lf 1112496872717058108) (lf 117111747322053) (lf 117111747322053)) (node (lf 137454927306978) (lf 8559982882616152113166) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403384938639) (lf 8412553052910864777244) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 17180917879) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 792714903646765076) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 756690508633669660) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 1112470480947937288) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 720650712538939400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138711704186634616894) (lf 990876586591518746) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1204359) (lf 3424537) (lf 130853695766576) (lf 1204359)) (node (lf 35736342749213) (lf 1144050654123114616) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 1112496870435356698) (lf 12819226783) (lf 12819226783)) (node (lf 15369789637) (lf 8117360102938608271372) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155211) (lf 3342667) (lf 8560289158177139441734) (lf 1155211)) (node (lf 26940786663433) (lf 123159530176596) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575462789314) (lf 13153894451) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1056879) (lf 103363622961166) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 9371909845535072895004) (lf 106114751783081) (lf 106114751783081)) (node (lf 117112149942421) (lf 1112519965414375528) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515448) (lf 990873288056635412) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384602653) (lf 1135014318951071772) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094124059) (lf 1044933528968298504) (lf 4094124059) (lf 4094124059)) (node (lf 9298154428528259072156) (lf 107761266884616) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841345) (lf 9445777885523826507802) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 8191246184813662093372) (lf 4630683653)) (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 1153019921233346586) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 108861046964236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9961593105864873598982) (lf 3490139) (lf 1153043558988234832) (lf 9961593105864873598982)) (node (lf 15637749897) (lf 8412417942723020161048) (lf 15637749897) (lf 15637749897)) (node (lf 745551) (lf 990900781685899334) (lf 745551) (lf 745551)) (node (lf 1007715) (lf 1071934784022380558) (lf 1007715) (lf 1007715))) (node (node (lf 31338296188937) (lf 13087604776) (lf 31338296188937) (lf 31338296188937)) (node (lf 93091568025198314593337364) (lf 1026930677478359080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 5903597689503081414664) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114833147) (lf 6493974574551758274586) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914654638229) (lf 1026927928699289640) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311931) (lf 9395658764) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 140746616209416) (lf 123710025162911) (lf 123710025162911)) (node (lf 8657838145) (lf 8117450185926272122912) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 1859747) (lf 105563719991326) (lf 1859747) (lf 1859747)) (node (lf 9445602264933595480224) (lf 882802291974373424) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500738601) (lf 9445723834631716569100) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1220629) (lf 3424615) (lf 8781695135152958406748) (lf 1220629)) (node (lf 12617908364) (lf 8264852999531353325596) (lf 12617908364) (lf 12617908364)) (node (lf 120960037978252) (lf 130853897093200) (lf 120960037978252) (lf 120960037978252)) (node (lf 9224480056518695862450) (lf 693635711844433940) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 15301959780) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 9372062987713613070400) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 81372987424776) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 8781442897289941483546) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18144022454287) (lf 1144021520219095098) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 891790799531458574) (lf 12685107381) (lf 12685107381)) (node (lf 70925010313297) (lf 6936642381429482881036) (lf 70925010313297) (lf 70925010313297)) (node (lf 1157563659344150720) (lf 140748226822176) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 108863462883376) (lf 286727)) (node (lf 105014032031887) (lf 1117015862219309152) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 98416223453204) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 6936696424625011425292) (lf 15772459235) (lf 15772459235))) (node (node (lf 1188972293469052932) (lf 3260741) (lf 9445804930211334963268) (lf 1188972293469052932)) (node (lf 6912532487) (lf 136351925076026) (lf 6912532487) (lf 6912532487)) (node (lf 7822338331541218279556) (lf 12617932860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523735143) (lf 87970459942926) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071953480082833550) (lf 954873082634993692) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134419) (lf 1044956071842349148) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 8560081965106489327636) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521691) (lf 878304192388087836) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 1112485874110955528) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 7231916385199915925512) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304358887647) (lf 1153006175592775706) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335435) (lf 3162395) (lf 8781641067768174051376) (lf 1335435)) (node (lf 53330676293663) (lf 85772107743256) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356260897) (lf 98416626106394) (lf 35738356260897) (lf 35738356260897)) (node (lf 16443547845) (lf 7231970430594467725324) (lf 16443547845) (lf 16443547845))) (node (node (lf 147336437276676) (lf 3260753) (lf 9445804931310846591046) (lf 147336437276676)) (node (lf 89464347826477860678582280) (lf 125359358771296) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575395639430) (lf 990899682174271556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944145) (lf 7305793436785970806798) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893319) (lf 3539327) (lf 10268893319) (lf 10268893319)) (node (lf 434227) (lf 9371954881531346681884) (lf 434227) (lf 434227)) (node (lf 134704470204565) (lf 5239505895649074839560) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641238713) (lf 1153002877057892372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569869) (lf 810734803673841694) (lf 51131384569869) (lf 51131384569869)) (node (lf 8254873627) (lf 806229005090111500) (lf 8254873627) (lf 8254873627)) (node (lf 69825498701915) (lf 9445615746041636225032) (lf 69825498701915) (lf 69825498701915)) (node (lf 8658083937) (lf 792721500716531744) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 120958896275516) (lf 13221568645)) (node (lf 123708011454621) (lf 95667980976156) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 98417028759584) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076843046387410583718) (lf 9395896332) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95668115988618) (lf 3277149) (lf 122060555403356) (lf 95668115988618)) (node (lf 128105521160329) (lf 8264952076524132401176) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794253) (lf 1153030368271532102) (lf 1794253) (lf 1794253)) (node (lf 2056437) (lf 127552879132686) (lf 2056437) (lf 2056437))) (node (node (lf 88520954929289) (lf 13087703092) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685058197) (lf 9150611973642008690728) (lf 12685058197) (lf 12685058197)) (node (lf 9076798001593970114710) (lf 639585919246123016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816747) (lf 720660608143589402) (lf 17114816747) (lf 17114816747))) (node (node (lf 121508719763613) (lf 1144021519413788718) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 1112510063635562508) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144037465621479638) (lf 8781650052977196253192) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358969569) (lf 891800692518862880) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 1044942872669454404) (lf 4765048839)) (node (lf 1876131) (lf 123155906297886) (lf 1876131) (lf 1876131)) (node (lf 581699) (lf 11812134960) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 8781695091172493295628) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801155093) (lf 3244397) (lf 9445804950002544263272) (lf 46732801155093)) (node (lf 61026184060943) (lf 6862945485923151052828) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 140746079264848) (lf 5436465167) (lf 5436465167)) (node (lf 8121131093) (lf 8781343814799604269076) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404224882845128286226) (lf 16644595832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564839) (lf 1117019164847833190) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 8781316786604770230280) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719069) (lf 8560136011600552755226) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52229017165839) (lf 1035935129564659776) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021021) (lf 9529876494) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695200) (lf 8117234002149041668108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 9445723845626832846880) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3293455) (lf 8781541988576371720240) (lf 548899)) (node (lf 122608365592719) (lf 1144037459983581280) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 9933086740) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 8117288045344570212364) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110511187370117) (lf 3211591) (lf 1071965570347958342) (lf 110511187370117)) (node (lf 15503532199) (lf 126456722931776) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1112510066856788028) (lf 1630279) (lf 1630279)) (node (lf 131407411994799) (lf 7305703364793423233038) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 1117002669220626460) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 1044957166320730163) (lf 51132995625029) (lf 51132995625029)) (node (lf 974935) (lf 8117414150532183326740) (lf 974935) (lf 974935))) (node (node (lf 33537051025421) (lf 954848892238331932) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 98415418146824) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928797) (lf 8560081958509419560968) (lf 123709890928797) (lf 123709890928797)) (node (lf 140203773386943) (lf 130852219371546) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3326235) (lf 9445777897618454413360) (lf 1597603)) (node (lf 10625612834976808796184) (lf 102264782405656) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567457) (lf 12013748250) (lf 70922862567457) (lf 70922862567457)) (node (lf 61029808136231) (lf 8560136003903971360780) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13758603405) (lf 3490133) (lf 15972810832) (lf 13758603405)) (node (lf 97318121824393) (lf 139653010145376) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 1071964475467087940) (lf 128106595131529) (lf 128106595131529)) (node (lf 860241) (lf 8781532962685419290638) (lf 860241) (lf 860241))) (node (node (lf 10671546503) (lf 10201096216) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 9371972895929856196636) (lf 1482931) (lf 1482931)) (node (lf 1098995421161226388) (lf 7231754255613330292744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521933496) (lf 130851816718356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682651) (lf 1008913529518686238) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221082) (lf 1112485874379390988) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 9127460872) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590881) (lf 8560081971703559094304) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1220741) (lf 3326251) (lf 140750105870396) (lf 1220741)) (node (lf 8265006124671624773784) (lf 116558702215196) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728417) (lf 16577200160) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274597) (lf 1152998479011381260) (lf 7047274597) (lf 7047274597))) (node (node (lf 5570256915) (lf 3318163) (lf 127558247841886) (lf 5570256915)) (node (lf 19998818338) (lf 9371810764144247308312) (lf 19998818338) (lf 19998818338)) (node (lf 1925315) (lf 2023504) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 8781641049076476379150) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349897) (lf 13087801408) (lf 101715631349897) (lf 101715631349897)) (node (lf 516153) (lf 8486457139288823463994) (lf 516153) (lf 516153)) (node (lf 6241869851) (lf 8559928836122088685576) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 8781370839695903424538) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 1135014320561684532) (lf 121508719730829) (lf 121508719730829)) (node (lf 11658630518499585720348) (lf 1071955127001006092) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1144036915530088606) (lf 6493893502061884063756) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224751809) (lf 999887084515360800) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 122058944790596) (lf 13355786375)) (node (lf 12148088965) (lf 102265856147496) (lf 12148088965) (lf 12148088965)) (node (lf 1630403) (lf 999895880608145456) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 666610815545278478) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371656237074) (lf 3375473) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7449468943) (lf 8412471988117571960860) (lf 7449468943) (lf 7449468943)) (node (lf 7449862223) (lf 16577708126) (lf 7449862223) (lf 7449862223)) (node (lf 7852564565) (lf 720657309608706068) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404369013426501148690) (lf 17047249022) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023591) (lf 9298276031209849946212) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 693629114774667272) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 107762474844186) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52231030431759) (lf 1135014321366990912) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953559197) (lf 1112510063769780238) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212065) (lf 5903651734897633214476) (lf 123710025212065) (lf 123710025212065)) (node (lf 3383707) (lf 7231970450385677025328) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1071953475720052784) (lf 1204357)) (node (lf 8191210140627843104910) (lf 1135032463510175844) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 846775146571595802) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 7231916387398939181068) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812293645844612) (lf 3195211) (lf 127556637229126) (lf 900812293645844612)) (node (lf 15503581351) (lf 15436677222) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504384708614) (lf 1112519962461585468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407344877742) (lf 8191147080333092323342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362477609) (lf 9150539909450900865052) (lf 4362477609) (lf 4362477609)) (node (lf 12544308438262509879364) (lf 1112519964743286878) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023639) (lf 8117450179329202356244) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477269) (lf 1008913529384468508) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 990890333439754248) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 103363220307976) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2105473) (lf 8781641055673546145818) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3277089) (lf 8560172059089269456956) (lf 1409359877)) (node (lf 10625756967207516225560) (lf 123155503644696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268288176160) (lf 1112510064575086618) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108608643271) (lf 8117450174931155845132) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1215997190170861574) (lf 3424599) (lf 1071977664975962192) (lf 1215997190170861574)) (node (lf 11879653513) (lf 138553901154406) (lf 11879653513) (lf 11879653513)) (node (lf 1044945627757707400) (lf 108859637760070) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 663601) (lf 8781541969884674048014) (lf 663601) (lf 663601))) (node (node (lf 13745439023113) (lf 13087506460) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 9372080982320913285148) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 8559919828922833928200) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389615675) (lf 9445723839029763080212) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 1134993976845107230) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 891811141905858572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364353055) (lf 120955406614536) (lf 69825364353055) (lf 69825364353055)) (node (lf 70926889394241) (lf 8117414157129253093408) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 8781695117560772362300) (lf 1006706695)) (node (lf 1335331) (lf 138548935098396) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 846775148047990832) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274537) (lf 130851279847436) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403111059) (lf 3514795) (lf 140753058660456) (lf 10403111059)) (node (lf 1548465) (lf 6862900449926877265948) (lf 1548465) (lf 1548465)) (node (lf 1053962173263921290) (lf 122057803939920) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 2056371) (lf 6493947549655459119124) (lf 2056371) (lf 2056371))) (node (node (lf 828746454143238280) (lf 14362435670) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515699) (lf 9150593972437638709312) (lf 1515699) (lf 1515699)) (node (lf 6107586587) (lf 6493920521460625080328) (lf 6107586587) (lf 6107586587)) (node (lf 8658067549) (lf 96767358402586) (lf 8658067549) (lf 8658067549))) (node (node (lf 8117414157133615939724) (lf 954870335869190202) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187765) (lf 846775145766289422) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 8190993956846249820172) (lf 53332690051105) (lf 53332690051105)) (node (lf 1157564759124410560) (lf 120957017227296) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 8191345268403510935620) (lf 13355901063)) (node (lf 1876149) (lf 102266258800686) (lf 1876149) (lf 1876149)) (node (lf 1459221260487139394) (lf 1112519961656279088) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117020816129196200) (lf 6936669404126758780942) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 99516071190675) (lf 3391859) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221927) (lf 7822203199355556839452) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580942) (lf 16577790056) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114389) (lf 8781370836397368541204) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043492070650799079562) (lf 1116999920173121560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 806222407751811080) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 8781343808202534502408) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548161054572732) (lf 891797393983979546) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 105014166282395) (lf 126457260564582) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091061) (lf 1112516660839645198) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095008) (lf 7305604284502109274124) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260681) (lf 8191201142220318539824) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 8191237171017337569328) (lf 286725)) (node (lf 122606352326799) (lf 1135023663659057236) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 1112496870032703508) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8559982881516640485388) (lf 6913040483) (lf 6913040483))) (node (node (lf 1188963496369373188) (lf 3178821) (lf 9445732872617296904260) (lf 1188963496369373188)) (node (lf 6912548903) (lf 105565599039546) (lf 6912548903) (lf 6912548903)) (node (lf 125908377215173) (lf 891816092325429308) (lf 125908377215173) (lf 125908377215173)) (node (lf 1024101) (lf 6493974567954688507918) (lf 1024101) (lf 1024101))) (node (node (lf 86321931657349) (lf 3375481) (lf 86321931657349) (lf 86321931657349)) (node (lf 131404458745999) (lf 9150422815860589019164) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 999920075568562268) (lf 14698586323) (lf 14698586323)) (node (lf 16443547861) (lf 96766955749396) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236565) (lf 878294296783290396) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 693629112828510216) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 87970057289736) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138711701987074490430) (lf 999883785980477466) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1335431) (lf 3473689) (lf 140749300564016) (lf 1335431)) (node (lf 53328528793629) (lf 1144050657881211000) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 891811142845382682) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644037) (lf 8191147079233580695564) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1171595) (lf 3178833) (lf 8781650087062056714310) (lf 1171595)) (node (lf 31339370061833) (lf 138552693194836) (lf 31339370061833) (lf 31339370061833)) (node (lf 963880284776317062) (lf 13154803780) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909393) (lf 8117414147233648443406) (lf 909393) (lf 909393))) (node (node (lf 5838725143) (lf 3408255) (lf 5838725143) (lf 5838725143)) (node (lf 12953460905) (lf 8412724189696705167388) (lf 12953460905) (lf 12953460905)) (node (lf 134705007206597) (lf 1153049059969204328) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872496543863466164280) (lf 999880487445594132) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537050976269) (lf 1144021518205829148) (lf 33537050976269) (lf 33537050976269)) (node (lf 8254890043) (lf 1112516660436992008) (lf 8254890043) (lf 8254890043)) (node (lf 9298167940976408625308) (lf 8191237149027105013768) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8658083961) (lf 9445804907121590779930) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 8560181066288524214332) (lf 9463472261)) (node (lf 123708011454623) (lf 139648178307096) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1112485875721568288) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 8191246158425383026700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 783713206178758790) (lf 3178845) (lf 1071984262045827152) (lf 783713206178758790)) (node (lf 101716705222793) (lf 9297861658262689251352) (lf 101716705222793) (lf 101716705222793)) (node (lf 745539) (lf 999907980940656710) (lf 745539) (lf 745539)) (node (lf 811091) (lf 1152999578523009038) (lf 811091) (lf 811091))) (node (node (lf 10330428900450345598996) (lf 11678081070) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363716797751741530132) (lf 1035937876733116456) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108007568553951382) (lf 6493893499862860808200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 6936696432321592819738) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682645) (lf 1116999921246863400) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504349) (lf 12013633548) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 8560280116893024223240) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304359002361) (lf 8191237162221244547104) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 8781541999571487998020) (lf 2617368583)) (node (lf 12148088995) (lf 13423067166) (lf 12148088995) (lf 12148088995)) (node (lf 9445602264933327044768) (lf 1112496871911751728) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032745) (lf 8560289126291302236172) (lf 8121032745) (lf 8121032745))) (node (node (lf 46730922074131) (lf 3457383) (lf 9445777921807710224476) (lf 46730922074131)) (node (lf 1433647) (lf 8412426952121298173980) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 135805658841168) (lf 5436465223) (lf 5436465223)) (node (lf 2007157) (lf 84672327663636) (lf 2007157) (lf 2007157))) (node (node (lf 50029859676187) (lf 15302418532) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564851) (lf 1135030264822464608) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 8117233999950018412552) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768221) (lf 7231970438291049119770) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165851) (lf 954870336271843392) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021045) (lf 78070694699022) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 7231790286609372577804) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162371) (lf 8191345248612301635616) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3211535) (lf 8117459201921619902512) (lf 548871)) (node (lf 122606218076303) (lf 1117015865977405536) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 81371847065620) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 7231844329804901122060) (lf 15772475619) (lf 15772475619))) (node (node (lf 92919001325703) (lf 3293509) (lf 13288210502) (lf 92919001325703)) (node (lf 11342766243) (lf 138550948364346) (lf 11342766243) (lf 11342766243)) (node (lf 8412634141899923931268) (lf 12617441340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927727) (lf 8560009904213916385294) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108257235077) (lf 3473785) (lf 117108257235077) (lf 117108257235077)) (node (lf 1071961176731410574) (lf 1008916278163537948) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698569875) (lf 1044956067815817308) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 8781442893991406600212) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 878307490923020316) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 846775145363636232) (lf 12416622745) (lf 12416622745)) (node (lf 121510733455517) (lf 96766150443016) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304358887615) (lf 120956614574106) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597579) (lf 3195163) (lf 8560289146082511536176) (lf 1597579)) (node (lf 35736342732825) (lf 86871619387416) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222010401) (lf 84670381948954) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099005867797004484) (lf 7305757406889440149516) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 17985282052) (lf 3342673) (lf 14764703824) (lf 17985282052)) (node (lf 11879653543) (lf 126458870415456) (lf 11879653543) (lf 11879653543)) (node (lf 128106595147973) (lf 1112510067393658948) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657952849) (lf 882783597659455502) (lf 8657952849) (lf 8657952849))) (node (node (lf 14429659287) (lf 1138755) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 8486529180390187106332) (lf 483379) (lf 483379)) (node (lf 1098999269653364932) (lf 5460866824533992112136) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956185273) (lf 120956211920916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521223397525) (lf 837756401438113822) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550665754) (lf 1112473779751305228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034719) (lf 891787498379329544) (lf 53332690034719) (lf 53332690034719)) (node (lf 8658083905) (lf 96767761055776) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 122058407919676) (lf 10000375941)) (node (lf 123708011454617) (lf 102265050841116) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 135800424103968) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 990868890010124300) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206178758790) (lf 3293533) (lf 127558113624156) (lf 783713206178758790)) (node (lf 8560118009301034123400) (lf 900822190256504856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925325) (lf 655411) (lf 1925325) (lf 1925325)) (node (lf 2007267) (lf 130851414065166) (lf 2007267) (lf 2007267))) (node (node (lf 88520954912905) (lf 12483387450) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460757) (lf 9150620980841263448104) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 78074452492296) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 87971265249306) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386137229) (lf 878307492533633076) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311925) (lf 999897532962947084) (lf 68723839311925) (lf 68723839311925)) (node (lf 1008928926708973726) (lf 9445732839631948070920) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304358969537) (lf 108862389141536) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 1071964470836330564) (lf 9597689991)) (node (lf 15369412771) (lf 136350046027806) (lf 15369412771) (lf 15369412771)) (node (lf 680003) (lf 16577331248) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 9445777877827245113356) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154436111) (lf 900812294920142876) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 140754065293392) (lf 6375989319) (lf 6375989319)) (node (lf 8121131061) (lf 6936696429023057936404) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404368998033204142098) (lf 16912572540) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564823) (lf 9298276029010826690656) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 6936669400828223897608) (lf 14967070875) (lf 14967070875)) (node (lf 141304224719037) (lf 8781496940485470027802) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 52228882915351) (lf 1116998270033264704) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953559221) (lf 12013649934) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450596896) (lf 8559955859918876213260) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3318163) (lf 9445732852826087604256) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518817198302440767492) (lf 3326223) (lf 11811815472) (lf 9518817198302440767492)) (node (lf 7010483411371519295630) (lf 1144037463741677664) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 999897533499818004) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 8560009903114404757516) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3227975) (lf 1153030364848586822) (lf 110512261243017)) (node (lf 11745419427) (lf 138551351017536) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504854511682) (lf 1044938479656304700) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140203773485231) (lf 792711605111881742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 1135017067730141212) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 1044957171353976926) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 8560136008302017871892) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 954870333855924252) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 135798813491208) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 8781442887394336833544) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445881521099734106302) (lf 140747824168986) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 7305793462074738245692) (lf 7158066364012550996100)) (node (lf 10625756950164884652056) (lf 105563317338136) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862469153) (lf 10335739930) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118798886) (lf 8781496932788888633356) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918820095354028164) (lf 3539285) (lf 17180917840) (lf 918820095354028164)) (node (lf 128104984289447) (lf 126459138850916) (lf 128104984289447) (lf 128104984289447)) (node (lf 127556839325892) (lf 1153029268759904324) (lf 127556839325892) (lf 127556839325892)) (node (lf 860209) (lf 108861181181966) (lf 860209) (lf 860209))) (node (node (lf 14429708439) (lf 13087473688) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 9150620974244193681436) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 76974940848136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315186360) (lf 140747421515796) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86322065875085) (lf 1026907585788018718) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004373065261234) (lf 1112492471449255948) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909938719) (lf 1044909887320621064) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889590849) (lf 7231970441589584003104) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 8560280145480326545468) (lf 13221666949)) (node (lf 1008911880453079196) (lf 123155772080156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288670369) (lf 1112510064977739808) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755045) (lf 120955675049996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 3342687) (lf 130856782774366) (lf 10134659219)) (node (lf 19998916654) (lf 1008916277895102488) (lf 19998916654) (lf 19998916654)) (node (lf 1925339) (lf 120958292295760) (lf 1925339) (lf 1925339)) (node (lf 2023635) (lf 8560289127390813863950) (lf 2023635) (lf 2023635))) (node (node (lf 6789122479188201341064) (lf 1638595) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 466983) (lf 9150539925943575281722) (lf 466983) (lf 466983)) (node (lf 6376087635) (lf 8781289765007005958152) (lf 6376087635) (lf 6376087635)) (node (lf 9372081034554964132026) (lf 6936768489915630878746) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6936696433977169445004) (lf 864793392365174842) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11658900736126696767516) (lf 1153019920293822476) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1843297) (lf 7231763265011608305676) (lf 1843297) (lf 1843297)) (node (lf 141304224555201) (lf 1044923081460154400) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134610055) (lf 3309885) (lf 127556503011396) (lf 10134610055)) (node (lf 15369412777) (lf 13423149096) (lf 15369412777) (lf 15369412777)) (node (lf 1728707) (lf 999895882286219312) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 81373390077966) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 61026049777679) (lf 8486258964412544385052) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 15570108467) (lf 6375989263) (lf 6375989263)) (node (lf 7852433461) (lf 87970862596116) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008792731) (lf 878287699444989976) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 12013461584) (lf 2023575) (lf 2023575)) (node (lf 53332555817045) (lf 84671522357256) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975676) (lf 8117450182627737239578) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614550798358) (lf 1144019867797536832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980123837) (lf 1044913185855266830) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490593) (lf 6493947545257412608012) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178761) (lf 7305757426680649449520) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 120958090969136) (lf 1335429)) (node (lf 8191210140627843072142) (lf 1117019164512288870) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 1112492472388780058) (lf 12819325103) (lf 12819325103)) (node (lf 13134604255219359170628) (lf 7305703363693911605260) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 7379454317793297612932) (lf 3244363) (lf 130855172161606) (lf 7379454317793297612932)) (node (lf 15503515783) (lf 16644636792) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768159698950) (lf 891820490371940420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139654017663150) (lf 8560081961807954444302) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369129474381430824) (lf 9298113862040845713436) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308438262509879316) (lf 1153043562411065438) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 8781532965983954173972) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521685) (lf 1116978478823964700) (lf 51129505521685) (lf 51129505521685)) (node (lf 9150449853405299277976) (lf 1112510063367127048) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265136760400524181660) (lf 8117414143935113560072) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023841401) (lf 8560289133987883630618) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630585349) (lf 3326241) (lf 8781532987974186729532) (lf 4630585349)) (node (lf 10625756967207516209176) (lf 125354526933016) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268019740704) (lf 1044933530176258074) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777095) (lf 8191237151226128269324) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1216014782356905990) (lf 3473751) (lf 1153042459476590672) (lf 1216014782356905990)) (node (lf 15637815465) (lf 138555109113976) (lf 15637815465) (lf 15637815465)) (node (lf 127556839325832) (lf 135802974240838) (lf 127556839325832) (lf 127556839325832)) (node (lf 8657903697) (lf 9445624756539425865742) (lf 8657903697) (lf 8657903697))) (node (node (lf 18143619768329) (lf 10604339230) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538930286613) (lf 7822176178857304195102) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248672278) (lf 9445363544462503018504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833435) (lf 8560289130689348747284) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230797) (lf 1144001176099864606) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 891789700019830796) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 122054918258696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8658034785) (lf 8560136014899087638560) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 891820483728162884) (lf 1543577607)) (node (lf 319523) (lf 139648446742556) (lf 319523) (lf 319523)) (node (lf 7121298999747529801888) (lf 1112492473865175088) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500754985) (lf 140746884644876) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161207443) (lf 3457381) (lf 140753461313646) (lf 14161207443)) (node (lf 1450125) (lf 900806797361922076) (lf 1450125) (lf 1450125)) (node (lf 14832738501) (lf 127555362160720) (lf 14832738501) (lf 14832738501)) (node (lf 1859795) (lf 6936669407425293664276) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278472) (lf 14362894422) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 9298167925027583557696) (lf 1564857) (lf 1564857)) (node (lf 8255135771) (lf 7231790284410349322248) (lf 8255135771) (lf 8255135771)) (node (lf 8658067517) (lf 8117360110635189665818) (lf 8658067517) (lf 8658067517))) (node (node (lf 8117414155484147122316) (lf 1116994971498381370) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559227) (lf 1112492471583473678) (lf 12953559227) (lf 12953559227)) (node (lf 70925010329681) (lf 8559928838321111941132) (lf 70925010329681) (lf 70925010329681)) (node (lf 9482770506747171569856) (lf 122056528871456) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 8560280149878373056580) (lf 13356032135)) (node (lf 15369412741) (lf 13423198254) (lf 15369412741) (lf 15369412741)) (node (lf 1459212463387459588) (lf 1153019922709741616) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117020815994978472) (lf 693632413309550606) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117108257235091) (lf 3473779) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015240155279) (lf 8264925057125391384604) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 15972810803) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 6936768486617095995412) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618172539944263818) (lf 1135014318682636312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639541) (lf 1112467182413004808) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 9445426594857286320136) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204125884) (lf 108861986488346) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 122606352326811) (lf 138551888470140) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971869) (lf 1071934784626606094) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564941984) (lf 693631313797922828) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 8781496952580097933360) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 8781532981377116962864) (lf 548869)) (node (lf 122608365609119) (lf 1135023667417153620) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 891811142442729492) (lf 4362592303) (lf 4362592303)) (node (lf 6913024035) (lf 8781343810401557757964) (lf 6913024035) (lf 6913024035))) (node (node (lf 1188972292462395396) (lf 3195205) (lf 8781695121958818873412) (lf 1188972292462395396)) (node (lf 6912532515) (lf 116560715481146) (lf 6912532515) (lf 6912532515)) (node (lf 125908377247941) (lf 103359462211635) (lf 125908377247941) (lf 125908377247941)) (node (lf 24428642404) (lf 7305631307199385174030) (lf 24428642404) (lf 24428642404))) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (node (lf 855780697969049742) (lf 9297996768450533867548) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916691) (lf 1112511168515915868) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 8117360107336654782484) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 878297595318222876) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 806229004821676040) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 8560009900915381501960) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985967) (lf 1044919782925271066) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597575) (lf 3490073) (lf 8191345257408394657840) (lf 1597575)) (node (lf 35736342749209) (lf 1144052853146370172) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 1112497969947000858) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 8560081960708442816524) (lf 16443580645) (lf 16443580645))) (node (node (lf 1269899) (lf 3211601) (lf 8781695123058330501190) (lf 1269899)) (node (lf 57727649128457) (lf 123159664394326) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035937878814244998) (lf 13154312260) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909361) (lf 8560136005003482988558) (lf 909361) (lf 909361))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 105564995961000) (lf 9150593952646429409308) (lf 105564995961000) (lf 105564995961000)) (node (lf 121510330671253) (lf 1153057309863182440) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259417144) (lf 1044916484390387732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51129237020685) (lf 756691608145297438) (lf 51129237020685) (lf 51129237020685)) (node (lf 67624059232283) (lf 1071955126732570632) (lf 67624059232283) (lf 67624059232283)) (node (lf 1826911) (lf 8560172030501967134728) (lf 1826911) (lf 1826911)) (node (lf 70927023808609) (lf 6936768493214165762080) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10000343173) (lf 3506473) (lf 8781541995173441486908) (lf 10000343173)) (node (lf 106113677893785) (lf 86871887822876) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 1112492472791433248) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 8560181039900245147660) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 86871016292486) (lf 3195229) (lf 1153049056546455632) (lf 86871016292486)) (node (lf 128105521225897) (lf 8264925054926368129048) (lf 128105521225897) (lf 128105521225897)) (node (lf 181425459019842) (lf 1112516664597741638) (lf 181425459019842) (lf 181425459019842)) (node (lf 111830139851395718072385586) (lf 120955809267726) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88520954929301) (lf 13087653934) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447573) (lf 1117002670025932840) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 6936615357632695353352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599003) (lf 7231844337501482516506) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638221) (lf 1135014319756378152) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 9396215820) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 8781641045777941495816) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304359002337) (lf 8560172043696106668064) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 9445624786226239815748) (lf 4764852231)) (node (lf 15369314467) (lf 116558836432926) (lf 15369314467) (lf 15369314467)) (node (lf 9445602263833815416992) (lf 11811577904) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608659657) (lf 8781650055176219508748) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 29139004497941) (lf 3178861) (lf 8781695136252470034526) (lf 29139004497941)) (node (lf 3288719375) (lf 9297870667660967264284) (lf 3288719375) (lf 3288719375)) (node (lf 6376005711) (lf 140746078945331) (lf 6376005711) (lf 6376005711)) (node (lf 8389599349) (lf 8117261028144852451348) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 15436636262) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466535) (lf 1035953272043389028) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 8191020976244990836744) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768189) (lf 103364428267546) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 18144022421519) (lf 1008913531800387648) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107357) (lf 98415820800014) (lf 12685107357) (lf 12685107357)) (node (lf 70925010313249) (lf 666609716033650700) (lf 70925010313249) (lf 70925010313249)) (node (lf 3195139) (lf 8560280130087163756576) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 8191246178216592326704) (lf 286739)) (node (lf 122608365592731) (lf 1135030260728823904) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 9932529684) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 720652911562194956) (lf 15504007331) (lf 15504007331))) (node (node (lf 110511187370119) (lf 3342661) (lf 999907975236288582) (lf 110511187370119)) (node (lf 11745435815) (lf 139650460008506) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 16577429564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523735087) (lf 6936768483318561112078) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 1026930676673052700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8043744303020015894674) (lf 1112516666074136668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040503) (lf 7231970434992514236436) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025429) (lf 109961632899100) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 891811141637423112) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928845) (lf 8117360100739585015816) (lf 123709890928845) (lf 123709890928845)) (node (lf 141304358756543) (lf 122056126218266) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335443) (lf 3277083) (lf 8781650074967428808752) (lf 1335443)) (node (lf 53330676293661) (lf 95667712540696) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221944865) (lf 135800021450778) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892455) (lf 103363488743436) (lf 1892455) (lf 1892455))) (node (node (lf 17985404941) (lf 3375445) (lf 14898937936) (lf 17985404941)) (node (lf 11342766217) (lf 136354475212896) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 999906881429028932) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449747505) (lf 107761669537806) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671546515) (lf 85771235647516) (lf 10671546515) (lf 10671546515)) (node (lf 417827) (lf 9150611967044938924060) (lf 417827) (lf 417827)) (node (lf 990909030104334484) (lf 5682227753418909384712) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445854497302812360888) (lf 122055723565076) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521223397517) (lf 864777999202385950) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559963) (lf 1112477078286237708) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 108860778528776) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023611969) (lf 8117360113933724549152) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1155205) (lf 3260715) (lf 127555966140476) (lf 1155205)) (node (lf 864779649745649816) (lf 105563585773596) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557105825) (lf 10737836064) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 1044912086343876620) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3342685) (lf 130856648556636) (lf 1204243)) (node (lf 3959808035) (lf 900825488791437336) (lf 3959808035) (lf 3959808035)) (node (lf 1679499) (lf 1466448) (lf 1679499) (lf 1679499)) (node (lf 2007251) (lf 140747018862606) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349909) (lf 13087752250) (lf 101715631349909) (lf 101715631349909)) (node (lf 16443154581) (lf 1026930678686318650) (lf 16443154581) (lf 16443154581)) (node (lf 6376104027) (lf 8117206978352254140424) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 8117288053041151606810) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572181645) (lf 1008913530995081268) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 1112511163147206668) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144037465621479582) (lf 8781695088973470040072) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304358772929) (lf 10738073632) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134560903) (lf 3178813) (lf 1153029265336959044) (lf 10134560903)) (node (lf 1482921) (lf 138549069316126) (lf 1482921) (lf 1482921)) (node (lf 811075) (lf 990890336124108848) (lf 811075) (lf 811075)) (node (lf 136904835899593) (lf 9445804899425009385484) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243471) (lf 7822176177757792567324) (lf 4228243471) (lf 4228243471)) (node (lf 7449731143) (lf 14765416540) (lf 7449731143) (lf 7449731143)) (node (lf 8389566549) (lf 7231844334202947633172) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426501156891) (lf 16913031292) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023615) (lf 9372063005305799114848) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 7231817306008113594376) (lf 14698569883) (lf 14698569883)) (node (lf 141304224522429) (lf 7305793443383040573466) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 52228882915343) (lf 1116999922857476160) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 9530433550) (lf 106115557138589) (lf 106115557138589)) (node (lf 12987084341976316379168) (lf 8781316788803793485836) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3514795) (lf 8781695102167609573408) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 990888681219424304) (lf 1106053)) (node (lf 8191075032088930599054) (lf 1035953271707844708) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 1044933529773604884) (lf 12953575599) (lf 12953575599)) (node (lf 6778806341) (lf 8781370831999322030092) (lf 6778806341) (lf 6778806341))) (node (node (lf 756688309476966532) (lf 3342663) (lf 120959567364166) (lf 756688309476966532)) (node (lf 15503515811) (lf 139650862661696) (lf 15503515811) (lf 15503515811)) (node (lf 12027664488512300269574) (lf 1112516663926652988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203773452463) (lf 96766553096206) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3288719401) (lf 8265096193911231774748) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045637) (lf 1044957167327445086) (lf 64327672045637) (lf 64327672045637)) (node (lf 2089207) (lf 8781496937186935144468) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569883) (lf 963877533110681628) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 9127223304) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 7231970428395444469768) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445881521099733975230) (lf 8191345245313766752282) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3178785) (lf 107764756545596) (lf 1089541)) (node (lf 87046201075363972919820312) (lf 13423018008) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 96718788228421268288241712) (lf 16577151002) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108203214755541699262988326) (lf 882782498147827724) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1171471) (lf 3359063) (lf 999920069864292432) (lf 1171471)) (node (lf 128104447402121) (lf 136354743648356) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514207752328) (lf 1153057307447263300) (lf 110514207752328) (lf 110514207752328)) (node (lf 1056849) (lf 8191246159524894654478) (lf 1056849) (lf 1056849))) (node (node (lf 14429642887) (lf 10470121500) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 9298275991627431346204) (lf 1466531) (lf 1466531)) (node (lf 1098999269653250196) (lf 8117197971152999383048) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 8191345242015231868948) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1116979578335592478) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 1112496869495832588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 1071931485487497224) (lf 69825364451359) (lf 69825364451359)) (node (lf 8658067553) (lf 7305757417884556427296) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1613957) (lf 3457327) (lf 8781641074365243818044) (lf 1613957)) (node (lf 1008911880453079192) (lf 125354795368476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695665) (lf 1071944679626792992) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273498665) (lf 122055186694156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403094675) (lf 3440993) (lf 140752387571806) (lf 10403094675)) (node (lf 19998916642) (lf 1135017067461705752) (lf 19998916642) (lf 19998916642)) (node (lf 1794187) (lf 120954265763920) (lf 1794187) (lf 1794187)) (node (lf 2056419) (lf 8781695092272004923406) (lf 2056419) (lf 2056419))) (node (node (lf 720660063086346376) (lf 14228217940) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516135) (lf 9150611983537613340730) (lf 516135) (lf 516135)) (node (lf 8255168603) (lf 9445372551661757775880) (lf 8255168603) (lf 8255168603)) (node (lf 2072701) (lf 7231916395095520575514) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 878307492936286266) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11658900734477227950108) (lf 1153057303689166860) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332690051153) (lf 78074720927756) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303956119745) (lf 1071944679627030560) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208351879) (lf 3326269) (lf 130855037943876) (lf 11208351879)) (node (lf 15369314437) (lf 125355600674856) (lf 15369314437) (lf 15369314437)) (node (lf 1859779) (lf 1112511165563125808) (lf 1859779) (lf 1859779)) (node (lf 1049465172316979368) (lf 8117234003248553295886) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371656237060) (lf 3539313) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 91277957943850287122137102) (lf 9150341751067296202780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 15570722920) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 8117288049742616723476) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008776339) (lf 711652313336627224) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 140749501890679) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555816989) (lf 8117261021547782684680) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 8560172040397571784730) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521357615255) (lf 1144021520621748288) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472861) (lf 1044933529370951694) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 6936669403027247153164) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211529) (lf 103365904662576) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 122057602613296) (lf 1597573)) (node (lf 8191210140077751713934) (lf 1135043454868357240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 882803943590625306) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425541) (lf 792710505600253964) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 900812294652502150) (lf 3260747) (lf 140750776959046) (lf 900812294652502150)) (node (lf 8486285992611741450374) (lf 16913072252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 1112497972765573188) (lf 127008023060679) (lf 127008023060679)) (node (lf 139654017630382) (lf 8781442890692871716878) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 9371900838335818137628) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 1071984266676387944) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515496) (lf 108861583835156) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537319477261) (lf 1116999920441557020) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 999873890375589896) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 8781496930589865377800) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658083965) (lf 8781650062872800903194) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 9445615774628938547260) (lf 1409392645)) (node (lf 106113677910173) (lf 126454038577176) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228420168508112928) (lf 1071955127940530202) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407277777063) (lf 8560172032700990390284) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1216014783430647814) (lf 3539287) (lf 1044957166320730192) (lf 1216014783430647814)) (node (lf 12416524425) (lf 139654889193596) (lf 12416524425) (lf 12416524425)) (node (lf 127556839309448) (lf 13289021510) (lf 127556839309448) (lf 127556839309448)) (node (lf 7047094321) (lf 9530114062) (lf 7047094321) (lf 7047094321))) (node (node (lf 18143619751945) (lf 13087522846) (lf 18143619751945) (lf 18143619751945)) (node (lf 64325524299797) (lf 9150539910550412492830) (lf 64325524299797) (lf 64325524299797)) (node (lf 122609976631495) (lf 5460875831733246869512) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523833403) (lf 8781650059574266019860) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730843) (lf 1144021518340046878) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 1112497969007476748) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424395685918) (lf 127552476479496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8658034753) (lf 8781496943784004911136) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 108864805060676) (lf 2617319431)) (node (lf 811043) (lf 92369580261406) (lf 811043) (lf 811043)) (node (lf 9445602264933595545776) (lf 882802288551682096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032805) (lf 8191345237617185357836) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161240211) (lf 3359079) (lf 8560289170271767347292) (lf 14161240211)) (node (lf 12685025421) (lf 7822131141761518780444) (lf 12685025421) (lf 12685025421)) (node (lf 13758931085) (lf 127551335628880) (lf 13758931085) (lf 13758931085)) (node (lf 1859763) (lf 7231817312605183361044) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635262088) (lf 15033524320) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515687) (lf 9371954901322555981888) (lf 1515687) (lf 1515687)) (node (lf 104576584825608357357961242) (lf 7305577260705321746440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566557) (lf 8191147086930162090010) (lf 8389566557) (lf 8389566557))) (node (node (lf 8117414157133615890572) (lf 1116999922454822970) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 882803942785318926) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801)) (node (lf 1157564759124213952) (lf 127554087092256) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 8781641078763290329156) (lf 7305658333200028598407)) (node (lf 1026919682362589316) (lf 138550143057966) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1459221259480481796) (lf 1153057306105086000) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943843) (lf 84671925010446) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (node (lf 131404458762415) (lf 9297942725255005323292) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 15972884590) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 7231916391796985692180) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 1144021517937393688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543145) (lf 666607515064238088) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 7231844327605877866504) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089087) (lf 8560181047596826542106) (lf 2089087) (lf 2089087))) (node (node (lf 88521357582479) (lf 1008922874092453972) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091037) (lf 1112485874916261908) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668512) (lf 84671790792716) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178765) (lf 882802289357127728) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p33274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c052821723bd47961108229127a269c20c83f308b947561c991d5021205628f1c6f50eae26d626b84cf126e16844da51d5805a00ac00c8021025a451a3ddc6f512be1d5c26b84cf0b36255c2bc901c84571bd4110895f12a21eec8df822b046208bc4d38931126e04a48ea81588deb1bd48e9c0a7014a3a5c0f18f5a94471e7c51146f58dea24f24dac0a70146478c6fa81a11eb90eb61968163075926b619683ac8deb1bd411084d9014e02948d2897112a2106410a8371060e251434e868f2045269e05380a506c20d7410a4925814e02948e946f58442249481287a30dea46944b846f58dea24f2484d1db0f36217c3e589ad136e0f0c38683830dce10dc43f890b12121c84332865f134e09c44da51db880a102c4d6885f137924963cd86f523b6088405380a3014a24f48d282170b4e25c43878739124a102c3c18931124208b41c08923126e21ec0ed83bd086d24964b887390e1e029c11080a5042e169c0518129042a0d74201841f02b225348ea8783065a0f0c49b8925123621ac1d691e3830e062c71151d5814e029409482150806085c2d3897123aa1c3c39c878310f6478649189208deb476c2148221014e028c0f0840923c21e6c113822303b6075c1de80e3020e04244a4895706f61bd41a19189086d47868ed82210c01476e8ed85f10f7240928edd1db23bf24f48eec0a7014a47747af81e31d35477605380a503ca07ac73c51db8442029c05291a5042e17c481287a312e147662ac81ef02d9475e068816ca3ab029c0528129020e08544a4841f083225348768950910f245444351d3883211941b08214a3a305b48e7d1090ffd47268e480aa8e6b19cc39a51cd826a472e2818546a39311f48e3c80910f2223a8e2c019005209641f88112a387108c18383710429470644a8903101d46fe11080a7005a00ac00c8021014a08ac10b85c9084e08548a3895f046224c2115c93d0456257a113c93d044e24c242ec90b10b921a64918868a37b1654111c937044624f28ddc1951dbd46e605383e522d146de4a889690f5225c28dac2930c9546ce20b91b28e5f1c541cc872ea3670a3c19183069417288c3d58a0a884b109434d4a138f7a284a8d8c10f0b3946be38686eb22061c9445bd1ab116d44761548359223a20fa78ac1ab1e29468e0d48e0090bf10848d147f18fe2217a1a1c32b0685088e11189509163246c45843ef814e028c12583ef03a926ae07389aaa35b0ccc1f883890e060d428d5c923120946761c3870d233946a64b687b512a1211647a8844a34f0d7c18351a5814e02942e28216a347029c19a874f0775468643f919f92162422509c7a514251fbe3f7890e91f3029c19a88f8a33b0aac392919b908a23d4486519986660e241a84edd830e3b7210dc4270429085e10b836d0435465e11a91959002464e48a8838a3233b740ca8f12a31f1c0c3bb48818fe222028c6c6090c59208e485882291f310541d948bd917a239647a88e48fe71fcc47c86c6a3171824325518990fa216e48d885aa30f1d3c3cb48618fe621841ac518590fe210e485884291bf248c46f5183828a0d6488e881e8e5f1bdc39751818db60dda8bfc63f06ed209e17d83768fdf1fbc413517d866a1c5c3a786e2943f1d6c80149ed943e288c3d189eca2f7237c491883ea2f3248c45b430d8e861e52185c30b06d60c328bbc1c504b145c623e917101e145d6093815aa2e7098414f51719116206e478881aa2df140c299516d8ace05ea8b5c1fb03ee05fc3bec335076a1b4c1bb47798efa1b2c3bc5169866a1d241dc51678e3604b42818544a2cb0cd41d9515f8e2a457a8b1c7010ef54586203843d06b2447443d51458e2a4512233c719052e183c324415f8d961b64298415782be0d840ab446388ce0d74231515f87321bec399515d838a149c2ce515b8392014405a47cf8f9e106c3cb5159872e0b328abc1c122ab028c02680b4a2a705741038376a2a30e4c120815c88af115c223837691d723ac444c9031111453e270804d039e02d287ec05121f9129e23984a68e6b0e6439a453787220e5c12b452f8a5e1b3c29b514d8d961b6429648578e1e104c3c282f7125223d442b514b825a05728a4c3990e65451e09481270b9a135c01a514587361cca8a1c0a50191450614d86090c9144fe09a85c9084e151436c8796a27b029406380c90136026409a8423072e440289dc913109144e62348619007a11fa89bc1ab0ec202bc2c29135900a44ce47888caa263078c428c06709e202f23f6c7ed10a144be0a68112a25b11fc3f5c7eb1111212e48a884aa2570bac05f5105a20a212a894c56d09b5449e0308086a24b0ba416951238dee1cc2890c2c90135447e48d88fa8fd71fac40180ac9123244c448401d804a007404d511d9246218288dc2bb0135446609f8234a22f212448987fea22b019c05f51138586026a888c0410159041621387430209443e3ff910d9226202a885c14b06ed4426489882aa20f20b4882c9151019236646d88d8a20713f429e41058e2e17143e3879681f303e40828034a2031c641498376a1ff10843a783b684ef099c13b8034a1fb137c24650fb8726091c0ac50f9881208ac21e50f78e2e1a5c87ac29b0c9d2d363298661169943ce1498648a1e304b42a250ef858e0ad41bb50ed86f60efc21b46058c0a18d238fc70d0e3d) (ReplayFast.packedGroup 6 0x242c45d525b851e0c2292cc02303020ed619a83b4a4af04fc8eb82331056244c41b5255809e47927fcc5611ff1494e0368045013520f643c883ca4a3493c26d51cb8e36472a927c6810cfe1b8a926c2052355492e05280caa49310bc11c5247a4060e8c42791bd02dd49167d383770e5a1f8a921c27f24830d241bb508fa14a424c279908ea14b13a427390a4a47f00c426d523d827204528d5c5f5235548ee3c985cea4731b3436b877aa46f1e2c34e52358fbe173c3f0874724671bdc3bd515d89ba4572918c749076948be23b86e2a45b011405a522b836a035c0895227835e489c05a4871922a21c2424c3a324060f54424891310dd48a62ec8584a44f132c0bd51d78986475a912c14d0131488e02780b4a44301b48a1521f9f9606247bd521d87460f52439c8f110e5486e43c8808a433064c05752118f16158427081cf0be2167490885caa42f1e1c34e521591e220ea909c915118d48462908546a41f173c906c5d1241715a4904c71b0a8d481e1d18a8ca40b02948f28017018d480e1d182d4a40315842e751fd8ac21e2c8fe51ff8ac247f62f885cea3f713ac75a51f98e021dd28f6c0a323d947de0d18584a3eb11c426f80510c5212328f9c0a723e3035c8b651ef814a47b603680c6a3d7067c05751e981ae15b40bd51e78b2a2a528f2c4e1014a072405a51df807202b28eec71b0e2e174a8edc4cb23ab1c6c38b85caa3a718f434d472b8e561b8a8e4c33b04fd470e01c8086a37f061c4de80d123a146f6478882ea3571e2c2e75187809602723b3c7670eda1b8a7fdc073095e129a7d8c4cd0c7a1a627d7c05502293e9e224845906ed3bf626484cf188b0ce419b80349767432c2f28fdc944f18f425684a693eb08142e649f1915a233c27d84c30b0527b602091c893ab015426e8527091526f601f8199015526ee04d8099072e05624dbc1ff04060dda4d8c2850c0923b646988ec9357015c24749a989aa1732492c1310a89248638b8421230d1e5e38b879692130fa43a4877487670cd41f183510766014c13480d700691cc639c870f0f3e1a3c3c0444d8666041c1c6835086eb029c1a6c335124908ae115822309ae133c05180190052060c2268efd13560d341a384010226217c0a7839b1766269c39885a1204a26dc49e434d889a0ef41158223014a0dd41a6879b13aa26bc4dd91db087621ec4918921136224244de870f0e721e04344868f135126c61ba89d51376060c26b84cf0b4231144d849d5869a0dd477e81830456088c26b84cf014626dc2d08255176526de11180a3014a26dc7428bb303de17c47d849b7814a17d42fb89b7032a3a640f79026936f028c0528dd303de38921a6c3751dfa08ac812834d136e058c398885f13aa27843da89dc8e6327b451389f10f3a27d21a6c9ab089a060c00c80290e2a1cc41a686fb0235289e3d487b5144d3786176916086eb3bf41ba80a3203a06547104c458afa4072405c80b12261fd25d9ce09032a3eba1bac9ab030608ac11184d7099e16842d1852906ea17cc2f885c5188a3e9c8124375899e135c0c185a3135614a42d0822b014e029410b85f7204a0dd410f836f084e3e9a1bad02504560dd4398918893573bf40c1822b0446135c26780a3014a3fec7048bb31ba637840c88e230b42168c2f985f71c4a40940f789ab231146a605380a5234b0d841ae821e9357029c05286fb0e620d841ae838f043e0e6c4d55189a35225a24dbc9af13761ed44db4ffb9dfa06347824ff98be616827d3c731236d228e45184c69dfb029c7ad4e8f910e229a226c0a7089a3d6a70cc04118bb02b45d8c4fb1293202443c88ac889b088c051844d1c12064c7d3444d899e135c0c180a3089a168c2d091890456006401480a50be617dc81289491d1e31747fd8efd03de14a48d4893d12d2090c398838f0225252611580a7014602940c98bb11ba638941d181ef12920f3c4dd892513c1252605389af13aa249620f83b2889b11340cb81951c31113671181931ff1110e20d845e87771c54398422b8456029c4a4902512da46941258245124a24dc49e844d088646ac4a6833510be0eec4b886d30d961e743988968a357029c0b18f5aa34b25b44a490250f6e257a8c4c18d031e38624d5c9ab12ed1cd638a87349eab02b440180870ff3240c3fc49b583de24f24d4c30b13512526115845301460b8a492c8f9129a029c1258245126e24f41e481631ea90fde183829b0d3108ae7d68223845625b4492822304420fdc4a48462924b474c1118221136a24944a4c949044608843e487bb23bd26d64da8949845625b48e9822304421f54492c92512791eee26b85cf0f76172a474d1ab12411bd648a88e88447088c11089490dea136434e91bf1289448e38a91229293029c05291c284471bd41118951204a08ac26b894923ba174c4b887a90e36089c4b491e312d925264de89bb0f5226dc38a91e3044d088e37a84d723aa2544113879b0456088405380a323be24f4111896d0be210240eb81db07d61f440718109020e0ef44a6896912ae25241c186eb21da46241a146f58456088437a91a512da1f1c11091bd0c01478e1cd9122a37f02948df51d58b9e477a8dfce9705e6408a3ddc0a7014a106409a82148deb46fc4a8422b8dea257c11591e30f76479449847bba3be478c11586f5044247543dd51df8442)) (q (ReplayFast.packedGroup 6 0x1374051915a81430b2404fc09f002e0282478c6ff0ee9231e26188498ec2161241dc0612385032e06588378d764122417c3590d8e447c431482b8986491a160c2c106ed0326052807706060322404c6ff0ef5151e10483768a6f158c37140cb81961aec93886bb2119126e84784ed09de4302065c547040a126c94f84e509de4a8c29b8779249a02940658305018e005c011831305c6489c8b28a8d0d7249f229bc54706264954171449b814a151c10280c700ea01dc065882b093648342fa8f9709de338c6728fa70d6a431491a85f51f4e095c3c7878906ee491429b839b0ef61b3437f90f50ce9126e2fa80a5040a031c03a807700b247bc2b091fd240a47fc2e691dd1f2e1e3c29c84ef1b6e338c728803906ee3e9c35a80ad0a6e095c86288090736491443c8757093520ae2a384e5251a3e5a2a3c0a510564a7c27292750a8e060c0cf81890336068c7a292951dc6453c95a454790564a7c2729275085e0c4c2318547105e20dc93a831308c620ec7a281bd05c520ee2178561149e479c2e781e1254920be27284ef254649d4217831308c620bc41bc779152920be93a842f106e078410692a48a8f20ac94f84e509de4a8c93a831308c602943b092b50ac220bc41d820d0196031c2e991dd060a01d42a386d924b120ee27284ef25461d8495a8561085e02941898953149e2a5c17180b309b61e7c3408ce924fa0ee4542482f89ca1d8495a856109de4a8c93a8313106e171441782e2906f158405283130196031c34a802709b61384171482b90761aec41581831e8a4ab2415c6bb1076130c42481e1041a312c2ea88c7085e20ac95988f0905710bc2618f7b074605bc4158913106e08e27bdc7611f05231e95788c698971aec94e884903c20834189926d0eae231c2178c4a9e97493c34c4c4ba5063e02478cf8324f621ba463c4c324f23d2c18c924690934aac94e878b0d7620ec18988490baa47b4478842f211a4ac446348f1a3da3f2c95792629093029406380170046032c182878b24da173c265856d0ad602d4919916303b211741c9838902310b2e16583769077029418985610be21aec90f878b23fa49b42e5820d0ed61d9441d81831896212427080b5003e136a424c849033e480a424ce0f03263d2a41dc6bb243e47f40f083130be249b43ab820d0f163dec10992ab22e249e4052914f0ac2172c38d8211009e20ec036922105ca0c0c4248377057e025c1c9839b0fc120ee9508d731dc6018409f803b046620ec47887fb010945c618c842f22e249cc95cc2d5256f1fb441852ab86260b8a90fcf7b0d764aaa433c3591106219a7bdc6bb0be20c4c7cb91fd24da07841068757243e3dea919c7df24661f8295ac6b921794ace11c88970b0949e69418f4aa4c74acc27288c724c520b648a882c918f139405284c324f2161446688c711a6245443a883907aa08f41cf8db3027e3c841d18f810ada06d40be5263814a130c6268fd10b0a2334469887507aa0e7c1d18f4b0ada060493185d2a56713942178fcea5631d8493c52af8ec23f42956d2ad032e068c7a552ad9fa206247c15193847a225e8c988c6898319f433d86090c9d126e26088ef112e126a955c4ef2165126e3438615093619d2954c7290fc54a9e25b8676a54b1ae47c5927d10dd4a8e35c90c8a52b1ae472952758d723f62625c71b099a060c2ce8503252a493c93a8c4a9ef73f2c7bd92a1885e4a0a94fc6b90d76425294ecf9709de13948594f978d4e1aec8494f45814a15b41068f969c173d147058df7031638c27a2cf45030e06847b44f459f7606547a2529b8fee200648a8800992332446498376a4ef11c402b848ca24f00e48935267886a414a81fd0390eb640fa8f4c0a723d143fe19a90fe9197232c478888a9f2f49dc0bd4e039f2e397c0cb8e029f2f064c0d58f96a3e307e48f8474d8e9a1e5a911c35d06113d3e0368047012d384e1c9926702a90ede19a841f076d380605192229be737cc0cf8189034638026f9ce130356065c6f94e139c26064c7a751a7882e469c22e449b8c5e126a94cc1bd04294a5e19a83b6a52b140c294854706d24a4e371924f08ee136a948c159251f0d7c184528d840a4832424c849185549363ae8761217a483605280c700ea17d43c5920d24994a2e39687e091c7242c471528982e2003c16b52878a061b8a942c2bf02a2025a893c2a7224d23ee47d86c6a5070e8c437c4c310dd4a0602681b501ae046a93fc62f0ce949f61d18f8aa4f70e8c7c1527989ca42b293bc023018d498e06f80db0a8d45c62b080a3073e0e8c7a5820d22e1480e0c48dfca2e306f40be486f87aa05bc884886e905f138405184ef09ca1d5c3ae85a10b3633b48648ce90306073c0de851124c63cac7c5906f01a245c46dc91ed2442078417291d7105e480c478884ea4eb06240cd8ee2a4e713bc2728c4d1fae47f40f0820d04223d2c9088ef3031e475a938c4ed215d45c602184c1027e45c2936c78b24d949be0208619225926ee09489baa4db1f7c3ec839508ba084c18285cf09aa1a72935c4dd24c5205e3fb808b922a205a044c08b00020222934c13904ad499e1b6845ca4c711c4931859aa4cb149428f924ea2a304a48a852638a4a147c92851cda3fa1e2c2e5871b2399498607a88199206206292fc0d102e1235e8cf88d6a4bb20ac48988849177) (ReplayFast.packedGroup 6 0x4d14055482f827e02121d5c04501690ea61d483ab105d4d5605593539036201299ac6fd26694d460f78900a69f4d0c88a52fb80924bea9a6c4f503de03029a5c1130e1204521dbc749076d4d2610291eea68f03244db91eea68b471c23f5343901a4d0640080aca67f03440c691d8a67b1264172862f0d354cee90d88a2a673192436e8544a66f0a84043532389ea4c8a99ac38f0775047624c91c12229045e08e801b022d4cce8ef929b23854cc62b786e2a65f49b418080c9040607fc4db90ef08aa0c9a965c1f925954ca620e8878a24f4ca4893532da64a02aa995d29b01554ca694d91dea64f069c28c89eca64b200c3fc8084a64707bc05e53218ffe4c7e886930ca58b0784962531d8566025a876c8070ffe1fb488690eca637146423e5319a61a4c5e4068801015d4c563ff80b0a6271f8c3f087430f314c46210874f0f314c3e3048648a61b0b9c88a530b89ee0bcc92b5309818e01d41bb53078a06151296bc4f725ad4c162a98170a607153c2c1510b82a6442a980d21b01554bfe4488884a5fb1e2c7d852fb8586025a96ad1ab0f164b5297cc78b0b954bde068819102d94bd688680bca5e746f440880bca5e31d5c34352ef8c7a128a976c8850aa6218a975c07300694ba626a91aaa5cf459c25252e585ce4b8c40680bea5c7212c173889900260b4a923d24708fd4b8696d82d2a5bf23142c152dda2b6025a96dc85311454b6626f805101694b5e02d912aa5ab135434c462184c61882969c023004a456c1a4827f090a0462968c45b04ad4b3e46888e0a59b198404352cb835a4a5243ec2c9064d21ae21c886b10f94b263ff80aea58f14e424e52c585ca0332961c26100694b0629186e2a57f116c19352bd834e00fc05852bb8692456a95ac1ad242d4ace311862b0dc54ac62b691aa8903146424052af8f161f7a955c14b05654936029924ca54b012c03984af01354a7e8848553253e05b2951c54f10c54a86884855302e24a7e0088862a4bf154c92f46318c62126294ec0490576025a94ac0d702f5480e2229202a51b00e4055528389ba01542938490a4f70c048a15279a1de0c9a93ac4ad13a949ce2ac8900a4e3016c05e526f828e053c1bb46218c4218e631c8612a4db0c04925525780b602fa918c0790199485e06b8114a3e318fc14f51d1815a000405f51c585ce0b528b5c74f08420ed28a9c1ef23b2451e00480bca27b17cc900512d8c7a129a162c079144d0ace15982c506ed447e03c80c6a207016c3ff910d017d43b605f90a580160b4a511c4dd24a926c601c911e9247029c8b5491b8252454a48cc06d2279245609591469227061492b490b83864712481c0412259240601f91d091ff11a493748fd8d02485a47dc7b1144523d638889b08c0b1c4430246378e2218da31ac7110c6911f6234847c890311a4240447b88d211ea23fc46908fd14f6389853c91bb1c4c88147238e1a1c8a393c70d0e4d1c8638687208e4b1c3439247838e1e1e0a3c2c70f0f091e063878780893b11ac24e449588d6125224cc46b09310d061958340868b0cac1a2449788d6125a46dc40521d9220e0d691f090f30cd4918449b89361394852486d910621b2414c88310510d66485835890ef21e443b485390f2214a419c8791065207643c881c902b21e440a4899922a226200ac9150029227646d889c9167236c45948d391ea2372468c91b11f5230e48d891890d7246c435455f9246157a42ac92310a921d646988748fd3240c3f4489592062252431c91310c51f9648987e49183244c46846c792021b1a450c8ff0d8d227e47e86c68abf23042af489d9186157a263c89f098d226e44e84c69133226c26348659142131a431c899098d0d6643283588fcf218c1ac40158fce00523f4c7e900291f963f28014a4c7029c0528216a4b306bc05a84cb02f544562789114a4ab012c24651e38e2a478a398c4130e6146d638c91b4924b142c492430d8e2e0c324d5c4711355462e38c918a8f9f1c5c3e7516d814e45b289fc717227d452638a9148a2831c648a0417d814e05f20bcc0a702f105fe053817e8303029c0c044ab88e612aa251c4730945033605280cc87730cd41dc47998e2e1e623cac7170f2905ee053817a8a1f11d428747338e2a1cca245c4710915038619c80e086a30ccc1a8464b8e32192a87ac71921e9193e38c864e8c8f1c6432350f38e3243ca324c7190c91193638c864c895311cc25444a588e61292309c4770c2512262388488892311c4248448f88e2123a246c4710919031e05280c6816b028c05a50f18e3643c22a5c71b0a95151638d85448a931c6c2a4524588e249124eac47113a9453e051914ea1fb11c487e51d1831a03448e880b0a49b0ddc0a783490225491e44387f6a48b015c26e85250c56124229bc5650a6d47c605291f0a46b0be48b940c5814a07e48b682550046036c2228455018a48b617c8376a44f187c31286e2a43f11c425e848c93eb15842f989f4a41b0c0434d4f7b829a3dea901c45522b547fe033846b0fee20344498085010e02f405f849702461044141911ea3cf1fdc4068085017a04e40f08250a2b701bc8ad517b888a0bfc19351718c5e19da8adc07106ed3dee7bd8114a23f470c042908f870a44727cbc5610be617327bdc023012d312e8bd82a8952f028c27081c924591ff643c87fc950b))) (q (q (ReplayFast.packedGroup 6 0x1e48a147398e721e0221cc7a3081610e21fec3fd08994686381844c8f6b1ed41c18723234210e2a2fc7430f2d48a62a79228a7f707bc2ac93fb01794e26401880111124e2423f545d8ac2136aa2dc0010155238e3c5869e8f33109c3cc48bb91c622ec31a86c50a79516612e828905a54e2603087f7112602140438499070a4e229e0d3c125294d869b0817aa8af15d423e5455840a095a062c1b30189514e0d994518ace1672a27c4d50b3920964128d9aa89301d422b541b8e42468421b532b8be24be2412c825096d20be01d882ea58314ac9604825897a4cac412904120925124a0d544d8ada512e0da9294a893453c272805120961794a0e88a7242618a4248851125b2060c0da85830aa63d9aa0dd449289601842728f11209620bca0d941ca8935124a25c03b1e21512603084e51e2220bc3fa87f9112222a424b84fb0a7217542ef85e9209a414c2b092f9288f1a94828532ba65612daa22d44128872524a0e543d8a724be2995d049104a12f4995904109ca50f4825941d114e20047179441807250fe0d080aaa87b139494185270c2a189430f8c8f191638bc29b8039015a201c40088ed114e1a1c27d87570baa166a995d04100c24caaa17d41b09f54caea178e2f26563c42a1dc56702fd20969348824a8734bd43fa526985ba3fda412c8251b353ede4258801113202b42a6800527ba05fa0b3c84b1002226405780ad02ce001416b4825a08249a44128e2e8b03131c8998580835b06b40fe9294904b41247db8825097950de38a8674904b00e403080e30ca202b43ff880311221fe424b8499107602140918285070a05144128845055149a69348d9a8fd31fa44015269a4d24102a19c205018d49a625e8ff720923edc9345431840a0952a16c6dd0d0550ae02b8629092149a6824943328563ee48248e2f00c250bc9348c8f19163c440d3904b015a200445384fb0baa479ca16526980c250bca1880ab09f620042ea91e7191e322c934942d818a3a8aa15d4331c5e50b4a158fb8a85b3d9c0c68f10a85750bca158061286213ec2ea942f10061fe4a1680850d5a04e4829845b04b150d628f86e2a85b50bca16543380c250cc7b38183286213ec7dc8183285e06cc934c5d51c5e412c05585d70bc6200c82690530ff207f422d9269010950ce0c1816103aa50bc352942da85a0184328889309321c446478c8b191238bc82891ff265e3a8aa18d42f285a229aa17c0390076378aa16c801285702ac71754298bca078ca13c4eb284213eaa12c8151159508e43188a4a84322948869270a83f078c05e541d8bca13eaa0dc7fd115950663c585d0a08f1394823541780c24d0601c932a9f6f13ac7db504389ca00e49a09042a82b2254454504380c21fdc4499042a08f018405587ff100622443fc90438932196c41d4ff58aa622627dbc4e509ce13a47db90471fea3a848219413840a49b2a08c03f015921668868858a81f1824253540d8be21682a05c47324a150262f88462a80f0e340ac54058ada0872a01c6152391500613d8116a7ff016c409d1c505ce1fb440980baa7fb221c23e53fb902a228a8f4c20d23d14fe606a8376a7ef12b48fa53f5876a1d4426d52978e924a5a9ecc8a31066214c9ec53f389de22629f8c7fd010d4fbe91693ed8422031a9f5c82d10964f669ec816ca5bf4f4c00192dea7d300f423e8085247b144491e53e78f161a629f2d1ed084648829f1c21323d94f862de853909494f7e17382d2a7bb0e7c16b53db82fe4d7c0bd53d3a7a611f248cc073094e246425253d9801e0b4a895c4f722554f5e27081bd01694f5628c931b27a7232c98153d186fa1c829e7c2f322294f361b88308a797222c447881b0ffa4f1e9e380f0a79316842ce87010e8a1b8a9e3c00901091d3e068938c88431d3c2108794a78b236445053c388520c9a9e0c41f02fd4c6e021931aa77f08348f653bd8a0614c29cbc20d0ada031c92584db00460bf49cb8180a6e300ec02d882f0fee1fd4416910d26e126ee4dd8098a77718a413f53b9895e2752165c2b705954ede449880113794b7e2a9938d0bb6442496f53b58ab24ece2798862a74b01b49d293aaa7630ddc10582fd019948b6063922d22854ebe1c68350a75b0c0c1828376a75701b494e53a984224e9e1098376a74b031c8a18151029248b6211922ca7470124036911aa743142c90453038bb64c0a9cfc1b9273b035c0bf539b823608249ad539989b605fc9cbc75107694e563fb8801251915062a0850ea727036429f850ea72309b401a538f90da1b1a9c6c1e50ab205b2995c199265620ba9c5c07500ee0dda2b7c057099615c42b792b3092118c627786308a8f082c2a3536381ae4d8c94a455b8ab61574459c51d116622829b1c17f04164d8a9c4c285189623d245cc4fd0a7a147445888b8a70f45ac2e952f38aa6078c979816ca70b05448ad5383804a09fa9c0d24f2251445e16b9117015d4dfe3c58600a6fb050c43388bea6f7078405e4811a42a204290bc1b9242d4de60248098a6ef05241bb537580fa0dda9b5c4f526d54dce0ab8a2aa6e3078c9b7d1d701794db606880f0a6d707ac05e536982ae28da9b3c06709e2078c0c39365817a443c0555129814e44a29b1c8790b454d862d1817f26bf107c43c535d895e01542938115023604a49adc38d02b94d6602d8084a6af) (ReplayFast.packedGroup 6 0x7720b8c38d014e028c0b88dff04be0d4471786cb07460ee44a6425f84be028c05381711bfe37a419d81392342135c26782d10306064472a8a051ff2168472b82431369281605181711bd2029c6ff82d103223954725876f125f1adc72e42d187f224da12fc0a3014e05c46ff833b027246841c681591c2204a40f1893c82e30cec09c91a1071a135c05381711dca3e0401f84eb04be02ac3ff8803221a206407780f7001254bc05e80bf1eb607841798f9305a205647a6812d26d63e3c2e9878b122b1adc7ca42d18a22029c61b8ee5071a0ccc26b84cf05b60d4436786cb0e062dac7b985191f1a168c124859a84bf029c0c18199034e06947a68f8d1ece097c12685f712a23e541fd87b912d9097e26b84cf125d05c619d81392342135c2678a051e4213ac0b88183030e064c0ca8ef51e223cb412f88070ffe1fb488682d11e0a113c48a893d048624be1fd85a0922b07840f78f2f0be60952168c2e72a5e0304005816305a1097e0c98f1109d60b6c78282e7015a47440038167101905c6057833b027246845028f2109d60e343ff910d04be05c40078009017a05a488b425f8ffe454c7978805242a04e4016802b0032056477a812d122a078ca4a4171867604e48d08a050ffe454c797921b1e4213ac1c684cf02e20fec1fc892f1ff2228c2a98f2c82e344246098c0f014e0d4478886e50d961c241d192a10772276488b817104be156a8d0c0a70146029473a8dd71cfe281601f80d1031a4d5407749a1820e135c267838d03960d448d087090b35264e4c9857b0afa28124c9c9930af22682aadc47308ea53c24afc96112be00d2aacc7c52245110e1ca87cd088549660fc92592927008c06349bb8846026404d9493137605441478376aaaf1bec8a255558f1e081c2e7555386da151240ac8150b7955461f98462aa9f0684057554d8562552e32091728ee31dc43715549836a4552489c18f03c610bc09f8912a9bf13d4a6f55478dc6493c23b945c9227244c119881124e1551610580d7273144660ce9118a40b0814902554380e6026aaa0c30128c154fe03181e7017950e6a1c8084aa7b078409c8252aa7713bca8f48d58c12191a40ac8d5102a02f2a9cc1390baa095a262c4c5002254e41d188310fda0b5aa9cc3a3032e05c2a9bc4e1037a0eaa0fbc0db03ee05eaa9ac1b723d154ce06a8149023154c60ca816caa5f0b9c05f552d8096123aa95c3f50ef148fe0538571076248faa94c4f1291d4cf6033910d11224cf405f44c78746131c43291bd0fda4a22a93c553031605b2950c19707464a82424c1a30bb6153c4245525833e02c2a91c03d08f95486020847ca94712cc92a53e18a9e230488685db26d607ac02c93e0a91f22448868067291e02f429c94a2a8b35164302551f80c21262a8ec1350a89546e0d095198b0a545e98088ceaa2b15b429f951381be143aa88c205223d543e0d09135a26a02ba93bc4ad24ed543609288dca6eb0df4391407b80f64dd2a85c4df091551460de9450aa1348ec32755078ac2172aa82c05b09d61ffc401910d0ff202fc05e8087299a04842088283070a460aa81c19322a554060288490a9ff016c275942fa85e0212a7ed19b0e492ec65d880aaa9f711cc26d480b80b613ac938880b299953e60c39482a9ef01e425254f5824a22e2a79c39308c153c60969208a9df0db41ae815ca47f48fc0bf54ed802e4e0aa75c4dd092153a6029811929cf00bc13f54e58bbe13eaa71c4f1291d538627584faa9bf07bc93854dd834a02aaa6dc1d1022d53663758722821b043407e803496d74acc5a3c05709212d165b58b470cb22d12a6bc05b2872021aa6ac0d1007e52ec0b854c5866a0ccca6252a98ed64aa2a69c5b111715346094821ea48f00f492394cc825704ac0938034a99f071429380550235533601e8084a99713ac05f4a778cca29daa64c1cb298f1dbc2cf54c58396114c3b78400a2a7442488684f522a522ae8de88aaa987186423f535780824d5aa60c131006952fe13f86cd06a152f632184aaa97746f440280b0a2c3016c05d4315862a0a0c8b040c380ce13c406154b9808611f29e8c6ed27a152de434891696d7199432d8b6aa96b01043f5847ca9671354a58c7190e2e1a62a57c05b010d52b603d84a6a957014c08954a9831e41228ecd10723b1529e0298117022a0ccc9fc54a5a2b602725a1cb430cc219945b44b43968e197c5a152f580b64bd43ff434587ae0f541bd8344a94707842e654a1834e4af489ad1350b05527ea0e88a7110e4c6aa4ec5e5118d526e03984a4a933153c27388988b4b019c24c459f8b3e132c2d2549788460c229b8c18526e152562ea8234a92704cc0948098a87f0104a1f5397841a4e5c01380c6a92306cc8b6548f80ce125aa46c56d03fa173248cc04b095e246292fd25f01ea0f1c2c352f78aa64bda43bc877119d522e23e88cb0b0552260fc80c6a90f0d1c089548580c2125aa41c041015552062348041034e51fe99d80aaa8fb15649ec547b8dd21c7aa3cc29b0c911f3e3a185c10f9d51de2b6817ca8eb00d4622829506ed46168c2843c8e8b1d143a384daa8e7104c3c054718caa1812a37c3050406492aa36c2e905a951ae2588073225951a623884dd09b5519e27081c90b3945263f087df0dee4522481c469120551963a187c70ee5518e3768724a8c3)) (q (ReplayFast.packedGroup 6 0x37ce235854f09da218a6f4c4ad1049378602a921e835b15b40d64c35809612bc2454c1389d65084a0e4beb910a223c88687fd017e0c5c0434a1389c25142507d31b028920560f584f50bb6153c40a4a0b89d650724ffc4f5017927869f8888e93bb153c9d949af80da49ea4d0c24129e525de1f4932892d3035c0bc495b88e601f496149578e761d8a4a8c0a7014625366f98e0a928b16c4a8649418e12043c9d74249820e09223ddc4d70f7609042e749318dd2198c496c3870e411c9e1c386650e4d0d1e207834687ef136405283f70615242e09a821e91f724748cf872290d70dfc33286ed0f7e506a411c6e70cca1c823dac6ed06811e8e3e98395224510e64d3812902b90fc6083815887c7041c0ea43db83961cca1c0c6ed26e9097e39d89ac847313ac97a928c82e347843c04083a2760b52031c063077a028c05380831bfe029411c8dd680c7018c051808307f238ba031c9370146029c0418dff02e20064014806304be0e041f891ad1c5e04540c481971c22242c72a438184be018c05180a7010637fc0b883db03120964708425f80c6020c051838100c6028c05380831bfe05c400c8029031e065c6f4825f1ca90f6e051808307030fec717406390d6028c05380831bfe05c41ed8e5d11f638bc49687a30bee39540c889310146020c0538dff07b639742fa8e570bee39542a9822112a2028c05280831bae029c6ff81ef1c5e39745e18bc7070213d42ea896d0f6a0f8c3e5894d12e2101421c887f1046018c0a2812310291e8e05180a7010637fc0528dd702e238440c581e31caa1e8c93189af045a25da496c0a30106029c6ff8e5d11f60fb471748fb8312065c70885f71ca90f6e05180a7010637fc3cd933523120f6c1f68e2f074627743d889e090d7028c05380831bfe135c26785a11caa06440cb91d11bd1217e2a99531239e02ba3d1c4d7099e1dbca0647338ede1682387c73f0f0517065098a0a86b300e402d9395010d0d1e39f85b30f050c5637e834680cb0c540b6406380c601941ac43ef883211821c5c8070fda0b4a1bac37f230a0aa21a3c38f0e650b46278933c84bf164408a422783260e8c05883d702d321cc4024083810605c4052816917d62fbc12f8ea30746253413782271281097e12f82d0862b130c05e416984be24dc0418171003200841fc826f012e250411c8c89191a366c01c805b01621ffc8868227129a0d1c886892d059e1f940b4831501790d1e92b831589d64122113c931070a029c42f88f923720dd48b2841d12e225444b68227127a25143d18121062908e60b884d7014e0e8c4a6885f11f246e41ba9165083a25c44a8896d044e24f44a2870f04721e8c0f782f319fa313c68091ab19e1044617283268107029c61a8c31014a39fc12f8171005600640108029126224dc1fc8f67010615cc0888951047225b4381859512be08c47a681c504ae0d448d4838b071e09ec2d3894112d2258c33187bd0bd6235ca3d423992620e0405383c3129a217c1ba9165083a25c4113893d128a1e8c09082e71bc1044604180a704be24dc1fc8f67067610a40888957015e201c4028875242a08e41ec41118e1204448cc42398eae0e242148573126e05c449880a5014e39fc26b84cf0a221bbc2cd85d507de092c0718f4d047204840f58f8f117217c44ad8f950b8223ec37e83ba8107097c05780a704be24dc1fc80a303b608840ee811101c605c44988c351862029473f84cf00320084137827b012e25042488d7501063dcca828f8084bf05c405380190052060c4ff8a0f04be3e340d381ab1dca3d9c9a5834712620fec1f683e312da1ed44a8894d07760e04202873b0f3621ac4d6425f93fe065412f81931341283e0c381a11f1927fe05389ff23420fb405389ff1826283c0b8893112a208b479751a198263d9c0c38fb89827064c0cf8f4c93ff27fc50785270e1214440c18171014e02948d08259049e16442f985f7182646941dd8193236d1ed64a8896d12d21b9c1f187b5080a25328dbd1890696414a8d0c9ff141e060c8d0890b82e20e2426b84cf0b42242c38480a305c613640158019004200a422d832107761dd43a189710d3a25a44af89450d1e1e9c86e51a187b627fc50785270a220914aae8c1287b70f6c47c4c13814e52d47b94a0f93fe1c240b88a0f07da4662507c0a7140a060c0528259049e16442f985f7234a0eec507818d23123e52507d1891e6927fe0c1817109ae133c0538019005204542d18703235a27fc502ca05030e063477a4a059dca06647a649ff8306133c26b85a30b3a00a400c8115014e029412785f30bee04148d283bb13fe06348db8f9493ff46dc79a49b59326283c2bf89fe82e328144da80a3014e37fc0b88107021e135c2678c131c5e0e8c0cb894d1caa46e42d14a0582e2041c50291a1126d525642182a8940b28140b88139014e029473f8f4d029a4d546ba51a1832646840ca8193140a05c4083810f09ae133ca4a859d0b4646e41a58fb9048655764a681631279525609c8fdb029a36ec9aac039264b016c99280aca34305c405291a0940b26d40b880a7014628149aa8dfe940b05c44da80a7030e067c5025355831247461a58e2ea3430d2c7514f2f86963ee2609c34b02e128161a58f66936b05c4083893693430d2c825425f831a06547964249814e028c0ea82491342) (q (ReplayFast.packedGroup 6 0x154c0c593d88ccf0b0c92991ed27c6011403680a501924ecc6378c4518fa199c9f3500fa572403aaddc78b0be21f8250dc479096a286a911c35f244556e610c9537203e3c14961901ca573488406482e523da07849f193bf1eb631a49d98f05030a03441708ff707464a4695c816aa01f48849f693e3252131be91091ed27da4f8c022806d014a56348078c6eab6f096c16955b590960b4a50dd253072e4fb40ac914f143556ce022806d08f256be04c92fb09694f9e26993e6a01f0544022810701f60eac264947498f30ccc637c33704fd316e27284e7201d286e022806d08f20294ad782e10da21b6c36f8c4518f231bc62d862d0ef618643b08a1aab634f9410c91eca50b01140369285036a3bf48aa55afa7c64fb415f49bb896a26eaad6c0470292035408a42bf857e0abc1bb55ab8c2a568aad4c6bb1c41569e29486e2ab4b06dc0bf55a384fe0d2c17153b3ab1a4a149d955a182520ddaaccc34929554b3e9679458ab1f5664ac7559f8aa6065c263559d8d661a94818559b8aa655f2accc6bb2b3140ce35986b7206556662399391137612c4acbc6b320414ece9d98218ab2b177c5d9558fab1e3882ac9c41d0611564612d827eab1b012403682112b194a16024806d250a151aac7d59128d6563aac8c6b51cb1563e3578e5aa9b70d2ca6d558da50a0ddaac5c213060a48c28d4c0a5037247cc06b811b0412082c8d45493841a524c0c05589a092032cabe558781ae013c05284c9099600d4a2582610a8d036e09480db22d95616182821301990b0615882c0ab07036c0c055818ace168aabfc63f22e516f60f285590b7955f60c484c6aaf71d841709048aaf3035c0da8114aaef035c0db94aaaaeb06f4ab9c56702f94fee2b693faaae34f2426d5497a23e525ca30556f837e167a4ddc06d008a47b44dd9220912f068c2ed8849112e4922a0dc56728354e7e2b3939eaadb067c0d28ef2a72302940368049188909f613e93909dbb067c0cc8edc956b2ad432c8ab6aad7077c9fd81daaa2f01040ca95172ad54fb603a93ecaad7154c0ca8584aad30834ab3c0cd00460602776c19f1dd9559623984b912a9558e03b922c9f7701e488f81ff24593e6e38c871b00f212aa77bcef7032606ac7cd4ef79eda065482b4eed9dee06ac0d38eec9def3eec0d28ef6aac33efc0d58fe8a38f02c48e3847caabf0bf410180cc9af3154c2a78d78a4bb4c6c92e92f6aabb113c22d90529e9f05347a74db189ca139c6d84fed8bae178c7f64ef99fce069c77c55558e3212aaaa2c06d008e54ce25a809aa6070684981553189de5212604cc09236d5496273950b8ab2218a077c13f105e0024077550180c218c29f7c06d27dd53962ac81e502dd3cbe7978584a9ab0ce419a817e825f04bc09494aaa993177c2f490e0a8c7031c104922c87a708340634169816205a41e95451836607e4a49916ca86f0afc04b542181ae06dc029834b02354cc62b89330a83702948f981b92a895036102924aa7f7035c0c05309936e4c229f8c71b026a0dda9f4c719286d4ece0a48f4ea6bb04a40ac535189ea4fea979c18b25e54c9e9ae89d490d70c6c435485f832a217a982c4e528394ac62ac9350a2270634a6a50478072411a4dac18313693a3e2fa955490471ec441144c580261312678c0392a492dfe23493268903010c24046118c222dfa4d0c41913411ed602395328e1f0df43da45a589e21692207c40f0e1d321e2fb94c8989f0df4a314c4983fa4ac247ac65711e930c6028950a9853137ca8043fd8e060ff2310c67f0c41249638d8924981f01248894c099d1e11fa5cfd3350ce92e5e196832f05ad2e46094821c9713159c0d985a0970b0b0c04f4b7f8ea21a0a4f6c05327651fa628893d486570cac3f481a1032a069c4f68b7f2a4214449f84b7f911222a48dc8c0f1862313c0d68cf093db0cac3f481a1035606540d38183189230246148c87029a011c06b834b02251fa60ca81a7030601042348331065e1fa43f287f5110a2294a90857b29c230246148b9101ae014c9f447e980b62e5a195c46913da1fa4a41832b00b61ffc4008b9116fe442445384eb237250749828b9f171206b45c249ed93da50fc40088a7141633324f6c46913da520c19585110ffe442498293f19862303c62793d5808e053495a530586620cb498247e986620cbc02087e9290510962128698a78f07ec22282548cd3182433490f2a63b17cc2ce526181ae05fc94a841f008e05340fb931c86570104198832b257a146493053b38696256c93794aaa72b18a44d55261834e4984401537588d227b29b6c13f01dd47ce0dc91f2a4ab12bc92a5353a6a603ba99ec06129994ca6272951ea5eb159c0df85a2a58706749ea52ab83620ebc0fd8178a53b4a7404c92ab01354a76038806f22160acc04f526383fa15b40d8817aa4a3153ca505225808e4892920c14d2539446e024911aa45f0e6c1dd5121809612cc890521fa2f6456a8f4c0471ef5475e0c291d6915746dc455874ea3cf016c8f351d1824226c28e7c0fb006946e627385d709f546de27394e4a353256c92051a180b64daa8ccd3350cf946262a7858493c311d491742a7854e278489c474f830a1d3a8c2c05927d13cbe26184fa903b179401e8519027e06744f887fd103a4f1a772c1b523d1382e0c2936c8b1711c428f858b24a1) (ReplayFast.packedGroup 6 0x8ee8a5815705c24124857842f10e600f423484e110721fdc3fa87fb110e485423e8511109e3e042b381bd1426168c2ea85ff0f8e1f5411d8ad30b7616dc431484f83ca213a41cc4e1209242bc2178873007a4f9ca1e805910723e042b381bd211a4124217887308f20294353847320923c84859819b274e2b04492817f082a4e6241cc189107122ce28190f10225034e0c4938d29ca0e9c06988b290df176c42481a3232520e60f280850466002441c882d27191a567e78db30d2a21bc7728f8090df055c8a58873007a0b84824842f10de144423e888d1116223c3f6881b0ffa4f9c005805900124874771820d2aea03341cf82e505b148760cd80f090df21cc8248f211f02066c0de8a1328122b02427c18904651a566d98695109e223443a90ad03160b84824842f10dd213e1709049085e062442787f710e242b4437c7612439213e01e82e120920624217847f215a1d8496783a3109e0f54437808510ea08a446688c6a59f11a4acd46959b66453c34a914ba15a452c790469590e60294270856105c241242178189259e11cc26d94db0ff64854119823d03c2175491885cf0d2a551e35390b2a9b70b848248189085e21cc01e93e70016536c446888b0fda485411981e12462551617282d2a9b7213c23f4873827e3c82427c00b031210bc1d182d7109e21cc34283d4a59f4b3c44787fd287a4232967c0cb007a11a489c847d08fe186c30b908d00c250f43fb87f510962244a4284990e2613f4824958907460b5c2ae946d065e4b3aa1ec06127cf20bc79053cb841a1732908c4ef10c5452e01e813f263614640ce93ca825f014c09794daa01b02140438139054253a2097c12f02b921de43b83d898ff014c8d44c5b8b7a392a47ad2b9025e0b8a450c053010e0214150813929d20d2495c80252b4516f607c95a90d7616f440e489d913a228240ec6a5204516f635d8fad0d764f9463f88f500f2013c62d900d08f211a4aca93a709f614e445388a5103a221c46095230a22407c2de94991eba3c1c0da914aa01b139c80f4c5b85c2013c9f286bb18fe23d403c847308f202949d38925006a096c62d803d114e22a4456808b1096221c3fc883d2a461444806901f0bbe3fdc782813f033603bc16b83bf047940360e7914a91eb3eb434488f518b746dc80f48f598b61acc47a900a9897153c44c48f5807a229c443847f11521fe4452889100c2547c99e8087028723d4142814318953d66172869e9e031d943b5954698ff1aec7808079009e02942398c452b163e6c23c93a70a8614fc35986b72042409463f863d0f163d2a40ec81d203931fe81090250c7a31fa780d3e50d763eb43448f59201a4074780941c9eb33d64806c4e520153d6680585a70d1211a40308c6d2a8a13ec2ea85e9204a47f49f38211105e48447824f0191521fe4a1e88a70b4e11a444c95451e0240342a98ee51eb1551601e88a7110e11fca9188a90ff22294448884b0d665214a8f933d024651f646e88bd28b150f640e813f267a40329f3c7f70fea2264448854d287a52129f2c6bb1b194e9e25284ab0c7a12fa9cec1890746539263fc2c10c4e31fa96fc8dd117a23d28a5c925023604541c6914aa51f098c30952858582488e1bb872d0ce9403e28894e898ff1ca433a4c6f8c7a12aa527c5f10b3520ae3c887548ccf13840e785a281cb03943f24397836a4e72097c1d1069611f423f85110c2a536c08d839729cd03e607c8cd301f204bc35d866705c21c5c38a86d30d920dbc1b1845d0d6e52c463f84cd0fc21f6c1d585950ef5199e1b9836f061248820a4c77b0fb504be5e480f98cce405433393a7105604bc9108fcf18fa01b497d922302b2403c63e806d25f6488c0ac914f014a4efc9f18309052a0b84824845d029210bc4a980f893771564263482ba50a26ec097922105ca20ac63e93e5251e403a415c82b23d926ee942922127da4f8c9df812f008a01b423c80a506120d7c1478295012e05648a7954508e603e41708149a092117421792ad149d04be4dd812f25be01b4637814925f54b7e09789bb24420b948f6804500da0b0c97d812902b20e341cd83932b6254dc2fd92df111a4ece9618f20a5bf23b43f682d304b609fc30a86870d721d5cabd87e321794b0e98d90ac825f04bc942c6b51fa904be91082e5137647b4415914f27ce4f9406491ed250a31bc9d9826f0f6a04bc28881830d6a42fc85c92df1f0d20aeac381e108d21ad485f92c3217213841709537075641247c38183105651f24ddcfcf27ca03248f6846913765664a35914f277e4f9406491ed2b1a30ac66a82e10aa65622accd3e72b1926ee4dd958fa8d6286aac3c6b51e4d286e35a90b0937726ec8f68211277e078491082e5008a01b405282c325f605647908f8107360e34021925d215a13842b082e11436412430a83a308fe020c44249bb88f226ec9f3c6b519b94f660a89598a79b098413f53a78cce392a95cd3ad019a55fc9d34667ab1e56a433392538d763eb2807c06d27ca56c418481b506ce561c1d54c7d86da4f3250dc27f0066136c34986748ccf1aecad986a50cce286c0a8814918d2408c8f680c90a8e56c250dc6bb2b66199c50d4c6fa3da032494295b0943747b49f281292b71199e35286b72b661aec50d922105ca47b40f093bf08d20b0c807914f0cce404c7b1902b09ca))))) (q (q (q (ReplayFast.packedGroup 6 0x363405688070fda1ffc48186170c3652d40718c6b18ce11a410281ad1eb6156c15182d310c60b94272923120152286a35881c8427034c07c8041202a3eb405688031112530c81088070fda1a948118213201601e4a358d8d22860a8caa2421381a6405407c8041015a200445391b7203e1a9481188031112530c8108c6d18d24c1435b901d04264092152c04108fe548430a900e8547010405688030ff246220f6c0b10c2a4d12069c0f91142034c35d804108f2475c6698cd1199e33346d991df120652d447f88071006186c30b90b10fda1fe444482a31e424ecc28a82a500f24e9c45f90af124a23ac7c092730ab207840f6911324620b94169800b04ba02140a083a8917f01e4102958b20365022152cdb323be200c44493b31e421fe43ff8891296a010423c8469211a12dc030808501d20a9485784ed23ca52144318f810b6a07e40d98adc854b477c4018889276622fc35c90b4854736cc8ef88070fda23fc85894b50a22240c30a8ccf19a6088423c80a500a60a8c2398079274e0a94492803504b62086aa29142854b01e4ac5854328124eb41608349029e53a2151c0e323be200c3fc94b50a22240c30b861b0c2a1ffc47f804108d2423441d8061054a0a8c042900d24b220828c2c0232309406e181901aa4b30d2c06551d78d76551a8c4c00b04b64962450c0d30d76333c66993472a8d1fee036823b00924d242398f9b27221fea3e5d46b21651ed626a850f249d034e35d954701f21aec7e794b50a22240c30a88ff2162010405688052266200c3fc80a90d721a1485a87b51b661f2c85780d3034204be2ed918881a71aec07c80a900823f3c05688030ff223fc85889030c2a52d428886b9216a1a143da8db30f9642bc30b861b11121ffc884880710ea333466890ad11423c840979049033e10bc06983d51f020e7c9cf412f80a60d2c09781d101aa046a450c0e3027e055c521876f05c51f2e0648ccf1f9e334c9f688a1211a18f4ac592848f6b1aec85a80f9296a144448186170c3623fc8588041015a1ffc6668cd1015211a4a35908d0f6a42bc6f984ed23ca42b44318f810aae15543f988af120a147438f819905c61dbc0df943d25ea2c5459b84cd0cd61f2c34c47b581f21aeca5a85111206185447f90b1008202b440188890ffe2244884880710ea333c66991d7215a4b0c0d08f210f6a0cec1a59436a3af1e2ca35908d058601b46678cd301f215848fe85f10426172c0f08211041a3c8429c92b91f02475c24a872d24fd50f63b7956e914350f403088a0a86f412421783d88f6b0b0c03694e90f6a054495c53d380da303a9a3c06d04764d1a47ac56d2ad1084e029804108fe185405491fd0422084c16095a3004a23d29dac1d1298d156e2a9855aa71b3c949da8ee2a67b06ccab9425388a606c412948dd882a0f861f0887890432244a8f948509fa048c0a2881f1042237c8bc88b10c6a23744ee851ca59f07142cf525980a602a448193d3238503960728084a3cb13b4a854865830e52ec432500988ee098c01a4f038aae218a77ec567030121960c3938c909b23a43c0406b8d661a940208469120602b4a5a8e190c36185c3ff8863112213fc2ab85a911a2125c24a88e100d618d223dc4e52711045e1c4837681f3045c23d80f928da3e04101d33d24b1045ea36804f08f64054101847b01f251b41709049022e447c8f28469109a154c0cb9436909b1a9c85d420388f603e4a3682e1022e447c8f2946f0192492c06382e5004601d480a904908d2032cacf8cd919aa0e8c16a884d11124b3c9d9411781f251b48f2847b05c2045c23d80f928da0b8482481ff040a07848f2846910ca154c92e81971e06455c80480791f36525c77e835f0ff5045e0b0820322ca032482481e108f2334c66790ad261249740cb876107463c840e0926f0692045c583914d22c551b623d8e4aa47717cc2b0923aa03718f431085f30ac2150c29f85cf0f221cae37186270e55402682494372036402427784c6a86f412406584c69e073c0c3538f2890cb11a480b90b72176156427988650fda0b8482483a328d9502610280cca7a70a84ad5489b8d2e19d223dc0f92b521aec40e804f1136407c8f29259019251bc80e8c6918da3d6c2eb930911963c140e0926f0a9e175c273847b0a22487244dd3ed2a2208148f29259019251bc234901d18d231b47ad900b06ee154c272889b11124c6c78281c124de48f2465d31b1196160a99ec01729114b7e7d38258a59f0704926523d818e008c0898389049d160e2a985190322160a90ec349022d472629c85d28b031aec40e447b88d2218c2c088850d0a11ea8c9c54f09ce11a4507c899141d452e38d87170ba1316e064946f06660e249844a0f914e46e2165c2cb2216027a45fc20523f920a645f8829141d1cae1bb82c10e5619d22c2c761032e1612569c061007a021ca428499267a048c96f4ac18f920c32475c1f92921213e0a685bc907325041a887030b3d1fee052847328c2447c10189b728ea0a6c49284aa8b7b01b411d80492b5e025c2398f9b223e0abc9c889b6847701240a9943681f303e42de8c5b0476405234ac47f11d61a1a2ddc25b239108ee11d8fce8b6f10c47ec423b8d2a36cc2db90af04760b84824842f007a16ec02690ad1f02068c43780d7036a48f49e945bb83ca225c85645b7a29e) (ReplayFast.packedGroup 6 0x145e38a87170fc10cae622910a81870cac061845b00820aec19382db05ca43b45f490491106116c16d904905760c9c172804119c233740418f870fd242e42fb8be50366344c79382590c2a337c28b47e980820b6c82482bb064e0b940418f8716fe52d43f48f269a270aec0248be5036609649e38153221620e49e648838c3211fc34a888d111e1fb490d888285eb13dc02d87ff100644343fc80bd017e0bd40424cdf8eae1dbc343904911de226e0d293008bdb348412c432b8186344c87688ff0655145e68b859e8657226c3cd832a874f4a7c3ff432b96fe0cac11080411b6a337c79391df00b6014c40387ff100652d448188750ff2144428b85130c2a185c042900d02720cec1a592b520923e1c0d5876107ae545c8a983a7278a17b2413d17b104d226e22d80411b6a42e48ef805b0bee1ffc401910d0ff2226a690c12904a9345eaab87e29a27030c8768d1300821acc18980ad10061fe43ff910d09d61a9467e8dcf1a4244b2689c3131a1211a402080ad0ffe2004453889f09d613ec40187f9221a1acc5ee82ed05de36fc686c05b017a02140f085ad024247f46898d171361342602080ad1002229c40187f90ffe443427586b308d213eca5a889f0aea37146848d0d225b016c92b80bd010a0bb417791d0a22f069407583bf010a002c88b50ed818601043f590eca22723fc3528ed69a8f353c0d58d46a1db0104a618ecaa03742b428c8f20950718f454194ad117e43ba807c4f718cf0bcc5ed431181063e02113d3310301047e27a92a281870c44113811f08b60b6c43e82e5057a01245f785f717ca4aa45f390490082030c05881a51e41030e0248041100e1ffc40187ed221a2224169847f04b6423430a827f01864ebc0f092d0823f047c63382269b971a946e04cff90f245ac3ef4c67857a319c95f4c6b896e36bc33b862f0b49319e6d98be985ca2f9a188c227023e116c020831110fa0b9416d8be720922fa48564bef8962550a5f4cb7f296a1444790808327aa3e025f3c04117bb13ac5edd0ed01590c466d9804108d213ac0568e19296a1ffc43185751b75089e1138bdb1d7e17dc22d92a9057a047c0208add009221f45f282e505b60c441ae842306a209540c180b1100e200c3f6888908fe1854adb827e8623116c16d85f717ca21f402492a9057a0c441b9836706be098494e835104fe185433787e30eae1a525edc227023e2f9c2fb82bd08b60c9c8bd82db05f6351c5ee8bdb2216012412c92d125ba06cc39695bb23492f9e2fb82bd023e116c0208d4d17e22fb443e917b05ca0bec041910b1cfe06cc12c4be5829a45da113cebf044e213a56ec6a51aa9220e16a83c901611a5e27385d71c31089e08f82bd120652d430a851127d23b1c5bf8e751a9a2fb40a6805329d2025c1a4921e823f047c34b82271105227e2758862844f016c02091df10061fe404281391002229c44494b50a22240c30a87ff08d2227c9d98053201a4ad419d834b209242b43b082271f01227e88684eb29c202f40f088630a9a15d42d691ab2195220e34b811f1d7e0c4c3288041015a1a2423d88030ff2201c3f689030c2e186ca5a889f05ca0b4c197888305b63a8a44fc041015a20044538ec723723ad4764863d11c5220e16982d5001609741d28085010e0e1415488451d8e144c5f7889e8d2f220c02d8651062601048ef87ff100644343fc8085010e16ac27586a50d2d2b4e28893fc950718f4896867b295a01f43968377117f0bfc3c6869e823f047c22d85f7113b010405687ff221a200c3fc805b1137021409c80870542095c19381e105ca458239ec05b10061fe43ff910d197232ec84984f7017a495c17ac12108220bd44d84697817a495c67e812108220a0c67f89b08b574c2c859447b808211ea27cc4ed2711047e4418689296a144464389030c2e186c30a8041015a200c3fc88070fda1ffc2fb85730ca2116c1898469057a45ec19393e905ca0bec44d872d117e047c54c867709f21a5c31e886327122a8427f8be117c63a8439e85ab0106227244dc89b0fc122fe48186150d1252d42888c87008202b440187f9100e1fb42fb92a9010219443cd8479096e18f433a872d05a60b54005825d010a021c09c838504b20aa40e2883f10860d4446f887f0c0a2a0c46d8a92823f41245f28be717d20ddc16982d5023e002c12e83a11361220e75f884f8d4a3b32041c3a30326020c98a482180b61fdc40691c324ae0a84088455b8082166c2d085110306471a1d4c567037e1682151cdcb2272439a145c34b2aed084e0dc958081f3063405540d381f2034c1098f0505164054020847908d22dfc80e82a31b1a1acc48180ad296a1a9481087ff1006408c44887f90752407c27393892016549403c93a71eb6249447543a9a04631b463485a713ea22fc80584e515a50a8e06980f904263c141458c6d18d240549a3881c8517010480a8fad137a200c44494c32042200445387ff1122201c3f68199296a240c5bf91b70de6145430b901d203e0a2c6c6934100160164410428b8ac21a948118c6d18d6319c634806d058651ac80584e509f61adc2ea902525f247f429c8211041a125c24a92b91eb6002c145806906f20ea488b421381a6405407c804108d2084c05687ff1002229c151901f2372407444195251eb50a8e07c804101a6405423c8213109e)) (q (ReplayFast.packedGroup 6 0xc0403582bd257d01ae06180c506025034a30946f059e36dc34087970d3e1c649978329199633a468e8b7709ca01aa062c1ed216607b41ce80c3018a518420482a100821acc6e790a7098301847aa4409818a0e740f682cf257e1022062c2db00820b3c0f6839d018610241728313098243146718ce52092186404186951f121d8406290ba898301043598dcf20b6020c0568fa108f607e488f90a6881343ac35990c8873b07b416780c3062619441ce82bd257e2a7a1cec65103da0b3c061831308f20be415e8a9f05b60e742608041018607b417282f905fa143418982cf153e116c1108479096e02b45328a9114ea201c20483750fda26de12e82d28a1b07e40ff8c410106326c64c89b6873b0af40618313059e07b43288a9f05b6116c17e82f905ca029402080a908f254447cd911f00f207e40ff839d261231040418c98873b11cc39693130bee090c271839d04d209e413d8349006a19d4070863b0db2143434184da953f01042348dd1219202b423d87ff2156544488f90e903f254947d245f988b6115424dcd251a4e26da0f6ca9f018607b4a06946109360b6c061940d18b61a8423486a5217e41242fc8f86953f030c0f6940d28c2126c15e82db257e030ca0682cf20a62a7c62dc1f924952a7e23486a5218617e47c541ed83da1a9444dc6a121610c4635280e483db0af406182f908f2226c54f82db03da1a9482484c10622316c38c8715096e19ea62dc0c320920bf417c804108d251449848cd51b72336a188c2e500820c42260c363098107b622d82bd008211e4a1982050bea005c28b825518b6060c0f68c78953f030c17282cf008202a423c846905b62a7c8298d170d4a430c6dc9451217936e64ee81ab2629345e052939728a2138a44dc2bd01860bf417282cf008254447cd911f03f20b6c54f845b11363eec3529049010630aa44dc04108d21cb43529049262617dc121839d06924ecc442888f11364e3254fd05300821a9454f40c58bee0312260c72d096e130262dc2fd05f217d4a2a9309096e0e6c26042cf8d6e0b3c0618c5b06020324a3786b119c23374984845505720c9a62dc6b7059e2d9635186b1218917e62ac8193098d16f69d185bd096a052c3fd42cf859e030c2fc89af05923d3c5bf86a31e6517e6167875b0f36030c0208479057a1a8c62d84b70bf20c04936946f064e07fc22a86950c2a345a2fcc479059e1a8c62d84b70eb615cc3cd8db90bf243542ec8b6505b61de26dcc2cf0eb61e6c061804108f236e430a869498b71d6c0619511223e51840fc830121aa1764a8b86b71f110b3e3cd80c308f20af4167830124da49ec4d7946f1b6e5184a06832703fe09040118017099a13543408455047e09143cb869f096e1c6468b932f18b6189c37081130a661adc2ce90ac9b730af4a199511002e009425b919904fd36de180940d28de52c434e932f0db61e5a6dac63d25de52b434c84250a8a1b643cb4c41987e31041bb4d2189ea218a68bc6770cfa4fa431f83bb0da20dda689c1e128ed039635086a3218d030e47f80e50186436c35b90b09a07444c7614d01a5da4c6a5d1cba517460dda675c07b0a8612aa673c1a520a9337e78a8f38972b016ca1c4b938e2e1a7a44ec5d529c120860d281ab1e751fae8ef88011041054e020889c81cb1fac06180e502a60b3c85a86a521b92a7e0418f8a859f1adc68b4153857a0b6c020917b153e2e4c35b90490eba334c66786950c2a054c0c181a503263c847c080d70ace49840fb80712499054e15e804917de42346678cd305b6412405882cf0ffe3e0444881b30ace07dc2d281530c5e025c33a8025266a09fa413c1c51ef5054e02482bd22f64a740a9808f2216209cabf4b93857a01245f7804108d242d46818d01213e02b4275806b0ffe386443190d70baa1534a474a9f80822a7c35b90490eba42b45bf81ab016220148999229215e3c8416781ad1f012a7e020846920a643440d580b10ffe200c4008889114e11f485a94e10aea227a1eac14d01410b3e058880710ea020c1d182e527860f52152d24d03f647ca072c0c3059e0a943f582bd01ca010405684eb1002240c35b86850c2a2a7c33e8dc30f4620823f5c0c307af2f9475f42a580820f5c3f582a502724c946d942a5859e0a9244ec4f127111fae75f83d7859e0af40618cdf09d6386448194b50d0a175430a851105b62a7c33e877923c6071467542a5857a030c02087eb08fe0a9430a9198859f030c0208479096e0b3c68980e519ce04e49928db9172a2e4c44e86a31b6d039685a8db323be200c02087f926b2201c43a87ed0ffe52d402d82db20921d74328831308d22e5c6688f21034a039409d80eb07ae09741ec8405136133ae12c87a30b3d339e23c84b7057a0c4c6738ceb0c7a345e35190b299d70af45cfc903296a18542888b9e99cf19440208db919ce33ac8ef82f5120652d486486150a2218f45cfcb9f29d1344e1678ebe913b051c0a782bd22f618f4413926f00f645ca167c479096e030c02082cf0272337c05688030d6e1fe49ac8dc2859f0af4061804108d2337c05684eb100e1ffc40186a5120652d470c86850d6e21d488687f9111218542ea8d13266a0a9416d90531b863cd402d889d24ae03940d28429059e0f52689c6750c7a437266fc0c317cb1adc76748838c8219d23f4c0732235) (q (ReplayFast.packedGroup 6 0x10423490af1092022466b870b0e222dd46068c7f2a7632ea1bacb9705a60b54005825d0742021409e83748a2b067c056880310321fe43ff9109100e1fb45cb838b1f1230b40448f8489f3010405687ff221208340f088070fda0b6c824819f067b0e2c7c040ef808213e2044c19f09e627744318f030aaa23443f98841115e147409f934101de022402f833d0551126e44887fe88ab01a40a9c06b1f9d01a615e8153093601a42728dae80d3030c0a9849b08aa240c30a8041015a372c1808069019a01643ff889108f236bc24c862f254d01a60f080690a2a130c2728db11abe08344808d708a2b01a46e589030c2a01040568801114e1adc8db87ff2212201c3f68e190baa2e64180840927d20b6c6de81e1042208349d48edd0a2a1e2c2d5c457251514566be838b20a501a60f08041015a1ffc88488070fda0b6c03484e51b62366410683a51ae101a64818041015a200445391b701c61ffc44888070fda186ca5a86a50ca211a4a0e886309fe147445788df1b5e516424a849900d222e224dc153018601e493d8dca88ab054c0358d8482a7030c328831300821a94056847b02a6115424d83010b5614542dec0cd00b24d0478f45158186240c30a83130ca2010435280ad08f6054c22a86b7057a126c18084090a2908ce0cc813f01de445c1194515857a4fa423c84b70cfa32fc28a45ab8186010435283130ca202b423d815308aa0af424d830105b6240c30a805318f24fa42048041015a200445391b70d6e2014899880311121fe423c84b70cfa14540668025230a09fc0c19335208242648fe9097293a511228ac041015a200445391b7213e4264286c72d2751126e02080ad06261944352847b213911560a98041015a0c4c32886a508f601ac7e6440980ee55fa1d2c1930715054e4818615018611e47cd807902a60af41d2954b2462102431e93a70d3e19d409a84270b9244fc39685450dc20dda204c3a5246201040568801114e46dc3ff9109100e1fb435282db03c241441e1819f07150f0e86a820d1f250e9602080ad00f23e6c23988030ff2201c3f694b50a22240c30a86a5014a0b9417c830105fa0b4c005825b26823ccc029900d188a00d41a493f882a7030c03c8f9b12061854328806b08f20af40a9954b24620e7431e93a70d3e19d409a84270b9244fc10c85450e5a1b842a3439d8d4a01ac7f0438b87460b3e16b800f02d5054e02080ad10061fe440387ed1206185c30d94b50d4a01ac18982e50602315c62c82d305aa002c12e839f010e53341c282a9107e0b6c7df83a501061fcc7a985150a263bec9cf8fe881870e2c6d9838b0ca20c4c0208ebf23be030c167815321190b3e3ff8891221a4c94189868909ee1cf4a8f868d24ad030e1c5806b01863afc020805b23be200c3fc808705421ffc88689030c2a16ac31e83270d3e19d416d82cf08360e54230438b8186010423c838b073a240c05686150ffe224415e832718d6240c30a86a5057a1adc6e182cf1b810e76035838b01860c4c02084791a860af43528903015a355430a8801114e0c9c35b91b71aae3544167839c87171944189804108d20e2c275805b03da4c948ef94b50d6e38647aa83850ffe486c14182a9221a228c42380bd0aea23642d682290bd50e2e061806b0ca20c4c02084790d4a02b4400847b114e0e2c7438ebb057a46dc35b8eb71d7a0e763c584b714ea29f4550828310ad0e2e48186150d4a0af45f283271d9a0b3e31e869f0f9a19d2061c04105ca030c167838b1a964d3c6d6438b85ca194403583131d7e016c8ef87ff100644343fc911522c23f2c65d8cb903ce07a44d8825d07150b3e1728041059e030c172806b0ca20c4c02081ed0d4a02b4403880308f61fb43fc8e8717c62f8416982d500160974042813d05b626c41d08ea08187030c6d980c305ca19440208ebf00b64c948ef88070ffe200c3f6910d0ff2458409082e506260b4c16a832f04ba10341baccd11361030e061837517d201ac0208d4316fa2dec15e86a5120602b46aa861510020bfc17d863d114e19d439691b706ee33ac6a8437581860af4172879b0ca20c4c02086a5120602b430a880710061fb43fc839d0c7a19d416982d5001609740428f55070a0aa441f88df0c0a1a141908abb15261f44202837504622ab21cec6a503da3b32194c12902a907b602084eb220602b2061c1ed1b660af4172806b00823afc99291df02721ffc886925709ee42cc31e8b9f018507b6172804103da0b3e5ee8d4c83db0c845f284eb0fd5030e4398fce80d707b4061806b08f216f20f6c0c300d607b4910424f88b621f20f6c06b0592030c036955f135e4d2417c93d325f607b422d824f2626090c8f741498d921b4c38b8148849f012438a866f18f2442a0f6c06b01860b6c03692fb059e0be4172955f0082414c041824f221607b4676424f86720cd49c88c4309a207e40c041ed80da557c4d7910b0d4a34a2062c1b1049d01ae03580c3018a49ec02c926d03fe07e4180946128de03240208479097207b422d92bf05420ae416d827122ca0ca4824839d0c322d6434a83c3169d0e7666e8ce126110ca60208f550d662e8a0f6c06b01860314180946108f212e493681f928de032416781ed064e0ae416d82710936414c8b286190d6649f45a741ed88aa17e43598ce919da4c22035c0c3018a) (ReplayFast.packedGroup 6 0x222490a847f08fa186c30b90b3211a2e5c45a921109de13fc7e78cd11f020f4c8578f0311a20f5c2da853b085616a411b442b885210b421583270fce0b944db43d789de010405887ff1122125c3468494878701a41cec06d135e0b6c0209447073a067c05686a51002229c45a91b70786031a1cec06900d629921a2c15300d201ac22a83450f9639cc5bf8ec0868b11540a980690ca20b6c0358041068a0e74776868928d61d0405887ff100a200448194b5221a224489988a704ba0f5ca70870b212d1156034806b08aa16ac3e5c7cb1f9d16ae75f8455868a0e743a083d708d2240c02080ad0ffe2004453889f0a9a194434494b5221a2244a70870b0baa1adc8db8069059218549f4804918f2442440387ed033e51ac84f909917ce4be48fe878b08aa0b9409a8f7d0d3e083c31f85ab27e10f5e1ce8741008202b440088a7236e1ffc44888070fda01a4a35846907ae3ad427284fb0baa218c764854d0f164be429c8497092a429445ec62f1eb11d06034806b28d61a243288041015a240ca5a87ff1002443444888a71d1653847e6870b8b4a538c42891150512181445e8944873b054c03482c900d601041ce80ad12061a9440088a7236e213c02080ad0ffe224488688070fda1854a5a865121aa11ec84e84b100e61c2c33e839b094a150c0ac434580d2194416d806b008202b448194b50d4a201c3ff87ed221a22447dc8a7d08f63a8a0a9c06900920b24020815305b60d143a09049033e02c4401888908fe185463c93e927491a3640387ed0d1a429245ac04101621ffc88488070fda020c962838a8e8301a43a0946b02a60d1432882db008241240cf80b1100e1ffc40187ed221a2244444847f08fa3afc23d908c90eb4cd41dd86f904fd1d061a290b30fd60d1475f470b896201cc9bc457586ee1c2c193855f88361a720a9c153068b01a402482c905b601044a480ad12061a944008615114e31e48db8345135e4eac0a893e927de43521a2c041015a200445391b7100a44cc3ff880710ea240c30d94b501c611a42ba819f04ba2a44272868510c613fc28e88af116a1fc41a287410746157a548c0e3152251ac8fd8903008202b440291331002229c0cf825d236e1ffc884880710ea1fb430b861b296a11a4342886309fe147445788b50fe20d1419687410fe6157c22a8be295231a9454884eb1d992a4602086a519fa240c056880522662004453819f04ba46dc3ff9109100e21d43f686170c3652d4234868510c613fc28e88af116a1fc41a287410fe6157c22a8bfc8aeb01040568801114e1ffc448910d1206186c35294b508d229f427284fb10c615d47514a7da0a251ac820494980d201ac4a48a65935e27763528fe0929301a41ce8903008202b440088a70ffe2244886861b296a51ac071806b08d23a2ca70889f1f9a15d62ba885129c616b4a7a48b9aada4122385c2fb0e15215e7ea86a11fad1f2e02080ad0ffe224488688070fda52d4481865108f61fac3e5908c836f06dc94a48418e321c5433d47eb8082403a39ed1f303c22142385c2ff06ed17e6505855b929250fa077c075083203ba28ad1150d1a169223dc4f100ce1694a7193cf2a7e4daca3e445583c60e2a077d3e901dd0a8e89183bb0df6168a119c05318f2009403a92428427112c1934117a3e64e7c9af821281df09fc061c333022d01a647f80c300d242c2061c069018623fc6df40c380d20c4c02086a511fe52d405688070ffe200c402880108f61fb488487f91032485489988a7018603bc1ba86b7236e0a8c16d855b03c21454827823308a9145647f83130d4a0104056847b100a44cc40088a706ea1adc8db82db0a2a156e91890a9214641148fe819f04ba428228ac053008202b440088a7236e201489987ff2212201c3f683130d4a23fc23d94b50a22078427c819f074a097428a90a31a3234547ce91a921bd14560f083a5041a3e4227cc2db209d115679e83a5041a3ba2151c041015a20044538375236e200c44487ff2212201c3f683130d4a23fc23d90a7054648c410681e11f420e9416d905a86eb23fc0358fde83db01e41568645246903be0618069008202b440088a7100a44cc3ff9109100e1fb418986a511fe11eca5a851100d603bc35b91b701123b6476a8d0317ee2fec75c878b0d3a136426684d50d020b6c753819f03da545412e8ed10be20cf6780855a84bb17943b08f2e83db3a9c0548e8307720e941d181e1149a47f4ab540ef808202b440088a710061fe43ff910d11fe1a94035831308d23fbc74684eb03da1adca70889f1a120bb41778d0d1fe1030e034804111fe1a9403582e503da030c18090d8818702b440187f9100e1fb41898bf517f23a3416a82d300160974042813d05b626c41d08ea6811302b440088a70ffe4434275932524e208a4a70406980d236cc061806908aa0224925806908aa0b6c82482e5008202b440187f9100e1fb4328831306e9022615e8041015a20148999215100620643fc94b50a22240c30a86510626078427c82db2092022434493e904660cf4857884901de3c840298c79211a46a4856433d833e010405687ff2212201c3f6833c8113078402080ad100a44cc90a880310321fe440387ed0ffe52d428889030c2e186c18984690a2a2e5c119808919ca338c8608f29109203bc85d8c7f2125022644885110626)))) (q (q (ReplayFast.packedGroup 6 0x326e0a58b98970326f4a208b80992f052c19a8339273e159c4328181037a07845e28c110306177c01f80ab100a485411a813f17312ec601f8bb098d70cdc19c847325d5316e23983370672011c9754b9f8ada524a5bdc06d16ed26c62b68180913706fc432c56729a9207e08a838d023501a635280688ee3115c3f043b18c2a4bc42cd406980d21404846406980d22dea156c0791f360ab415c877085fb44242e592a08477035c1d895a480d301a472540e5834608ea034c069192e0bf4072889a8ee34ea406340e58072039403c84ad29ee26c401c88650ee202ac40388ed00aa0b6c351881e9363170c063481fa16a01e425684a70c8253dc2a18473014a31147cd845718d61d5c3438615091e12348b184cb0f12207c2e7486580f20f4a17ec89b00d200e464b80e517f217ec17e877105b6219217ec2db2092067c05582db20921a2440291330d460bf462d48658bf6076c52a42fd88e601e402a80a5095a129c3208c451f360bf2072c473014a01e402a8c451f36052c4ea85272506137425689b110ca1584a34860b272603942b085f10b361dac5cf486593aa12b43508f87217e061c2ac886509e602ac008933a992f054c8344c6b8fc61f7c396878f06ed316e85e88492185316625e848a9887310ca344c57895a2f925fecbfd01c1310e2a286d9285901a6352806897f32fe48574c2d8c1a1922034c0691135303602b803480d3052c6d980691e412ff636c868280d314048468069095a04fc0a5936897f742f42ed90c297cb18a45f24bf98bb642b217ec2fd06c2518a17ec0791f36115c9d8872d26261f8417e842724612fd63598dbe97c71acc72c40698d4a01a25cbc19d1c75207e28687e080d3392c03490688c6707841c5450185ba052c09e8d85027a2f8c07186330a02207a4d8c0d723e606e49cd9216903f04f47e74633827a3842280c03900c213bc2358f55015a1ffc401880111221fe44539531010a13ec091838510c6051428085a9103e45e429e413d8d4a2dec16e86a505b64124189813d1c950bc64ea92830c5212f209ec06109de00e467888070ffe200c3f688910ff22e5ca80951f010a1c44319813d13620bc41d082d497c70b745f14839871a20e25f1c6a517c6392a5f4c20d01992f9e25e8be497c71a945f18b7a97cb015c26e848c97c72f8c01c80610d4a02b440187f927cd2f8e3528fce97c300e4042929b28212f762b693ca975b1aac6b44ba3a82e3cc2034c14b00d12e7e3a286e2949f15845274b9583ca49ca5bdc14b1b652ab6a0b8f20954308349fd4a9f8ec2414a4d7c32700ee115a46ad13925fe540216cc00f05b10cae1c382a884771d842c4414b847601b4890832b029626bc31847fb8d663fba318c6b321b10cae0a589af216508ee5bd814b954218c454f93ab02961fec03692410476557c15d8049274626bc052847122420cac91a826111aa191c16d94be953f18c454f8ca52756052c036823b245918c631886ab172918c655682dd00da44843188e58955b18c416e8aac972b18c416e8e4a8c631a94318482781ae3eda318d3a30c62209c257908c904f18c49d18a9f20ba12c4350906a8c633f3c052806d172a2ddc5cf93a505764eac79089bd0c620b944134b9f972a01b489090b0972b2a7c8344b7d836a4b625bdca9f135e41da5bbc471009631125bac553098a55f25acc18710ca02ac00895250ffd2d3e0c68f808c63201c3ff87ed11220b4c0058630957704b42a44aad953e38e2550c6a519a52a7e16e89af15260b7454f416ba56e05aa54fc1530d4a392a549c1531cb52a466ff95251cad29f65d68bab06ed299671981891c2926de0c68f68818b07e4062432b81260caa4a4c45b0bee09624a2d191032606ac7734923914e46da3b8c18703423e0a2adc55b26091da63b4877092071794a6445e78bce42da44fc89f0332061c77048b583423c8a44fcf49031a3bc242bc6d32301209e03680cd064e04a41c981588fcf50140bf43af85720ab41bb41fb83f60ebc99e47cb83c6451ca934583a636222c899881b0a324974068858303c254e4078474189ca13ea39ec0df0a65172e1d185ca87af0e1402d9257017a0a0c1eb468d924605ea2e5c4c3251116ae2b081c5263915de0f28e7c8a7713542d144ff8c2a45c222ac041015a200c444847f1002229c3ff8891221a52d41ba94e0885b011c413442ba3be0104044950487af04842089182878713d45ca439d87ca046a1bac5150e150cf62bb886284bb07ac4284237a21a1cf20a9c15305b601a40358041046e26bc19e904904ba215a19ec069073a08de0a982db00820cf411b904904bb067c0588803111211fc30c90b0846f0cf40a98069008202b448188051002185489988a70576012463c8375033e097402080ad1002229c35b91b70ffe224488686a5296a240c47f846921b20f0c11b8eca87873b2ca70870b213508dea70889f17ba17542a682e519f6436c866823721a50d261a4959086eb01040568801114e1adc8db87ff1122443435294b5120623fc0a982db08d2325c753905b20b2414c5ee94e1113e282c17285d50e16153482a823720890d16023809b270a027a19ec15306e908de3c585cb0d3a14fc26c84cd0679054e0a9806900920b2416d806b008211a41a289af00da4eac5f78139078622e482480b1100e1ffc40188050fda) (ReplayFast.packedGroup 6 0x30a2628c301257d31061738bda987f15b405394fa8f9720b488687ca987b01cc25386690135145640688930a2930e629385aa85eb1ffc88692d705e907360e6915487a70f4c1068b9f00ee564c9254c2582ae28b260fc20d0b9d306e8a287dc983317d49574c17814630c460ad265173530460ca928c8c1f0a5c307864a873b074406b839d273d10b6293842c981b011c94e814d24820aec9694b6f8df64ef25b1c12d093e05749d0864b011e024c14b803496bf065460e47ab96be1eac5ad87ad16dd1eae3d587c316c52d7e3df87bd0f4a2d7a603ce311bc606446fb4c01980243442eb90b4980317642ee90ac97ef435c85785e321952fb616e8e2e97bf56d44064bd38ac247325cdc47109ba51725c6cb8d1df238525c6cb8d1cc2066479c4b8d833a06846f649ff80924e0c04e486583820eaa429c1950155142e285813101c120ce02d89fe8fd31bec1dd46db9066214c94441658172328201bc0b900d600dc0b24633895e1fa20b2c6a50d6632cc5ac8d1e806f02e403580370d6e1acc65a8b591a4900de05c806b006e2f7c5ac86b317ed00de05c806b0c66059401b88a716b2307c4328181195646e46574037817201ac19c880117aa02b460f80370db5059605c806b0c6613ac0b3880d114e53842ea8007100e1ffc3f6910902ca02f406083a50012016c172885f049e2e6ca628b8c82cb1b841b481e103de05943c592d50ba218f4904416596b232ba003c4eb02ce203405680af000a000400380bd02c605945c74b5980ae1b6e15e8b588c6718cc45383390db62f4c5eac80109d602b4057800703063eda5e9c6b318791b6e2758167900202b400381668c6702e422d806b0db6538435985d5196218cc68591b91a2a1e2c16d92328c6702e41998339299e2194a628c17187a32540d294112562201c3ff8d150fda442431991fc979b01e42534bbb905a05b25d5c04d229e07045c04b9989be455a5c7d2db05ad2e0636886e106660ce4296811a96f700148924b7985ca2dde275925696eb011c89741818ada0cd419c818090cb06cc4324a818296034a4d8ca8915020f1c558485989be1fae0d783aa830307f40c0474f8bae494236fc0a516f502e635d80b8863b216418e43678bca010ca4f85190986522a1b2c4e5293d0cde18c8946817331a43a780b918a108e60518b8e81732fb45d480b9030e02bc11c84eb03c61ffc88680bd00b20d941b48161042a012449f893d188908e605c81e31752061c11c8b9881732ea405c806708d630cc275833506722e040c180af0ffe443405e81e1066e060205cc0b9175202245cc43378a9a218a044c039011102e65d480b90ffe0cdc5c08183015d0cde16d91eb183502e605c833706ce30cc19a83391df90d9e1b28369042a029c36f4337817244345d484eb066a0ce461280a70ace06040f080bd00b22eaa05cd10d09d60cd419c80b9017a4dac0f089b103c22dd45d484eb186601cc0f083350672029c0c08b7718b615342b68b792902305205ccba917760164005913b06ca0da419b8b77014e085416980b912790cde5d483370d661a94658946b19650cde19b833306ce1b7c00c82bb04fd1b7e0248c6a86cf1b7c368836706ca0d6c1b4862d009251ac63580a70fd631025ddc059184a029c5d5cb7702a632725d4c2dd178926c661289b119892e3e0228c6a970f13ac7fa4b8186ca0da419a833902f25014a6a4b7d83c24fea5bcc335067207840f181eb183e26c46574b75866a0ce461c89b11a092d6619b833327751d3e6288c690e9e24cc5ac8471014a0cdc19c8b7500f230325bac14b173211c40528b7500aa311402c8cbf178a139402a8333067200e4a228b790232046c09c818326592de62938cee96eb32fc64d813d00c22dd45e68ba917a620bc18087f511224ca435b862f11c62f525bad41718212d664998c69194a054c5e2493385ba31a23a7cc6906ca0da42d3893304321d3c5ac926d223e2de48a78b7503ca30fc09e8c2496f3344409e8cc296eb447c5c0814b06b60da40aa8a2d027e2df25acc36506d2169c10c814b014a0cdc19c8c3316ea2de45c38b8116b211cc03c803700692e1e0c3814b060248c45c7846b23ca4b225bacbc51247061c946880112451d3e1b283690b4e0864273814b0a9e1d3c5ba8a0f197e2eec5d59445170d2eee23980a5066e0ce403c8035006e052c5ac8cb9174f139ca224b5996b22de2507c46b0a9e139c5074b75a4da447c16f8ba7184a2dd46424ba786ce0d941ad836908d604f464c957d18812e060a58ba7027a2e3a3a7c14b17320da41b285a7043249b488f91b9114e22a441687f90e9e2df660c813d180d1d3e417874f00c23092499c5df09ce31a40a5835b06d2325c67791b9114e22a445688010ff220f45be81551702326c4998ba9105e446403081e1223e2eea499cc9b014a484c2a78ccb126601446004ccb8a9e32ee23488989267300c09f89331131300623892d9188a06ec02c882f109230025becc69192e33bc8dc88a709ce32ec90988010a9e052c424889908d2001c5be80ad16f132ee6348c9719de46e445392130a9e139ca228cb9197621245be8bbb08d622625becb7d05be320265dcc69192e33bc2739445197246e445487f9114e221c199803d1812548c30a851125022eec030900c9973029419b833908e601e401a804d1789)) (q (ReplayFast.packedGroup 6 0x41c87d4249803218540bb84450482091c12484c9099605f436b47958f2a25446ef81971bd525460c791a28f2b06944a246d7871a09a413c8b490e32030c14e86d3097200d235eca9d0cc629d2354caed0cc62c4a25cc3510d9e0382124c6151692111438c80c3053609e414e824104c22d0c4a08b47048e0b7422d824d003219441c6899d09720d448d688390d9e1b2c36687950c8e256c24f80e1291a1b5c1248ae10d5242148708b1d1e811aa635486bd21811b5e3288b6520a5092612486d702a620860d581a51e351b5e2e086191c7517060d48def0d5a379a124c8211be2398c58e8e40803318543288941071a008400c802b0146133c26b824913062d1c1908b4316921c6436b8351235a1b2c2d18951049a111422d89b5018612e43ca85c120a6208473144b98c8a3bf425c46d78e32092426c84d7099e19444a0838d06660d3c4ce89510b3a168c3ea94f30eea0dac36b85750c9126760a684be93072674331898295371e7482949fb93f62da432c8b6693f7194c54d4657966a195c57b49f996022c143d38b088fcf1f9c0bc46d3852e1b4a25dc47108e6194425d89f90ca627ea5a5c9c50cc228625a4cb49169a2d2c5b84baf871a0ccc239807b1dd12c862bf857d14012ba69aa81531d611b4e14e8ee882ef10541c68333175e2ba41da86d302ee456c8a849c78afe15f455148f99cc2054c83e477d8d4a438a0bbcc5511f20e3420a83b510ae2c8422e8baf15d245940bb86cb06a2042c4ad828106661b4c1d787510dae45ac43c877d1dd20a7c34e8efb071a11741a8833312821a743238d0906660ebc189838d04f6057404089c71e5e1a1450c4f2f8dce3cba79dc387061d3cbe8ce89429a1311741d7866b068a057262ac38d082a2c84190845c938f281c4e38a210dd64672623c985132a268c4cf86ef23392ebe797844c96472c8c5d78bcb03462ed2591cb231926067c62a4b23834206ac6234b218482091c574cf3b082a2ba494a916495d313446844ae39dd2134494a8f8c95c32b845718b210b722caa571c5b30b622c8a570cae315c216bc57442f980ee0be4066483b9d46410441d8d9a9e9303ec08589411dd2257c4ac893b1e7b15ec8254f3b871a10541a88f2f8d960ed2793cf1514aa15e45294f1594b62a942bd8ab09e073c0c80386a51ffd3c0e35d86a720d93bf614f91f10c8a54ca77dc6510c8d3be6482890f22f22364a868a6b148e15ec2f54ef1870e46ba58ec7610352146458e477d84c21df2776ce2f02a640da774c10b239d3ade1488eb687af200c3fc87ff221a00e41eb4edda63637cc44248f18d02136a333c56108e2138405181cf2506149c2ce86670be21d144784d098996342240ac4f510290f0e0f583c2997f443c9b54b8780824d0c9b5482989aa4be2289c4e5007a01843a08cbf114e2294454888711221fe423e9485010e144c0918385105214f208ec06709e20472008c4eb03c64bcc05e8011170e203276cd0370966366a247c04b096618a42474ed580d63b0635d8ff69d7b065405743d59f72366c78883d51fed3aee42894e30b6213ea25ac4b5013d3ade1468034882703f48ba430f8d1e1e94209872111d21e12147c28f061d160e0c885829d4f1334a274e8d872a0a8a743c82d10960e2a741c47308e212ea73ec3a31eed39ce37a86869bef45241934b4b8cb62d2a5a4c6650cb2197c5a44dd18d1243d2684d165076a035c2b88d08854f00f41534db98db6233a107c56d28960e5c10782e127e90dd69ba935710020dd46dc4dc390a250943a04db9914e1d02103c201040e0afa6dbd33f220e537a6d8c1a7176136b63bc8ab09b33018465f4b9ba49e2e6a6bed5291ae3135416843758ffe22448868cdb06e935a618280cc9abf52dc4d6443f8cbe51ea21dc43f06a610ea6abc75d0eb6412a6aac6bb0d4a3ff21b8c35f06e2057264ed1b7284a4daa41dcc9d1c5e49a441d880f261920ee35d883a993b477c3ff8c9d0a7213943ff8801221a229c28a885109f641440f085d50b6226a682689a905a120ee3fc92691c5e20ec01c8895265202046468c891aaa200432d858e9aab477c6cd4c3989ba30e26a5c04b095e01cc04e40f9807e03e2204c2b108112d9635b8b649a8711ac8f24d298d765672692c6bb2065347e11095949a3b17947f64d199f363eea68bc46b27e533a62f98ce89a2b035c9e04d118ad24e4a48cc6df12313436103923a9a17005c9eb4823870e208a098c1312741163e27891fe8b17163c2c549ed838627b2684c0a72731341626a93c89a071d2c26d4815a7c220543ff945a99fb07e488f4cef8ace015429391f322ba090c95a4ce98ac2519a385d10d11221c2a671c0670f16047634e869905ca18bc08e400d89ea4434431800d26d53376064946f2611336e3ff8803112222242d2865308fd335e2578073058618a48c392e72a59332e0398c0e998b12cc8fa47cb914e1f2c4524a83895a2a0a661d27b0192512265fc4e5285d32e62128306996b1b743668530996752b49834cb184a209541c9815a995f1d6c54f45838086160a655d1c129c5327644894e29937006c011809a9933108ca684c97a002407428c8f048dc30da43708544863b0b9c18e952e985b016c04383d787ae4d62349c693053630b211dc5710475325606b9326990b06648cb89bc873b0e7497a4c5b8c2a) (q (ReplayFast.packedGroup 6 0x115e124801902ee25041c684170d7a1174061824d0482091c38d86c922960d444b483070612115c53b84b98a762e640698c83195a065c61144579d4e1a62222c0c7060d0be620b829901850a7e1c680fb097105566008bf681271e74595401984f60a7c049874705f2055400c894100c61c7407d810b06260e34192832104d215bc22b8035011e05743f3844501851f9e07d810b12b61b4c33a84bc88af261c4c2885713290a7e049834f02aa0e3419987e70e2a0c5433983bb0cd6116c22b815d04c2023c190829e8fcf1d1c17c8a588adf4fa467d4093871a056c2b7838d06a21b3c07086fd0d9205543a391ad05f2006418989410666020404a8093011e0564222910b04d20a04623879580c600d23a3c56f048e041c16e81d48adf0b740bb838d0ade03ec083896904822c4c3f3456f871a05641c683510dfa1b2c36786c9235a0be40bb8941066609342228241048e116c99e947702fa1e5c878856f15c22c348708e691e822dfc84246ad871a20e412681588a7714ec3568b5f19251ab60d581931875190664181ab195914ee1b9836f179629f40cb8bb4889b1324268859c85f3060c0aa8941064a14ec126844504f60b7417c88390b3e4a0c4ce814d0f464fa425b888301850be613d817700320554190853b088a090422d844d064a018c2e0814d266a0be43a38641032e2f2c3568e608c830e34702864114f91d1e0aa8019176a38cc356c0c30c8319d4369864108e212da17cc53b02ee0c84222824108b611342e0814d02721ab40d58195183a35b4061803905f24c9473d46ad8a7605dc19084450482116c22685c1029a0e3409c86ad032630ec6bb80c300720be49928e808d5b32446ce82f900724c9475245c18f2a17044a281a7136d17063ca8c06889b060c4a0933d02fa25a4a3b84cb09aa1d3416e869d04f62d1c22685c10e8e06a482490530d5a38d23a3ce4d0d6e398a2e0cde31bd617046f8444d82a62084226453b830605dc1c6853b09961d1c0bf80fb02b11d1e3a382dd12991d1e29d84c900c6060c0aa838d0e8e20e413489b59dd2023c0ae474782aa0e344da453b830625043a3853b05ba25342d184d10e8e018c0c1815512820e342cf89b58aea05644d0c2691dd114ee0c189412b020e340ac818302ee0e3419980fb22aa2a74591853b01851d1e0c181770e0646b407d8747273e05fc2b8877a8e8f060c16e8269134209ec8d68703064a018c00c8941066629944a693e90b3a3a9c26887470a6e1dd430986d308ad26868d6806302aa0e342ba87d51dd22684a7984d12ab6106c2e985fe91f3029c05187951e263da40c68e3082ab018c0aa485785060cac1c386eb29f916e62808d808a7725a412095630fcd113681c8e2b0853069c7874345899a14ea188c5b92a1905a6877867c82ab05a437e8019069e055458890fb05ba0d141268310868b05a436486fd069e0ccc1c68b1102aa00641a28445075e10a464d815a8853250400c81690d921c0c37e8707069e05545888345088a030c87d89ab0852098416e8279006a23e44c88b2113f910a60bb81690d920d3c38186fd21f6250400c815516220d141208179088a030c22d86cd027201c414c89b50852215a1a2d0fb05ba0c465c68a5082ab00640bb838d162243ec41c82dd049a05540a582bb19361f9c8b68b4a82d305a4190834508b61de41c68351266a2c440bb844d048225a4126814d088a00644a081390852215c38c80c30da60c44269869c88530b7412482f904f626ac21488f91c0a38cc0cb8b0a90af2c4434f831185ba0c4442b80c305f209ec4d5842890af349c69186ad19c110a60a98ae91b4d05a61c6834506a2116c99a8b1102ee1134120896905ba09340a6844500322504214833b259e27543ba856510ae1d0c2ce84c91b7e1b4c190869f0622054c01c903b166a39f40b44311862239aa1a2c38d068a0572588c2bd04f619f2553cab3154e16e45354345871a0d445888177273e113400c82dd068a2d2e5328a50868b0e3415d8841066609ec1a2867d088e0eea532cb4b14ca38125a5cb4b1ed6067c7a84b4b8326061c7de4b359eee40ec0c98e3e96232c440bb844d29e60e341a882dd153a294258ac75d207d2c3658687b70f3e2caa586cb370f7a2ca23dac7b50d392c2e5858b150af22c32580cb011f7a3dac0c5905496032c047a881971fcd2c461c68b1105760572588c0191622210467d4b1382960572588c38d0666111c1a8834526b52c060d181891f310066328831500312bb657689910cb61b4c5884af795ee199432c8af495ef2bdc32d8b348fcf10643f34ab78e36452c53bcae119e526d638c829d0186192c222807329dd15d604789b48a1f143c3aa86e284931c5c20d80c28033092400c827b14ee15d255ac0fb20123ba4239864a8943023c250924b00fd1af620b87190536030a2bac6bd0ae91f9e3f38214953b10642228969129929d630486d30942192a4dac24d02b915d612480190ca20e34199826904f6258c50c8b2f16862d2438c89b50da63ba4250864b0c9a19fc2ba49b5803205dc5ab838d235a2dcc1e486b120a6116c0ac46bd803211343838ab684930aec9ad827500320e34199844522022ad200cc3250d7a006430a826906422d2438c895104923ba4369808f0942030c03f84192495254630a865f1695092612494068daf) (ReplayFast.packedGroup 6 0xfc63ec899d08c50eee4a0801900fe0eac08383e3012646b422b870304da0eec085865104ca4564046809513f6018c55a43bb9282115c25c807f0756041c1f180930e0646b400c840304da1cc420c82490f422962136c10b0ca20924136827515ee462c3048649231a11cc031869d156a133453a848a81270e34049870307760fc4398c3ab020e0f8c03f89410de7294c3758a5887771f4c1dd46d78d1e51ca1f8c0190126100c1f883ab020e0f8c03f84b9083209240bb8a55136a23a45264403849a1f5423143f180fe0eac08383e314b1024e4a08177049212e420c807f0756041c1f1827b08061b5c0498b0315ca2ccc58c8b2f164a16cc393883881271b5c20183ab020e0f8c03f84b9083209240bb89410de61cc44fc899307e2024c59346f38dd21bcc58d4987949a26d452c88e990722972398c6d70492100c00c88e90e62261a4c9c9931675261e1d5810707c62504201859f00fe12e41c681390676056422489869327299c5948839166d261e7ca8e5d1e6a4344068803f26a64af2474c3ab020e0f8c4a0859f00fe12e41c6815d08923c9c8684731829a1f6423146dd8b4e2aec57046d788060e3413d83ab020e0f8c03f84b908320dbc124817712820ccc37e835104f209a413783bb1f4e0c540ae8bef0dba2aec57086d68dbb10641b787bb0ba2143ca78808f0dba1424a8486768daf167c86586d70a1e023c58546d793262662201c3ab020e0f8c03f84b908ae092400c8177049a118c3cd87d714962504201827b11d2261c5998b19165e1cc439386d6930f100c13d88e914ba1cc4493919f28f62962474cb0716762bfc5988b370e7e1a3c3c08927233e51ea41cc7a7130d1ece33783148e4f1bac3778b368daf23a438f43e3848e0f8a083c6d7020e1c9c126914f10711c9e083914f280d0d1e1c394d8820f01fc25c84190806115c12481771282041c38183fd0ef21dec3cd87d50fa61cdc13789c70e4e1ecc56f8afb163e2c6c577834705060e1c18b8665292a249a4e3cb2b15fa2c5c5938af10dd61a3c426866512591ece08387790fa61f5425c807f0832115c12487b28e4f2b6c5848b050b661e0c493919f087e1c9c581827515d51ece1fe827b04de296437587a1949629744da8a4914ae197c79d410780fe092400c810708c6091c4a08a5308c6091c1268a5b266a29542bc90d107e31ecc3d08b38820f01fc1d5833309720dbc7d38107138e29a414f91550992041c1f88a5094d30e3419984b906de3e9c0ae4a6796522b9c2d98b3a948f295c52c86631491271e1c6833309720dbc7d3815887e3013c051808f04d200d2083c10703b10eae25c841902ee0e341d584cb07e205f21d5c38d07560fc612383f0936f159c2cd49b594aa291c2d98a5c930f1c7c474840e8d531aa4587456f964e2c943318af0875705dc25c841902f2006c00c8345816a0b8a03fc4b9083205dc1c6818300fe09341a2896902b10d164a080190492115c03f824d08c61f541a284b907560e3413d894102ee0064124845700fe093423187d5068a028c3eb84b906de09a413789b70aea143c0ac43ab830613841d594ee868b060c4a68345136901fe0c184b90832115c124801902ee25042b7898712d201fc4a68ea7136b1a744da89c714ce1a9c6fa819f1e85299e703819f1ea5271e0c481931c121a9c70b49b59fee1a9c7b68fbf030e38d24d0c4cf09ae167203fc9870ade028c03f847326b601cc4d048f99a3e3f6a03fc9b502ee12e420c8987003215bc1b7824900fe060c4a0859f014625a4134850f011e455454c879d157623e429d8bb32559143e1a780fb02160ccc774900909a2134caad850e80ff060c4a089b50b3e028c0bb84b90832261c4b4856f0032299c26484df138e034c03f89a094cf060c8aa49c794ce271c7e181891ee9299e81c8f6503163ed24dac987229e060c00c856f08c61f4c0bb84b90832261c4b489b4938f068c0cb8f46936b060c1c680a322aa132413d826f04d226d44dbcb430cfa2c024c3c56f280d256e00592e091f320dc7fb456f830612e420c8457049200640bb8941071a15bc1a891ad10721b3c4c288f902f205f4a3b801b099602d4878853b209a397c0d28f3691f3060c41c88f9053e170402780b5099209a4925803500b2256a4c2c183138e3c524adc79d12b6261435d94a91f0526167738f231e6e39dc2ac84eb25c9256e7fb8f07031e3d724a2d0490352065c77148839cee069475248219fee3c1c0d28e228fcf064c71147779aee34dc0c98d9c8e8f3fdc0d581971be915be0bb8019049212e420c84490ade4cd40c1896912821ddc3dd85d12ab61e743f387471042215c3a2918e90af060c5468f1502c63e32410c57d10420f2454587b321a120862be90531ed21ecc0b18a8a8fcf4cd45448aaf1566173c2b5918f15620f2454d479d8996173a3bbc18312d21ddc826877902aa2a241e48ab08eef14ec87886cf0db21ddc3ce8a89154629ac55881630afe0f247b4479d8e8e16cc5478abf02c60f247b3474794ce29b4538857b0f4e434229dcaa70a7629c42d78a688e3b380c82646bd9cae064c7c7453b8b6216cc55444b9871a006422e80c30d920d440a681770482091c4b4824d04922adc64786c906a230dc8a58193032e14ec2b784b918e22e745f983a303de4ffa2b7d14f05c514ee5e7914f1a0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd360ba834c826f04dca6043ad8df645ba1d5c3eb252d0b2e00280b0856f144462d4099813201c403782ca8133026404d82b722150dce22d8c1886df0a6417c8ca486a713bc4514299999e24cc14c8c6885630ac4634814b05ba0d4c01b8bc486a70be46348ca100d62f021a7cccf029600dc5d442f998d20be45ac8cf6868f07e49364339a21e20ca17cc6b3199d0ac605c8cce855f17cc1029200853302e40358bc4852300e4260428d87fe0962139c33306722dd2136c761240d099688294ca84932a0436f8ca0838f071c96c4241944e005c25692ef099a1a04245848d0a06489a115c411024221820f8c05b09d602b404483d7266505de20d879681c303847068b971bc9042e6fc8e3b0322379207dc6d50a6103860708f1b03323f0a070c1a1034e3bba04ac90d120e234c458861d0d8a146a049c71927d22d24687408d8ace158c070401987da006203fc8b51de5006600c838d00fe0dac22e824d0482091c0468093012a0abc0ad40959282167c146829101c6042c07d809502ee26143ca84c922aa00b472a8ae303263d220bbc0631d6e556c4ca89811346266c4cb87270af20494a69409585620c52049c07f011a0a4c1468291071a00641b5845d048e0904126845f06e605dc4a091ad0f921f4c13a82af056209cc07d809300c62ebc75b86dd09760252049c36b08ba09041238969049a07c4048c4712ac902361c6801900fe0dac22e82470482093422f817712820ccc0468091235a1f24130810b01f625a40498ff70492099429d822b2ab601f40f842659ebe065c0c99027229e3892124cff712d21e748aa85ab0e8e1f9c132409386d61174120824712d2098422f87d30f921e6c126822106e6024c08381f100f60a74115920f029a25a41248b99096e19ec5a286bb217d092635e904c8457169c55d853a83e3257c01a80a30f7625c44d0893d0b661c72083c947062e250a049c36b06e60a641fb94752ab625644b5894312ba14ec77c8346812302341c6801900fe0dac22e8247048209340bb89410b3e024437e844306a225a40498107045626140f8422b84c20dac1b9829907ee143a0f8c1f107923da40b18a61062e297a0f8ca73062e29ea083c38d003201fc1b5845d04c2091c12689410b3e0dcc0bb8ff704560f2428782f9053a1a7c4c28a8f14f61a3c8154093871a006403f836b08ba05dc1208247049a25042cf808d151a024c78a810681270e3403f80910dfa0d44130809314f1041e132816314dd024e07d810b00fe0dcc4b7896d006a0c5c17c8a7e81230e3400c807f06d61174123824d1282167c0bb809101262a340bb8a8b011a05dc539838d003201fc1b5845d049a05dc5448019071a01fc1b5845f08ba08842bf879b04920d1a049c091071a006403f836b08ba023422f879b0482041c2bf86ef07921cec049891d122e467c434826d03e200641c6807f06d611741208a6c84db10341d641f1868e53641a989ad02c6297a083c38d003201fc1b5845d049a2ac41c6801900fe0dac22e824114de0234048832d081a058c53c817700320e3403f836b08ba0904123824d1282167c083896910ad041e0bb8019071a01fc1b5845d0482091c12689410b3e15ec132822108be0a041a886e50e0e041c35d8f82820f15ec3cd817902fa006c01184cb018e02d455c8abd0cc624c43868107070e241443081f111063762132cf5d12d205e40be88210036132c05a409192822a941c6801900fe0dac22e8247049a25042cf8aa3011a0e3400c807f06d6117c3cd845d048e09040bb89410afa024459f8b55081a058c1e4873b135a3da44368969123e0d443728092812302342be838d003201fc1b5845f0f361174120817712821b9c048838704ca198c32e826d11f6024a136c941071a276c4ec8b5116a61c1c369835084cb1e6c2be86e7125a241c4618a8701270f244ab4091967a2d04206816307921cec6af8956811b0e3400c807f06d61174123894114a60e3400c807f06d61174123824d1282024c3ab859f0122023422f879b04421c9c52a8a590af21c7c124c90f11b217bc0aac6bb2039041e38f88d70bd5024e048808d003201fc0bb8092812b262c4ca89a51336267c375883881270e341b5845d0482117c123824d1282296c3e48a550de6261a048c38d003201fc1b5845f08ba091c0bb89410dfa110c3e98351062a024404987b314b61a1452b409384f619da048c26106e60a7449b850e811b194418a808d071a006403f836b08ba091c523408d871a006403f836b08ba091c3838351029a018c328831515da2bdc74186d280ff024c328831501260eac08383e3053e01fc00c808d02aa133c264809104fa291a048c4b900fe0eac14f810707c6024c00c808d0832115c048826d09421aa2048c38d128201fc1d5810707c6024c22b8248811b19448ac8091011a0254132898f132200d2136c26d0cae2cba136c26d15e6195457a426d8cba198c596415581260eac08383e300fe115c4a0838d02aa0926383826d06a1055603f83ab020e0f8c049840316862bdc32884b90832115c1248941071a2d1c1a783510d5a1b34324864b093e1a7426a85d302b2093422481550add0d3e1dd80930ca20eac14f84b906de115c124801902ee25041c683f1049a15d41a744039306258a1a7c34f02160e34199850f201200cc2338b630f69) (ReplayFast.packedGroup 6 0x15f62688031131a0f442be89f28e4f270c3328a188e4b132400f83f301691c764a583bf129d08ae141822b107e0aa21bac04106ea520a13cc71d204a0b7438e902508e209e2391c47108e612dc4aa471d8d7642d22bac18f008615d2377c00f0016442488686ee8e1b02942b588f084f341e40a98e5c84d309a413c80348e0f347c5fc41919bfa379c0c88e4c8dfb07f4a3b46f389da019c0f580bd10224922377c1e300c916362c691bb1e351b9680d90688dbf401c1738eb28c9b192c326860d0dbb1e4c34e46d585fe48da369c4f50a9e4b92366ccbf13791afe25692ee8d7b1d0c37b87c50ee9117620c823f08b91ab62b68c1e8d534084765814b1b7d107e20c841724950eae375872482eb05d420f83aa869b0f9c1a6469187220c9422f4437880e10da347d38b0199051e5028e38828b313c3f781448033051c00c429b8e320a6c1bb467b8d320a6c34e465d8c1e192c23b80348caf148429492928c93137c0e6462585ce3104002800105a64414a9744a7894e06343128d748c8b17dc3994625969e19140cc818d1e9a01ac7b981a50c8a027c0c68c370c8a0c4c1b78649034a16340c186570c4a063432e46258096137425986250b22122a32ec6b70d663e8a32bc76f013d19260c181a5031a06647a6858d0c8a01ac32486570cba0b6c7b2465d8bee09542cf8949029613742928ff91932534412784271835195e0c689148c93113c04f44d789ba30d428f852524aa01cc257804b09ae15942518c6b281e1b8a312c4dd009612cca51848b0c3e189428f85370ed21682253c4a7169d184e28f86098a6e55c2251c71b0e32128a253c58d034a03e40c684a70d663e42253c199031a3d3401f8183094e17dc48a44a7986630dc35b86a50d763e547c98f5b08a24cbc3048e7e891313742b18565244e122429284d50a6e18ec3098025094d19160c6861d8d763d6a304c0ad0ffe4434275805b264a1816a9e80bc8bdf190c94745c780ae4914314862129d6164e29b851f249e51a22c6c18d034e3e322c5c36106ba08721a1c0ed06850e7602a84dd0a4e0e722c1c2e511f915f69ed91688af31c0429643518e060d422bac0d10aa6146498d88851116442440d913324bd15be3a291f8859b0dac1ae82cc8ab7171ca8e432b85060c5c195451b85121a4430244c191d607e401180cc87b715841ed43d58ada05ea04fc09f17d909964428d710981027e82480f91b361acc8278153206e3b64132905128d6410404f851a81330b248bd809884cb412407c8d9b02963a8c0b6c4eb05e62f6c002800104ca0b4a04fd04901f2366c0b683d51d461aec7fb86b3209e0b240d085e50ab63b6404f80af02721ffc402910d242a445411e82e527850f5682480f91b36052c760416d87aa05b482443d59f72412476a8fb901f2366c6478c8b206e3b64025809907aa3a8c0a5946f1aa90f5607c8ed91b360f5478892bd0ffe20042b78ccb208115be4538891221a21440f0851529c653848dc90510a7217544d443d581f2038c35d83d48a7701cc258809c8893035c5ea41db809630f207ccec117da03e40b6c6b3209d03e607c903702da0204760831309ba37a45f2416d81f240dc22484eb09d213947519051208201e4513904f02da1afc7fb416d8892139482084e920a213ac75184e7209a130c82580a901f240dca0983011f7248c4a2081a10bca078410687ff100a486c7b381db221248544f8816d237e08d428880cf1e2204e47d74449a09602a4a228fb90af217542f190530d763fdc29d8f6718221ffc22491091e22077497b81e10ae914eea228fb90a7641342bc85e320a600e42b78c8d191206b46248cfd1e22414475192bd0d560bd22b7c0810ade20ea2bac45b04a9112640187f90ffe443429d904d288a3ee401c8c8d1912038c2248ea3040a447c2b7d4451f7214ec82682050af217542b785750b9915e629d904d288a3ee401c8db109f63c4445381ad1002214c7b34575a08200e429c8131290a224c40080ab10a6060c0bd8f668adf4104235853b209a15342b68f672676304229dc0390bae317207cc0f90ade3a8a215c4e70bbe31721acc2dd01a503e607c86bb24d103e601e8e2f085603e41ac8ff70aea548c074932486b311e477640f99c5e14ec825805b08564d047dc80f91ece06cc275803d251a2ec440085d523cd03e602d84eb031a03e41ac87ff221a02fc18b81531fed10ae6468c89085514ee01e8c8d191214ec2fc8b7f1ece3ee478881ad209a46e445288a9221a1fe4224453b807a3234644856f1d4650a429d8e2f18222dfca82453b8a763b022bac05b09d600f45f5453b8ade3a8ca148fb900b614ec23486b30d4a1adc827905120a655742c18f1122ae4d447d8878b209915be29d807901a649eca23453b88f2020441d80d305ba3bb228dcbe52095143e1f9846089df537c0f7855901a22eec40644c1910a2224a9488a90baa1d0225dc1bf2875074606c805303a20d2c290811a854f016c15344b980fa1914253412b82560562250c4b317c9127e2c9858d0b2e49aa22bc5250b1511262758c2c88872dec056440d8ec25462201c4bd153103be1808409057a49ec9258327002e009407743f78f8a517a188c6eb062222dc39143f1872a1f5c3f443ef88361d321f5c46107de10540be43e3884656821e4c6f1079a0d021ddc6fb245d)) (q (ReplayFast.packedGroup 6 0x92c0bf8857048602543d4822b048e042c0c6859112fe28240748f18848f060c458409586661c0c42b801904f227dc3d389e704de0fec4e08779070e15cc2c8827b13ca27a41d586eb0129090e12580eb003209e412183fb0ef1090e4a983330e06215c018818309a205fc238801f0f5208ac4f18591078204541fd8f65048e090c4df424581d6060c00c8279003e00c4122811b0e020c942c887bf08e2279c3d38ca51952214c4fb432581d6060c00f803102360b1e380847108ea14b2122c0eb003211c423a8861139a0df437682450ef20ef4627890710b60d0c29a89e4848b09e400c80eb0642060c23882c713ee1e9c4f3859113ca03b41228f0f078a15f44eb43218d720dba163c7430e2e060c26884c908ee11c423a80310ed2278438089e50b3a03b40828f0f02f60f1487f89d6856b03ac0c184d1006209340bf92631241093623881830992007c0b4424787821b7a122c47708e211d460282c682c703ac0c1801904f211dc238801f08ea00c44f78245048e1644501816313a2046c1e580ed180a300c126416384f203ac00c89ef048a1644501818309a211dc238847500620ccc125817f13be0f040b1818d12f603a4602824d8ed23c3a0c6c703066611dc2388475275e1da41708c23180a06345db41638306007c01881630229092e381874907ca1dd20b1c24503061344238803102fe277c1e083fb1eca058c4dc8243848610c47da82dd030e38aa123c47108ea15e43bc827901d600644f782450fde519438183e90306007c018811b08e2060c26884c9003e00c40bf8169816a042a0a2c0ed1e3503ae0a382790f7e03ac0a38145127609e40b48595048b1f0c506416981d600643eb827881d705a40a38145127609e407585950d7a1f0c3d68a1481d7051c075827882d3051c13c816901d71ee4075422b845628543d48a0c84571f043d78a2482d31c540a2847708ea1da41ad9122828b05140a3c01912a5051613c87b9127625bc1ff877881d711dc23880eb0df218b433789fc81d700cc00f933504fe1cd44fe401984f2134426481470032092c075841b028a05a42f98e8d28be20ea0b4c145028e006412583dd04f211c43bc8b15134505161ee814700320914125803109a205ec075841b0992007c05a824d04f211c40a2845f0712044c3cf810b0be6517a0a2c1470032092c01884d1048a05ec1ee80eb21fe0934393865108e20c4c190894f128e24fc49a8325065a058c4a18c21070a08aa075c1470032092c26483dd09a203ac3bc8e8d10d903ae0a38019049600c4268824502f6132400f80b5049a0f7413c847101d62c544d18a290b821e9408a83f1144103ae12584c909a21eea00cc01902d209e423883ed116900660a38019048e08fc1ee82210e4e194413c88210ef207142cb91ad028a28344e78979136603ac50041458f7a25aa075c12106fa03ac0a2416987ba1af41ca84c904f2134423887e90b362c544b74019828e09e42698471003e00c415a88b5296205a41998389003204549a589e10abe1d0c3f488208abf09e423888b502d20e242af416984f211c445a82b5028e0f7400f80310226046c0b483930e021dd43a1855f87ba143c2af845e856b0f7426884c908e211d415a87790b3a1c04299455f89a60c8434e43ed87ba134c34e850f072a0c8422f42b587ba051c393827909a213242388033003e009c4108715072a02d42af88b529aa07dc287837708be0ad417d91f087bb051c13c84d10062113c1f683f307ba0fd40bf81690e4a1e7e26884c90abe1e7c3ddc5a307e21ed23cfc4710216268c35c8a1e8abf134426484710b42042c4d187b713350b1e601876882d309e400f80310226046c12683bb10410596019801f072a21d20a3c14704f211c445a850f02ca0e541fa846082cb051c1fa827908e222d428784d3296205940a3879f0e4e007c013847308c253cc1b082c70642025c34e87430eea1bfc25b8168828f051c99a87ba8a1f134c20b855e828f09e43da81470f3e09e42388395116a134c28783210abd22d635b86a320d9051e0a388b50f75051e13c88b7003e00c40a3811b07761ed20a3c8b104f2134426484710f76051c1dd89a30b461edc300899a916f22c413c84d1099211c400f803102261eec45a8147134626244ba87b713360fc42d1899501d61d6c78d48b5872a1344018817f07ba0faa458c4c9003e02d23cfc27909a211c400f803108c655441f683dd07ea05fc3cf8465072a0e4c41d81130e4a051a3cfc4d308e2009c20b841b08321a7406682e913961e7c4e445c58b8a2482393c27908e21ac435b906a8b1b2544393410b8b1a042a451c471003e009c23995332ac914d63808534911741241d18f708dbf058c7b242e98dbe0bcc1748e90886310c47f984351f6910c621884331f51220e1fa845e90db09e44b587a512e521a623b847313d646d44e0465f943a197c50b48618f7e09e242bc71710a71d0c4f043c986f60f22410c821141a1ec4508483b93461ec44cf48218f6e1ef4510481b87463dca3f7c7ef0f5a1efc51248118f5a1ee451447ef93ee1e944f747e78f5a25ca3ebc7d713e61ec44f747d78f7e1ee451047bb84f21ed64b587b112dd1ece0f593648f4313c431247958a724e1a3a3d32122211cce32c865b1389193e149864e8d17259c34589728e6311540208cdb2221) (ReplayFast.packedGroup 6 0xdbc3b387c512e600644a986e30e6e102c3a4894f02e2252c1c780330062007c013895f012a1e0c4958881124e210c4a1832706fe198487c843d055224fc118828107c50a0e0198031003e009c4af801912a60c4c048896b0f8209e4117894b06661c0c141422f8032254c4b583830f8202441c08911110243e446d893f129e05d449d822f079610ea0b8c3bf11b6412443d86a502e10b1e048894f12ee0cda155c40b080a278a149c0970e450a3e11989608137026c04883ff05c50a0e42b87e0832300644a941078dd21954390409b81361344238801f1276041c11694d517021aec0c884a71815041e0198031003e009c4af8107046609e404884d108ee11d43b3885723aa25cc04a8cf2846700643e18952820f00644a980910eda1bdc13c87c112d5026e04884d100624f6c04d4105806600c400f802712be0244268847708ea215c371897323aa0254826409b813600640488033003e009c0188255076e253c4a9893b12be0f041638f3d12b1026e4a6893a8033026c08280190992007c1a2409b87ea024200cc4c9003e041405a809b0122134c2688477006611d40138031062600643e487d508b611441b7895912be25cc49d8701012a08cc371871929624754083423389a200c43a4876502fe253200cc3130122006414c82330e02215c141423381362562082c091013611c423a89590e02165c296402d88ee11cc01686468137024423b8033003e11d40138031046609e414787170e86106c04d895f05261ef437186f712d5026e048828f020a24fc3e7895d024a106c119945f0b4e1d0c38b809b054211dc23a82930dc61bfc37b858d1de225aa149c01901220d6c14c831311050a3e119828384f202444b987a50f4625aa119c09b012200cc00f802700621f243ea87d312e6257c4b58665070e1bac04a830f1072251c4a7841707c1041e3458d1a812b02541ed409b812211dc2388033003e009c0188943013608cc1a1897312ce1a2c083879b0faa1f4c4af896b0dd6196438f890511be478414189650dfe2554338862c85070d0c4b38091046625cc013851b28e2251c1ab8323082e0a3c3c28095018d041e04882790f4a25ac397867312a9026e4a184d3013600b41a986988137143c04d83910122134c23b802708e61f24a2f8465286646cc149409b89a611dc2398323052502562d385af065a2572048c96f012209ec1954091879e250c04d896b070e25bc155894b07ba194404a879b125a241c42d834105060f3c18d8107082e252c4b7809109a6009c1de83d1078e253c8b5834d018e111433d830a8507026c1e78943050625ba1eec3cf11450f464b7894b07a224ea1edc5b3127d00b6269801f005a009c01884730cf6197434c431b92860c6c4a9409b879e228c1e78033003e09fc013866f01361c8a1e7c96f04e20caa1e2c7150e2e1f6a1d5c65f0ca6196450c437d81a63c0a1b4c73f06cf21349e842938d360a4c32583538cda25521a1c47708e6193a196c47508e604d42a542ab8de21b9c4e842318066007c013803112a6257c118893481230aac04882c90e45024604882bb05550c9615d809085570c4c4a1896f065a0a0e4b588230cca24148f08283055602043914283812a1e6c23b847306ae0a0c1428325128e259c4b990f50d121ce2196c8a30e46007c013809b0cde0cae3428964864b11dc2398283050a251c87b896685570e1c15543218e521b8a155c2ab2336208a0b1c19702c505261b481488607061c37742fd8396191217ac66506550ad62f883da854711ac1a940938e2a024a14fc62924ed049e093829e849b0134abc424b97322eaa123c303081101f603e954c848b027c7fb42438a12156a119c41b158108b614c8c60812b1d5c04a422b8072163a0c6c03905e905a62788ce282cb053c91e4163a2760bf203bc077046505261b08cea828f133468241458be22f4a085c19d06cd03b601d936c80d3088403440eb8e2a052204ac2790f6a02544aa873502c903a60f78f4c812b02544a940e78512251a04ac09512dd03861f3916a812b1ee413c401984f2006404a8811028d025607380950dee038438a80eb03061344264847708e2007c23a8031054602d41ad89e10ed21d240bf80e9094e38ac0c78df881d33c3c76f81931bc9039e04a86f701c203ac0c184d3099211c400f87790ee648fc0b440e1821602540758183003e00c40704019821602540758183003e00c400c80e182360eec08940198032039c07089cd13e60254075818304f211dc238847502c62c54200917d0df627942bf814481cf0254075818309a2132437b874310ae1dcc1ad82a281c30254075818309a2132400f80310216039c1dd85a3023603840758183003e042c018809501ce0eec08d84c909a2168c23889d3140e03b478d857b142203a412640e781ce03ac0c180950216007c018811301c2058e26884c908e211d42d186fb0a65038613c875b01d60f3c238903f056a03847e182df086a287a073c0eb0306042c00f803102260064264847112fa274c11680e707963c3c77784011242498c7fc824c82174cd404ac96b10c2006413c87d7003227bc085809504f20c8442b86ff0e0627a412286630caa21a2085c27900321fba04ac279012a00643eb40e989a200c40bf85c502f5025632880eb030609e426884710062058c12283330e06))) (q (q (ReplayFast.packedGroup 6 0x4b621edc30106610f463b091f6879f1c443898494879708346d243c18a2203921dfc78b02d2135497c85cf0a720784a4291c110a10d9ea5991d486c71404867432d896e0cb20a1c061007a36649948087028611fa19bc46b007a3664a91828326fa5432196c8a90ff2018401e9337114e2294443889108fe13fc24c42f5aa6a0ed2155c8a90ff211e4030803d266e0bd20d1c42f24cd04be0d18877025d02563178094851f3f341969253051e0d9c19b84b3059221040a582ab0c522f94a51952d0cfa133428886fb06c63a2c2728fdb1dea1d3c01f8fdd0d6e2f6c17283be86c7188405c85230dc63a2c2728363101a1adc88a85831fc50efe91b8fe2876f13940568c5d0ffe17546be431189660b2402586292a5a09fc16d8940851f494c188828f05563a2c0b68fe084d31c6438a86788033006413443b380321c321d5c0190c110e4600c856e826f006409b412b803204aa107c019041d0e3600c8ee884fb006413e43878032506a086c01902190e0e00c8c44870300643a2437f803251721bdc019270109de00c9128821f006413b40358032136a010c0190069007600c804b096618a41618369170a54b400e802129da043c1c6812a86d312cc607436785560d9c0a98fc086cf0aac7e086b301a6115435d8e8486c7059c2248f4c86b73a1c40643579a3a3faa1a9c2e501050aae1558e1086a34764991434d85ce05ca1a2c4e1037a037c9b042d9828a16720b9c3a30ab207bc9a6880d105a212c16c817286874c7c452416b82d60b5a1a0c4c52b3d0cde1888d84866b006492284dd014a12342458623093e115c30942a38aa60e8c36d82a286671d949ed851f005e493c37192270c7102f6030856123fa17c497c81e10a7202f48e0948486631c645c9432f831e13ba188c311065b1acc7ef432b897a305a192d37f0ba50c46188925306263f3432882ab13ba0c94708803900c211ac08291df0e221ffc400828304563a2a192d25301df18a4077429385263f82191c03b052d0c7e030910d1122532c45e932886371acc70a43119f820aac1884319a3fa1434add4311a4a60c3e0a98e10861b221ca2b889885eb00f404088a7114a221c448847f265212dc27f42c7905205a2155c2dd24a50a762b1851f2a250a662b0932a852f016c27588a5115244343fc80bf017a52bc9ac82ef05da048484742938a023f32147c14b0b723622141c32f06621f92140c14b1d5d09ee0f784f5032a4d9207cc0f91b3509e60538571281509d6382928684df154c8df4233839e028c2b380f682674014094c0d31d3503de00c80d7009a0e5c0bd8d15043a162c094813326960ecc08940f39f023c8475f90af267e392a001c0f7000603ca118c06709e24bcc0019366845f006414b829d006908b63e2830c832300643a68d030f2d05d60c38171a62e44c2083c4530fc50416994849b23bd039e8dc9004813706843d9409589ca1d04a0a84988123407435d90ac8067106c1ca87cd08c100c676d8ff7032e3c1a016d2ad2091009e18c8436803f3f7c2ef90b08033007c13c80190122254c01387bf12d61bdc42b835b2ab1009e00f827900321f9c4a9401f803e0244269847708ea1e6c3e887c70322009c3178699005a0e0c01983330e0600c404a89730d16102c04d86e30e6e1e04493919f020e0c3a04dcc7b1a460af413d8674812b18bc3998275075500c60198019006100ce00f80910f8e25cc01680270c5e064400f80910f8e1e6c2058033058e1cfc4a5868b0cb20d9a019c02d004e1e6c019894b012a249c8cf865927a102560c8840b005a009c317801f01221f1c3cd868b129e19643c093d10d86241446f863512ee039a019c191005a1e6c4a583bf11b621fc42e870e805b007c04887d112d5009e00f80910fa225ac0138967005a00cc0c8801f01221f1c3cd89731296250c20593d110d6243438e884512ee0bd44a34033805a00cc38c801f01221f1c269847708ea0d0c34e836f0ece06440488977063e1c747fb40338322007c04887c70f36006418d8343058e25cc4a58689080a0da2018c26f063500b600f80910f8e064438c870308ee11d419986e30e920aac39b879b08e600b448291e112e61b5c3c08dd1128d00b604887190e0611dc23a83330dc61d940c883830f3611c439086eb229a2562013c01f01221f1c328802d12cd007e00c89530066007c013803112be08cc04a809102e2165c4ac847708ea09e43b587650136252c1bd8105077e253c19a817522fa1b8c49f89730e361c544ae831112d5041604880950eca1dac3b78471020905c604a809109a21324238893b0b3a1c0414782790ede1d9404d894b079604160828c81106e0a6204dc091012a1d943b5876f003211dc23a83330dc60d8c1a8809b046205c42cb825918a505c622681c518a5026e26884c907fa46c204ac095013600cc018801f004e257c00c8953099202d404887c304f2145c0b8894b07fa09bc14941718032254c048801f099202d41ff822d045e1bdc0b8422d8122007c26480b507fe0b1c1df883682e300644a9809108ee11c423a822d1fee1b8c1df8749129d026e16e80958032024423b847501360c4c4a982830e2a1bdc14782790f8a25cc1b7840b0dc61d9c39b8749129e05c44a58281012a0c3e13d896485030af4192409588ea024414186f7051e09e438a84770626) (ReplayFast.packedGroup 6 0xf403380a909261944019822101c611ac0b482ab0e8246e41868c7518e61fdc4068893299a021c42891150b4a0e14142812105de460a0b4c2a30152124c32880330442169c28985e302d24092073c155009a02a42498651006607040f38b8105461aec07342f59a8a034c6c540e789ca11ac073816581a63a5a073c1c1009a3a44632820319ba3d5c0b28ff5040a229c073416982d213348ab42a385ba02a4249865100660bd435282a309ca11ac35d8d9510ca132c0a681c105c24bec7fb802300e2567c9ec868d1ec50bd616e865103ce1a94054849300660a8c35d900709ca11ac24982ab237240bc0d68f632b3e0b846aa42a38d7640aa113c1970545079e05484930ca22e64019414385ba050c3149283009e13845a38511051e4f5c6e581e703d31a9479941e78c3a068e030803b027e0d0c417414385ba0a3c0a1914f0d763c0c0d181b78d4a36520d1c6a503463c320a1c37d012b1aec048c6a51d3d00ce0488143002200cc00e8e588067004414783ed0122050c72c93052b520254452910d10a2078488a82e509ca097444887cb0c4202e42d2862f0d3e37fc0198627036e0b6c8b581df28ee395a0dbc71701ae089c8b5917d284214140db4033858600ca04ac09501c21aec6e940e181a638e204ac14b1bad004614783ed0122050c272809500ce004469d9305182650a464e88a5115207847028e6511221fe42b69485105e14e40708dec802302440a18d35051e02440a183ed012a00443149305114a4434448911526520b9431782f5057a0c7c019c675064e0b6c019401180ce1794272801103ce34cc6978365260a370c64e8d2d114a078469c93fb112215b41fd849683cf019c2f284e5260a304c64e88a7114a22a40f081e703d2221c88688910ff24454a429329105e0a2429c8713066e37e471e8de50ada03862e9840927f502561f6809102861394235828f012a377469d8061260a229c45288a911221fe4a42882f0a7237b435d8e2706022264a4c8ff50a9a3994702820d06b223d204ac28f07da4c1404881431bae0a3c048814307da02544528891114e484c2f284e508d60bd418083e10c5e4ca444c94991fea153469c8d2f041a23d4066802300b205ec24e80e123910f8615e83130c52483433b84cd05b62d1c1e0882485eb02440a195a8812b22a43fc88a51122229c44385e50d12025469584051ba9025645487f9114a224445385e509ca11ac205830105ea34cc1b28d2d1fea52646978d39041a23d4a9a80cd22d6016404a869e85eb0c0444385e50d1213942358061265220bc1f0862f1bca483434f86811fea52646fc8e3d11ea1e4c17a440b81a61aec70d4409836e45aa1f6c0911caa050e16e8409051e050c1f6930487e31adc81243ed914a224488688a71096484c2f286bb05c23fdc3b080e508f639ca0a1c2dd051e10240a184e508d6507445383ed198a3fd4a4c86bb1d3a407c9df8f6087db1394a0e88a90ff2229c23583ed1fea526435d8e9d1b263d848168061105e3b9478543ed8c5230a428883ec87cb1aec748414388120a3c272941d114e11ac05c81431fea52641f286bb1eae40149df8e9087cb11ac272941d114e22642a68ff510962a041b286bb1cf239c45ec83f08287102414784e5283a22a43fc88a70bca1a2423586bb1fea52640a18d8b1d224014030882f07c9050e45487f9114a2244453888701a6050c6a2440985ba05521f8c04f014606d406b839727b234541cf915b05ae096c01043e98ad61a0401a4343902e382a048c09106c60d0c35286bb05ba40c21a1c4e5051e0d0c26f8629168e14441f4806707fa1794008941d114e22a490987f901ca1a9466283f1105e102477581bb1e2d102626f81cd2a923db21f4c62909be2d1c2888cc509ca0a3c76385e507d250721a1c6a508120ff483b8365260a22948868343261a0b7478643438bca370c0f08067193a00441a182dd1ec65134817434386864c12204c6a50d760b7474f44058d76050a1fdc1b70f290246147840901220fec72d85010816153c202930488171abc7124409812239541fdc28f07f64c1445384e508d6312c16e86bb203d0f861f080d2880b345c4534401807a30221fec6a5219d0fee86785010d5e4072048c09106c71a9472d4359aa6a4e1a048c28f0122137c1ac836306fa13942358501029636a41b293051ad6229c7728ff51af50d8e1ac809109be0d8c28083f58296371a1b1c0d320e10d66030809109be0a3c1ac85e5260a229c45288a92426221c44887f9105e0d8c35d83d10aa60f9428081431e3a3b947bc43e581a63bfc7728f5686c7137c1b1930511521fe44528891114e221c2f283130a02050c16f903c86c7034c26f82e10d4a40f21acc4df06c6034c1f24091851e024416e8d2881230d643148cc5168e144404843f185c2367a048c09107db179498283e9914e484c07282e101f1024616e809086b30b741ac86a50d76401a1f2d07f0d5e400a1f1c1e10efe16fa1f0c31302850b3e416884b059d0d6e2b091d509c2028c1bf8681039e195c753431999860c62184c18906b50a56685927a8347010c033882f027e1fdc3fa924729fe221c38594b88257068c81284331fed025e02280a327c6453c03692210612496c1af82950256025a1eec8a7114a212c88682d710a20e7c689435ba262078c1ad41bb8376)) (q (ReplayFast.packedGroup 6 0x17c43b7871b24d505f60538567006902f624980a1044209ca050c01101420cfc05e817d07c224ba0bec3e502f902f619f83e5058e028400884e5017a13ec0be85d5077e24ba05ec0111caa028419f83e50d1202f219fc01109260a3c05083f507ca1a2419f8e56817b139423588a7114a3fd435980bc87cb0044272846b07ca0fec6eb43e581420fd40088bc906260dbc249828f265e2f8a163c3f506260dbc0508493051e004416383ed080a012415d83e5125e052c1f085f7257e2f3c8bd82fb22164b744a492d103664692202c01109260a3c05083f5058e0fb469c840907c210121f6c4e508d60fb41fdc37d11320ede1db94e1114a443444888510b6a538a1dbc5ad0b520eda163c3fb07ea00441f68095057624bc1fa80a109260a3c27292bf05ca4454407910d112a2294a7184fb0a721754163817c881334aca098d38880b1adc69e43fb8022283c72a43f5802256a21f6c0a109260a3c00883e59bae2f245e293471a690c462a9858481431a940c74025a24212cc01283110141006e00d94e6845f08bc32e43e1a3fa0a640f08539076f32ac428437d89ca203444988a71d750d960a594131b790c8e1918ec686b737040a58ecc86b3367c0a58ea886a30fd4769434383c2154c480433f9bae504c72d42af8ac20294a0993ed13ea0abc01a92090e9650b2199c5f709ba06cc2b394530b420bf4199433786260dbc7378bd7265d0cb600d93da83eb37cc3ff413d815a200445387ff112213940fa8ed12a3e04f462e91b70c5e438c2f490df06021a7c3c590e486571adc180932f21a21a7c3c588f88647052c6dd430989ca317405687ff1122538c88688510b62200428a90d9076e434a164c6b721b50266189836f0592012c420809885d30c04198932e85b30bec39693f085a311ac43142878022397211ec5a910c506de400884b0885068e3848530831f004472d401f803e434a0bec0111cad05a60088dd682c31ee411e41558f0e50d2099c0111cb104a631792c70ba503b6974923681cf132c2b49227294502560088d34806713943124031866a025c25e40158be20b62008c011002a06f42708e0080230b740aa82dd0152124c139801105c200cc0738031040606bc3f584cd012a079c3598161044205f4099409587ca1394033809501da0b9417486bb1fee1d840d48a5b141e1de491b9004812b1aec77f401185ba02a424980110d6600cc018820302d2063c04a86bb1d223b7435b8129189240920c7c0e7031d05a6101816104421394033813301da05a4174817d9dba4c6c44286a5017905a60b082210d121aec0b486b72372409405e8c49110a4c6c8024169914e221c98d8d8b18c6317c19140ed817e203488686b70d76221c4529025263646e40768f0280231acc008403385ba1acc00a80a9092600cc101817d02d1063e35d8e7082fb02a42498033031e1aec0e38ff70ec206a400a81af09be0884027816109ca124c3528a0f017a239c45288c50d0e13ec30a85d5092214442c3854d03ee472c80f81fd0ba245ac0be418f802a04ce07386bb02661adc507902518923c220a1cda5189236aa099c6a51e1903b66249004817b44344488124802b0b7400a4097a48a188431485930921005635d8f5b05ba025c05e82210d760cb41708ff703120c24099818900c2139423580d1105e068c01d86b30d4a1fdc3fa8283002a022c44880ed290a4ca419f871309fa0a1c303863511c223442ae84c682670b847fb80810172039c272846b09262ffc73880d3098e3bfc2ac8f0902661944355832b1e1904ce0738bff009e02e427080a30926050c785409785ba0b8435d80bd05a222ac0998221065a063c0db80910d4a025c817418f8d763fdc05e82d1115606140688133044202e41968493031e0e8c74b922123da0b940f09290831f028c5c58d9105ea30546148629065504ce05e86bb05ba0b841848ff6817b0d0c05e832d09260a3c16f8a8503922a5c04f818f066d02f61968493051e2a1405e832d09260a3c35d83510266481474b435185c20d0c35d8ff7031e139423589ba861b15848ea8c14817b16041a8834301a20cb4249828f0d7613941708ff7017a063c186901e86a30d0c068832d09260a3c54b86bb05c23fdc0c786a5061a1adc6ca8d91204a0514674434385ba0b4205ec1c909c2028c67480bd07223fe219bc4b714a1050e0a18629182a1242196c2dd02aa00c616e86b3006202a424980330d763d6c272846b2002071cacf8ff6863f179414742d181ce099635d8f0480630b7401882650d763d72132c0d31d8e1a9418f86bb2056039c23c82d1192e0994a5c431f81ce1aec78341f59da2052c6e2403189ca11ac018931b111222a435286bb1a0246e416e831e806300c416e80e70d763b6a018c2dd01ce034c73a846b0aa6039c27281f505c200c42638ff683eb019c2a984e525c9049642891150b4a538c2088289024a07d445d8834863f034c73c8f6304ca3d7a186c06706a10b4680e8f051196175c80f40e7a29e039a151c5f306b509ce359803282434874a5340e78d660b7407386bb2041047627284930659039e16e80a909261944019812110ca13340a681c104e60a8c02684e501ce0b4445284fb0d761adc2ea94b1023a409412c841b08b20b0c96e41e781a605a635d8e9682430b74073815503ce1aec6c6900109ca) (q (ReplayFast.packedGroup 6 0x4cc057880d11260df44288225024904ce00380af0306209c6ba409789ca048c27d85d50022000c3ff88011afa025a091c011012a000c272846b114e2294400910d10a20784a0881231002001c44c80af0a9a060c94a8d748247229c4008011000602546b28133015a35640578a0f000a060c1ee8d66812f0df46de4011802204a4352835a8023000c6a68025002204a418982f90006124c05286b3011e2e94163408f89ba0c4c17c8057057a18a49f48096810b50441788032802304a4352808500220d6a042c0031a99004600884e50252124c191941d23720d9414740118006048c56e81230252004435283508023048c45388010252000c04a801109ca11ac95e817102ce02b40578005011e02140194167812a124c147850123d60d62091c8a71002000c04a84e50926048c6a792bd02ce34fcaa78a0f1a820a3c0d68d50824704a445388010006025400884e508d6124c0b881691b3a02b48f580af282200141478123006505a64008003012a139423584932a9e05a4147417185b604a20b4d41324da07e46bc88988267200475e412980064f92091c08f010a351a047cd75032a1dda042c1832596035c0fc854d02f20e7c5c740338006358a012c033012a009435d803900c2139423587ff1006200444887f9114e5214a8f91c3010a1a9435984fb070a0a1409182a9107e237c8bc86350d8a08f429e4071812a00e403084e508d61ffc4018801221a224414187f9222a0f3ca8f91c3062e196c1154033804a477c04a4025806602543988003004a054c04a406f812a00e403084e5208e4a343ff8803100222443fc88a7290a547c8e1808523720a141c28123055220fc8bc853d0aa20b42019c0031b45009635d82f48007023c0198025000500ce0b4800306260ac404a8153092604a41479241004601c40378133030600cc0b8819319520a947b94033812a000c0a9849302520a3c0b49241029a008c019813304be01240c1934b057647a4037807106260ac432081710a5a49340c985051a2a3dd2099c133011e05a4001849302520a3c9208313056202540a980af0ffe1adc886911505ca093c43e8cb7240505c60b4849302520a3c0a680032482008c019809e825302540018153031e04a40cf90368253063c0b480950006054c0948133013e47ac0b887ff046e3dca094c0950006054c272813300ce097413e8231015e1ffc0fa86a5221a224488a885105ca078483c907320ee3dcc2b688e30f1604a213ec0950006054c838425d831e088404a800302a61e6c2f48b150c0236b20b4c08f000600940c78095000609740b481a5013d05a604a825d007e000c047849304fa0a3c0b4815301561ffc886911505ca093c35b907884fb05a403380950006054c272825d007e0664366936503c21adc13e907320f247f4140c16d20ed09f6272809504ba05a40cc8067007e4d940f093670d9a08840c7800302a6004424981df20e63dcc2b683d528ee04c49c3425d812a000c0a98f1882d3023c00180250267025400181530501023e00182bb012a0044249813302d20a1c0c786b3011e0a3c216904f03564332047c183009208840d0819f14ca415405380d72506149c4ea81150236023c13e416980060c4c15882bb012a1394249828702d21acc12e828f029a490405787ff10021adc88688a7222a214427d82e503c2175419392d11a4e480a12ec1690d66025427280af0ffe200488688a710a209740f086a50d6e507486c90d321b647f486642aba88647aa143c1690d660254798803f061202520c7c2db000504ce04a800302a6038635990748007000c099818f00220382099c133031e194435d809508aa4002099c18f0006004409980e185c618a416180e082d31aec040816884bf06ac81b40338696070ca554003812a00cc00186bb04be128413281a72039097e35d8003006602542498265034e129c0d281991fee0a3c12f84dd0ace0bf4692425f8d6640a20f3d38f04bd000e019818f096618a4a96851105860254057826506d22e1440194ed0272206419d8002831f1aecacb41698d661aa2019c18f200205a40198094831f05a4398809482d305a404a849303ce1aec6348eff1d2231940cc828f268e3c0a0b4c09502660dd48008095263204ce35d81e7200104760a684b481c30d2ca768368817b337c0d38ce6814306840cf9056812b1a940c780a100220384033837b017a025402b80110926047431494eb028a24ba08ec6b30022038405e83e10d6e39b2070c0bd012a137402b80a1044202e400880e102d202945e4809681c300440508221017202f4359809509ba015c2498ddd17a20294070814b0061038635d8e26812b04740508011012a019c1bd4095823a1acc05e80a1044202e400884e501c202546ea8e3f176e38f40a58621236e34cc45288a900c222446a187f92a3e37e4417862f1bca48340e884cd070d025608e86b3026602840088493050e025415591b71cad0a1e0088a811bad047608e80bd07c21adc143411d802203846eb86b3017a028411080b900221adc72c8247023a2edc18c8e40823b004405080bd0296088405c86b31cb234d4123811d0e8217541b38319125d07460e894210476569a070c0111bae0044070437b993a395a19fc56109ba029c1bd8c152a25045e293839d022d0b1e05284dd00ae00c2139c5610532) (ReplayFast.packedGroup 6 0x1cf2197c06105210cae000912a86473de4188903c86131aec0189069061242b218cc0d31d7d0c260698ebf052211a427a854f05ce4b8400586d2821f4b8c173880d0181040603981010212043a183d40118510a1e31e8286813700e404d40fb8d9203ea17ac46b2b3d09c678f90971efa0e7482041e58006390a0d4cc9523e504be1208db480631aec018411b8a06526a083c5f70396114c0438c872aae0962018c031143503ce49288b3023502f685683411f01021e2fb876f020d018617e8e4a8077137c92a8271254900ce2a781a10bb644d2018c03327ee00cc183829100622a1484680311b6642d485681c72092137c3148b470a2200ec5cc8f2080771d842a78ccf19a6018401d81a90b0e231446488910ff21a9c05e8087216618bc15086750e5a33743698ebe8063137c02880a31b6603cc7e782f110e6334c6678f2100760f0c75f80312a8d03ce6d985fb09be01448568fcf05ea03cc0e69049112e10bc3b081e510de04bc7c08139067648aa079cfcf02ae21cc51d40339c9603cc14884ad06321a9c019830886330b14aa340f39c960c1c18c8db30646477c3ff91090d4e333c66992450c524a0c85982c701e50c8e1838db323be1ffc84683230521056e2fb81cb08a61dbc2f682590fc60e6c0ad43239be642b218cc30705223f3c314831905e217ec12e8aab0d0a42b42a78e4b1b6600e4a8d43199c9636cc556908c862f21cc6d94307998a0c1a184c2fd1d8505c634d817122fd0c1e1488e4b09664f4c18340f3a16a334c079833321650c1e75f82fd89ea189217ac25d1f9d0b4692785ee856301cc8b3850b021f043c6a542af8a5214841d542a989ba531417e84530a2e08c2152c4ad0c7a32cc35f40338c7a1afc25c84a30dc2090401941ff895a0b14a7b8f9b0dc218a44d585030a8a0d841b681ff18fa1a3a148d01f0d7642ba143c4b90065098e3b7924500ae137422982fd190e17dc2b285630a6e1f8c9598263062a457c13f42858ef6458c315849085073e6c664427d8962332a13ac2dd1cb5099e19c91de828305048b280a70069099618286dc810b135404240e78ad6039a0e8c89b03a1098666282e284bf158c1a240a18142558212ec5a70e0d02662598098849f1c6c13a419f8d02067a06ec56901b907c601c81f0847b3e6c63f423786d61932118c4ad0911076e24281da841f029c10740dd81ba15020d2c02b04fd068e00d8103034505e60c981a51dc105560aa81790462179c7e94095812a15dc74442258f6e08920aac15517f63f62118c5e10bb23f420bcc5e91a3a17747f241378a722052024c07302f2012404e84a504ce04dc15f42258f7a1f0c5b041f583ea2db43df8b5c83eb1ee43db87b116b507a636c8544833f15ac415418f841635a20bcc71b2aa905ce9f8890b0b9219ea089c67b060e1a72017c05318f209fc017826102264f649bb4171884e108c34e41698f1617d43f041679cda054c844415592060d5a0a0c753076904f681285e3203904ce5d985d711f104ae213945e8253190c34c4125a1be0b1483d41238b9212aa04dc05b0135048640d9036820b0bfc3c684471bed03a6792939d1dc503167a68d831fa60cbc77940bda15e13b4a8f8db2812f0b9c0b98f80812b07ac07440718e8e01c2049c03f29b902161f7869c80ef0f5c14840718006405201bc0a701ae0082019ccb90d350096824812b0b6e3eaa003c26300a6029403b900904fe0e3407f81030241000e04a8007006601c4012800309260bc401b808507f9023e359877c810b02140128095000e1aec17c8037007213940478629057a024c0828c5d1d8e18bc195408f810a00dc04a8007007201842499043266604f415086b7051e43946288ed0810b01c4012800309260bc404b4071812a001c01c8071017a023c01280c50d4a124c0038061012a4d04147808509ba00e4272846b015a31743ff8ecd1122218c15794850b52435205ec581011f009404280bd0246023c31486b700ae53ac04a8007007213942358493015a31743ff8ecf1122218c0a294850b523b22091c025010a1aec001849305f23a5c63682c6818b021401280bd04ca39d40f4808f814a023a05ec0bd000e018404a93410d7600dc01c84e508d61acc35b91df2666041462e8be10ffe0a140a088910552521442388d9047a17aa05ec095000e410c7984085812a001c01c8071010a124c04b80bd051e0af401b86b70d4a3b1c8678c5121a102f601b8095000e505c79640978d7600dc80e4085812a001c01c808500e301c40564085810a00dc0038061012a025c09181251da202f479c844f094e031409c8be0824b02548218006824702540038037208e433204bc6bb208640a2042c037000e0254249828f282e410c79c406f8602130201bc00709ca025401c846b0d7601bc0568c5d067a1ffa019c07123bd00460b68dce800f001c0018dca800f02540128003092600cc042809509ca001c27d85d50d6e1acc0128033248a004405b8129006e015c00187ff100244344488d7d06fa44542d28ba11b9a3724172862f0c52188434f815529d5001e0128033012a000c24988a7100250441788011114a2244a718539114e20040128033248a04a405b8095006e000c272846b1706001c44c8d59076e0cfc6b340338d120044001809509ca11ac09184fb0d66025ca088033000e))))) (q (q (q (ReplayFast.packedGroup 6 0x40dc11fc6b720f2238c129907282cf4a343ff910d00721acc8438eb11f8e40ec275805b16ee4d9417286b704a607840b380ed2101048616d8087047e13a409085e504c62ec46ae41218006417c04385731f8201e467e955f03ba45940908a4c847f000c11f85e5049635746cb8da11b524af403c8301100a033489981e110920f2c128424b847e021c0019441100a485483b830120be179491881e1042e08d211fc003047e092caa08da08497021c001928d1002229c8dc9541051e504c830423f80063c747e4823f0495098e274944484a34af4402921504de44646b7424b800641947bc8343223d08fe67e81f924da419211dc79b0061088e26e82b4843b12cc1618629272a19f499a83bb13fd081e27584e71bb500ee10386b70075081e80a86b9007507fe1a08f5a83f7000c75a41b78006417a0d3c0030d6640420cbc16d2045053619481378d1204da04bc6a5202500ee04b8309007504de359834c817b13ac9b240978d7600ee80a8097152e00c49a480bd1d8a42f409b88590076071c7c5909503f6412209bc2e120de04dc7958a97217a41243bc814d0aea3e2a0a6cf2b152e42f483781af0a5e2c7209bca97217a06b40e08f8b05c241243bc8caf032e296a05ec097006204dc0e390490076216454b9349211a3afc27880bc826f025c1708031012e2a5c856814d269207fc4a281a7209206dc7568f710ec2154c2c388cd0fda04da0dbc1b71e4107fe2fa81af0fd607f4a3b916b0f3907ee27882f4836f15d47c0414d8bea01148ab814d0382092c26591db04b209447478459040e4b720d8c63b0641069e790851920d1025e04b901482b713741d894ea812f025c7254113809612bc61e8a22812f00c49a48ebf0226025c85941138062563c089413791164712089c1130f424232089d3491d7d043e8fe837f047e166460c4107a49e044a074c003212d036e001909c812f0bac27b81b717b620341954087835610a2030c1b9043900c603080870062099c19493f72b2d021e0189001052200c4030810701d240547d68087012e034c80e8e9703d6036ca138d8c81b711a481286b301b622842738f61236e1564a1140dba04251ac02280db065d03a6148803101d24052083c03100c240540838097021e12b461882a51039043eacb9014820f0a44018902500c20d44800901501d2363406982e108d2407474b805b06724d447ad40e9a326400204bc329202901ee966868680c300c4710807b0522099c074803106a20ca40308fad012e026e35286b320420b148114097812e3634acb92751d2e016c3668f04812f139c35286b3012e407404d8e96812f363c6a28d931b2a068425681370d7d018604384e7021e041c111815b114e025c40080d300f23e6c4de8d8b1dfe248c02980611ead056e27384fa812f229c40089bd23be362c6ad94f9012e35d2087c087021e0d6c1ac8e991b1e07aca13410f89ce041e70c8fa8810f177c7d6407b806238841ab835101d200c41b79025034e01ec06990010ede114c2fb83c50552098a03dc087190e1bec3b784530bee1f7c1e281cb021e041c0ad82550bda07ec11d939f0e5a14843cc930700f652f48be41a786ae0d44133829101d200c41b2901d034e07fcacb41a786de0dd46c6854f1d2e3c146db81a7257a3d6c3ff81b1127234821bacd8d00723a5c636805b04f63d6c05380d7255627b21b2c35920390d6e069900086b31a5c800435784ce00c4194435184ce00c4184428b8d660a2a1a6d02128d6408a10fc85f019e27b2074c031052203a410f43459f5a363409f8f04843f087c80a9001067b0ca462b959686771c6425443298006402a18cc5f719de06cc0fc88eb04a2095422c9174843f388480a8ff704a64072074c0310522034c07490150006087c7048dd31c3a177c0f594271a6201cc3598e270962303a10fc6b32042444440088a7043e0c648db8e84863344443ff910d1f5a46846c6421f800609f480540e9843e00c4812829104ce388427380d308d23fdc88887ff06120c640d980e92a4a39e2074c0e91eb50c668888801008217dc0698d8d23ce3a5a184c6b30006402c145c8a12041099e018901484a7153c2eb9136843f0a44018821f1c42444440088a72372407210fc0d308d23fdc80b8e1f1d2a153c0d5804109ea51fa10bc13f1e3107462fb8c87010e094caab872d0825043e0e585f70ede114c12a85ed0fbe109c10f40f59f36327a04bc1bf0ace025a018c6bb0061018606b900903a100c6018806120d103a6a8187ff2431018635d806081b70b8454b81bd0466036c0ac835d0b161cb41c99575262221e43ed40c59efa540c8204097851647ca04ad40301e9018618c809701a601841848291021e0b848a7804f20924f5c10b8095018a0cec1a691a1145a203409f882d01d1043e148809700c2034c133809509ea043c1a2426785220c2404b806101a60cf42b383510b160b8c0df828b065207ac133831714560664725428b9a2a2e441454351867a07ac8f9831718490d368248e13085e298a133cd6104ce379a1a2cdfd04ce35ca19ec4f50c4a383a030c2910612025c18c80d300c254dc04a84f51f02043e2ac810e865f0b0c29d421da52a3454ad6821c812f42d40698ebf061200c4148832f05c2412419c809686770d346b94339839213842fb856714262e243b593db01ae) (ReplayFast.packedGroup 6 0x49c40f08003198200e462e86b70baa427c22d91fd2552014484c833303960312093c36f0286049c1b7812f0d6602247ef412786de04bc10b81270d660dbc09780030496016c275803919f233d49aa8bdb266607c417782ed070a04ec88e41278d6604bc09382c8842f1acc86641b7811a06dc71c41ff8a4e13742b381b9073a4d8a0dbc21703c9069672b8c9d1c21049e92280570ac217cc8ea812f06e6116c14c878b0eca56ec29f914925660c540d28b9a811b00dc1b7808d024e38e48388231036e41dc1348003007207fc108c4bf042108c683b9071046209a60348fc08463000c352906502da22d484541ffaa2207fca069451206a0b940418f6e842334645e694f706c20d7c99c41ff8396113c2f9943082db17dc22d80792a223464aaf872d2625049e04690771d5e05b471c408d811a03e600186a521390236093803707fa0dbc62b808d007203e400386a50ff610ac86a41d58bbe059a07ccf9b00f202942b0946900ae1a9488f8211041a03e40ea84ab08ce18345fe802083ab083492280572a2213747cd8079014a14fc2e1850b20120eac16d81d481f3158407c852704d217c435b90dc811b08c472d81ff000f015c7cd8079014a3464aaf9461223e0d841af82b9048612ac233869328f245040109469000e0232121c243188509a626e8b6b0702166a118ce5b2a2207fe0348e1083d312b45e6863b014a3e6c118946929ee544468c836103d21a0a0fdc0030d4a3922093c12703ca07ec001816d2139049e01b884f06c6049c0b686b318ae4362093ce551d8e05b486741218e360cea028c8030ff21ffc886805b0c0a4d6201bc03700a23632081d1cb16d5014601b80510651026e0c585530241014602880372001014601b809b00a103fe07c8b6b256614ac16892c08033006407f812702060c1a0ddc6a51c5103b690d928d1c41014601b82691d2e03b41b781ff00a2048c3598fb328523d82028c1ff01da06ec7fb84df00a202d40da80a30ae61d840cb83e9050a055c1a28a4283ff03b414184eb038e07fc7fb428381da0dbc091819718923492134c037103903b61b7826901da38841418bd90d6e40943598e9d048318f412086990f1600c2141c4eb288a3eb2134c269103a388474b803900b6065c35990210c7a3d6c0ca80bd0d6e078496a902484d30dbc0768269052231dc1418241095a0a1a148cc4907e10a0e359902c84eb139c62e42698b4e065e35b803081db38840cb8e96806f03b401b8263800636ba01bc03701da098a133c0691b09098e1b786a51b8209460978bf48363319c6a940ed8d4a03b20b3c13f190905061da87510281045608a881f06e2246a07cc5231a2103b601b80ed0362094413a86b321b2059c7f09441100a44cc2f284ad05b64e541e080f884a3036c0d8c0ed2a8206c411fc2dd03c9087e09f8f1e836300dc0768167051e000c18f9441100a1adc89986b3174e06c47be82db062203e20d8c3012132427c84d820d0ada48dc3c58629019a174c266807523962d1a0b3c36f02ce09d4052803900060a0c06d80792a22518488f8cfd2abe0b940f081b11f3e154c0418901209a087c79f41b18072139c2eb854f03621acc7d080ad032a0e9a0d8c573095a4e5416d85111dee44d20b3c36f02cd06361a0904482cf0ba493d807528de5504180816718a20cc41d741678d66000c35b90a881db00dc16e823f02ce03b472d863106de18a415e80db095a09a416d86b7036209440fe818d21b90946275905106823e4a0d8d0d504a641420c6c5f5095a15b4a468e8f0b9e150c29f90ef0f12489c33e81b10ced04be131812e81db08fc128803900b61acc133818d052203b400182db2132094c07c429180061adc84f42678072016c16480ed21a6175c2a7913709f103b627580ad17b61ffc172910d26f603b2128c2dd04a104be25684a3025d0946359825084c712b435f863d0946150c29f82410d3210943c890ef244e19da128c0031cb20634721416782ce00da125cecb1d6a2fc4097c4ad150604ba11fc2dd02ce08fc7f084eb288a396a11fc16709d60b7411f828f288a079211fc2dd02ce085c11f86b31fbe0636256818c847f13aca22421786de1acc35b8bc91cb22a0c72e418d8c7a18a415e867682cf0dbc0b3412182420f420b3cecd03f6050e5f886b30d6e3b2c5418ece824712b487e861f1862137c05186bf054a0fa4127400d8a9e0032090c3a31b7100de16e803681eb0d0404f40878c7a048c34f403785b60dbc0438e391b4600dc07086a5000641dc82f863d206e477c3ff910d1d5e2de411f403781ea098c07a805301c2510440088a7100a44cc0d085e5000615cc2718037024240d201bc5e500f200dc180863d019a12ac34f91b70b9241ca01bc079207a21241919083006e2a843088c3e8243231ca2240f58d4a000c07a803902420c040a1932f051e3ed403c92310c7a094c255869f0b923f120a1d5410d66418a090d0651f9240f403c8cfd22860d4c7bc40879c720b6c0438121028617940b38d5d1a9213ac5d84167828608842b981df010e088410b93728287050c6d18087251a1aac7578ca7194606320a1c1671afe365c6d48d4909d60d0435b8253028635ba0b3c00302ce40d414790651d5613ac1a086b704a63dbc8338c4920c1059e0438167010e4a343ff910d20ee18f47578b7705ca)) (q (ReplayFast.packedGroup 6 0x1834305830b02920b0403e9222810f1e6c02c8031000e0164069806f06de021c28880bd0532140c2b085f723aa1e2c8fe8d0d01da1dac08340ed8a0631243c58c190fb2116437d924f02e502f6a9180d303764dd40c181150121021e02c806f190e3fdc00385f701a600f41b780870ed61d9406691fd05321e2c624836703c203b409480031c3a3a4c0bc805b017903de29f863d1e9503b68fe82010bee0d9c3c58d0d0b560714266867b24de4b7a066c0591039021e2b085f70b3e166c26784cd021e2072037c08700de0164003901d019a065a06cc0a3036a552426580f6819b03340698fad01b2049474b40d981a603b4234941d114e3fd47ad40cd9f5a042c7824087810e016480e4087819a01bc02c800701b2021c19440ed89d63a5a043c81d01a611e474b86b3204218f40438c972a46221435b910d204a49c40f092d4810f06b47ad83411fee0fc40e085f508a6021a037c05900de001c710901d01a63eb42fc8e9680df01bc066c059032d01be02c8e2100b201bc09e8007203a033406cc4eb02c903365bf84fb114e3c1440081ad18223d6a037c0590476001c02c80d30bea01bc22984791d2e021c0c181c3192e548c076888e810f095407f825880df0164171405f89c2159c0de93d7065a168202cc2dd00b1017625b8157043e28da02cc143010e15cc003836f026601bc0b68003007a054c0348e45177e2ef45dc8e4909ce10048db83010d66186c30b88a71152391c425888719761fe4123847d0aaa15642ab87f30d8e37ec45780d90016016402f805d019a151c1bc82db10ce38b41d082d682db0dbc0038087028604cc037836f02a601a40b6817b034a46dc2ef86b302ce22b46f68301107a04fc91881e105b608d40cd8e32834b054c3598e6482f7054c03c8e5709ce46dc2ef88a5118205ec1808c6f0c7a48c429c83e30d3d05ee0348a9282db55040348153007a11a473391b7114e2294443847d2a4a144411e8e0680df05b414781a502a611a40bd806f1cb244e45488884834b054c17481fa82f7396c72188d51cb105b60a9816d08f20c6caa0821082db054c03c86a524f6385c0b686b7066d050e16e8142803f13840e48ff919d217cc2b080a323aa0e4400f81448287001c0a98dd70266050c02d81a48287050c5f141678d6639aa0a1c133040e1a940f28087000e396c497863d007a11a42fb88bf0286078493894d7101a0a8472b8887113211f423f85590a2218546ff94530cea06cc7d883f70b3d050e31e88bf08b617dc02d84691cae4d446ff8567036605ec99e81d119fd04ce003815317c6001c00181531c860dbc003808702a61a9472d863d125e17c48fe878b0532238c0998367026a0bec3b84133a3fa0a6447188bf05b104a629f81278dc6493c094412589d600f4a2681e1101649c409c880d15a6093208ac4eb007a222444388a9113a479a06cc82f0a39021e16e800702a6001c06c8115010e3954aa0800323263912043cbe303ca0c0403c80872461045608a80071caa2f8c3288dd7007a38445e18bc7052e282a08ac007022a39542348e571bae153c8dc8d211149045672a80d9000e0454624892e822b11a46eb8dff09d6567c16d8e2e81ff078409c880a81b3001c0a98362803f1384051837f0cfe072467485f31ff2051c1c8853f0531001e003801f2001025e0018096803f001c19e801e818f055c51940378d663a7200fc007006e4072003c007003e368a008c61517cd001e00f826305ba007c1b7825106de00dc00f8dbb0022001c6a682671b81001e0638d4d2a22001a063c1e91a9900461b7801f006e36ec6e084eb1a6a004462b80c7007e02dc35581b0818f315c5d64011802249d406386b31b9e354c0348d86818f004494192751872353405280791a32450c06383612282090c25540c5837206a2008d2751a6a1acc00840bf97be02fa046c3e901fd007e16e801e80a32b5c1e38acc803f007c001905f011a5504028401f811a01440db803706de031400f80d9022a0a3c180800301d207fc09281e12132075478f412583fe000c2de4115851e000c84c89231ef9036600180d9041a049484b40d981d2029426e83e9051e000c359812503c2049c0c18187113e3dfc61380550a4e4a0c08a80d9244d049e001928d100e1ffc7be87ed22120e2c35b904104e6427a092c56123ba0b1a00fc08d00a20dbc01b81b7018a049c092830124620784162813303fe1acc7ef801f02ce3cc2099c2c50d663f7c7c8892321a504963598133007209d40924127824e1acc0528301246208340f082c5007202b440387ff0fda442435b8f9121b60e94139809e824f0b1410b40c5aa820ba425e927b002e03241749541000603a426e848b091a149428f918b241a493c3598cc680a301440db80c51d5e02247e04051818a000c82f80c51d5e00dc04681b7018a41c41b780e1024e13ac01c91df0ffe443493890730d6e07bc83c8f730bee116c0d98050824f00e49a186210c7a15842f991d51a1a05242758b7724e20b940f091d300fa3e5c340853f0e5503160db8003011a00dc09380c5051e03a475a800302864a348f589bd030e09c20a1c00309d61ffc88691a124e21adc84c81e123fa427a062c037011a06dc09380c5000604ee359909a818b00dc04681b7024e000c75a808d006e06dc09380e906de13ac8ef87ff221a) (q (ReplayFast.packedGroup 6 0x256c9a840c5818a0bc200ac561002906f62f88145142506ee2708567006a19fc0d3825f249d06e63ae8694822f137408b41b7887224f20d4c381035106d634c860f045e4aec13f4151899a1a0433f92c1092101ce2578073094a150c7fd92370daa0a6c15981511a9503de15d804b09664e540738629043a528c33e878b099a2dbc39686d50ba64d74a5240878576352c16d8086817f1ac407b400582ae05ec51c400189ee0bcc8078005000202fa03fc19900fd06ce7fa880d283d06c6170816682e30cc40b841a980ae0a12024c2390091065e3688196818b33bc06241a78a4a164a0d2c0570669068e28381a2832f1b2436786cb0a562daa0c6d3eb1019062616e805880130624004400380061b920bdc003062d00960018024805b000c016407f800601fa0bcc003049105ce00188b882db000c439416b800630ba0b4c00319b1059e001904882cb000c728415980063e020a6c003199d05260018e0e828f000c7294143800633b209ec00319c904ee0018cd2826f000c626413580061b02099c003202d04b60018cd48253000c85c4127800642f2092c003215d04860019068823b000c794411b80063c8a08ac0031e55044e0018ef2821f000c790410d800642ca085c0031fb1041e00190b4820b000c666410380063342080c0031dc503fe0018c2a81f3000c7c140f780064062079c003216103b60018fd481d3000c84940e580064242070c003211903760018cbc81b7000c84a40cd800636ca063c0031c6d02f60018e4e8173000c75f40af8be615840d981f703fa32c204bc097057610b408e409780e64902047c003215901660019014806f000c7e740198006392a003c0031c962a5c7e74003800e00dc13e80970006001c54080191d6900de01b809711fe001c5408ecb003300dc2758625000e0164145803702a6001c02c80370032023ca35828080b30ca401b815300b1028616f809e812f001c047827d00b1023e00c80e080df0bfc11b88be806f00dc03786bb029a001a037c2dd006e001c0f2946b17c500de01b858080b3000c00c905e806f0b741b14019800e023c48c86bb000e023c037805928d6006401b4091841a0c945ee40499ff6190c03984af094a028c26f90fd1862093c08d83e922ce554c02440198d7600640038059026e01ba00cc019000613ac02c809080bb1e7402e40918c4a402a00cc01905c2024200cc06f011e001c7fd864300e612bc09084a500b200ec05c804b0122028c26f90fd186218ac08d824f07d209e41588019020203ca048c0592b51023e02c80030d76402a044c44f06e605a4044876d2289016616d80070c660162043c073095e12940968ffb0c86048426e93b909ae288c9228c3502b2093c2c9916706ba269c34087910282173c2c8875480b3021c003814b00de023c00186b300b23a8475c8099051e0c7c15584c3226d01663598003000e01bc02c90450132007202cc007010e13ac3598003011e15cc03782ab04a60a3c35b809900b1023e07480070006128409d4089889e0dcc2fa828c810f001c319823e80fb0aec04c8c4908b617d495f8367020a0bec606910b03ba096200dc5f7003501be03780f8803713740d985671712514c4a493db0eca147c4a092b3003501be00381130d4a036c0378007095e01cc090804b007644841a7929d244a4a941b58ffb261e43cc65a952c80df01bc003807d19ae023a03ec00700fa01bc3528cd70ff6001c0438cd70111021e0038cd7010e059a044d54f0ffe1acc873800d1dad021e25790fd03b630c2037c6a5219e001c039806f06d234a2037c6a51fc201f403786a505b60284057880522661acc0438ed720b613ac15540878bca1aec00384af272a1444072808680df001c0378362810f0b6c122407d9232001a037c4af00e6129429f8ffb014643f461887050cd214c48c3826b021901762e785d10ad215ac0814059a152428c62490a1031a3dfa003c6bb000d00261d181e3059e2034a0f800b001205aa003c05d05ba001c02c805d02a634d202ecd8d00b301641f88059047601bc02c800701a601f4044914f09c2028c23c836f0ac217c402e808723fa0a643c5837f23aa04d428183ad0cfe3c043ee814708324a62043c00700ba1444a91888f0ffa01bc02c80d300fa02248a7803d068a4d64048405d80de17c42b0800700fa02248a784e10146000c23c836f0b361dac043829906fe4754927853f00ba0a3a043c06f0ac2022427085f10b361d943b5859d03a6284c2d38059000e034c03e914f01461e6c001847906de025c04391d5006a0d140ab86e3061645a40638a370c0618343058a2f097e28fc51e8651051218dc46f88e5120a24a42078a450f1e08b421f8a40811301643cd803100b2001c0448511296a3882044c06f019a47f42b085f123aa1e2c14c8059000e034c03e800308f202240d3853f097e02f49da834526d102f61b780bd0ed61d9409340bd8b3e1f643ef839508b9022614c91fd026a1e2c2f88089287a1dbc10a84190fbd02262b085f123aa1e2c14c91fd06de02f43b580f71c3a3a4c044828e817b167c3ec87df0e5a1172043c5610a7e545406e95070436173203ec79b00b2001c03780870062072427080a30bee034c23c836f0ac233a415a8ff9003e1dac3b280971a523a3c01a807d285a14ca03ec0a30ac2138401a91d5055e) (ReplayFast.packedGroup 6 0xe48ef88071006200447687f9003e049401480f300f61ac43ab8373020d00a6082810300060c4c17c86510051007e8ef88030ff2201c3f688ed0ffe00e402d81050206000c18982f91be6038409780f300f606d43ac875f003d004e00d800306260be40068057001204ec066805b0072477c40387ff100623b43f6910d2212206400981250be630e468685610392056c0878159094e144428f830d03964dbc06880f10056018c0f08139227a1e44959827f05b61a4412b401391224434066805b0276000c92284dd09ea20cca6f81e102b24cf4053856729220e7c06f82d72816004c07088630b6a125a00dc00d001202a400180990c6603cc070801b0082049403e86b1020d0106001808f013203cc6f986b10ffe041c95e80eb021d006e04c80f302760aec18982f905b6025c0b3810f0d6200fc083801b257e00ee1a98158803f443401c805b023e09ec419801308de11b40f981e705ad0036004800302760534006801580b21e8407086b9020e09040de400d80120534082810300060c4c00680cd00b6477c4008015011e007c0798029825e08ac070401fa3be200c3fc880711da06d400ec2db02cd005601b8009019a016c8ef87ff221a4dac092814d0276000c02b84dd002a0bc408b8527011a0564014806303c606dc08c4015819a00dc9a0810e801b002401b814d0276000c02b8015011e0684aa788070ffe23b43f69109001a049400f801d00760b6c0b38761000e1a1c0ac861502a209da01dc0f32a9e1ffc88488070fda23b40d0814d0276015c26784cd05b6059c3b080070d621a1c0ac81070c2a035c039806e803f00dc047954f0ffe0034092880711da068415d814d027602a400180f701e61ac4083801f05b648dc0b381df09b213343b081a90d0e198457c401f806e023caa787ff221a000c17291150c66038200ac037029a04ec0019245010e0384278806702ea056400a833f022e14e408793b7092d00562b38037000602dc09286cd021e149c0304009802a00242b980030032028c26f82dd038e016401d8167019a016c369812502460fa40d48159077209b200ac0090032000c26f80a3006e15cc05b82dd00b20b9c170816703521d842178a7f234e2a52004c009029a006404782dd003e01c2004c08b000604ec0a680370032023c05182e1248a059c33381bb021e05649b88009019a13c402480e0801f036c35880e48017062c080400382420054007800300d6016401d80cd054e03cc31e8041015a1ffc88682e7008a45840f092d50311000e0078041000600dc0218059015a201c3ff87ed221a189417391c527be13d41cf800b0606049405d8b7d02b1010e0a9800f802a003c02183130076033415380f30006006402286b9020e4bf48ab4043801e000c00c803700ee0334153808901e6000c8a7808f009a005417386b9020e4bf4aa480b502b2060c0214077802a51ac0de40158006038c0908103020a038427880150442025400c806b0076444403b80cc812b000c00a8095035a0564070806709e20534151808f0aa6026c972805881370b7c07a4095802a048404a801900d601c204ac2dd00e3070402c40158242038400a801900e20196090815300310056032803701c2019c278812108d2000c16e8059012a056400a81b3011d00560e784e1002a062204ac0590006019ca26856d03c20e5c1cf881280cb00dc0708067024204940328b870031019609080030112019402c4089806e049404480c1011d02260928469016e08cc044815880cb00dc00180b7229e0b7c06c808f0e0e027c04d8158809f02fc01840438aa6078c0c69160804b009402140078b960d02001c121021e001c0018095009e01945bf808e80cb00f40358059015a1ffc884910d00b6020405784a702b2034403281e123fa0622027c0070006016c9a08036800b066434387b702c1000e0988095000e00f4002801900b2013c047800308fa22343f6819b02b215d40d8419b835e1bf41cf91c483131ae4083404f829a007a002c0810032016401b804f000614bc002404f85c2013c0b393d71226056204ac10f000e022c04a82fd0249025604a806b00b1025602d80370d9a0492045c00f008b0c4c0e0400f83120062003c0cd0242001c0e8800f00b21d1c070400f82a6001e0e881310032001c08781d1001d010e0b3877908c6049c54a400f801e00ec01b400f81c2011402c82e102ce066c217800f00ce13c435a930d063a04a440682a10ec21bd442588710d0e4f7c1ec86150b75003e02c82e102ce066c02282c300860b9c986880d0116212c44382d3001e096c0478519012a1202003c007021d06f635a80f2817f070405f400780320b840b3800700b203840cd84f103aa00240ac86b9037a041a0eac059024a08ec37985e1020d07460e880cd28d603cc0e9c6b500b10746098818182a60482098c2dd0031048e16e81c709be028c1f481af03fa06042b686fd23ba0f548b583b501be174c9598b6b0262068c09182cc803f0b8400f41c18d7200c2093c75d0ec2049a04cc0990075022617381c080fb0c4c1b7808900f9072e11191fd02ce07841d240eb88b60c4c1b782bb05b645ec0758c0c83931374053945302fa19fc0d341c38386521a0dac0390ec201ea037c2bb0f1601bc0da41c59032382a060c2e703d613d42a780c125c620320e0c4f50ab2)))) (q (q (ReplayFast.packedGroup 6 0x401088dd0bfe1eac0834029803e0c0400a80270ace017400080210d3a1a04198831306de1bdc927877501be242425d4021924204ac01d4001803e0174189836f06020cc40358027052a1a242b38651002a052c02f8029004200fc26684dd0d3a483409089210cd64e7c01d8171071e0e54187817b0bfe2b3c3e18000807f007c180805f0052008402e8331004e005401f89b70fd20d741d49335028201440b3405f802a041a014c01f00ba0c041988027002a0c4c1b7802900be05f434081770d3e18fc0328415076a112c0344065803e0c0400a805d0052009c02f817d0d0205dc34f863f0ace0c4c1b7833100d600ec10585470186112c1c981670bfe014600f804d273e0a542b3831306de052c9358121061e05ec25b80511591017e00f8027052a1374032403f802a17fa014c0150bfe00a201dd567003d00a611281f4804f0174006801f0052009c00a81550bfa0c4c1b78301066201ac042803b0d3e1a7431f84cd007e0d7422583890ef2059c0a089b0807f007c00a831306de151c1bb8441082a55ac1f5403b809a005420d819109c603bc00f4029803e0134013801506260dbc0068301066249ec064806b083e0214011801705be54ac0618167005224840c880b302fd00a60aa85fd0d3a133405a803f1361009e00f806706260dbc006830100d649b410592788043007c0a5839b00ce0c4c1b7806b02b900065638ad115962b6420383cd0f7204d447988f710aa22040008355004d005600f8029004201c402e814b019a049400c8037011e09742a78039002a0072014c01f06260dbc010800d06020cc4035807100ba17ec0a5927b2a8249b40648cc300da082c03482df21de45241cc84bd0f0e1f8c404923901e6192c4fd40218042003200dc01b003d00860388037009a007c02f84dd029601c4062831306de0c04198803b00d600842ea80cd02f601cc163801f00f248c40c781e10052059c0b98235232a33c2039c01f052a006202fc01f052a0192010c0210242054c02f80188043013400f831306de0034180833100d6159c02e84dd007649aca34876b249e0a7406f854900f201345a3805704d60082038c01f00df07e4936800c80bf0b7c02f406d935e007a035c01f06c20db4104868e80d3007c2a3868e80cf007c031850107b604f201ac20d24960c0401a40618082075c02e804b07a6007a025c01f00ba034c090806109ba2e7c7a281bf0095018600f80410ada0244106924b060a4fb45cf911f1e8a482436c83e70769017600f800d041a49b202dc01f022601a408e404d814a007a025c141041610749254041803e01040064049a8563162020d413008250cc03a8079040a46ac90585f52831011e00c808f032a0562020c1070d72016201fc41507be050201acb9f08421ab2019c08102ad00be066801f014a01040178035001a2a040bc8121007e00cc09d803a8067023c110807f00c2201489988070fda010401f85112606010407d815f196a007c036818f150204840258179024a15b4106809117d2140c12782e50a621c24019403f8082144409d8047011e043c0ac92bd0aa609bc01f805a808f007c540812102f202940208c15021e04945ca81588077069c26e867f02f900d601d816705c20062019c2d505a60e7c12d9583057e09fa017c0cd003e00ec0b3802f150204843248018805f033400f8049005e1754066801f008214440a5803b02ce149c006808f00b21c1c0d0954f0d7254d44038805020e05643f691330f16154c2c38757003e54d40ac806d0082149c00695850276023c2958523014a011c1c1804d019e03f406a885f057e07846a5805c805f0034066801f00da02940238383008214440a5803b02ce2a0409085270a4614ac01995852a6a019c927834b00d604cc017803501ce01ba017c0410a4e007c0368047090e120c038809d021200ba038c01f029604cc161806f8d6a04a2035c041003e2a04090852b00da029402383830a4614442938067249e56140d0954f2a1e201c402854d0fda44cc01a8589090e1d5c02680d5057e068a033c16902d6154ca874033819a0104288801f15020484293808f0066049201dc03b0199018e7cd80dc8077018c00f83bd029609840de803a80c7012400f40618162553c01f811a80b7528440182290389013680480210dc6096c9ee819e8083007c020804995020482000c00105ed010e04192c507490106020848f01e5010600f814b03a50036000800c8077007c0a5805880574fb400f40298ede4bd45278218803f000405c401b80d203a2005c831237a1fb440282cb05ad000e00580f9030a046a000c00300020062001c2dd00b21a9c00140018002000e001810c802b06ac2064013829201a40b2400b833a002a006c0b9021a00340098015003a052c06682dd003200e4035812100360384178810f01261a8c3ff81071122116c18c950102b203cc04182bd0221006e0a580cd007233f401d9460802700340868013002b00dc16e80688027003408680150026006200ac00d011e043400e814b019a00e435081ab01e602c435182bd100e1ffc08387ed02c6116c0ac832719fa0b9407082d51be60e7c5cf81248027023c050820302b20d0411384f301c25444092400da3ae0162004cd57153e4342001c009001a000c09d814d00290036004801300360034066808f00b6) (ReplayFast.packedGroup 5 0x4c018400f804a192400e4009803e009400e800d09be010c01b81cd285618840b380350a4610bc009803b0bf60554007800916b9004e2498025003a137c0e6801302ce065c00f8043041e008c016802b0dc605a4002816a805704b41a080fe803b007400c401f804a010c01b802f0102124c178401d801a00440218037005e00e405688070fda006c090912700a6053409d80f30d7218a40838151007600ac91b801f05ca0074160834905a5010e020803f808a0042012c01b024100060008024807b0004027403b800208ea01ac04d035100c60008030803f099400f4029809a171a013c1a5003d008e1d9801e80430b1400f401da75a007a00dc01f0002034a00bc203003d005600095508027032c00f401180020162007c00108c5002e00082e2800b154c002400795861a145624001801600040208124800300dc006801f0262052c0668039001e061c05587ff2212201c3f6800100c6002c189836f0602038409280792462010c0b381ed055a084c9d440018002056400f813102a60484249831306de052c0668039001a00dc09d81870156201c3ff87ed22120b1c04780070039002e00f81310296033401c800f0ab2002c008846b09da00dc0c3947e802300a4070400b801a007c007855906260dbc098927b24da008c00b81e1001649cc0b3813b021e33740a781c2801f00040ac400b83260e8c005816e800b1d841d186db11de233c34382b70b0d000600f814b019a0b740078011018e00f400080bd002a051c00281670c3206e2008c181001f007c037801f002a0c4c1b7814b001e00a40628013003600440a1401b858e007a008c001007e007c0a5800f0052137402b80110091004e00f82dd0036004a008c01f029600a4000800f018a2f9c00a848500ba17fc0ab817b004e2b52007c00f003e00542ea803502a9003e00a8601002a00140b381271b59001616f8019003e00341a3800d0052003c00880210009004600f80a906260dbc0a58137061e0b1c0904005803e003c014814b0002005401d80050d620452002c0cd027e016c4de8807100620144768889242a44e40028011024100ee00f814b019a00045d180e4801f007c014814b019a000400a803b00a2016c00786b11745016e06d941702290146085803f8d6203b201dc01f0052000400a814b2a6a17f40aa84028053007caa0800c804f17840924021803e052c06281808037007c14980a90296033402d94170035000600f800106260dbc174800c8003003400f80150602000403c863d246231bc89f869e8003007c013829502960334000939f006e038408794170031000600f802906020054013856700ba)) (q (ReplayFast.packedGroup 3 0x14004804100790016012801d17c9000e00d8121000600145428036800b000c01b8017038e059c26f8e010306023c00281588007005400680210f3600c400186b50021000e079804b0036088409084df005e0004314829f285600cc0a2800305c2076401a80068043004c0174015803604840088015086a041a00ac22125b200540178221000200cc0098a34803f020425e401d89660332001c0010005004e000816c801f043c000c00101c2006c090800f00420032007c1bd002100260178036800300440078009003e010c0004009801a1e6c0218037004a007426f80550012124c0178081097a122c2918de10c46) (q (ReplayFast.packedGroup 2 0xdc0208030800f1ae40084005800a000c0038009000200cc0088573001e002c1de83ff07e60f9c1fc8a43146a28cc51886f10e760f243f8891f0d721d8a007c007006e003c00280070006000401980091456066400c4009802600da003c025000e010462b803c800f0014006814d027600a400f8026800b) (ReplayFast.packedGroup 0 0xc0028007005e0004110800d002600cc01f80610096011c5154007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33274 : (runProg 6 (evenMask 217) (s33274,get4 s33274 0) p33274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h54 h56 h72 h82 h85 h86 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R (R Z7645 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z757,Z4596,Z757,Z757⟩,⟨Z1549,Z6190,Z1549,Z1549⟩,⟨(R (R Z2487 u104 104) u108 108),Z6926,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z141,Z3619,Z7759,Z141⟩,⟨Z936,(R (R Z4831 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1737 u38 38),Z6494,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2740 101),Z7062,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z492,Z3841,Z492,Z492⟩,⟨Z1184,Z5131,Z1184,Z1184⟩,⟨(R u57 Z2076 57),(R (R Z6649 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2978 121),Z7229,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z670,Z4124,Z670,Z670⟩,⟨(R u27 Z1400 27),Z5962,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2350 u38 38),Z6784,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3233,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3433,(R (R Z7669 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z777,Z4724,Z777,Z777⟩,⟨(R u91 Z1592 91),Z6255,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2571 82),(R (R Z6975 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩⟩,⟨⟨(R Z193 u72 72),Z3668,Z7783,(R Z193 u72 72)⟩,⟨Z989,(R (R (R Z4867 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨Z1801,(R Z6538 u104 104),Z1801,Z1801⟩,⟨(R u56 (R u54 Z2860 54) 56),Z7119,(R u56 (R u54 Z2860 54) 56),(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u86 Z1229 86),Z5165,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2150,Z6695,Z2150,Z2150⟩,⟨Z3074,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z686,Z4182,Z686,Z686⟩,⟨(R u21 Z1449 21),Z6012,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2379,Z6839,Z2379,Z2379⟩,⟨Z3267,Z7393,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3509,(R (R Z7698 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z809,(R (R Z4748 u8 8) u72 72),Z809,Z809⟩,⟨Z1634,Z6288,Z1634,Z1634⟩,⟨Z2630,Z7000,Z2630,Z2630⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3733,(R Z7810 u104 104),(R (R Z324 u5 5) u8 8)⟩,⟨(R u82 Z1030 82),Z4910,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1878 37),(R (R Z6576 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u56 Z2884 56),(R Z7146 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z579,(R (R Z3986 u8 8) u72 72),Z579,Z579⟩,⟨(R Z1329 u18 18),Z5354,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2209,Z6732,Z2209,Z2209⟩,⟨(R u57 Z3124 57),Z7286,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z708,Z4272,Z708,Z708⟩,⟨Z1503,(R Z6070 u104 104),Z1503,Z1503⟩,⟨Z2414,(R (R Z6867 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3283,(R (R Z7446 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7736,(R u1 Z92 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z4770 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1655,Z6454,Z1655,Z1655⟩,⟨(R u56 Z2660 56),Z7023,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z455,Z3786,Z7836,Z455⟩,⟨(R u86 (R u82 Z1138 82) 86),Z5065,(R u86 (R u82 Z1138 82) 86),(R u86 (R u82 Z1138 82) 86)⟩,⟨(R u101 Z1940 101),(R Z6616 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2944 121),Z7179,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,(R (R Z4024 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1381 91),Z5750,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),(R Z6756 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u54 Z3178 54),Z7339,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨Z1530,Z6133,Z1530,Z1530⟩,⟨Z2445,Z6905,Z2445,Z2445⟩,⟨(R Z3315 u120 120),(R (R Z7472 u44 44) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7652 u104 104),(R u1 Z9 1)⟩,⟨Z761,Z4620,Z761,Z761⟩,⟨(R u27 Z1559 27),(R Z6201 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z6934,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3635,Z7765,(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z954 27),(R (R Z4842 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1759,(R (R Z6505 u44 44) u108 108),Z1759,Z1759⟩,⟨Z2806,(R Z7074 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z498,Z3860,Z498,Z498⟩,⟨(R Z1196 u85 85),Z5137,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2102 121),Z6657,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2982 121),Z7233,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z674,Z4140,Z674,Z674⟩,⟨(R u91 Z1421 91),Z5969,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),Z6791,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3240,(R Z7375 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,Z7674,(R u65 Z28 65)⟩,⟨Z784,Z4732,Z784,Z784⟩,⟨Z1606,(R Z6261 u104 104),Z1606,Z1606⟩,⟨(R u82 Z2583 82),Z6980,(R u82 Z2583 82),(R u82 Z2583 82)⟩⟩,⟨⟨Z247,Z3691,Z7793,Z247⟩,⟨(R Z1011 u18 18),(R (R Z4882 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1815,(R (R Z6544 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u56 Z2864 56),Z7126,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3884,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1254,Z5176,Z1254,Z1254⟩,⟨Z2162,Z6712,Z2162,Z2162⟩,⟨Z3089,(R Z7270 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z690,Z4198,Z690,Z690⟩,⟨(R u21 Z1461 21),Z6034,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2383,Z6846,Z2383,Z2383⟩,⟨Z3271,Z7424,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3517,(R (R (R Z7705 u44 44) u104 104) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨Z816,(R (R Z4752 u8 8) u72 72),Z816,Z816⟩,⟨Z1642,(R Z6317 u104 104),Z1642,Z1642⟩,⟨Z2642,Z7007,Z2642,Z2642⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3745,(R Z7817 u104 104),(R (R Z349 u72 72) u103 103)⟩,⟨Z1034,(R Z4981 u36 36),Z1034,Z1034⟩,⟨(R u101 Z1890 101),Z6596,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2930 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z593,(R (R Z3998 u8 8) u72 72),Z593,Z593⟩,⟨(R u82 Z1347 82),Z5403,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2221 u108 108),Z6738,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3138 121),Z7298,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z712,Z4416,Z712,Z712⟩,⟨Z1510,(R (R Z6076 u44 44) u108 108),Z1510,Z1510⟩,⟨Z2427,Z6874,Z2427,Z2427⟩,⟨Z3294,Z7451,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u1 Z103 1)⟩,⟨(R u86 (R u82 Z914 82) 86),(R (R Z4776 u8 8) u72 72),(R u86 (R u82 Z914 82) 86),(R u86 (R u82 Z914 82) 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6466 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2677,Z7030,Z2677,Z2677⟩⟩,⟨⟨Z472,Z3811,Z7848,Z472⟩,⟨(R u21 Z1152 21),Z5072,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),(R Z6626 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2948 57),Z7184,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z630,(R (R Z4038 u8 8) u72 72),Z630,Z630⟩,⟨(R u91 Z1385 91),(R Z5776 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),Z6760,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3194,Z7347,Z3194,Z3194⟩⟩,⟨⟨Z732,Z4532,Z732,Z732⟩,⟨(R u86 Z1535 86),(R Z6139 u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2455,(R (R Z6910 u44 44) u108 108),Z2455,Z2455⟩,⟨Z3321,Z7477,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,Z7656,(R u1 Z16 1)⟩,⟨Z768,Z4668,Z768,Z768⟩,⟨(R u27 Z1570 27),(R (R Z6206 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2532 121),(R (R Z6939 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z181,Z3642,(R Z7772 u104 104),Z181⟩,⟨(R u91 Z970 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1763,Z6510,Z1763,Z1763⟩,⟨Z2824,Z7108,Z2824,Z2824⟩⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,⟨(R Z1200 u85 85),(R Z5152 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2117,Z6666,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7241 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z678,(R Z4152 u36 36),Z678,Z678⟩,⟨(R u91 Z1425 91),(R Z5997 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,Z6824,Z2367,Z2367⟩,⟨Z3251,(R (R Z7379 u44 44) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3447,Z7683,(R u65 Z32 65)⟩,⟨Z796,(R (R Z4738 u8 8) u72 72),Z796,Z796⟩,⟨Z1621,(R (R Z6265 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2600,Z6986,Z2600,Z2600⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3708,(R (R (R Z7799 u44 44) u104 104) u108 108),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u82 Z1019 82),(R (R Z4887 u8 8) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1854,Z6554,Z1854,Z1854⟩,⟨(R u56 (R u54 Z2870 54) 56),Z7133,(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3974 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5181,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2166 u108 108),Z6719,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z3101 u108 108),(R (R Z7274 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z700,Z4226,Z700,Z700⟩,⟨Z1483,Z6054,Z1483,Z1483⟩,⟨Z2389,Z6851,Z2389,Z2389⟩,⟨(R u56 Z3275 56),Z7429,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R (R Z7716 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z825 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1647,(R (R Z6322 u44 44) u108 108),Z1647,Z1647⟩,⟨Z2647,(R Z7014 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z411 1),Z3750,(R (R Z7822 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5005,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1898 101),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2934 121),Z7159,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z605,(R (R Z4006 u8 8) u72 72),Z605,Z605⟩,⟨Z1356,Z5674,Z1356,Z1356⟩,⟨(R u37 Z2281 37),Z6743,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3149 121),Z7303,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z716,Z4460,Z716,Z716⟩,⟨Z1519,Z6088,Z1519,Z1519⟩,⟨(R Z2433 u103 103),Z6883,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3302,(R Z7462 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3599,(R (R Z7748 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z922 82) 86),(R (R Z4783 u8 8) u72 72),(R u86 (R u82 Z922 82) 86),(R u86 (R u82 Z922 82) 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6472,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2689,Z7041,Z2689,Z2689⟩⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨(R u21 Z1163 21),Z5081,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1971 37),(R (R Z6633 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2953 57),Z7193,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4046 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1390 91),Z5854,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z6770,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3203,(R Z7354 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z742,Z4546,Z742,Z742⟩,⟨Z1539,(R (R Z6144 u44 44) u108 108),Z1539,Z1539⟩,⟨Z2464,Z6916,Z2464,Z2464⟩,⟨Z3339,Z7485,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R Z7663 u104 104),(R u65 Z20 65)⟩,⟨Z773,Z4684,Z773,Z773⟩,⟨(R u91 Z1585 91),Z6226,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u54 Z2553 54),Z6971,(R u54 Z2553 54),(R u54 Z2553 54)⟩⟩,⟨⟨(R Z189 u72 72),Z3661,(R (R Z7777 u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R u91 Z979 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1788 u36 36),Z6526,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7112,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z509,Z3874,Z509,Z509⟩,⟨(R u56 Z1210 56),Z5159,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2135,Z6676,Z2135,Z2135⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7250 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z682,Z4162,Z682,Z682⟩,⟨(R u91 Z1429 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2375,Z6830,Z2375,Z2375⟩,⟨Z3263,Z7384,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,Z7691,(R u1 Z36 1)⟩,⟨(R Z801 u8 8),(R (R Z4742 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1629,Z6270,Z1629,Z1629⟩,⟨Z2621,(R (R Z6994 u44 44) u108 108),Z2621,Z2621⟩⟩,⟨⟨Z317,Z3718,(R Z7804 u104 104),Z317⟩,⟨(R u82 Z1026 82),(R (R Z4892 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1867 u104 104),(R Z6569 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 (R u54 Z2874 54) 56),Z7141,(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z565,(R (R Z3979 u8 8) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5191,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z6726,Z2170,Z2170⟩,⟨(R u57 Z3106 57),Z7279,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z704,Z4244,Z704,Z704⟩,⟨(R Z1498 u85 85),Z6065,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,(R Z6862 u104 104),Z2401,Z2401⟩,⟨(R u56 Z3279 56),(R (R Z7437 u44 44) u108 108),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7723,Z88⟩,⟨(R Z829 u72 72),(R (R Z4765 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1651,Z6343,Z1651,Z1651⟩,⟨(R u56 Z2652 56),(R (R Z7018 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R (R Z7828 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5040,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1903 101),(R Z6608 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2940 121),Z7169,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4016 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),(R Z5711 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z6748,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u54 Z3166 54),Z7334,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z720,Z4478,Z720,Z720⟩,⟨(R Z1526 u22 22),Z6124,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2438,Z6895,Z2438,Z2438⟩,⟨(R Z3311 u120 120),(R Z7467 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R (R Z7753 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z926 82) 86),(R (R Z4797 u8 8) u72 72),(R u86 (R u82 Z926 82) 86),(R u86 (R u82 Z926 82) 86)⟩,⟨Z1712,Z6478,Z1712,Z1712⟩,⟨Z2697,Z7056,Z2697,Z2697⟩⟩,⟨⟨Z486,Z3833,Z486,Z486⟩,⟨Z1180,Z5086,Z1180,Z1180⟩,⟨(R u56 Z2019 56),(R (R Z6639 u44 44) u108 108),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2974 121),Z7198,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z665,Z4096,Z665,Z665⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨Z2341,Z6774,Z2341,Z2341⟩,⟨(R Z3208 u118 118),Z7360,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z752,(R Z4568 u36 36),Z752,Z752⟩,⟨(R u86 Z1543 86),Z6155,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6922,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7646,(R u1 Z5 1)⟩,⟨Z758,Z4612,Z758,Z758⟩,⟨Z1553,Z6194,Z1553,Z1553⟩,⟨Z2488,Z6927,Z2488,Z2488⟩⟩,⟨⟨Z155,Z3620,Z7761,Z155⟩,⟨(R u27 Z941 27),(R (R Z4833 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1749,Z6496,Z1749,Z1749⟩,⟨(R (R Z2748 u85 85) u118 118),Z7064,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,⟨Z1193,Z5132,Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R (R Z6651 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),(R Z7230 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,⟨(R u27 Z1401 27),Z5964,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),(R Z6785 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3234,(R Z7371 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3434,(R (R Z7671 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z780,Z4726,Z780,Z780⟩,⟨(R u91 Z1596 91),Z6256,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2577 82),Z6976,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3670,Z7787,(R u101 (R u65 Z227 65) 101)⟩,⟨Z995,(R (R Z4869 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1812 u103 103),(R (R Z6541 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R (R Z7121 u44 44) u108 108),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,Z5171,Z1232,Z1232⟩,⟨Z2152,Z6696,Z2152,Z2152⟩,⟨(R Z3075 u44 44),(R Z7266 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z687,Z4184,Z687,Z687⟩,⟨(R u21 Z1455 21),Z6014,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2380,(R (R Z6841 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3268,Z7394,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7700,(R u1 Z44 1)⟩,⟨Z810,(R (R Z4749 u8 8) u72 72),Z810,Z810⟩,⟨Z1635,Z6290,Z1635,Z1635⟩,⟨Z2632,(R (R Z7002 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R Z326 u5 5),Z3739,(R Z7811 u104 104),(R Z326 u5 5)⟩,⟨(R u82 Z1031 82),Z4915,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1879 37),Z6578,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2923 57),(R Z7150 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z582,(R (R Z3988 u8 8) u72 72),Z582,Z582⟩,⟨Z1330,(R Z5376 u36 36),Z1330,Z1330⟩,⟨Z2214,Z6733,Z2214,Z2214⟩,⟨(R u121 Z3132 121),Z7295,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z709,Z4292,Z709,Z709⟩,⟨Z1504,(R (R Z6073 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2415,(R (R Z6868 u44 44) u108 108),Z2415,Z2415⟩,⟨(R u56 Z3284 56),Z7447,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,Z7737,(R u1 Z99 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z4773 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1656,Z6455,Z1656,Z1656⟩,⟨Z2662,Z7026,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3787,Z7838,Z459⟩,⟨(R (R u86 (R Z1145 u85 85) 86) u118 118),Z5066,(R (R u86 (R Z1145 u85 85) 86) u118 118),(R (R u86 (R Z1145 u85 85) 86) u118 118)⟩,⟨(R (R Z1957 u104 104) u118 118),(R Z6622 u104 104),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u121 Z2945 121),(R Z7180 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,(R (R Z4026 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1382 91),Z5751,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R (R Z6757 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,Z7341,Z3181,Z3181⟩⟩,⟨⟨Z726,Z4512,Z726,Z726⟩,⟨(R u86 Z1531 86),Z6135,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2449,Z6906,Z2449,Z2449⟩,⟨(R Z3316 u120 120),(R (R Z7473 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R (R Z7653 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z764,Z4662,Z764,Z764⟩,⟨(R u27 Z1560 27),(R Z6202 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),Z6935,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3637,Z7768,(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z956 27),(R (R Z4846 u8 8) u72 72),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1760,(R (R Z6506 u44 44) u108 108),Z1760,Z1760⟩,⟨(R u56 Z2811 56),(R (R Z7075 u44 44) u108 108),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨(R Z1197 u85 85),(R Z5148 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2106 121),Z6658,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2999,Z7234,Z2999,Z2999⟩⟩,⟨⟨Z675,Z4144,Z675,Z675⟩,⟨(R u91 Z1422 91),Z5984,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z6819,Z2356,Z2356⟩,⟨Z3245,(R Z7376 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3441,Z7676,(R u65 Z29 65)⟩,⟨Z787,(R (R Z4733 u8 8) u72 72),Z787,Z787⟩,⟨Z1609,(R Z6262 u104 104),Z1609,Z1609⟩,⟨(R u82 Z2587 82),Z6982,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3692,Z7796,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1014,(R (R Z4883 u8 8) u72 72),Z1014,Z1014⟩,⟨(R Z1817 u103 103),Z6546,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2865 56),Z7128,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3886,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5177,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2163,Z6713,Z2163,Z2163⟩,⟨Z3093,(R Z7271 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z691,Z4202,Z691,Z691⟩,⟨(R u21 Z1467 21),Z6038,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2385,Z6847,Z2385,Z2385⟩,⟨(R u56 Z3272 56),(R Z7426 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,(R (R Z7712 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z819,(R (R Z4754 u8 8) u72 72),Z819,Z819⟩,⟨Z1643,(R Z6318 u104 104),Z1643,Z1643⟩,⟨Z2644,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3746,(R (R Z7818 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1035,Z4984,Z1035,Z1035⟩,⟨(R u101 Z1891 101),Z6598,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2931 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z596,(R (R Z4000 u8 8) u72 72),Z596,Z596⟩,⟨(R u82 Z1350 82),Z5405,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2222,(R Z6740 u104 104),Z2222,Z2222⟩,⟨(R u121 Z3142 121),(R Z7299 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z713,Z4420,Z713,Z713⟩,⟨Z1512,Z6080,Z1512,Z1512⟩,⟨(R Z2429 u103 103),Z6876,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3296,(R Z7453 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R Z7744 u104 104),(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z916 82) 86),(R (R Z4777 u8 8) u72 72),(R u86 (R u82 Z916 82) 86),(R u86 (R u82 Z916 82) 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6467 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2681,Z7032,Z2681,Z2681⟩⟩,⟨⟨Z475,Z3813,Z7851,Z475⟩,⟨Z1158,Z5076,Z1158,Z1158⟩,⟨(R u37 Z1962 37),(R Z6627 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2949 57),Z7186,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4040 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1387 91),(R Z5780 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z6762,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3196,Z7349,Z3196,Z3196⟩⟩,⟨⟨Z733,Z4536,Z733,Z733⟩,⟨Z1536,(R (R Z6141 u44 44) u108 108),Z1536,Z1536⟩,⟨(R Z2458 u44 44),Z6911,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3322,Z7478,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3388,Z7658,(R u1 Z17 1)⟩,⟨Z770,Z4670,Z770,Z770⟩,⟨(R u27 Z1571 27),(R (R Z6207 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,Z6940,Z2537,Z2537⟩⟩,⟨⟨Z182,Z3644,(R Z7774 u104 104),Z182⟩,⟨(R u91 Z971 91),(R (R Z4854 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨Z2845,Z7109,Z2845,Z2845⟩⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,⟨Z1201,(R Z5154 u36 36),Z1201,Z1201⟩,⟨Z2122,Z6673,Z2122,Z2122⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7242,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z679,Z4154,Z679,Z679⟩,⟨(R u91 Z1426 91),(R Z5998 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2368,Z6825,Z2368,Z2368⟩,⟨Z3257,(R (R Z7381 u44 44) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3449,Z7684,(R u65 Z33 65)⟩,⟨(R Z798 u8 8),(R (R Z4739 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1622,(R (R Z6266 u44 44) u108 108),Z1622,Z1622⟩,⟨Z2613,Z6988,Z2613,Z2613⟩⟩,⟨⟨(R u86 Z293 86),Z3713,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u86 Z293 86)⟩,⟨Z1021,(R (R Z4888 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1860,Z6562,Z1860,Z1860⟩,⟨(R u56 (R u54 Z2871 54) 56),Z7135,(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3975 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5182,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2167 u108 108),Z6721,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z3102 u108 108),(R (R Z7276 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z701,Z4228,Z701,Z701⟩,⟨(R Z1494 u85 85),Z6056,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2392,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2392,Z2392⟩,⟨Z3276,Z7430,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3525,(R (R Z7717 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨Z826,(R (R Z4759 u8 8) u72 72),Z826,Z826⟩,⟨Z1648,(R (R Z6324 u44 44) u108 108),Z1648,Z1648⟩,⟨(R u56 Z2648 56),(R Z7015 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3756,(R (R Z7823 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5011,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1899 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2935 121),Z7161,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z608,(R (R Z4008 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1363 27),Z5675,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2285 37),Z6744,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),Z7305,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z717,Z4464,Z717,Z717⟩,⟨(R Z1521 u22 22),Z6094,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2434 u103 103),Z6889,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3303,(R Z7463 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R (R Z7749 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u82 Z923 82),(R (R Z4787 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6473,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2693,(R Z7045 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z482,Z3826,Z482,Z482⟩,⟨(R u21 Z1164 21),Z5082,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1972 37),(R (R Z6636 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2954 57),(R Z7194 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4048 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1391 91),Z5860,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,(R Z6771 u104 104),Z2329,Z2329⟩,⟨(R Z3205 u118 118),(R (R Z7355 u44 44) u108 108),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z744,Z4548,Z744,Z744⟩,⟨(R u86 Z1540 86),Z6148,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2465,Z6917,Z2465,Z2465⟩,⟨Z3341,Z7633,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R Z7665 u104 104),(R u65 Z21 65)⟩,⟨Z774,Z4688,Z774,Z774⟩,⟨(R u91 Z1586 91),Z6250,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u54 Z2558 54),Z6972,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R Z190 u72 72),Z3663,(R (R Z7778 u44 44) u108 108),(R Z190 u72 72)⟩,⟨(R u91 Z980 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1789 u36 36),Z6528,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7113,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,⟨(R u56 Z1219 56),Z5162,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2138 u44 44),Z6684,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7251,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z683,Z4164,Z683,Z683⟩,⟨(R u91 Z1430 91),Z6006,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,(R (R Z6832 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3264,Z7386,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,Z7693,(R u1 Z37 1)⟩,⟨(R Z802 u8 8),(R (R Z4744 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1630,Z6272,Z1630,Z1630⟩,⟨Z2623,Z6995,Z2623,Z2623⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3719,(R Z7806 u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨(R u82 Z1027 82),(R (R Z4896 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1868 u108 108),(R Z6571 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R u54 Z2875 54) 56),Z7143,(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z567,(R (R Z3980 u8 8) u72 72),Z567,Z567⟩,⟨Z1307,Z5192,Z1307,Z1307⟩,⟨Z2188,Z6727,Z2188,Z2188⟩,⟨(R u57 Z3112 57),Z7282,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z705,Z4246,Z705,Z705⟩,⟨(R Z1499 u85 85),Z6066,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2402,(R (R Z6863 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3280,Z7438,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7728,(R u1 Z89 1)⟩,⟨Z830,(R (R Z4766 u8 8) u72 72),Z830,Z830⟩,⟨Z1652,Z6450,Z1652,Z1652⟩,⟨(R u56 Z2654 56),(R (R Z7020 u44 44) u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3763,(R (R Z7829 u44 44) u108 108),(R u65 Z443 65)⟩,⟨(R u86 (R u82 Z1132 82) 86),Z5061,(R u86 (R u82 Z1132 82) 86),(R u86 (R u82 Z1132 82) 86)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6610 u104 104),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2941 121),Z7176,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4018 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1378 91),Z5735,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2294 37),Z6752,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u54 Z3172 54),(R (R Z7336 u44 44) u108 108),(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨Z721,Z4480,Z721,Z721⟩,⟨Z1527,Z6126,Z1527,Z1527⟩,⟨Z2439,Z6896,Z2439,Z2439⟩,⟨(R Z3312 u120 120),(R (R Z7468 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z7754,(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z927 82) 86),(R (R Z4814 u8 8) u72 72),(R u86 (R u82 Z927 82) 86),(R u86 (R u82 Z927 82) 86)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6488,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2698 u120 120),Z7057,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z488,Z3835,Z488,Z488⟩,⟨Z1181,Z5106,Z1181,Z1181⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6640 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2975 121),Z7200,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z666,Z4112,Z666,Z666⟩,⟨(R u27 Z1395 27),Z5958,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,Z6777,Z2342,Z2342⟩,⟨(R Z3209 u118 118),(R Z7362 u104 104),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z753,(R Z4572 u36 36),Z753,Z753⟩,⟨(R u86 Z1544 86),Z6156,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6923,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3355,Z7638,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,Z7647,(R u1 Z6 1)⟩,⟨Z759,Z4614,Z759,Z759⟩,⟨(R u27 Z1554 27),Z6196,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z6928,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3632,Z7762,(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z945 27),(R (R Z4838 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1752,Z6498,Z1752,Z1752⟩,⟨(R u56 (R u54 Z2764 54) 56),Z7070,(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,⟨Z1194,Z5135,Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z6654,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2980 121),(R (R Z7231 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z672,Z4128,Z672,Z672⟩,⟨(R u27 Z1402 27),Z5965,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),(R (R Z6786 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3236,(R Z7372 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3436,(R (R Z7672 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z781,Z4728,Z781,Z781⟩,⟨(R u91 Z1597 91),Z6258,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,Z6977,Z2581,Z2581⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3689,Z7789,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1006,(R (R Z4874 u8 8) u72 72),Z1006,Z1006⟩,⟨(R Z1813 u103 103),(R (R Z6542 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7122,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3882,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u86 Z1238 86),Z5172,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2160,Z6698,Z2160,Z2160⟩,⟨(R Z3076 u44 44),(R Z7267 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z688,Z4188,Z688,Z688⟩,⟨(R u21 Z1456 21),Z6016,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2381,Z6843,Z2381,Z2381⟩,⟨(R u56 Z3269 56),Z7397,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,Z7701,(R u65 Z62 65)⟩,⟨Z813,(R (R Z4750 u8 8) u72 72),Z813,Z813⟩,⟨Z1640,Z6304,Z1640,Z1640⟩,⟨Z2639,Z7004,Z2639,Z2639⟩⟩,⟨⟨(R Z347 u72 72),Z3742,(R Z7813 u104 104),(R Z347 u72 72)⟩,⟨Z1032,Z4919,Z1032,Z1032⟩,⟨(R u37 Z1882 37),Z6582,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2926 57),(R Z7151 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3994 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1331 u18 18),(R Z5377 u36 36),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2219 u108 108),Z6736,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3136 121),Z7296,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z710,Z4304,Z710,Z710⟩,⟨Z1506,(R (R Z6074 u44 44) u108 108),Z1506,Z1506⟩,⟨Z2418,Z6870,Z2418,Z2418⟩,⟨Z3291,Z7448,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7739,(R u1 Z100 1)⟩,⟨(R u82 Z911 82),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1657,Z6456,Z1657,Z1657⟩,⟨(R u56 Z2665 56),Z7027,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z463,Z3789,Z7839,Z463⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨(R u37 Z1959 37),(R Z6624 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2946,(R (R Z7181 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z622,(R (R Z4028 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1383 91),(R Z5772 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z6758,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3187,Z7343,Z3187,Z3187⟩⟩,⟨⟨Z728,Z4520,Z728,Z728⟩,⟨Z1533,(R Z6137 u104 104),Z1533,Z1533⟩,⟨Z2450,Z6907,Z2450,Z2450⟩,⟨Z3317,Z7474,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,Z7654,(R u1 Z11 1)⟩,⟨Z765,Z4664,Z765,Z765⟩,⟨(R u27 Z1565 27),(R Z6203 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z6936,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z175,Z3639,(R (R (R Z7769 u44 44) u104 104) u108 108),Z175⟩,⟨(R u91 Z964 91),(R (R Z4847 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1761,(R (R Z6507 u44 44) u108 108),Z1761,Z1761⟩,⟨(R u56 Z2813 56),Z7078,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z500,Z3862,Z500,Z500⟩,⟨(R Z1198 u85 85),(R Z5150 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2109 121),Z6659,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7236,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z676,Z4148,Z676,Z676⟩,⟨(R u91 Z1423 91),Z5986,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2362,(R (R Z6822 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3246,(R (R Z7377 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3443,Z7678,(R u65 Z30 65)⟩,⟨Z789,(R (R Z4734 u8 8) u72 72),Z789,Z789⟩,⟨Z1618,(R Z6263 u104 104),Z1618,Z1618⟩,⟨(R Z2588 u118 118),Z6983,(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3696,(R (R (R Z7797 u44 44) u104 104) u108 108),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z1016 82),(R (R Z4884 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1847,Z6548,Z1847,Z1847⟩,⟨(R u56 Z2867 56),(R Z7129 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3895 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5178,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2164 u108 108),Z6714,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z3096,(R (R Z7272 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z698,Z4206,Z698,Z698⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨Z2386,(R Z6848 u104 104),Z2386,Z2386⟩,⟨(R u56 Z3273 56),(R (R Z7427 u44 44) u108 108),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R (R Z7713 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z822,(R (R Z4756 u8 8) u72 72),Z822,Z822⟩,⟨Z1644,(R Z6320 u104 104),Z1644,Z1644⟩,⟨Z2645,(R Z7010 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R Z352 u103 103),Z3747,(R (R Z7819 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1040,(R Z4992 u36 36),Z1040,Z1040⟩,⟨(R u101 Z1892 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2932 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z602,(R (R Z4002 u8 8) u72 72),Z602,Z602⟩,⟨Z1352,Z5409,Z1352,Z1352⟩,⟨Z2276,(R (R Z6741 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 Z3143 121),(R (R Z7300 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z714,Z4428,Z714,Z714⟩,⟨Z1513,Z6082,Z1513,Z1513⟩,⟨(R Z2430 u103 103),Z6877,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3297,(R (R Z7454 u44 44) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z7746 u104 104),(R u65 Z115 65)⟩,⟨(R u82 Z918 82),(R (R Z4781 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6468 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2683,Z7033,Z2683,Z2683⟩⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,⟨(R u21 Z1160 21),(R Z5078 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1969 37),(R Z6628 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2950 57),Z7191,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4042 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1388 91),Z5850,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z6768,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3197,Z7351,Z3197,Z3197⟩⟩,⟨⟨Z737,Z4542,Z737,Z737⟩,⟨(R u86 Z1537 86),(R (R Z6142 u44 44) u108 108),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R Z2460 u44 44),Z6913,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3326,Z7482,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3390,(R (R (R Z7660 u44 44) u104 104) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨Z771,Z4672,Z771,Z771⟩,⟨(R u91 Z1580 91),Z6214,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z6942,Z2541,Z2541⟩⟩,⟨⟨Z187,Z3645,(R Z7775 u104 104),Z187⟩,⟨(R u91 Z973 91),(R (R Z4857 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1786 u36 36),Z6518,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2847,(R Z7110 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z507,Z3868,Z507,Z507⟩,⟨Z1206,(R Z5155 u36 36),Z1206,Z1206⟩,⟨Z2126,Z6674,Z2126,Z2126⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7244,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,Z4156,Z680,Z680⟩,⟨(R u91 Z1427 91),(R Z6000 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,Z6827,Z2371,Z2371⟩,⟨Z3259,(R (R Z7382 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,Z7688,(R u65 Z34 65)⟩,⟨(R Z799 u8 8),(R (R Z4740 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1626,(R (R Z6267 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2616,Z6990,Z2616,Z2616⟩⟩,⟨⟨(R Z295 u72 72),Z3715,(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z295 u72 72)⟩,⟨Z1022,(R (R Z4889 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R Z1865 u104 104) u108 108),Z6566,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 (R u54 Z2872 54) 56),(R (R Z7138 u44 44) u108 108),(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3976 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5184,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2168,(R (R Z6724 u44 44) u108 108),Z2168,Z2168⟩,⟨(R Z3103 u108 108),(R (R Z7277 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z702,Z4230,Z702,Z702⟩,⟨(R Z1495 u85 85),Z6060,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2395,(R Z6859 u104 104),Z2395,Z2395⟩,⟨Z3277,Z7434,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7719,(R u65 Z70 65)⟩,⟨(R Z827 u72 72),(R (R Z4761 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1649,Z6328,Z1649,Z1649⟩,⟨Z2649,(R (R Z7016 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z434 65),Z3757,(R (R Z7825 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z5014 u36 36),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1901 101),(R Z6606 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2937 121),Z7163,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z612,(R (R (R Z4012 u8 8) u36 36) u72 72),Z612,Z612⟩,⟨(R u27 Z1364 27),Z5677,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2287 37),Z6746,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3155,Z7332,Z3155,Z3155⟩⟩,⟨⟨Z718,Z4470,Z718,Z718⟩,⟨(R Z1524 u22 22),Z6098,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2435,Z6891,Z2435,Z2435⟩,⟨Z3306,(R Z7464 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3603,(R (R Z7750 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u82 Z924 82),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6475,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2695 u120 120),(R (R Z7046 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨Z1167,Z5083,Z1167,Z1167⟩,⟨(R u37 Z1973 37),(R (R Z6637 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2956 57),(R (R Z7195 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z647,Z4052,Z647,Z647⟩,⟨(R u91 Z1392 91),(R Z5923 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2330,(R (R Z6772 u44 44) u108 108),Z2330,Z2330⟩,⟨(R Z3206 u118 118),Z7356,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z747,Z4550,Z747,Z747⟩,⟨(R u86 Z1541 86),Z6153,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2471,Z6920,Z2471,Z2471⟩,⟨Z3351,Z7634,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R (R Z7667 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z775,Z4700,Z775,Z775⟩,⟨(R u91 Z1590 91),Z6252,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2565 u18 18),Z6973,(R Z2565 u18 18),(R Z2565 u18 18)⟩⟩,⟨⟨Z191,Z3665,(R (R Z7780 u44 44) u108 108),Z191⟩,⟨(R u91 Z982 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1791,Z6534,Z1791,Z1791⟩,⟨(R (R Z2856 u103 103) u120 120),Z7114,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z511,Z3876,Z511,Z511⟩,⟨(R (R Z1222 u8 8) u22 22),Z5163,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2140 u44 44),Z6686,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3052,Z7255,Z3052,Z3052⟩⟩,⟨⟨Z684,Z4178,Z684,Z684⟩,⟨Z1446,Z6008,Z1446,Z1446⟩,⟨Z2377,Z6833,Z2377,Z2377⟩,⟨Z3265,Z7388,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3475,Z7695,(R u1 Z39 1)⟩,⟨(R Z803 u8 8),(R (R Z4745 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1631,Z6278,Z1631,Z1631⟩,⟨Z2626,Z6996,Z2626,Z2626⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3721,(R Z7807 u104 104),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z1028 82),(R (R Z4901 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6572 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2876 56),Z7144,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z570,(R (R Z3982 u8 8) u72 72),Z570,Z570⟩,⟨Z1319,Z5199,Z1319,Z1319⟩,⟨(R Z2193 u44 44),Z6730,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3117 57),Z7283,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z706,Z4250,Z706,Z706⟩,⟨Z1500,Z6067,Z1500,Z1500⟩,⟨Z2404,(R (R Z6864 u44 44) u108 108),Z2404,Z2404⟩,⟨(R u56 Z3281 56),Z7440,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R Z7733 u104 104),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4767 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1653,Z6452,Z1653,Z1653⟩,⟨Z2656,(R (R Z7021 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z447 65),Z3780,(R (R Z7832 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u86 (R u82 Z1133 82) 86),(R Z5063 u36 36),(R u86 (R u82 Z1133 82) 86),(R u86 (R u82 Z1133 82) 86)⟩,⟨(R u101 Z1936 101),(R Z6614 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2942 121),Z7177,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4020 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),Z5736,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2296 37),Z6754,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u54 Z3173 54),Z7337,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z722,Z4502,Z722,Z722⟩,⟨(R u86 Z1528 86),Z6128,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2443,Z6897,Z2443,Z2443⟩,⟨Z3313,(R (R Z7469 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7755,(R u65 Z130 65)⟩,⟨(R u82 Z929 82),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6490,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2699 u120 120),(R Z7060 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z489,Z3839,Z489,Z489⟩,⟨Z1182,Z5108,Z1182,Z1182⟩,⟨(R u57 Z2067 57),(R (R Z6645 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),Z7227,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z668,Z4116,Z668,Z668⟩,⟨(R u27 Z1398 27),Z5960,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z6778,Z2345,Z2345⟩,⟨(R Z3210 u118 118),(R (R Z7363 u44 44) u108 108),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z754,(R Z4584 u36 36),Z754,Z754⟩,⟨Z1545,Z6163,Z1545,Z1545⟩,⟨(R Z2485 u104 104),(R Z6924 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3359,Z7641,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z7650,(R u1 Z7 1)⟩,⟨Z760,Z4616,Z760,Z760⟩,⟨(R u27 Z1558 27),Z6198,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2503 57),Z6930,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3633,Z7764,(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z951 27),(R (R Z4840 u8 8) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1755,(R Z6501 u104 104),Z1755,Z1755⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z7073,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z497,Z3859,Z497,Z497⟩,⟨(R Z1195 u85 85),Z5136,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2100 121),Z6656,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2981 121),Z7232,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z673,Z4136,Z673,Z673⟩,⟨(R u27 Z1403 27),Z5966,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),Z6789,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3239,(R Z7373 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,Z7673,(R u65 Z27 65)⟩,⟨Z783,Z4730,Z783,Z783⟩,⟨(R u91 Z1598 91),Z6260,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2582 82),Z6978,(R u82 Z2582 82),(R u82 Z2582 82)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3690,Z7792,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1008,(R (R Z4876 u8 8) u72 72),Z1008,Z1008⟩,⟨(R Z1814 u103 103),(R (R Z6543 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7124,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3883,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5175,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2161,Z6700,Z2161,Z2161⟩,⟨(R Z3077 u44 44),(R Z7268 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z689,Z4190,Z689,Z689⟩,⟨Z1457,Z6022,Z1457,Z1457⟩,⟨Z2382,Z6844,Z2382,Z2382⟩,⟨Z3270,Z7423,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3514,Z7703,(R u65 Z63 65)⟩,⟨Z815,(R (R Z4751 u8 8) u72 72),Z815,Z815⟩,⟨Z1641,Z6308,Z1641,Z1641⟩,⟨Z2641,Z7005,Z2641,Z2641⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3743,(R Z7814 u104 104),(R (R Z348 u72 72) u103 103)⟩,⟨Z1033,Z4972,Z1033,Z1033⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6588,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u57 Z2929 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z592,(R (R Z3996 u8 8) u72 72),Z592,Z592⟩,⟨Z1345,(R Z5379 u36 36),Z1345,Z1345⟩,⟨(R Z2220 u108 108),Z6737,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3137 121),Z7297,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z711,Z4308,Z711,Z711⟩,⟨Z1507,(R (R Z6075 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2421,Z6872,Z2421,Z2421⟩,⟨Z3293,Z7449,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,Z7740,(R u1 Z101 1)⟩,⟨(R u82 Z913 82),(R (R Z4775 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1658,(R (R Z6465 u44 44) u108 108),Z1658,Z1658⟩,⟨Z2676,Z7029,Z2676,Z2676⟩⟩,⟨⟨Z471,Z3810,Z7844,Z471⟩,⟨(R u21 Z1151 21),Z5071,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1960 37),(R Z6625 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2947 57),Z7182,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,(R (R Z4032 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1384 91),(R Z5774 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z6759,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3188,(R (R Z7346 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z729,Z4528,Z729,Z729⟩,⟨(R u86 Z1534 86),(R Z6138 u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2451,(R Z6909 u104 104),Z2451,Z2451⟩,⟨Z3319,Z7475,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,Z7655,(R u1 Z15 1)⟩,⟨Z766,Z4666,Z766,Z766⟩,⟨(R u27 Z1566 27),(R (R Z6205 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),(R Z6938 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z176,Z3641,(R Z7771 u104 104),Z176⟩,⟨(R u91 Z967 91),(R (R Z4848 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,(R (R Z6508 u44 44) u108 108),Z1762,Z1762⟩,⟨(R u56 Z2815 56),Z7107,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,⟨Z1199,(R Z5151 u36 36),Z1199,Z1199⟩,⟨Z2112,Z6660,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7238,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z677,(R Z4150 u36 36),Z677,Z677⟩,⟨(R u91 Z1424 91),Z5994,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2366,Z6823,Z2366,Z2366⟩,⟨Z3247,(R (R Z7378 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,Z7680,(R u65 Z31 65)⟩,⟨Z793,(R (R Z4737 u8 8) u72 72),Z793,Z793⟩,⟨Z1620,(R Z6264 u104 104),Z1620,Z1620⟩,⟨Z2594,(R (R Z6985 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3707,(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z1018 82),(R (R Z4886 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1848,Z6550,Z1848,Z1848⟩,⟨(R u56 Z2869 56),(R (R Z7130 u44 44) u108 108),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3903,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5180,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2165 u108 108),Z6715,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z3100,(R (R Z7273 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z699,Z4210,Z699,Z699⟩,⟨Z1476,Z6044,Z1476,Z1476⟩,⟨Z2388,(R (R Z6849 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3274,Z7428,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3522,(R (R Z7714 u44 44) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z824 u72 72),(R (R Z4757 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1646,(R (R Z6321 u44 44) u108 108),Z1646,Z1646⟩,⟨Z2646,(R Z7012 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z406,Z3749,(R (R Z7821 u44 44) u108 108),Z406⟩,⟨(R u21 Z1053 21),(R Z5002 u36 36),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1893 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2933 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z603,(R (R Z4004 u8 8) u72 72),Z603,Z603⟩,⟨(R u82 Z1353 82),(R Z5666 u36 36),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u37 Z2278 37),Z6742,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),Z7301,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z715,Z4444,Z715,Z715⟩,⟨Z1516,Z6084,Z1516,Z1516⟩,⟨(R Z2432 u103 103),Z6879,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3300,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3598,(R Z7747 u104 104),(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z920 82) 86),(R (R Z4782 u8 8) u72 72),(R u86 (R u82 Z920 82) 86),(R u86 (R u82 Z920 82) 86)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6470,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2687,Z7036,Z2687,Z2687⟩⟩,⟨⟨Z480,Z3817,Z480,Z480⟩,⟨(R u21 Z1162 21),Z5079,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1970 37),(R (R Z6630 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2952 57),Z7192,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4044 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1389 91),Z5851,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z6769,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3200,Z7353,Z3200,Z3200⟩⟩,⟨⟨Z739,Z4544,Z739,Z739⟩,⟨Z1538,(R (R Z6143 u44 44) u108 108),Z1538,Z1538⟩,⟨(R Z2461 u44 44),Z6915,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3337,Z7484,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z7661 u104 104),(R u65 Z19 65)⟩,⟨Z772,Z4676,Z772,Z772⟩,⟨(R u91 Z1584 91),Z6218,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u54 Z2547 54),Z6944,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R Z188 u72 72),Z3651,(R (R Z7776 u44 44) u108 108),(R Z188 u72 72)⟩,⟨(R u91 Z977 91),(R (R Z4858 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1787 u36 36),Z6520,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2850,(R (R Z7111 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z508,Z3873,Z508,Z508⟩,⟨(R u56 Z1208 56),Z5158,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2134,Z6675,Z2134,Z2134⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7246,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z681,Z4160,Z681,Z681⟩,⟨(R u91 Z1428 91),(R (R Z6001 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,Z6829,Z2374,Z2374⟩,⟨Z3260,Z7383,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3469,(R (R Z7690 u44 44) u108 108),Z35⟩,⟨Z800,(R (R (R Z4741 u8 8) u36 36) u72 72),Z800,Z800⟩,⟨Z1628,(R (R Z6268 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2618,(R Z6993 u104 104),Z2618,Z2618⟩⟩,⟨⟨Z300,Z3716,(R Z7803 u104 104),Z300⟩,⟨Z1025,(R (R Z4891 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R Z1866 u104 104) u108 108),Z6568,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7140,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3978 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5190,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2169 u108 108),Z6725,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z3105,Z7278,Z3105,Z3105⟩⟩,⟨⟨Z703,Z4242,Z703,Z703⟩,⟨Z1496,Z6064,Z1496,Z1496⟩,⟨Z2398,(R Z6861 u104 104),Z2398,Z2398⟩,⟨(R u56 Z3278 56),Z7435,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3540,Z7721,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z828 u72 72),(R (R Z4762 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1650,Z6341,Z1650,Z1650⟩,⟨Z2651,(R (R Z7017 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R (R Z7826 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z5019 u36 36),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1902 101),(R Z6607 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2939 121),Z7168,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4014 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1371 27),Z5695,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2290 37),Z6747,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3158,Z7333,Z3158,Z3158⟩⟩,⟨⟨Z719,Z4472,Z719,Z719⟩,⟨(R Z1525 u22 22),Z6100,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2437,(R (R Z6894 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3309,(R Z7466 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3604,(R (R Z7752 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u82 Z925 82),(R (R Z4793 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6476,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2696 u120 120),Z7047,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z485,Z3832,Z485,Z485⟩,⟨Z1173,Z5085,Z1173,Z1173⟩,⟨(R u37 Z1974 37),(R (R Z6638 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),Z7196,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z656,Z4054,Z656,Z656⟩,⟨(R u91 Z1393 91),Z5951,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2333,Z6773,Z2333,Z2333⟩,⟨Z3207,Z7358,Z3207,Z3207⟩⟩,⟨⟨Z751,Z4552,Z751,Z751⟩,⟨Z1542,Z6154,Z1542,Z1542⟩,⟨Z2477,Z6921,Z2477,Z2477⟩,⟨Z3352,(R (R Z7636 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R (R Z7668 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z776,Z4722,Z776,Z776⟩,⟨(R u91 Z1591 91),Z6254,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2570,(R Z6974 u104 104),Z2570,Z2570⟩⟩,⟨⟨(R Z192 u72 72),Z3666,(R (R Z7781 u44 44) u108 108),(R Z192 u72 72)⟩,⟨Z985,(R (R (R Z4866 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨Z1799,Z6536,Z1799,Z1799⟩,⟨(R (R Z2857 u103 103) u120 120),Z7116,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨(R u86 Z1228 86),Z5164,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2148,Z6694,Z2148,Z2148⟩,⟨(R Z3073 u44 44),(R (R Z7258 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z685,Z4180,Z685,Z685⟩,⟨Z1447,Z6009,Z1447,Z1447⟩,⟨Z2378,Z6837,Z2378,Z2378⟩,⟨(R u56 Z3266 56),Z7390,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,Z7696,(R u1 Z40 1)⟩,⟨Z806,(R (R Z4746 u8 8) u72 72),Z806,Z806⟩,⟨Z1632,Z6286,Z1632,Z1632⟩,⟨Z2627,Z6997,Z2627,Z2627⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3724,(R Z7808 u104 104),(R (R Z323 u5 5) u8 8)⟩,⟨(R u82 Z1029 82),(R (R Z4903 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6574 u44 44) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u56 Z2878 56),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z576,(R (R Z3984 u8 8) u72 72),Z576,Z576⟩,⟨Z1326,Z5282,Z1326,Z1326⟩,⟨Z2207,Z6731,Z2207,Z2207⟩,⟨(R u57 Z3118 57),Z7285,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z707,Z4252,Z707,Z707⟩,⟨Z1501,Z6068,Z1501,Z1501⟩,⟨Z2407,(R (R Z6865 u44 44) u108 108),Z2407,Z2407⟩,⟨(R u56 Z3282 56),Z7442,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,(R (R Z7734 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4768 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1654,Z6453,Z1654,Z1654⟩,⟨(R u56 Z2658 56),Z7022,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3784,Z7833,(R u65 Z450 65)⟩,⟨(R u86 Z1135 86),Z5064,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z1938 101),(R Z6615 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2943 121),Z7178,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4022 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),Z5737,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2299,Z6755,Z2299,Z2299⟩,⟨(R u54 Z3175 54),Z7338,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z723,Z4504,Z723,Z723⟩,⟨Z1529,Z6130,Z1529,Z1529⟩,⟨Z2444,Z6901,Z2444,Z2444⟩,⟨(R Z3314 u120 120),(R (R Z7470 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z7757,Z139⟩,⟨(R u82 Z933 82),(R (R Z4824 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6492,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7061 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z491,Z3840,Z491,Z491⟩,⟨Z1183,Z5113,Z1183,Z1183⟩,⟨(R u57 Z2070 57),(R (R Z6647 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2977 121),Z7228,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,Z4120,Z669,Z669⟩,⟨(R u27 Z1399 27),Z5961,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z6783,Z2348,Z2348⟩,⟨Z3211,Z7366,Z3211,Z3211⟩⟩,⟨⟨Z755,Z4594,Z755,Z755⟩,⟨(R u86 Z1546 86),Z6188,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6925 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3372,(R Z7644 u104 104),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33274 ok33274)
