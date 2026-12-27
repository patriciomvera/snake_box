import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 125905424130211) (lf 131955757809750) (lf 125905424130211) (lf 125905424130211)) (node (lf 7822338331541218279556) (lf 1071955128611618852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925347) (lf 8781541976481743814682) (lf 1925347) (lf 1925347))) (node (node (lf 122891) (lf 94567664214060) (lf 122891) (lf 122891)) (node (lf 1417381) (lf 1080958479172468766) (lf 1417381) (lf 1417381)) (node (lf 130855776862350) (lf 135804450734160) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121131109) (lf 1071946878650122276) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 1135001672419401772) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 1144046258828066868) (lf 1532083) (lf 1532083)) (node (lf 1126020867820241050) (lf 74772159889416) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105000063196) (lf 120954869743676) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 2080595983) (lf 1144037463741677664) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860085) (lf 135799215980558) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789605) (lf 990869989521588238) (lf 15369789605) (lf 15369789605)) (lf 3391779))) (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 1080950782188306456) (lf 11342766215) (lf 11342766215)) (node (lf 180324806475784) (lf 990888681219186736) (lf 180324806475784) (lf 180324806475784)) (node (lf 139104127590573) (lf 792721499374354464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598986) (lf 878307490654584856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702671) (lf 9298023796645367906344) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 6493893499862860808200) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 8781641061171104284708) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393353) (lf 1026927929504596020) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 9372062987713613070400) (lf 1515699) (lf 1515699)) (node (lf 139103322218701) (lf 990866690986868744) (lf 139103322218701) (lf 139103322218701)) (node (lf 70927023808577) (lf 1071986466840494188) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1318945) (lf 774702708455473176) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 806241100657721370) (lf 4362592315) (lf 4362592315)) (node (lf 13208400242012121219110) (lf 1071934784022380558) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178801))) (node (node (node (lf 1613957) (lf 3309933) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 1080950782456741916) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063621130) (lf 135802974158908) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735759) (lf 107762877595680) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97317584773263) (lf 1008913529384468508) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737416605737) (lf 8264952087519248678956) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255893) (lf 8117261021547782684680) (lf 15101255893) (lf 15101255893)) (node (lf 2056315) (lf 891809488611885104) (lf 2056315) (lf 2056315))) (node (node (lf 837756402579759250) (lf 954870336271843392) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543157) (lf 1135043461646352504) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357932333449294) (lf 8117261024846317568014) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 3178761) (lf 129750962896976) (lf 3178761) (lf 3178761))) (node (node (lf 106113677893777) (lf 900812294115098664) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325167) (lf 87964957171744) (lf 17114325167) (lf 17114325167)) (node (lf 16175128777) (lf 720660611364814874) (lf 16175128777) (lf 16175128777)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 15772016813) (lf 9297969746852769595420) (lf 15772016813) (lf 15772016813)) (node (lf 1810637) (lf 13154803792) (lf 1810637) (lf 1810637)) (node (lf 958563) (lf 990879887542419488) (lf 958563) (lf 958563))) (node (node (lf 3557007385) (lf 878307491728326696) (lf 3557007385) (lf 3557007385)) (node (lf 132504104607917) (lf 1080987067548958766) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008923978503880856) (lf 882795696045195272) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889607277) (lf 13153992764) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10478164998020239958042) (lf 1008922877850550356) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9150449853405299277976) (lf 135802840481800) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101296800) (lf 7305649321597894688782) (lf 15101296800) (lf 15101296800)) (lf 3293461)) (node (node (lf 1368227) (lf 864793392700719162) (lf 1368227) (lf 1368227)) (node (lf 869299194036617376) (lf 1071944680231256096) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1117019166727536808) (lf 107762474778650) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3490121)))) (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 131956831551590) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 96765009690672) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 84670985928730) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758603409) (lf 116557896908867) (lf 13758603409) (lf 13758603409)) (node (lf 130304007577765) (lf 1080969474288910366) (lf 130304007577765) (lf 130304007577765)) (node (lf 184724396580942) (lf 12013535312) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566549) (lf 990899681167638564) (lf 8389566549) (lf 8389566549))) (node (node (lf 7895918115861830975622) (lf 878307492130979886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 1080987068354265146) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057749) (lf 74775381114888) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023825007) (lf 108864805142598) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 88521357615247) (lf 1144039662764933220) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 98415820800014) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 891820487888912398) (lf 16443613413) (lf 16443613413)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 7084360455804573614104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646791) (lf 1062946276330856496) (lf 1646791) (lf 1646791)) (node (lf 9298240007368015970476) (lf 8117360113933724549152) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113810124972175) (lf 1026927927625547800) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458762415) (lf 9150593959243499175976) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916741) (lf 639585919246123016) (lf 14295916741) (lf 14295916741)) (node (lf 1040503) (lf 891809487940714544) (lf 1040503) (lf 1040503))) (node (node (lf 50031738740763) (lf 1144021519816441908) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023609) (lf 9371954905720602493000) (lf 2023609) (lf 2023609)) (node (lf 8265136760400524181660) (lf 8707854069482969071624) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889394241) (lf 1062958370958999622) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10625756950164884652056) (lf 774704907478728732) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 891811142845382682) (lf 4228341791) (lf 4228341791)) (node (lf 15504007367) (lf 990869991937769486) (lf 15504007367) (lf 15504007367)) (lf 3309873))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 8264898035527627112476) (lf 11342766217) (lf 11342766217)) (node (lf 1925325) (lf 16576544828) (lf 1925325) (lf 1925325)) (node (lf 140203773255855) (lf 107762877988896) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 97317584773257) (lf 1134992876326379548) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369129474381430828) (lf 7084387488397454164012) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255881) (lf 6051252706886319079432) (lf 15101255881) (lf 15101255881)) (node (lf 8523833403) (lf 891809491833110576) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952621714) (lf 1035935129564659776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120705081) (lf 806222407751811080) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 6493974567954688507918) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1071977666184069212) (lf 3293449) (lf 3293449))) (node (node (lf 123705863905425) (lf 900814493138354220) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862583857) (lf 107764153319456) (lf 70922862583857) (lf 70922862583857)) (node (lf 16712081637) (lf 7305649328194964455450) (lf 16712081637) (lf 16712081637)) (lf 3277117))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128654538801314) (lf 7822284264148849655836) (lf 128654538801314) (lf 128654538801314)) (node (lf 663631) (lf 129755526299699) (lf 663631) (lf 663631)) (node (lf 2007251) (lf 882802294994108452) (lf 2007251) (lf 2007251))) (node (node (lf 10182836931263069306884) (lf 131952670171176) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132504104607889) (lf 1080966177230372916) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867118911640) (lf 8707601867903835865096) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889492573) (lf 13154385980) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14832378013) (lf 1135023667417153620) (lf 14832378013) (lf 14832378013)) (node (lf 11585104751532957909018) (lf 1112497968739041288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913024035) (lf 8781388847497343172622) (lf 6913024035) (lf 6913024035)) (lf 3162395)) (node (node (lf 29139809902627) (lf 1008911879311720512) (lf 29139809902627) (lf 29139809902627)) (node (lf 869299194036617376) (lf 1112485875990003748) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449976939) (lf 1062934181703024666) (lf 7449976939) (lf 7449976939)) (lf 3260747)))) (node (node (node (node (lf 286731) (lf 3293533) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 5829873772398985314328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093634) (lf 107763951657008) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441399517228) (lf 6493992592248802672672) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 112160656195716) (lf 16107724944) (lf 112160656195716) (lf 112160656195716)) (node (lf 26941189316623) (lf 6641602578033813061672) (lf 26941189316623) (lf 26941189316623)) (node (lf 102157552558725185994768402) (lf 1112519964609069148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980582645) (lf 891802891542118436) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410057) (lf 1026927929101942830) (lf 3825410057) (lf 3825410057)) (node (lf 93091568025198314593337380) (lf 1080987068756918336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861148) (lf 1062957273326649352) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140204511772910) (lf 108864805535814) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 87421577519247) (lf 1144040762276560998) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 98415821193230) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547813) (lf 1071964472984059918) (lf 16443547813) (lf 16443547813)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1080981568514342936) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 96765613596720) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 107762877431840) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 927837190414786694) (lf 1144021517937393688) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819226767) (lf 9298275998224501112872) (lf 12819226767) (lf 12819226767)) (node (lf 16443416773) (lf 639585922467348488) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 1071953475719888944) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957988797898440714) (lf 963877535123947578) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 1080989269927690336) (lf 1564839) (lf 1564839)) (node (lf 9298167940976408625308) (lf 1062924287440945160) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195139) (lf 8781641079862801956934) (lf 3195139) (lf 3195139))) (node (node (lf 88521357631641) (lf 1134992877669023772) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 1112518860668239898) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 6493974574551758274586) (lf 131407143526599) (lf 131407143526599)) (lf 3522869))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (node (lf 12416524453) (lf 7379472334386467536924) (lf 12416524453) (lf 12416524453)) (node (lf 1794243) (lf 135805524607036) (lf 1794243) (lf 1794243)) (node (lf 9372026984762365821102) (lf 8781541979780278698016) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 679955) (lf 878300893987373086) (lf 679955) (lf 679955)) (node (lf 97318524493969) (lf 1080969475228434476) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950549) (lf 7305631303900850290696) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 96765613834288) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521691) (lf 1135014321366990912) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 806234502379896840) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 720654011073822734) (lf 8657838161) (lf 8657838161)) (lf 3244303)) (node (node (lf 8265006124671624741008) (lf 900815592649981998) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862567473) (lf 1112497970349654048) (lf 70922862567473) (lf 70922862567473)) (node (lf 16711983273) (lf 8781388854094412939290) (lf 16711983273) (lf 16711983273)) (lf 3375425))) (node (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 9371810766343270563868) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 130855038509166) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 8707655926492527198244) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645553131524) (lf 1144021519011135528) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8855301943827497320592) (lf 8265006135112823734324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745555) (lf 7305703361494888349704) (lf 745555) (lf 745555)) (node (lf 68726792364093) (lf 1071965570347876412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18144022454287) (lf 1117010368419266646) (lf 18144022454287) (lf 18144022454287)) (node (lf 16845856923) (lf 1062947927477813256) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 7305703364793423233038) (lf 1876069) (lf 1876069)) (lf 3293467)) (node (node (lf 55528894308389) (lf 1008916277358231624) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 107764153352228) (lf 680003) (lf 680003)) (node (lf 13355992209000642732130) (lf 107762474942490) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 8264843990133075312664) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489704943750) (lf 891809491229130800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639781) (lf 738678305187987488) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171471) (lf 878287699444989976) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 1080962877890134056) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698602707) (lf 129754385612908) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 1062939679261327396) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 878304193998700596) (lf 10268893321) (lf 10268893321)) (node (lf 1098979476296319140) (lf 1117024661869101120) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510733455517) (lf 8117459179931387346952) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023841401) (lf 13154386000) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 855771900802187414) (lf 1135043458626453624) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 95509714830349899919622172) (lf 1112477079225761818) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307497435301) (lf 8707754993589701623822) (lf 130307497435301) (lf 130307497435301)) (lf 3457321))) (node (node (node (lf 1122437) (lf 3178861) (lf 1122437) (lf 1122437)) (node (lf 31339370061833) (lf 6420178592157042720796) (lf 31339370061833) (lf 31339370061833)) (node (lf 876623) (lf 13154803772) (lf 876623) (lf 876623)) (node (lf 13503516619794991923246) (lf 1062937480237908000) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715087) (lf 878300893853155356) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 6862999537914772619308) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151175) (lf 693629113432489992) (lf 5839151175) (lf 5839151175)) (node (lf 1693419988264583224) (lf 990899681972944944) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 102814874558611) (lf 1116999922454822970) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023591) (lf 9298276029010826690656) (lf 2023591) (lf 2023591)) (node (lf 8523620383) (lf 693632411967373326) (lf 8523620383) (lf 8523620383)) (node (lf 3416479) (lf 1062970465587003472) (lf 3416479) (lf 3416479))) (node (node (lf 106113677910161) (lf 774711504548495400) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325103) (lf 792721498770374688) (lf 12819325103) (lf 12819325103)) (node (lf 16711999717) (lf 720660608143589402) (lf 16711999717) (lf 16711999717)) (lf 3473719))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (node (lf 12416524425) (lf 7084333436405832597532) (lf 12416524425) (lf 12416524425)) (node (lf 14832738501) (lf 8590909500) (lf 14832738501) (lf 14832738501)) (node (lf 132507192107185) (lf 1071944679627030560) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1946361875) (lf 1134993975838007326) (lf 1946361875) (lf 1946361875)) (node (lf 132503030849681) (lf 1080987067414741036) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711852185) (lf 8781370829800298774536) (lf 16711852185) (lf 16711852185)) (node (lf 17114816699) (lf 8781713125362212110384) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093911069) (lf 131954818703432) (lf 4093911069) (lf 4093911069)) (node (lf 12953526441) (lf 135798813327368) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 720654014295048206) (lf 53332555735073) (lf 53332555735073)) (lf 3178773)) (node (node (lf 10699552943005363372067) (lf 1035926880006225972) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 96718788228421268288241696) (lf 1112510064977739808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16711753897) (lf 792718202181648410) (lf 16711753897) (lf 16711753897)) (lf 3162439))) (node (node (node (lf 7379454313395251101828) (lf 85771570872331) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723173) (lf 7084306415907579953182) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731087) (lf 1112510067527876678) (lf 7449731087) (lf 7449731087)) (node (lf 1728691) (lf 891802890870947876) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 1008913530458210348) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 9371846808334429126708) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 8781442887394336833544) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527069) (lf 130849266335804) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214846479) (lf 131956428505155) (lf 2214846479) (lf 2214846479)) (node (lf 35738222026781) (lf 806232303759261710) (lf 35738222026781) (lf 35738222026781)) (node (lf 1603345245797105700) (lf 792711608333107214) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3211553)) (node (node (lf 88255274378863047984037892) (lf 1117002668415320136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 135800692539428) (lf 1728707) (lf 1728707)) (node (lf 1941739) (lf 107762475335706) (lf 1941739) (lf 1941739)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 1035951069262037088) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 98417297588260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056427) (lf 990876586591518746) (lf 2056427) (lf 2056427))) (node (node (lf 221195) (lf 107214464483380) (lf 221195) (lf 221195)) (node (lf 15906218149) (lf 7084360459103108497438) (lf 15906218149) (lf 15906218149)) (node (lf 1513262256791076936) (lf 129754385449040) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131093) (lf 90168543903780) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 1135014320024813612) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 8265006138411358617658) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 990866690986704904) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 1071986461069115452) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2080563215) (lf 131956697751652) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860077) (lf 107764153171982) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681093) (lf 1062927584633257998) (lf 130307497681093) (lf 130307497681093)) (lf 3457315))) (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 6346436649659320827928) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 990890336124108848) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368016167116) (lf 882802294725672992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81605370723245044522893318) (lf 1008889885857349643) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16040468655) (lf 9371810772940340330536) (lf 16040468655) (lf 16040468655)) (node (lf 6241820755) (lf 639585917903945736) (lf 6241820755) (lf 6241820755)) (node (lf 16443416757) (lf 990882086565675044) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635278472) (lf 131954483036212) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 9372081002112122585152) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 1062924286098538504) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023611969) (lf 129755526463596) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 18144022470681) (lf 1008889889079164952) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 98416625942554) (lf 4362592303) (lf 4362592303)) (node (lf 13208400238163494748198) (lf 78073916162062) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 9371657643955939688476) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 5369200691) (lf 1695949) (lf 1695949)) (node (lf 140203907735727) (lf 990899680899203104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805715081) (lf 1026927927893983260) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681343016) (lf 1080962878158569516) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150857) (lf 8707556831907562078216) (lf 14430150857) (lf 14430150857)) (node (lf 8523849851) (lf 8117459201921619902512) (lf 8523849851) (lf 8523849851))) (node (node (lf 981871590655615122) (lf 963877535526600768) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 1144050660901109880) (lf 8120639541) (lf 8120639541)) (node (lf 12913153246644708950046) (lf 8707556835206096961550) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3211529) (lf 130850474541136) (lf 3211529) (lf 3211529))) (node (node (lf 123705863938193) (lf 131952670801960) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325151) (lf 98417028595744) (lf 17114325151) (lf 17114325151)) (node (lf 16175128745) (lf 6493992588950267789338) (lf 16175128745) (lf 16175128745)) (lf 3440955))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550774947) (lf 7084387479601361141788) (lf 12550774947) (lf 12550774947)) (node (lf 1941709) (lf 16577495120) (lf 1941709) (lf 1941709)) (node (lf 811091) (lf 8781713116566119088160) (lf 811091) (lf 811091))) (node (node (lf 5704491033) (lf 954870334661230632) (lf 5704491033) (lf 5704491033)) (node (lf 132503030833297) (lf 1144046258425413678) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253227672) (lf 7305649318299359805448) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68727732019293) (lf 120959433146428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10805813403) (lf 1026937276360065108) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 891787497708085256) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 738668409583337486) (lf 6913040483) (lf 6913040483)) (lf 3326229)) (node (node (lf 1859747) (lf 131953878761530) (lf 1859747) (lf 1859747)) (node (lf 106115624272048) (lf 1112519960582537248) (lf 106115624272048) (lf 106115624272048)) (node (lf 1117024664419893416) (lf 891797393312808986) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3195229) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 136355549151352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 135801497681968) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792429613) (lf 8707854079378573721626) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13758734481) (lf 125357412974692) (lf 13758734481) (lf 13758734481)) (node (lf 15906250925) (lf 1080987066475216926) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580936) (lf 16576938064) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389566517) (lf 1062957275205697572) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 954870335063883822) (lf 1253401) (lf 1253401)) (node (lf 3825639461) (lf 9298167921729048674362) (lf 3825639461) (lf 3825639461)) (node (lf 68725718556701) (lf 891820487486259208) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658083951) (lf 990900782826750022) (lf 8658083951) (lf 8658083951))) (node (node (lf 105014166282395) (lf 131956831969382) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311917) (lf 135799216144398) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 107761669636110) (lf 15906676933) (lf 15906676933)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 9297969744653746339864) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 1062947930162167856) (lf 13490512009) (lf 13490512009)) (node (lf 9298226494919463764140) (lf 8707655924293503942688) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113811198713999) (lf 131954482806808) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221903) (lf 9298167911833444024360) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785989) (lf 8117206978352254140424) (lf 121510330785989) (lf 121510330785989)) (node (lf 974951) (lf 96762392444976) (lf 974951) (lf 974951))) (node (node (lf 85231410240267290920763402) (lf 878307492936286266) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564851) (lf 1144046260170244168) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344028) (lf 8781641045777941495816) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926620958785) (lf 1071965570347958342) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10625756967207516225564) (lf 810733704497758236) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341883) (lf 98416626106394) (lf 8523341883) (lf 8523341883)) (node (lf 16040911047) (lf 8781713106670514438158) (lf 16040911047) (lf 16040911047)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (node (lf 101716705222821) (lf 1080956280014962716) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695939) (lf 120958292295740) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017742) (lf 891800692518862880) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 792721505079378056) (lf 1135014318951071772) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1369129474381430824) (lf 9297996777246626889772) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950551) (lf 6493974564656153624584) (lf 16711950551) (lf 16711950551)) (node (lf 8255266875) (lf 990888681219424304) (lf 8255266875) (lf 8255266875))) (node (node (lf 1286173) (lf 131954280783936) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 806229004821676040) (lf 3825541145) (lf 3825541145)) (node (lf 6510321745) (lf 720654009731645454) (lf 6510321745) (lf 6510321745)) (node (lf 3326217) (lf 1071986462277091436) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454609) (lf 131952939237420) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738222010417) (lf 107762877915168) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175112393) (lf 738675006653104154) (lf 16175112393) (lf 16175112393)) (lf 3309885))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128655344124076) (lf 8265006121918684200988) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449747535) (lf 129755526881388) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7305703376888051138596) (lf 2007219) (lf 2007219))) (node (node (lf 10182981046451145162756) (lf 131954482937896) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 7084346957107568115856) (lf 9297996781644673400884) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1794139) (lf 8781388844198808289288) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 108857020432444) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 120957017759898) (lf 1144030866671910996) (lf 120957017759898) (lf 120957017759898)) (node (lf 12819325083) (lf 98415418146824) (lf 12819325083) (lf 12819325083)) (node (lf 15504023779) (lf 738668412804562958) (lf 15504023779) (lf 15504023779)) (lf 3195163)) (node (node (lf 29140078370853) (lf 1026926277821235264) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115221553312) (lf 98417297031204) (lf 106115221553312) (lf 106115221553312)) (node (lf 7315742819) (lf 1071941381091983386) (lf 7315742819) (lf 7315742819)) (lf 3293515)))) (node (node (node (node (lf 286739) (lf 3342685) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 6198808653873847435288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 135802840809520) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788191944845590572) (lf 738678303845810208) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112161729937540) (lf 136352529252472) (lf 112161729937540) (lf 112161729937540)) (node (lf 34637904994319) (lf 7084324435803647606824) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 120958292590684) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 8117459195324550135844) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345598984) (lf 1035935128356700206) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 134702591025317) (lf 9150593972437638709312) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492372788973043740) (lf 1071964472581406728) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1148555360443678910) (lf 120959433146448) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014032031887) (lf 136355549569144) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 720660606197432346) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369543845) (lf 107761670029326) (lf 15369543845) (lf 15369543845)) (lf 3375401))) (node (node (node (lf 73733) (lf 3457383) (lf 73733) (lf 73733)) (node (lf 31339370061861) (lf 1080987066072563736) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490495625) (lf 98418102894640) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 891800691847692320) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 927837191354318991) (lf 878288799225069596) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16040583343) (lf 9372080988917983051816) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206597) (lf 5903651732698609958920) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023655) (lf 96765613670448) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897410068490) (lf 1008913531397734458) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564823) (lf 1117024664016584800) (lf 1564823) (lf 1564823)) (node (lf 6510305367) (lf 5903651735997144842254) (lf 6510305367) (lf 6510305367)) (node (lf 3227907) (lf 990900778263347270) (lf 3227907) (lf 3227907))) (node (node (lf 88521357631633) (lf 783713206245113886) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575599) (lf 738678303241830432) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 720660606801412122) (lf 131407143297191) (lf 131407143297191)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3424627) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 8264916049926136627228) (lf 11342749833) (lf 11342749833)) (node (lf 1925315) (lf 130853897093180) (lf 1925315) (lf 1925315)) (node (lf 9372026984762097385646) (lf 891800695740088352) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 878307491057238046) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 9298023798844391161900) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101239449) (lf 720650712538939400) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 8707854091473201627184) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878299) (lf 1144021520621748288) (lf 4093878299) (lf 4093878299)) (node (lf 12416622761) (lf 1112479277041090568) (lf 12416622761) (lf 12416622761)) (node (lf 6510223393) (lf 8117288046444081840142) (lf 6510223393) (lf 6510223393)) (lf 3260687)) (node (node (lf 1335331) (lf 864790094165835828) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 98417028759584) (lf 70922862567457) (lf 70922862567457)) (node (lf 16712081609) (lf 792718200839471130) (lf 16712081609) (lf 16712081609)) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350181) (lf 1080987066340999196) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302181903) (lf 135805659545710) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 8781442902787499622436) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645553180676) (lf 810742495423397932) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 8855301943827497287824) (lf 1080969475765305396) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1007707) (lf 792708306576998408) (lf 1007707) (lf 1007707)) (node (lf 114852675792889672658419772) (lf 108860241657916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214846491) (lf 1026943873429831776) (lf 2214846491) (lf 2214846491)) (node (lf 1126004372998078618) (lf 1112518859460280328) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930162520101) (lf 792711605111881742) (lf 59930162520101) (lf 59930162520101)) (lf 3326235)) (node (node (lf 55528894341157) (lf 1026930675867746376) (lf 55528894341157) (lf 55528894341157)) (node (lf 811075) (lf 135802840711204) (lf 811075) (lf 811075)) (node (lf 16040960235) (lf 990899680496549914) (lf 16040960235) (lf 16040960235)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3293535) (lf 1106053) (lf 1106053)) (node (lf 6912532515) (lf 6346391613663047041048) (lf 6912532515) (lf 6912532515)) (node (lf 1646665) (lf 1112497971423395888) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 8117306070738196004896) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961448981879698046982) (lf 878294296514854936) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567662002214) (lf 7084387486198430908456) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 5682236760618164142088) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 1071946878650286116) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715631349897) (lf 878307492533633076) (lf 101715631349897) (lf 101715631349897)) (node (lf 134152566751396) (lf 1135039060378615872) (lf 134152566751396) (lf 134152566751396)) (node (lf 139103053766813) (lf 8707754990291166740488) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841377) (lf 1062970471492714588) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 855771900802187406) (lf 1144050657881211000) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 95509714816837451367415836) (lf 738675004706947098) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 134705543946405) (lf 8781541969884674048014) (lf 134705543946405) (lf 134705543946405)) (lf 3522857))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 10920724719606218145828) (lf 6641539521041959993372) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647179) (lf 13154312252) (lf 647179) (lf 647179)) (node (lf 13503584176538449985582) (lf 1071944679626866720) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11879456911) (lf 878304192388087836) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 14430134471) (lf 882790198486974472) (lf 14430134471) (lf 14430134471)) (node (lf 1693423836756623416) (lf 1062957276011003952) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 120409073885339) (lf 1135014320964337722) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023575) (lf 9372063005305799114848) (lf 2023575) (lf 2023575)) (node (lf 8523571287) (lf 882790198889627662) (lf 8523571287) (lf 8523571287)) (node (lf 3514795) (lf 1071977664975962192) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954577) (lf 810740301567524904) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325087) (lf 806241101060374560) (lf 12819325087) (lf 12819325087)) (node (lf 15504023753) (lf 8117288053041151606810) (lf 15504023753) (lf 15504023753)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 7084360458003596869660) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906480325) (lf 16576938044) (lf 15906480325) (lf 15906480325)) (node (lf 16175194289) (lf 87969520812064) (lf 16175194289) (lf 16175194289))) (node (node (lf 3556974611) (lf 1135014319085289502) (lf 3556974611) (lf 3556974611)) (node (lf 106114751766697) (lf 1117024660526923820) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950537) (lf 720650715760164872) (lf 16711950537) (lf 16711950537)) (node (lf 16846119099) (lf 1062946277673500720) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241394717) (lf 1117002671837872200) (lf 6241394717) (lf 6241394717)) (node (lf 12953526425) (lf 107761266745352) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313249) (lf 6493992582353198022670) (lf 70925010313249) (lf 70925010313249)) (lf 3195157)) (node (node (lf 11208532131) (lf 131953476108340) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 1062947929088426016) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664420122824) (lf 8117360110635189665818) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3211591))) (node (node (node (lf 7379454317793297612932) (lf 85771571191836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686309) (lf 6420241643651337650206) (lf 11879686309) (lf 11879686309)) (node (lf 16040714439) (lf 1062958375723958342) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 90165322678308) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 1026927928967725100) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 1080987067951611956) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 792708309798223880) (lf 14832853147) (lf 14832853147)) (node (lf 1139548161054703836) (lf 8590590012) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 17044242358287) (lf 131956429316192) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311931) (lf 806234502782550030) (lf 68723839311931) (lf 68723839311931)) (node (lf 1603345246266892324) (lf 107761669472270) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 3244321)) (node (node (lf 88255274414891845003001860) (lf 1135017066924834888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1859779) (lf 990882084149420068) (lf 1859779) (lf 1859779)) (node (lf 16040943843) (lf 891797393983979546) (lf 16040943843) (lf 16040943843)) (lf 3195219))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 131956428898400) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 96761050193968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 1062934181703188506) (lf 1941613) (lf 1941613))) (node (node (lf 10537279621) (lf 107214867136570) (lf 10537279621) (lf 10537279621)) (node (lf 1941677) (lf 9297969747952281223198) (lf 1941677) (lf 1941677)) (node (lf 1513262256791076936) (lf 135805524607056) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131061) (lf 891820489365307428) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 1144021519279570988) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 1080969476167958586) (lf 1466515) (lf 1466515)) (node (lf 68725987057755) (lf 1062924286098374664) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104597410012) (lf 129750962896956) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 4228112399) (lf 1117018065000661092) (lf 4228112399) (lf 4228112399)) (node (lf 35738221977645) (lf 135802840530958) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681061) (lf 1071934784022216718) (lf 130307497681061) (lf 130307497681061)) (lf 3522851))) (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 6641602569237720039448) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 990888683031461936) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368016167084) (lf 7305703374689027883040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87420906365063) (lf 1008889885857701912) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221927) (lf 1080973873006575656) (lf 131403519221927) (lf 131403519221927)) (node (lf 1531287651155091538) (lf 882783601417109512) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9298276040562678857908) (lf 8781713118765142343716) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269787) (lf 1116999922052169780) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 1080981571735568456) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 1071931485487497224) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889590881) (lf 130855038091374) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 35736342749209) (lf 711654512695427100) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 107764153270298) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012120989734) (lf 8707854072781503954958) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244337))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 6346436651858344083484) (lf 11342766245) (lf 11342766245)) (node (lf 1679555) (lf 12013142076) (lf 1679555) (lf 1679555)) (node (lf 132507191861423) (lf 1062957274937262112) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 11879456905) (lf 131954482839580) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681343016) (lf 9297969755648862617644) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711868629) (lf 8781343808202534502408) (lf 16711868629) (lf 16711868629)) (node (lf 8389615723) (lf 8707755012281399296048) (lf 8389615723) (lf 8389615723))) (node (node (lf 981886983952629915) (lf 1008913531800387648) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543145) (lf 1144052859924365436) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932333383710) (lf 8781343811501069385742) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3227913) (lf 8781713149551467921500) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 810742500590780460) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 135800423940128) (lf 1581121) (lf 1581121)) (node (lf 16711999657) (lf 738675005310926874) (lf 16711999657) (lf 16711999657)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 15772115117) (lf 9297996768450533867548) (lf 15772115117) (lf 15772115117)) (node (lf 1695823) (lf 120959433859164) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 1062937481580478496) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5704687641) (lf 963877533915988008) (lf 5704687641) (lf 5704687641)) (node (lf 106114751733905) (lf 7084387492795500675124) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117010369560772760) (lf 738665111048454152) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 68727731888189) (lf 129755526299708) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 121506840682651) (lf 131955624009812) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751533025091634) (lf 891811141637423112) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7181475939) (lf 8117306060842591354894) (lf 7181475939) (lf 7181475939)) (lf 3375385)) (node (node (lf 1351717) (lf 1135009370343440442) (lf 1351717) (lf 1351717)) (node (lf 106115624272032) (lf 98417029152800) (lf 106115624272032) (lf 106115624272032)) (node (lf 1117024664285675688) (lf 84667764539418) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3244381) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 138554572406908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98530627489893313900199942) (lf 107763951099952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639378441399517284) (lf 8781641055673546145818) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13758734493) (lf 16107307019) (lf 13758734493) (lf 13758734493)) (node (lf 15906218149) (lf 9371954882630858309662) (lf 15906218149) (lf 15906218149)) (node (lf 1728595) (lf 1062970470351863900) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 1071964474460454948) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910025) (lf 963877534318641198) (lf 1677910025) (lf 1677910025)) (node (lf 4094074917) (lf 8265042170506912530496) (lf 4094074917) (lf 4094074917)) (node (lf 12839492374438441861204) (lf 107761266982920) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138711704186634747966) (lf 1062958376864809030) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88521357582479) (lf 1117019164512288870) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311901) (lf 990890333842407438) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676901) (lf 990899679691243534) (lf 15906676901) (lf 15906676901)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 7822284261949826400280) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 1062946277069520944) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007367613317292) (lf 8781442900588476366880) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206245908614) (lf 1116999920173121560) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11745419407) (lf 9371954888128416448552) (lf 11745419407) (lf 11745419407)) (node (lf 14832804037) (lf 8707502788712033533960) (lf 14832804037) (lf 14832804037)) (node (lf 974935) (lf 990888681219260464) (lf 974935) (lf 974935))) (node (node (lf 85232590831888008332066826) (lf 900827140340645946) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 1144046260975550548) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811278492) (lf 990866693402886152) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14167680482238421270592) (lf 108860241739846) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10625756967207516225560) (lf 1026906486611935260) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228243487) (lf 990890334647713818) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 1062927585975828494) (lf 16040911015) (lf 16040911015)) (lf 3473717))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 97318121808009) (lf 6641602571436743295004) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794255) (lf 135804450734140) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017710) (lf 8117459193125526880288) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 1144021518205829148) (lf 1204243) (lf 1204243)) (node (lf 1369129474381414440) (lf 7379562415175108132908) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255833) (lf 720650711196762120) (lf 15101255833) (lf 15101255833)) (node (lf 17114833147) (lf 1062946276331094064) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830107) (lf 131954483134528) (lf 2214830107) (lf 2214830107)) (node (lf 8120639529) (lf 806232303356608520) (lf 8120639529) (lf 8120639529)) (node (lf 8657838173) (lf 882793497424560142) (lf 8657838173) (lf 8657838173)) (lf 3162383)) (node (node (lf 8265006124671624773784) (lf 1135001673762045996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738222010401) (lf 135802840678432) (lf 35738222010401) (lf 35738222010401)) (node (lf 16175112361) (lf 8117306067439661121562) (lf 16175112361) (lf 16175112361)) (lf 3326269))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128655344107682) (lf 1080969474154692636) (lf 128655344107682) (lf 128655344107682)) (node (lf 5436465167) (lf 129755526389868) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 792723699739787300) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645553180690) (lf 1116999921246863400) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8855301943827497320616) (lf 7379562419573154644020) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 761947) (lf 792708305234821128) (lf 761947) (lf 761947)) (node (lf 70926889361469) (lf 990900775847247932) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302559) (lf 1026938375871692886) (lf 1302559) (lf 1302559)) (node (lf 16845889723) (lf 990890333439754248) (lf 16845889723) (lf 16845889723)) (node (lf 15504007331) (lf 792711603769704462) (lf 15504007331) (lf 15504007331)) (lf 3244315)) (node (node (lf 24741763391493) (lf 131954281414720) (lf 24741763391493) (lf 24741763391493)) (node (lf 1597507) (lf 135800692375588) (lf 1597507) (lf 1597507)) (node (lf 8255283307) (lf 84670985764890) (lf 8255283307) (lf 8255283307)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3162463) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 6641530511643681980440) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 891809487940640816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399468076) (lf 882795697655808032) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 112161730035856) (lf 138551552508028) (lf 112161730035856) (lf 112161730035856)) (node (lf 61026184060943) (lf 1080958479843557416) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698586323) (lf 1071986465699643500) (lf 14698586323) (lf 14698586323)) (node (lf 16712114389) (lf 8707755005684329529380) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 1116999921649516590) (lf 88520954929289) (lf 88520954929289)) (node (lf 101167217918116) (lf 9298167925027583557696) (lf 101167217918116) (lf 101167217918116)) (node (lf 12839492374438441811996) (lf 107761267376136) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140204511772862) (lf 129755526299728) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 7010483411371519295630) (lf 138554572824700) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95507501207548606221221916) (lf 806232304564568090) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134706081079493) (lf 891790796914212878) (lf 134706081079493) (lf 134706081079493)) (lf 3408169))) (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1144046256949018648) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646729) (lf 96765614153776) (lf 1646729) (lf 1646729)) (node (lf 69826438291503) (lf 87966299422752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837191354310790) (lf 756690503801831452) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040452239) (lf 6641611587432091074604) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364932) (lf 6051225685288554807304) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023639) (lf 891820490170613808) (lf 2023639) (lf 2023639))) (node (node (lf 87421711769747) (lf 1035935129162006586) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023615) (lf 1135039062526099552) (lf 2023615) (lf 2023615)) (node (lf 8523620439) (lf 6051225688587089690638) (lf 8523620439) (lf 8523620439)) (node (lf 3260675) (lf 8781713137456840015942) (lf 3260675) (lf 3260675))) (node (node (lf 106113677910173) (lf 1008893187614048286) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 806234503990509600) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 882793498229866522) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (node (lf 12416589993) (lf 1080958479038251036) (lf 12416589993) (lf 12416589993)) (node (lf 1925339) (lf 8590426163) (lf 1925339) (lf 1925339)) (node (lf 9372022478413690945710) (lf 990879885126402080) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 954870333990141982) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783057) (lf 9371810775139363586092) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852233) (lf 8117288043145546956808) (lf 16711852233) (lf 16711852233)) (node (lf 17114816747) (lf 8781641067768174051376) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241361947) (lf 1008916280780783688) (lf 6241361947) (lf 6241361947)) (node (lf 12416622745) (lf 806241099449761800) (lf 12416622745) (lf 12416622745)) (node (lf 8657838113) (lf 8707583856803861233678) (lf 8657838113) (lf 8657838113)) (lf 3293455)) (node (node (lf 2617548835) (lf 900818891184865332) (lf 2617548835) (lf 2617548835)) (node (lf 70922862469153) (lf 135800424103968) (lf 70922862469153) (lf 70922862469153)) (node (lf 16712081577) (lf 882802294323019802) (lf 16712081577) (lf 16712081577)) (lf 3522881))) (node (node (node (lf 6198790635083801870468) (lf 3277185) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 9298167905236374257692) (lf 59926672416805) (lf 59926672416805)) (node (lf 909391) (lf 13154803840) (lf 909391) (lf 909391)) (node (lf 1859795) (lf 792723702961012772) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 878300894926897196) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 9298023803242437673012) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 745499) (lf 8117360100739585015816) (lf 745499) (lf 745499)) (node (lf 114852675792889672658288700) (lf 120952453726268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18144022421519) (lf 1035951072684589152) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 1071955126732570632) (lf 35738222026805) (lf 35738222026805)) (node (lf 1603345246266892386) (lf 8117360104038119899150) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3490077)) (node (node (lf 88253503491431971867082756) (lf 1035937875122503752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 891811143516471332) (lf 1614019) (lf 1614019)) (node (lf 15906726115) (lf 1062957274534608922) (lf 15906726115) (lf 15906726115)) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 6641539518842936737816) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 98418102501424) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823917) (lf 8707601881097975398432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067773902854) (lf 878297595049787416) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879702695) (lf 8265006128515753967656) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 5903597689503081414664) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 90168544067620) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780617) (lf 900827139937992756) (lf 10805780617) (lf 10805780617)) (node (lf 466983) (lf 1144046259633373248) (lf 466983) (lf 466983)) (node (lf 139103322218709) (lf 8781541966586139164680) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841345) (lf 1071977670747471964) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 855771900802154638) (lf 1144052856904466556) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 95509714830349899516968988) (lf 806234503587856410) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9003074083391570215076) (lf 990869989521752078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359023))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 7084261378811794538524) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876611) (lf 16577495100) (lf 876611) (lf 876611)) (node (lf 13503584176538181550126) (lf 87969520648224) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88520417992841) (lf 878307490923020316) (lf 88520417992841) (lf 88520417992841)) (node (lf 26941189365801) (lf 7379508371979579588652) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430036119) (lf 7305604282303086018568) (lf 14430036119) (lf 14430036119)) (node (lf 2040053) (lf 1071964475265761328) (lf 2040053) (lf 2040053))) (node (node (lf 102815008776339) (lf 1144021520219095098) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 9372081019704308629600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6107619359) (lf 7305604285601620901902) (lf 6107619359) (lf 6107619359)) (node (lf 3547567) (lf 120954869743696) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893785) (lf 837761899331797032) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 792721503333777440) (lf 17114325179) (lf 17114325179)) (node (lf 15504023721) (lf 8707583863400931000346) (lf 15504023721) (lf 15504023721)) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 11745468579) (lf 7379508363183486566428) (lf 11745468579) (lf 11745468579)) (node (lf 1679557) (lf 108864805953606) (lf 1679557) (lf 1679557)) (node (lf 16175177905) (lf 8707854082677108604960) (lf 16175177905) (lf 16175177905))) (node (node (lf 5704458259) (lf 1144021518340046878) (lf 5704458259) (lf 5704458259)) (node (lf 132503030833321) (lf 1144046258291195948) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950489) (lf 6493992579054663139336) (lf 16711950489) (lf 16711950489)) (node (lf 9372081034554964132026) (lf 1071953476928258096) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384602653) (lf 1135017070347386952) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711688377) (lf 107764153122824) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 738668408241160206) (lf 70925010214945) (lf 70925010214945)) (lf 3227925)) (node (node (lf 1351843) (lf 1116991673299042356) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 1071944679626792992) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664420122792) (lf 8707655920994969059354) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3227975))) (node (node (node (lf 7379454317793767399558) (lf 107212853870620) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1450157) (lf 6641602572536254922782) (lf 1450157) (lf 1450157)) (node (lf 13893165199) (lf 1112518863621029958) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 990882084149493796) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 131952938606636) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 9298167918430513791028) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 107761266819080) (lf 14698569883) (lf 14698569883)) (node (lf 139105000128748) (lf 1062970465587003452) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2080595991) (lf 1117015865977405536) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504365) (lf 806241099852414990) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 891790796243042318) (lf 15906676963) (lf 15906676963)) (lf 3277089)) (node (node (lf 88255274414894044026257412) (lf 1144024266179592264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 990890335318802468) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 8117459189826991996954) (lf 16846282987) (lf 16846282987)) (lf 3227987))))) (node (node (node (node (node (lf 90119) (lf 3539285) (lf 90119) (lf 90119)) (node (lf 125905424130181) (lf 1135030261064368224) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 98418102337584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478821) (lf 1071941381092147226) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11611119761) (lf 107215269789760) (lf 11611119761) (lf 11611119761)) (node (lf 11879686309) (lf 8265006123018195828766) (lf 11879686309) (lf 11879686309)) (node (lf 184723389923400) (lf 130853897093200) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389566565) (lf 107763146031140) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 878304193596047406) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 9298023806540972556346) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 1071931485487333384) (lf 53332555816989) (lf 53332555816989)) (node (lf 2089087) (lf 130850474541116) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615255) (lf 1135032463510175844) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 1112497969141694478) (lf 35738221977629) (lf 35738221977629)) (node (lf 125909316706469) (lf 78073915998222) (lf 125909316706469) (lf 125909316706469)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 9297933715856727310360) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 1112510066051481648) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855504637150434525356) (lf 792721500716531744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96216999387271) (lf 1008913529116033048) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015240155279) (lf 1080987067146305576) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832804051) (lf 7305550239107557474312) (lf 14832804051) (lf 14832804051)) (node (lf 991351) (lf 107763951173680) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 1135014320561684532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 1080987069293789256) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 74775381278728) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889590849) (lf 990900775847329862) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10625612834976808796184) (lf 756690508969213980) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341807) (lf 135802840629274) (lf 4228341807) (lf 4228341807)) (node (lf 16040911075) (lf 8781641049076476379150) (lf 16040911075) (lf 16040911075)) (lf 3260721))) (node (node (node (lf 1006706695) (lf 3260783) (lf 1006706695) (lf 1006706695)) (node (lf 11879653543) (lf 7084306414808068325404) (lf 11879653543) (lf 11879653543)) (node (lf 1794253) (lf 7986610236) (lf 1794253) (lf 1794253)) (node (lf 140203773485231) (lf 1071964474192019488) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879587985) (lf 1116999920441557020) (lf 11879587985) (lf 11879587985)) (node (lf 1369121227842879528) (lf 9371756731943835041836) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430150809) (lf 693629117995892744) (lf 14430150809) (lf 14430150809)) (node (lf 8389615675) (lf 8781541988576371720240) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983818403986) (lf 1026927930309902400) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543129) (lf 9372081032898448162936) (lf 4362543129) (lf 4362543129)) (node (lf 12913288357932064948254) (lf 6051252710184853962766) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3260681) (lf 1062970466929311836) (lf 3260681) (lf 3260681))) (node (node (lf 106113677861009) (lf 864785696119324716) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356260897) (lf 107762877358112) (lf 35738356260897) (lf 35738356260897)) (node (lf 15503794345) (lf 882795697253154842) (lf 15503794345) (lf 15503794345)) (lf 3195197))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266259734690) (lf 7379562406379015110684) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436465223) (lf 135804451586140) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 1071944680835235872) (lf 2056437) (lf 2056437))) (node (node (lf 5704687645) (lf 1008913530189774888) (lf 5704687645) (lf 5704687645)) (node (lf 132503030800529) (lf 8264979113515059462196) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867253129368) (lf 8117306057544056471560) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889558125) (lf 130855037943868) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14832345243) (lf 1117009268907638868) (lf 14832345243) (lf 14832345243)) (node (lf 94905178124558541550665754) (lf 891787500996575240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181492323) (lf 8707601871202370748430) (lf 7181492323) (lf 7181492323)) (lf 3490073)) (node (node (lf 24741763391523) (lf 900825488254632000) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115624206496) (lf 806241101328810020) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925227) (lf 990876586591354906) (lf 1925227) (lf 1925227)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3277149) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 139654084034686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 107764153450544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639370194860933164) (lf 8781713113267584204826) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 94568470151300) (lf 16107307075) (lf 94568470151300) (lf 94568470151300)) (node (lf 1433647) (lf 1144046257351671838) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1071977669606621276) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 107763146424356) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797321) (lf 1008913530592428078) (lf 2214797321) (lf 2214797321)) (node (lf 7852171301) (lf 8486511185782886891584) (lf 7852171301) (lf 7852171301)) (node (lf 12839366271999406669852) (lf 990899679288590344) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824383) (lf 1071965576119566406) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014166282383) (lf 1135033563021803622) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 1062947927880466446) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443547845) (lf 1062957273729302542) (lf 16443547845) (lf 16443547845)) (lf 3309861))) (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 9371810764144247308312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646789) (lf 1071955129416925232) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 792721503937757216) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 1135014318682636312) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16040452263) (lf 1135039058768003112) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 8781289765007005958152) (lf 16443482325) (lf 16443482325)) (node (lf 2040055) (lf 1062946276330930224) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897477251082) (lf 954870335869190202) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 1144046261109768278) (lf 1466519) (lf 1466519)) (node (lf 9298154428528259072156) (lf 8781713103371979554824) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162371) (lf 8707854103567829532742) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516209176) (lf 131951865495580) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341871) (lf 1062947928685772826) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 6051252716781923729434) (lf 15503777959) (lf 15503777959)) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (node (lf 11879653541) (lf 7084324429206577840156) (lf 11879653541) (lf 11879653541)) (node (lf 1925327) (lf 129754385449020) (lf 1925327) (lf 1925327)) (node (lf 8855513644349823500462) (lf 8707755003485306273824) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 221203) (lf 774706001822973982) (lf 221203) (lf 221203)) (node (lf 106114751783085) (lf 8265006130714777223212) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101239497) (lf 882793497021906952) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 1071953475720052784) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537319477275) (lf 1116999922857476160) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639513) (lf 1112477078017802248) (lf 8120639513) (lf 8120639513)) (node (lf 6510321697) (lf 7305631307199385174030) (lf 6510321697) (lf 6510321697)) (lf 3211535)) (node (node (lf 8265006124671624773776) (lf 864786795630952494) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221944865) (lf 891811143248035872) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711983305) (lf 8707601877799440515098) (lf 16711983305) (lf 16711983305)) (lf 3350935))) (node (node (node (lf 9740205152083657170950) (lf 3539325) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128655344124066) (lf 9298023790048298139676) (lf 128655344124066) (lf 128655344124066)) (node (lf 647239) (lf 135805525327980) (lf 647239) (lf 647239)) (node (lf 2056419) (lf 8117360116132747804708) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645284696068) (lf 1135014319756378152) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 8855234388183685070992) (lf 7822284277342989189172) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241869851) (lf 882802293115060232) (lf 6241869851) (lf 6241869851)) (node (lf 68727329366109) (lf 1062958370958917692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022454295) (lf 131955758227542) (lf 18144022454295) (lf 18144022454295)) (node (lf 138001528610971) (lf 1112510063367127048) (lf 138001528610971) (lf 138001528610971)) (node (lf 8634112179769926238370) (lf 882802293517713422) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277083)) (node (node (lf 55528357437477) (lf 1135012668878323776) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 107763145793572) (lf 581699) (lf 581699)) (node (lf 7449960547) (lf 891820488694218778) (lf 7449960547) (lf 7449960547)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3211615) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 7084252369413516525592) (lf 3154452519) (lf 3154452519)) (node (lf 8486466154191170060422) (lf 891811144321777712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 7305649331493499338784) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112161730035844) (lf 139651064135806) (lf 112161730035844) (lf 112161730035844)) (node (lf 61026049777679) (lf 7084360464600666636328) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 1112519965682810988) (lf 14295916691) (lf 14295916691)) (node (lf 16712114357) (lf 990882084149657636) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780631) (lf 1135014320159031342) (lf 10805780631) (lf 10805780631)) (node (lf 134152768102578) (lf 9371954901322555981888) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218715) (lf 891787498379329544) (lf 139103322218715) (lf 139103322218715)) (node (lf 140204243271870) (lf 130855037943888) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 720663361889681550) (lf 139654084452478) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 95509714830349899919687708) (lf 720660610760835098) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 134706081079461) (lf 8117459183229922230286) (lf 134706081079461) (lf 134706081079461)) (lf 3424553))) (node (node (node (lf 303109) (lf 3441003) (lf 303109) (lf 303109)) (node (lf 31338833158153) (lf 9372080980121890029592) (lf 31338833158153) (lf 31338833158153)) (node (lf 745551) (lf 135801498239024) (lf 745551) (lf 745551)) (node (lf 13503584176538450182222) (lf 990879885126238240) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731956873) (lf 878294296783290396) (lf 9731956873) (lf 9731956873)) (node (lf 131403384938639) (lf 7084333445201925619756) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 6493947543058389352456) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623476) (lf 107763951337520) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 102815008792731) (lf 131954483085370) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 1144046261780856928) (lf 1368215) (lf 1368215)) (node (lf 6510272543) (lf 6493947546356924235790) (lf 6510272543) (lf 6510272543)) (node (lf 3326211) (lf 1062958372301406278) (lf 3326211) (lf 3326211))) (node (node (lf 123705863954589) (lf 131951999713310) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 738678307805233184) (lf 17114341567) (lf 17114341567)) (node (lf 16175128805) (lf 7305631313796454940698) (lf 16175128805) (lf 16175128805)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 11879653513) (lf 9297933718055750565916) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173398220994) (lf 12013535292) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16175194349) (lf 1062937480238071840) (lf 16175194349) (lf 16175194349))) (node (node (lf 945853788618670227) (lf 131954482855966) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607919) (lf 1080973873275011116) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295834777) (lf 8707583853505326350344) (lf 14295834777) (lf 14295834777)) (node (lf 17114816731) (lf 990888683635441712) (lf 17114816731) (lf 17114816731))) (node (node (lf 51131384569883) (lf 131954817695755) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 98415417982984) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 8781370833098833657870) (lf 70925010313297) (lf 70925010313297)) (lf 3326223)) (node (node (lf 6644080675) (lf 1008905282241953844) (lf 6644080675) (lf 6644080675)) (node (lf 96716463925156082222497824) (lf 990890335050367008) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16174882985) (lf 7305703371390492999706) (lf 16174882985) (lf 16174882985)) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 3309953) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 1144046257217454108) (lf 59927477755949) (lf 59927477755949)) (node (lf 647183) (lf 108863664291910) (lf 647183) (lf 647183)) (node (lf 1859763) (lf 107763145867300) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 878307491996762156) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 9371810779537410097204) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 8707655911099364409352) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180253) (lf 129749620490300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 34636831121423) (lf 131956428505099) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026797) (lf 98415418540040) (lf 35738222026797) (lf 35738222026797)) (node (lf 1603340847750594596) (lf 8707655914397899292686) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3178785)) (node (node (lf 88255274414894044227608610) (lf 131954818285640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 98417297195044) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 1071964473789366298) (lf 16846266603) (lf 16846266603)) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 6862900447727854010392) (lf 11745435815) (lf 11745435815)) (node (lf 180325276262470) (lf 135801497845808) (lf 180325276262470) (lf 180325276262470)) (node (lf 139104396091565) (lf 8781388857392947822624) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863866925062) (lf 878304192119652376) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12819243183) (lf 1080969474959999016) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 6051171642093026263048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547861) (lf 8707854084876131860516) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416458905) (lf 1008913530995081268) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 9298276011418640646208) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 891787501600555016) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023808609) (lf 120959433441372) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 855771350710796430) (lf 711652313672171544) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 738675009270349850) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1062927584633421838) (lf 1892455) (lf 1892455)) (lf 3440943))) (node (node (node (lf 1351813) (lf 3260781) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145800) (lf 8264852999531353325596) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876635) (lf 108863664209980) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 891820489096871968) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97316511015049) (lf 954870333855924252) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622121) (lf 7896017206044386557996) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 693629114774667272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039993) (lf 107763951730736) (lf 2039993) (lf 2039993))) (node (node (lf 120409073901723) (lf 900827140743299136) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 1144046262183510118) (lf 1515577) (lf 1515577)) (node (lf 8523571231) (lf 693632413309550606) (lf 8523571231) (lf 8523571231)) (node (lf 3383707) (lf 1071986461069115472) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938201) (lf 864783497096069160) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 1112485875721568288) (lf 12819226783) (lf 12819226783)) (node (lf 16712081639) (lf 8781370839695903424538) (lf 16712081639) (lf 16712081639)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 12550791341) (lf 1080962877084827676) (lf 12550791341) (lf 12550791341)) (node (lf 15906611405) (lf 135802975191110) (lf 15906611405) (lf 15906611405)) (node (lf 132507124990128) (lf 8781641058972081029152) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3557007379) (lf 878300894658461736) (lf 3557007379) (lf 3557007379)) (node (lf 106114751766673) (lf 1080969475362652206) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867253227720) (lf 738665109706276872) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072701) (lf 108864805060668) (lf 2072701) (lf 2072701))) (node (node (lf 6241624093) (lf 1144024269602144328) (lf 6241624093) (lf 6241624093)) (node (lf 12416524441) (lf 107761267302408) (lf 12416524441) (lf 12416524441)) (node (lf 15101304993) (lf 882795696447848462) (lf 15101304993) (lf 15101304993)) (lf 3277077)) (node (node (lf 15235063971) (lf 1135006071808557108) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 1071955128343183392) (lf 106115288670369) (lf 106115288670369)) (node (lf 1080990369708572840) (lf 792718205402873882) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3457353))) (node (node (node (lf 7379454317793767399556) (lf 92368640958504) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906250925) (lf 7084324430306089467934) (lf 15906250925) (lf 15906250925)) (node (lf 16040714383) (lf 120958292295760) (lf 16040714383) (lf 16040714383)) (node (lf 8389599349) (lf 1062939679261163556) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 1116999921515298860) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 1135039059573309492) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 891787497708158984) (lf 16846119067) (lf 16846119067)) (node (lf 139105000128732) (lf 1071977664975962172) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 34636696870927) (lf 1135030264486920288) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504349) (lf 98415820636174) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789637) (lf 78070694772750) (lf 15369789637) (lf 15369789637)) (lf 3326241)) (node (node (lf 88255274414894044227608580) (lf 1008923973939626070) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670172896167502018) (lf 1062947929356861476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1958123) (lf 8707755000186771390490) (lf 1958123) (lf 1958123)) (lf 3342675))))))
set_option maxRecDepth 524288 in
private def p36016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x774136483190be20c284ac5ff04d5424e249867aa06740cc30850918dd23bea808c5ff202121464288664a043408453742c5851e08ac162508f804a083a835c2b50bfe41aa846c3d11cb5422e4f68ad1010e29b2844c5710c1d421e4248746a10b143c841d03f0fe120ee41d88690fe1073e0e784691dd51d6e3a1807190d21d6a037c071000201ba840c10b03a11d163a288570f491d7642b875ca0ff0fec3008456a0c7180c300867a839f073c2349062a0fb069c83dc76910ce1dda83cc051016e02c283bc2b5207941d60288039016e01e2839c7f90eff1f3c3bf507188ae41be2fe85fb0cf541b61e781aaa0d709bc01280b4a0d30d8c137506787ea00f42188402a0cb009413750639e521bac7964d95819e03a20e7c1cf08d211dc6ca50618e02057c4d8505f86c609b282ec1e304dd410e01f9042a0b70fec33d50598bfe413a829c30d0739413e1408f98a09b0774133504b821e01a2822c1dd041510ee0b1843b01211f1e43487c69bf7153428847c986b20f8a0e7c4691dd61f242348465039e41140c481531bf541160a580b9206a02bc79380230036055c0488dfb0877111c0a141cf88d2413c3e480b9039e05b40c48465087610e421b8f291bf6184423a88391e56219c3b49045025d073e23487c908ca40d4814904f017210ec21c84371e52413468b8f270c220f1441c883d107e219c42b88490ed21d7440785110a92073c0e88163021637ec067803302620dd40745039804a408a3e4c4691dd611a43e481591c951f26234904b20b205b41e7904f08723ca4308883b107e40e443488491bf61de43e481a703560e642a783631e4e11840b384fb028e0074048810f20a5416682583cf08d24136827904ca0af115413750558942144a829c0b71a2d414601f902f83ba40ba827c2771e51413682684652052345a826c465087241343088f28a09b20ec41f886910921e8c3e482c9059a0e64147823506c602d40128e910502099a825c4691c95412642487c89faf10ec21b8fd6a08f12b4294504586c60ad42ff826f004a02c2821c281012d4106424877ca07310ec21b9038a07f21a4405503d8bfe194281dc5ff04de00b422b50399072219c3b48fd6a06f02e415a80b2a06b02e480f801b015d40ce41f8f830a2140c62ff8456a05f0a04105502d856a17fc7cc502b8d361bf2814c051016e02ba813c15d0a2140961fa845d0082164c20150238bfe09ba810cad3010e27ba80fc461017240760b48090a037122c16690198f521fda80bc1dd005d405622484430b56196c3275013855602c23b7c8490edd40460ee826ea01f00f403d500d80ae109c20a500b83ba083a804c611200f21044085005888a400e1828303005d400611a81f49fff16ac21284149ffb1b7c3084ffb856a02c23d4c81d0f513fe63fc8813090a3fde21b850e9feb00747f9c463012d3fc60c6818f0679210640e88409fdf117404b47118d621c427d6c6b1077a3eb27f6c6d30df93fae17f8355062d1d363a688670e811fb63f684409fd30edc1f14fe790ae1d127f2c86910753f8e2ea84e686cf0be409383669fc30be41b34fdf864e0c8c0ca4fdd89ea06040964fdb838a0f9a7ecc1c107cd3f5e067812c9fab12b42004fd3866e06527a6c81510ce1fba437c6ab1e991f563ea87d710dd1efe43887be86670ccc0914fd18afa19ea38ac6b10e2a0ccc25f4fcf823a01da7e6c4a70cf53f2e1da83e883371a9c1a1819a9f930f043274fb58d323ed27b6c31f1eda1e4a3d8c69d06311cf639e87b09f8f1ac43668710900721b44014fc582aa36d23e0c2ff06a21a7418b47398e721f041b24fbb869a1a9c7dd4799909a1e627e1c61f0e01217642f885c9f830e147d94fbf8d321bfa18dc2ff06353ef636686fc9f7708fc35c8fb98f3221344304fb785fe0d4418b4fb58c361bf27d9c34d0d4e0bdc34281eb03371ae418887ab10b5065e0cb833303353ec643487789f5f1a7437f484f876e0fa2419c84d10651cfe39f884f0cc91eae43687aa9f5b1b6438a47b38e7e1ecc18f4fab8fa61e5e42f8796905b21c44164fa98d9a19ea7d3c6a106313e9635883c10e2a1c5c33982a506791d9e21a811d00f51cee39d87669f470c0435886d90cf50c6617f83189f431b1c1b2c2f906c93e7e21a80789f3b1b343894f9b8bf23e660ee82688ebf21243af470589f6050a18ac2ff06291c0638286670e013e5e5238a9706fe2a6a3e8c69b0e050fae18f8f6d0fa10f9e1f5832307cd3e560b48f93808202427c8c3b70e293e3e1468463007e024a7c6c33107c53d4e0208f52882b0fdc20a4f8b808211740494f89850e024a7c3c0af016201e403b8105077e0d7c1114f858546193a7c1c849101d3e062f984569eff078c33d4f7d850a189a3c7c81d0f1d3dee14a809e9ef30124036409f8102027a7bbc025003e3dd612b80789ee70d6c1f44f7190da21423ecc8670fb13dbe3c488690e853db643887b29ed700b401285ab08293da608781a89ecf013c04f4f6584a601e27b1c3c31ec31b347aa4f5f90ce1d327aec11506793d6e43387689eb31dac434874e8f17215c3c54f5787420be41bb83649eab1ac438a42238d66088c19e4207877a1b641b942018402081c0174f5388ba100a7a8c2270b693d3e1a082f703e60e14188424784aa091c19e4f4d8ac6168235bc6a70d6d) (ReplayFast.packedGroup 6 0x1f4c3e78578846308c489a43f18502023a118c8531df244cc75586c31dee310c62381631bca08c468080c31dc2311c6218ef71df21b0c8998eab10a6058c6f282311a0200e406785e908ba3e2c1408e7b006e0fc41f78eeb084e015c03b91050802042c2b884a10c1e03ac1f9c76310850fc606784ef010217a43f68773104d08c606784ef052a02042f48fff0e9e1d547f2876b0f761ea44258611221a04b41f983f105920b1c31d86e30dde0eac0bd834504620ada429cef922663aac04c8ef7225e030c6808fff0e9e1dac89b814b10a544de75582751cf6077401f8271225a11241368f9907720ae41928245041e082c2c8831690a7058c42951078f6e20e488351359f263b82883d1071ded3e4e22e8f92a267031c8988ee0a24b1edc892513184fa3e2a897c27122073e2c77046c39dee068477a90d908c205a46809103052a3ffc3a787551fca44b42f486110c1e1a1c361512d84e209d404b803f1cf53ffe0238f7a83bf077c7ff512b903a20ba894c0570fad449e8788402a24b20e4883512388fa017414780b4a24313bc097511f8c22447621f8510a237007c13444918b0e166c33d40d1894612e40688490a1030f148408068a233004c0fc50918a92424428851178a9a3bea88ac59f0bb5443e7ad84ef221e04b2439c78510e5444e250850ea2233d6c2778131221f00543db510d89de442e0678130a21310cc03e50cda19a3d9a883d0910c2143462ff907788f616ac327506b853a0cf280bc04701393ffe2c085a70add3f7606082ab08fe02ca7c3c44f04d121de23e805d1ff51b0e42587a905920b1c31d83a5068a1c7436183d90faa1bd22d6c47d00ba02d2114c5ad045121d614a8f6690e30604413886d80120272434c5e9052a18ea433c4290829217e2d5841490af01743eb485588fa017405748539bca033c413485180ae0fdc80b484d900a1292424c47f20d5211623b8d7e906f01447c3482988ce43420cdc6850335209e0418fdc8b471aac2d145a58d5616922d0c6ab0b410da617c83688d771a9c35d46b98d4e1ae2386c6a90e1904ce04181328257020c0954131810604c2097c083025d103e1f7840e825b020c09640a181020282188c2f70621026e040809a81470204051409d81020272206c3ef0819208623f90768faf11ec7ff47818fae1e023cdc7d70f351fa642f87e88f0b217c3c247cf90be209a39bc7cf0e6d1f363e787cc8f231f3c3c847738f9e1dca3b1c7cf0ec51d5e3e787568fcf21a43f347bb90d21eea398c8690e611e264348788900b208440247e190421f823bac8210ee9076642681d8904b213441447df909a1f7a40ec86d10a11cd64368734902b21b4412479d90e21e723ffc81d10ed1f2e40e87ca8ffb212443a47e590ae1f92399c8570e651f7642b87dc8f6f219c3db472f90ce1cba3fdc86710891fae43388148ccb215433247e990a619922f8c8370be112463ff84908fcf1fec24847e58ffa1242220c7e908811f8e3f384408f771f9422047b98fd611023dbc7e308810c7e3dd831e8f6b1ee418f47858f6e0c7a3c1c7b5063d07663c181d88f031e140ec47358f02076200cc73500311cc639880188e6f1cdc00c47338e660062397c72f00313d9e23980811ecd441601e84029f3b1ac47ce4f918d623e4220cc3f7083110461fb84108e271ac4389449f87f2127a200c3f508011c5e358871681af0c1406b431785fe0c5a7a8c6b31ea116d635985b49e9f1a3c7a7441787ee105a209c3f7082515be1fd856e87ff0fd41ff440787ea101a202c3f50809100e1fa84029ed711ec7b544bf8d6a12fa87cc3f521f1016e23f805a9f370a0c7cd4f5387ea3d4a881d0e71d55211e31d8545108e2066424881884c700a41318146a20309ec7cc50ff84f6083a87ec24f041d43ee27d9046a1f3010c22c84b30b36101a823c55f208d43de23d8456a18f13e486350f5845615c410750178076405a823c459208d43ce221844d0a51212e40e884aa1e315fc2c7867aa1df1c2c31d501388fe404a871c0c708c2438a876c0c900ff10d403f50eb8da609b2870c05321c143a61ee82a905e5439e06390e588c205a4871c27d0129436606190d8a1c3015419e50df818e4076230901ca1bb1b7c2b886149f2b11640638f94a1b70c7c3db885f0f3e0a6a86cc46102d2435e01c80908e971f3c3a550d588b23e52869c1650e09434620e8486a19f154424450cd851e09a203fc11d04ae01f603e801b00fd432e36786990df943262ff82a304d13dc63788510856f0c7c3328f710f690856128833c841b085400f820c80b7016c15b80b0a18f13dc33d50c5886a01da861c81d06c61f2c1cc508784b20cf23dec31f0fae1ef23b5c8690ed51df6843877ca05b0a0481650c186b20f8282ec60120b93ec60d7880b9f62202a407d087101d42fe34886fc9fab0fd422c8433007a3f5285ecc4b189a0cf285dc3d50dd227ba85cc3f908ad42de1fa8043080542d677186e91dd142ce087806aa163057c0a98d40a15f09bc103c301040d42b636b8f5495631bc43084aab95622aac38f8ab2a1570ac419e437386020eec1b95033887210dc3789032a153021c44350a78f460b32852c30106e5428e37586f11b51428637586f11cc11da63b480eb10ce1d6284fc3cf05914276301867a839f11bc0e7509b85023e2a84cc281212f)) (q (ReplayFast.packedGroup 6 0xd403680690836100c2b881ff03f2004c00b87bb0bce17b4070812d1bca207416347e78fce44d23f4cf5f01391f9e00c860709da05b40d887871dc21dbc3a9816d0082405c68087e7008a013c03b84271dd51f9e0b687e38ede1d4c04e47cf8ee221043b784410c1e0fbc06d8eea8f0f052c0b187e91bc9181e77a86071dc11b8e3a7809c8c0f4364680804702d2118400c816d1f2a0104755809d0ea23f9c8218e7b006a08d4036841b095a1002246c6e90c290c7e063827d0462007c047430f804601da118c27d219104567d6865481a316ac2084019846200646bf847f206d0066770804108ba3bdc00c814b1f26025c06380c304e23aac68090431cf600d411a80d1002e10f41f78eeb01b6037e0fc878b107a183a06dc571084a3d4a068c14b1f26031c061845d1dee1b8c020809704e2410c11884ed02aa37947558d011cf608d401a85ff008e020406d87430e821d2c3c487bb1ebe17ac2f6809f013a0a3c14982910306034400980df03e903463c480350bfe31146218c4718921f3c0e9826f06e210bc20184010ae2128434f81ff06160c3c3de8665091a1f9c068867b096e3bac2b5847b0821036e7558d011cf608d401a804701023114624806900da038406c841b0f9e100c20084a903a615c434f81ff0f0e3d7c04f828f04de0dc43f140199dc2010422e83f50462311462481151f26031c0618eab1a0217fc8218e7b046a006445a83ef1dd611ec2d5842508ae100c20085cd0b1e15fc24a864b0dae19ea00cc2310dc63b8422e8ef7022a3e4c020809704e2031c06184ed208600646f28eab1a0239ec11a8035008e02047708c4518920c7c0668013028613f427f80db0c0e1d0c036841b224d036e00980350f761fb43a1879100d2036c0fa431f9d56340473d8235008e17fc770831f0bda073440ece7b010234040238eab046a1f3c0eb81d503a6310c623828f052609bc1b888530e861d040388789207e3d7c0bd809d06160c3c0c18783103a128c3f385370a1d214e73d8eab1a0208d401a8c45189201b420d87e588061004254869f0fc715fc33d4019822a3e4c0638eab0186340422e8ef70dc6010404b8271208639ec11885ff0031181e3c4903f0c0d1f3e01a872f0e821e1c03681f9083615c4201431f8102449200cc235006a011c18f8019039b027c098c7550f520b1a00cc5ed019e13bc11a8035008e02046218c47051e0a4c14887e51026424400c81d304de0d8c09887710eda1ea47f380690216214c0e64019819e08d401a872f00321d040868068863f13bc04087bb0fda1d3c3f2822d851e027a08ac231022a011402787d71dd504563e78d01046204541f791291dd504563e78d0101863e2c1408e7b006e08c42ff86e308ba01040f490691d5609c40b18de509de020477b8c451886311c6249107022a0a3c3f28813222e143a0f4c4a102ff10c4200417b806e1f8a08ac5ed0bd6033c277822d022a04b47ac80a2822b07540e98037019e13bc0d0817b02fe045409887710eda1e3c3ae81e9063e1f8e0ff80f10e7715c42508406863f1d7401b830b061e1ef418f86650e76128c08980ea83d3075401b823303d20c7c3f180e8822b0d8c1b290230f860acc1578785067e438419e811520ab10cc03b422d8bda00dc06784ef01021cdc397873110261e1c3a780a302f605fc00c822d0c0f07e42b8860720aa101a899c057005d006601b80cf0e5e00643c3876f221a0d943e18785061608cc0fa51078f9e34040618f8b04e2058c6f286e309de0204883512f8dd21842834c7cf1a02030c89848cf880201dc26384128f9f058c6f280cf0dc613bc77b8231008e00cc1d28eab0f9e021c83485ff21f6060446750fb819e13bc0409081051e027c3a7876b0e6244340e9905ea10309a413581d306c61ccc3b6813090ff426443f8f98a0d309d473d81dd0bfe09a4136887f851e0d8c04f8f5902611f3e1d28eab008e1b8c0b18de509de0204020845d1dee08c47c582710bfe0a0473d823520d20a3c3e783ef10fe3bac2d584250806173423d864ea0d300cc023809f0e9e1d543a8903f0f523f9c848908105851f3e01980cf09de1f94409909120d21dac3e78730a0d31d0c3d1806902160744429c3c505991f9606787730e6e1f3e88681d320d11b8e7708ef521b2340411886e31afe011c0b487cf013a060487d47cf82d2118402080971dee214c0638eab225a1f3c86c8d0104621b8c6bf80470fca1d447f3874f0f1200d411a806900da106c201857101c207fa3e7cee102d208c43718d7f21b2340402387cf225e43ee87d8de4a25f060404e874f0ed61fa6067812c8f9f05a427590468dc711fc81a4231846235fc05c87cf0dc51f961408e7a8dc708c46bf80b90dc644d21f8c03f07e11b8e89782311afe02e442a8eeb07de3bdc8998ef51df217a40b18de5010613bc06787ed0ee604c409686e31dc11f8e39d81128dc717a46bf88551dd60fbc3db88390c1e15c430886ef0dc60ea43f18c43188e11747c58041080e12841b282810f8639ec2b987e909721f92897c2311afe02e48975133846235fc05c8853a1aa3b82361c8090a1d0e96063913084633be436191331d56214c1d282310f9f052c89a43a5852a3bdc2f481a1018634047ff874f0eaa3f943d4884b0c22183c16482c70c7218ec37486ef0ac60e941a283d9046a) (q (ReplayFast.packedGroup 6 0x6440a58fef1f26006471a8c45189205340ad8de51dea12b427d852f080e186434c862101523fb40a251bd8322052c8de51ef82b63bd28f6c425204947ae2b891e98dbe18aa8f3c6d321493dbe7b781f8a3cb162c2178f52a3c710bc8f0c5711ea544ee231913aa3bf421c03a51dd817609f41508093016211240128268a3b721043dc51d9809e11cc04e51d7897a104a8eac43500f947462199102a39f40a41df9078a36f150c25b8412a0e311ec83850c5852a02827bdc45321313be6215883788fa015c20a883708253bde01c91b69d5711e47bd4e7b88c2059c0484d7f816e014401c90c4947f00e48da4a038ed646920f4c1e901d51106214885e83d3002403541919dc200646228c4908ba01048d98ef51cf607a42208051016e02440b5843100f2280c23f90290322064c8434a03816e01047a9845d012615c400c8e3504e23be450182851ded280e8c090071885233e028842708fa233a4ffc9f113fe102c5014441888211740208e7b1d56109c2008f530d3e015c6bf91b31dea0fd400c8e35188a312423d8413082a124c2b5906f0cf6130422b84ff02f2153c0b58197147d110673d8eab1afe46cc77a8ef908ba010421381e9003238d422091031ded47160628eeb8516024a220c4ed08f202042f491cd188600342204eaba3663bd473d845d0082006471a8d7f1dd6013c0f491cc9cf739ec8e2805d08fa006471a8d0123663bd4020845d07ea311462491cf1ea61004209841509421a7c249856b0cf647447558de4a39f108c73d477d8efa06a28e2cd7f23663bd468080191c6a043c0238594a343180c623459582f2153c8c645838b06165433d4eab8c06468273dceeb1a0246cc77a804108ba473c21791c51d56117402084010942006471a8049021e00cc8128e7b046a01a43a191d3a07e310a220cf8308814746276810f0066033c0b987690c0d473e6808eeb009246cc77a804108ba006471a8d7f085e100425091cd988645f48e5c757102547260238fd6a19700cc02390b30e861d043b58f5f1fad18661fa8457095a1004203852f0c32432a8e3c171202d471605d91b4a38712b42118400a383117482151bf8b2608428dec04108ba46ee13e8096a373010422e91b7818a46d613e80928dc7020c1f7804f02e21cc437151b380821174256842f080146c623a8638a35f117c31350878492421a8d6c12102320cf2855c43500a201dc03c812102320924855833d032602b28d5c59f0c6d4676277919d0a9e1b0e7ad86c2a35311d43db51a78ec6204a8d2c0cf2339451e0ee9146a1570ab485551a38942310e2a78c42a34313fc22b519f8bd218e28cec173233713d409651998bce115a8cbd07b0351465627781710fc604b28c9c7b30f2608fa8c8c36b06e21c4a8c7c6510b6e19528a6c3f7229946368be81a9231741043a9518980c20cf28c3cf5f22fb11dc8be4fd782e23f5c04e5185819e03aa8c1c04f08e645f28c0c5e90c1d43fe0ee90fea2ff17a4306517d82f202728bdc26904da087c8bcc3b90571006600c8ee0a2df1534286506588c645ba00cc01920ca45de02082851fdd45d62c58f52a2e700e406180908bbf16ac2ef517188c60a3401f8096a2df0a1404b516d850a02528b5c463018e0a2c04a5169856202b28b3c5af082d458637b867b22c216a48b2c1e30add1d9623b81810141044e3d987650225458e1d983e29ff711fc7fd51618bee457e2fa867aa2bb1a8418d515b881e0a3c2cf864ea2b3431c33d85f708ad455e15a826e8dff1a4437f515589fe0dc40a351538da61bfa8a8c27f0c4d452e22d914aa29f11dc89f514d8be643da8a5c599216d179632e845f0b1a093c144862d0bca083437c914986ae0c5a8a3c283041d45162fc827f04d1186622d85830b2a0ff4863852f0c32115a7eec4fd0cf5063e0608fdd0556016c0c7818d1fe2091c1ef82f2a287117c31190b98df21bdc86390b90cf5450622f85890afa431c29685290dee3f3289fc1810139419600c9065227b118c01c80c322770a14049513988fe40a242fc47b10bd22d614181dd04a622d2881c45b0b164412081c5f904fe040a3c3c03d0f0d419600c906501720a1488150659afe3b8468081631bca0064231814b225a3aac2fc82852192419289bc40706a644d63518316a25b031c1458f8aa2530d2c4195127877a1b643894fd18b123f42892c443089e189a419c8330f6941967ff8ef90b16419288bc5f30cb2189a883d0a50da619743144fff88f23ffa864c0cf21231d3c3b58826a0d317cc832c6570c4d40de08e80749eff13d43f6877302593d761a98316988f12a4258867a988713b4287411b82363d7245ac03b10a7163410748458cba1634313481d877242923f3c13b09fa13fc7bf826c88cb1a6c37f410388b619742c586268033006408184648f9f00fc143808e88cb006423287cf1afe11d477c82b508de02c402e8eea8f9f11dc00c4787884e015c03b41038172211200cc1031afe02e400c91348c0f033c0aa812c803300640818d7f0312379427a80b902da3bdc3c38ee11bca020c1fa845d1f1609c43e785e70bd23be423f82b508ae02c483281b38db60dca081c1b31dc103fe07f8103005d06ce00c816d0fce030c68080c71d56405c3a88fe70eaa1ea43a787890ed6011c0d9860709da3bdc040845d0082410c8968e7b046a) (ReplayFast.packedGroup 6 0x481c72249fb9e4609f494389fb1e35103e2a4848b0fde3d7c03e840f023a3912207c40f008a45f2060c2d30176030468889d180a2103e01c80788183030472280bb1e46103c4f383d31dc9103e2a48f15091602ec3f787d90cb63c8423582d713a248a47868049081e18d44fe92e1876e1c5a060c0c10abe3c6a060c0c11e4627ee77285030dda1c044fd52df808e481a847c01b211d18ee3aa884b0c750b9e40f8757013907462a481d085a70b9c1698e4505ba4a1c78d8ee5049e095479187011d160c5437692dd861a277a913c46d008e121c3bed1f100d90b4e78a822b05ce0b4c16e82571a221df46c7846d049e3c8c745855d006a122402387f31fce412a3bed2dd0036489c05880ad1e1a110c0b6810f083a0254037814b0aa61df296ec093088602c4022805d1e1a107441492db8fe63f9c903412f89de05c409752d98dda0e6296bc46102ce435a04dc17103561de43bb876b1ebe028404d8437001204b20c3c0d3030e050a96ac353062921fe140887e8b2f0574836424380ba217a0edc24303b6082a2c2c5970b0a19ea423c0af016205b41478846a5a711f43fb87ef10961fac2a2854102da12dc05a8419051e167c31e52d1838606dc42a52cf8a964b362348488a59711a42434405807a1012964c44f04d54b1e17c83a90f79168e2b185a2a3bb05e43f4515b88d6122284bc283212d446e2c68463051a41a27c3c04f1ebe1f648ad809e854302ec150911b0126006c00f8f870161446e15084430892446c8ee52c584fa118c961c5f90126007c883c26904da0a7c88352c1879e0b3295fc4ef02a204b20bfc03908ba05fa7b8c15d0a9e13b47b852bd9076183a922c051016e473e83c91cf24894a2621784ad251146de27687eb1ebe153c8be8179008a46da95dc049081d4ae62c683daa16f109485b52b78052034c936d26d0339459e0309166a313017c8c452b588ba1002959c3c30291482e0b3920aa443011c236806b1fce4882958c8650d714abe186827314994ab623090428f930b943e452058082101a87bc04708da3ee6902806a95df47dc2444a69a31606aa533c23b1f721ae2528ca6725262942514c7f50909285e5348a1701c603845774a179452285a516c3f721ed28561868a14945328a40738a2ca5573b940ac8e44856f08642b182b6a553017423e8412a54f05640d740d188f60342952c2d104cd4a8e7f387f309154a862368488a53f1ae440a885aa53b07bc0f8839ca537054c18689aaa53311ac243433386b60ccc1f2529788b2101a94ac55309114a4e16f83e6881b11cc2064a69942e296c0728a68a52311b4242528f8302405a946c03f25170a04049528988b20ffa943c46102d20252565c3c30e2d1fa602387e900d92b261868be695732ae45698ac506ea2b2a55ccab915920e0455d4ab986f60e2455c52859dbe09dc75a528388da027a940c2af05660cf293fc57f0b4e459293ec7ef090d49ee3f7848890e33d6c7af847710e149e63b787f4a4ef1fc424352758afa431a939c6b50d5e138a938c101005d49be351831884bb0974017526d877e0eec811526b895e431a934c46d0141499e0c08d8aa4cb11b424352579baa033c92b526388da35c2930c6b30d62192a92fc03524bb011c036525b80be105292cc047243d41c616481cf0f5241c292bcd6f24ab42443b25253971e3d9c63d52518bd211ac3db524f82da12dc2a3524d8072030c03b524b89de1442924c4ed08d21eea923c4c508251e7614d879d0f2514c6027840e8a5714ac2238530a1970534865524580ee01e410f91ac9f5700e47d552438e161512206c04f081920de01e8427106d233e01e88cea483033c277910d01e20e04289460789de181a91fc285247b17e4136523b8a1e48e430347cd8f9a204a91cc773102548de024840ca393043c0a680cf01d61d647af8f5b2391471600d802309f6059c22b814704ca025a11fc345047d3eae23191c48c5b11fc83c46258d021ada1edc625089218b211fc23f1f560f6a367c6cf0da2115a386c3af0e1948d6216805710bd48ce1fa845908ad48c62ff9100a45f1b3437d522d8d0a1ae2915c3b1214948a602e922788fa02c2912c3c10c863e72911c69d0da6429419183b91f360c62910c7f3090d487e236848723ee027a90ec5f30c5137ee2768dfaa437031c04a50fd808607742c990fca433152c24147dd8fba20a290bc287012d48562ab8482a25744ac2d052138bce1b7c31452118a5214c427586df241f1edc41c86109f1300fc7c447998f321eb20c7c65b031d48360b2920b89f614a2904c28f1ecd481e01990b2a4031974020828b0b164802902d1f10909480e0b4916aa403025c20385250c59047e27d8146822f047c08b833c8fd31fa43a051ff9f0614328fec6af0bb9457e31686270d9e457a8fdc58b20d147e60218593080d47de3ab87f8a3eb1edc3f751f38fde3d7c80b46e3819e1b8a421c55909091e463c88842a3e31d2c3fc47dd8fba1fca8f7d0830a2946f642090718fee121a7bfc4ef0f753bd60678f7e9dc30b1c0508e359ebe1e82680c4770c3305e4050419187ee41c200ccee10c3234040c880191c6a056c7ea8ef48c33064400c8e350c3211848f751578be6194230cc6191dc137968c387409893052c8214619803201940c8814b1f2646f430c80ca988b17fc8ab46198082)))) (q (q (ReplayFast.packedGroup 6 0x2fc75d840f0ab21fe43bf92eb0b2e3b92975d27d02da0224688913902f2363a316c2b50c594b9691a8f0ca5b33d9c2ab8aeea5a309cc84f529f82ce025a947c0770bae01d293ec0bf0cbd3da611a82c693a34a7c2ba49c180ba00ba044c0bf1d7602246c7804724fa391478a846d251e3c844e087a10f4a3d7c7f3809f25164bcc74549c1a51e3c840448d8f1e2a11b405f927d00ca032c7228f691bea011c9688e8b007e4a2c04f89d11ebe1fbc4e052d1a4fa391405f8ebb046a3b94950c27325814a3e05f808924fa01940658f151c8a3da46fa8d8f008e3aec7ff82950eaa1d447af87a91fce1fbc4e889c1006200fc9788e8a9383023c0b389c10ab23c6a945c28f20b104c67ff8295026149f60448d8f008e02fc75d8f1508da4a2c93e8fff013e3c8414785ff209e4bb4745527da51602246c7927d1e294a2e0448d8f1e2a11b47b48df502c6011c05f8c6b18de1074786928f251605b404e8f5f0fde4b3c78d84610abe14b4294869b094e064432f528f883a3c3420d80891b1e11b47b48df5008e02fc75d844d08aa13ec78d92cf0fde3d7c7ff809f1e420a3c7b585ab022b0454811528b9e2a1074786841b1ed237d40b180bf0286008c42f865ea4fb11b47af927c9ed302246c78ee5019e054c84880891b1e294e23b928e94071d3c4fec76b0c0d27069508f14881f15642444089811227f46fa4089817e3aec4e08e45081e052c044854902ce3c6c772810f079e06bc82087f525e927f677280bf1d762704722840f029602242a483cf021e280a4e0c40f017205a4977803f2516022420792d11e1a058c6fa816925de3c6c0a584491e2a4b94414440f881e391405c89c107e24bba4e0c55f0111103e207846120864be2207c0890a923c6c97a87f90efe103c4f980bf1d7615240b689fd14a5103e14092ee811302244e080b91c8a103c01f80bf1d763da478d92d9012e052c0b38ee51bea0f3c08792eb140706bc5018778a5b302e47228f15010e4aac9718e45017e3aec77283cf252629aa7b4c40f0502270405c8e4525ea1fe43bf8f150ab20224207803f017e3aec04b814b14a73b9408783cf035d27e602489f5883a481a044c9c10172391478a80bf1d76110c230808901163c6c2ac89f513fa294c019810f1ed20b043be89f900ba3c327b4ce450ab206bc8208a498fea4b3a4fcc03314921df478685c30bae10524fac9c10172391478a84611e3615640b692f50ff21dfc4f9c15b1ed1270620780bf1382112482782b50cbd2706946840e89bf0f4496c440f817e103c4e084df25ee3c324e0c0b925f2391226fce8b006a02fc75d8235081e3c540248467083a270403685d50b9a1d042e189f913e61f644fa86810ac648dc2ba84b7102a139c26f885b06be1ae4937834313a94be67458035017e3aec11a8f1525f23c34024841d00da3f9c3f992fb8aa6122a97cc40f017e4bde121865ea5df103c7458035017e3aec11a8f1b25de391478a85590efa3c3423e805d082612dc97a87f70fde1ea43f584ed08d2150c0b680b5051e0b1c1398ee4a5eb4b3c78a52f3806a4bc611a904a8efb012420e877ca5df3c6c2078e8b006a02fc75d8235017213b478a854b08d24b3c3f787f30fd63f9c5598f0d009210740364ab388fa017442a841302da12dc2a1440f881e2aca3bec77d10514bb605f8ebb25a700d411a922695672acc74551ab86aa0c52559c41b006a02fc75d82351e2a122c3f98fe700da01242148f0c946f08d424587f31fce043c03749d1817e3aec138909f1dc9030605b80c085a717fc32a40c180ba11f46358c6f245221541df842b0826105425e8227067a46b412c807c817f28dc060841b1e2a0b4c5598f0d083a344405f89d095673c54060841b146e0174234847d082a167c207865b1e423c8c3858489147f01743fb92d3109610fc31b4a3781823c541698d8f147e344432d840f146d18ee31d809e946f1074786846d09123c8c7908047083631ac63787f70fde212c7af809d013e05b4147917d1c8a09f497681810e1637d48d5826904d600a40f08fad06d63b9486981171e361c043768ab300ce28da8d5c44f0bce46ac20a52ed82da008c012826908aa4bb40c08df4a5db058c0a14a3f947e363a975d2e31e293f5e02b8078947f030420d8f1505a631ac63780c5007201f403c8025008a015408e91ad1e4639142ae8a3f08da056c24487f10fde1dac7af8fd7013e37d4147827d25d30dac13349ad896e1062060cf15135a030424349ad88d611b42338f211b1e3c3415580bb245103064d680c11a221fcc7f38e4505424b7c6c74a3f9e36118451f40c1886a0302973c44904d94b963f8876b221a43961b19098935b3c544d681691e36058c6fa84ef1dca439432d8f211e4611ac2ab86ed242a420e8418510935b031c87280c105a61f3c4d38e8b0b9626b40f791f584fa26a2859c047202e1d3485950e59dca4aac0af80c721ca3c6a4fec14b029a056c6fa8f1b0e0a118400e809693f747d424142a184fa0a82060cf1513fa391406080bb1b1e11b424380bb1b1e1fcc7f389fa93e3012c0ba809c818327f472280c11e2a27c4971c55d1e4527f606080c713e2103e78a85511e45030678a82d30a92122c3f98fe70182363c20789fd018e39124fecd8f13f7031496f8d10881f152424587f31fce103c688804713f6) (ReplayFast.packedGroup 6 0x3e4a1f5c06f1a1200e462d8c5721b2047403e807704b243841cf8ee908ba440c88287e50e0217342e886c106da278c5058a0d06ca19fc35b885d0f8504d677d81351b0e0fac0b18e3d02ce3c042369325082518668c387ee87d704d46c3806f1a120fac71e801908da4a540378d09007200648e98f0108c202440628eb3026a361c1f58e3d08da1fbc7af8ef31e0e0a5430c4ef38fde3d7c0378d090032474c780846109f604d46c383eb1c7a17fc5168ef3009e4c4477451d380de342409a8d8707d6474c71e5219807209f4062808ea3a71564236841382f2103c8e984ed08da02043f887ef1ebe1fac04e80a10a861514022800d009e12dc9248ef30c66104c23d8f06a3a711b40378d09083612143f78f5f013a013c2158ef2826b01bc6848039016e0b9c71e91d320f204d486b846108c600642b0855305420ad412ec65f140904d60378d0923a640a401c80b700a241e409a8ee907ea09747c551d380de342401c80b705ce110c23f8091012600640b393250ac20a8450282850cbd46be0a1844d015d01be0378ee8a34b02e41429286a343117c29445178a2e115a82dc46924313fe62fc91ae9e0b01742204e83808e45f26f2c697229121ae27685108deb1cfc43586f4946f115c3b1c3f920b51d2e82089f28a3305348d243d98176404a0f4cff90e961d8c0f4406f80820064037841b083a4ad477984a123863c041ec8e3d021e056c28c8f070fae090c02285951b0d14662ac915b23a61fc21ecc06f083600648128e83006a010420e8ef308ba470c7808c5b18ae1f947a985710a32479478280b9018e361c759846d008e0f6413a82350296021c0b18ded0c0643ec98091a080df146492c8a371bda01bc71e8163260d01be28c806f1d6602ec6c380471bca14640378eb301764b7c6c3406fa4b2043c00c84870fe63f9c03782351d064bf62179024a4b311a400c4a378a324c9c3f887ef0ed63d7c97e8f01146e38f405c80c71b0e3acc0aa910d008e496404f8fff06c6021c14790951e0d28de97e8f0109de4c9c3f78f5f0fe240fc28c801908ba15648e381510a1e361c25080bb240a3acc51b85931d054bf699387f31fce010498792fca30b05348c252fd9c7a407c0b492fd1b0d4c3e02091c3261d4c9e24380188a333e2c13e8518a64b059c0b18f010ab238f298dd2bd1051146698d8e83006a1464779801926423aca98dd325204914669928f530b264c947a991310afe3acc02092b50d3e15c47c5827123ca3c1474185191e0e460498d883908fa3d7c7ff8d868a333e4c0209325256a11ec8988f8b07ea117481885191e0212542ff8eb31d0608d401a80191ea61a7c2b8814b04e2316c62b857f048619ec6c386d7260213fc8c781f91bda0a3c0099254a64b108c7c580191de609f475982811d064c8e01a9321846a1df298fd03f1fca143c21f860ea63b4a2c7b3531ba3ca3c1401a82352636117462d8c5720fd4c6e2f4827518b6315c27584950cf613fc8c08ded107a210423a80830f161ee48d0c01703f141fe1fa845720fe46827c2c5ff0cb63e1298cc7f1259d4c5e2608410a62b3f9c3f98828a62713ec0b29046a62313ec919847f22fa361a987cef3261b0124903530b850a3e2a984c58b251128a628784691f0628a2983d2fd0172361a982c5f904d14c0e23b91b6a417043c50951f3807a109c20051c388b2470a62cc46d23e6210a62ac307029603a20d9c461241504fe09f81b287b30fac1ec8d0887d7030c7c98ee887b3006423681a125fa106c62d8c5718aa3164023841d1de63ba40208f9308ba3fbc7a992b50fca409497c80c704e215c42c784a91d063c047598033046a4c040fc81ff03a6075418593030eaa1d443d48fe7058e0b34034829307b204341f55303808e316c62b8fff013e3c1c14781910db6408a980c78f25ff1fdc96752fd9c7a496600c92591d063ba47c980c3018e34249698eb2a4b3410c0ee83f10502112413480c300320a3c92c8d08a5f3010425692b4827b05e423b854f09da04f297bc46d10854bd623b809ca5e7059c7fa8704a3531f8c303518d89da46a2329c17923191936329844f0c9948c60638f8e8c8f191c32484569f430a8c91847d58f7e3e82379c21704751b1e1a4867f06f61b1c1ec87d50de51a163428310a5e30d443d852e587821c5a31dc4790c754aae8fb8764a4fb1fdc244513f87823d8221bc3530d42081418c412d886e04b27f4c3b507c93e1e1ab869706311d5e2398f86886f10dc04e435f86ba3fa2173c18902c610ec0488023088602ba09ec2e70a8503063ab881e817f0d7c19e4089a27e363c78a80c1027a022468890d91c8a05e478a80c1027a022468890d91c8a02fc75d8ee5079e49f47228553255549f689f8d8f1e2a030493e80891a221ddc7af809d009e4b92955ce45255606aa977c0a125d738d4164513fa4fa02243168d1081830224688846d08ce363c0608f0c827b3c6c9758e451e2a02246888039018604f46fa8f230aae12243f78f5f227d4bb61e886ed0e5944fe0448d11023a4a3c0228051227e363a09ecf1b25d639140448d1102c645cc223813d0286008c0448d11018600e408e928e827b0224688927d25d639149768d8f02c645cc2238445018600e40478f1502da4b3c3f78f5f01420274147804504c600bc09e9022a5db062489c52eb9e2a)) (q (ReplayFast.packedGroup 6 0x127a125d31104150906125824106790a7e14f92e890db05c443692bea79b0c345615153a12e4f348a953e988d24fa2a08d0eb1039503e2a585511a5950362a8806ea81709fc31454098dda37eaa03c1731a7d0a9693082a4a80b157469654038a921212892c65d2249490e23c84f50302490a9cbc59f272d0bce206853723b10a9619e82a505e60edc32853fd96f63d9c5fa42a5854a4ff2a00c6b30d5e178a9ffc2ff0606082a9fec2a906794fee32d82a305dd4fe612382eea7ef13ac296503d854640f29facfad04d50f961db835d07c94fce37583d307394fc607d8122a7df0c04181826ea7db1bac9c24a67869a299a9f5c84b0fee4a629f4c55109054f9e23b87b6a7cb1ba49c245df8b56110423d80d10bbe178c25d85910d7e41bc7e49188a7c7009400f8076a7c3155c374915b107645fa9efcf830a254f7602b8416a7b716049ecc5a922c94f5e276850ca7ab167c8cf53d3887e14329e8c6eb14194f3e13d826c8bbf10a42ef4fdd9fba05227ebc42d1fad4f362c8869d04194f2e13d82ec9f0b11ec2d58f849f9b12bc7e6509d8d521aac31b505d84de417484e486b8a9e21aa9e4c43505cd076610d81d8a78f1afc1b040dd81ba01aa994c46f265107461e281d0835b15541ea81aca78b1a642ce519f88d6467a9e1c59f0c714f063018268a77f15742454f6586020c0c81142e780763d920c4c18905cd4ef62f493bb88ea4ca2872d0e522194ee629684af1fd94ede8038614a72b197c44651af896e4e520c4c01b003a02e40c48163235d477e08d91dea76b09dc9d9c6f10c294ec605c901f00363fea9d7c039086a315a9d6d087023601f29d5c55709154ea637881570a21219e23e8866a74f09c430853a58d420c5a6cac14f021e0c346ca53a3878a0e629d0c5e923194e7e83d93609f63153c7b8815d1f611ce639c8782a0fb05cc83e8518a1cb179c872539d8bd211c43db539b8bd211c43dd539984ee1bc49074a0f93da4b845074ffd88c2059c27d80971ffa14ba9cbc28f0c994e560b68feea6cb11a49b24ffd84e23ff29c9c449209d4e4613b92c0a6e7020c9b9538f87aa4e36385872ca71716ac20c538984ee4e1e37893858bd218429c1c5191981402e01f828120154e0613b86f1223f057488f40dd81ba1cba9bfc04925b54df602492db25f54dee0229206a657020c99553798cbe27b29bbc47f0d621acc169c2b505a54dd63838654a6e713bc9284ef581063bd29b8c43522d3094c83a40d381a600ba0c9c19322d14dbe10192d4a6db10d483a51cf886a473a9b5d019058d4da62a5850ea6cf052c28753658bd24ca284fc277213d316e21a8c5aa6c305cc9b0536382b241b2891c16d22454d860a7906ca6bf1fbc96643df88fa0f7a825c275046a412a9aec30d07292ac613b8ab0a6b7157468f535189de4d42405c1af101614529acd049107e1852907c5e9241d4d5e99d8614a6ab004c078535388c2059c821535182a2143a9a7c02308c2059c38280a501214d36230929ea6970784114534987aa15540d55347810613bc2078245a4a21fba10ac24504294d160b384fb0a5d4d0e05b90aaa6831dac28c4769821e14640a680cf0ed1412e0fc800b20954cfe04184f50fda1dcc28c40118f1600440fc533ba6760b32804cf710de2402299ecf5b0a314cee7f287a2a6731c2c58e533782ce13ec0a2533584ee0062994c0832651473e02880b70072473a95ed2bd25994cce0ae854f1ee2202c836523b88c248ea935c52d24d614aa998c3d303554cbe028803b20050a9e15380b3076a0bc21efc6b30d6a017420c42f588d6119c68e425587be095417a51518bf24542996c46b08ce3942733c5511ccd456622f9158a577110c95d4cbf8a3232fa995c469265313d43db53278cba4ae2992c3050602051a988c6a11fd53f7627f8fdca61f157c8a0481d84da207413452238426488c31552cd8aa64b32983c021005a082a8fec6b323f94c062de82eca1df11d48774633887218ca371c4730dc51f9621787e4a32b05448ca47e788aa1f9a888c0832221443e041910e8d8f1c9c36351dd88ee477295bd2b7032d471623091c4a42b11ac90a519d82a2467277dc0331df537b601a8dec825f054409751c980664722900c4632401211614488448f030bec3c041d985f6076239ac2fb0e69066e17b819a8d0b0d0c34241db8076076a173c0b905cd14c62398530a4ff180493f50fd84f643f2916c343245944360aa910ca12f17e484b52b580824ad2902c45d240945963009164a4df0d5493752df8d3a3faa0efc5fb03bd4aee227862882673d6409952958e5e1d040365259862e083291dc4fb1459474e07d819ca20713ec0b2852ca1c30ecc15c50898bf218a2800c25300f93fbe27685428c6713b42a58633259e3d342a24fc99f92192a7e7c5570911101601e8405098e01ea7bac45d1f113c1e2ac850e9e0301047f74efb85fa0bdc779c10f01d13ba621391049d6711748334e3d883642247a94ded85f60bdc8004d87894203ba684c467083a4aea62dd1ad00f5315e02880bd1f9d1ade01e84331ee904d634e8fec80df04d403784351a110fae97d92790a3104d609a8ded00de342401c801907d6030c05b8e3d1b0e05c477492b525f21284780815109de156491d43eb826a0fac35b8ee89417033c42ec29524a91ade97c841382d6) (q (ReplayFast.packedGroup 6 0x2eb6142826c971b01ac11a877d244e2f3c02e8b78943728840358a1b28d2014402e8b4d26462f3a50dc06b178609cc15d832b06420f845678611107a1e2c30286730cd60c0417f8b8d17ae1c0c55c8bad1f26052c1868a1b002600dc0fe4bad85fe021c186815f14c12e365358b95019e054c50d4acf8dd62f9250dc30d006e09cc020845d0c1e20f43ae878b01e205ec2508235256a10cc5a64195887e144a039c57120cd01ae035807328c651c40ca8a1b04ae031421a807d170603145c7867302fe3f542698b8d0fa22dfc2ac913294cb103ca378b8c94430fd402090029437065450d841b17064ad497c84a1171a15640ad8a210ebe1d743fa880d1fee103a510c19516922e0c087841b25f22e340ad92b50942267c5bd803501e60c345bf4a1b96920c0c18292fb0fe63f9c5c183f500824dec017499f850e00fca1f41959436065401c8acf230e0114027942918b9065650d846d06060c140ca899f008a013c0238b6507ee00bc0208b5c933f3d7c1818301060a027404f816d051e415c0a44195832a267c0b5946d174a2eb45d786730cd60c0417f8f931e020b7c3818ba30de205745328a6106ea29ba50dc99f032a11b43a087590fde288450d946d081e2eb250dc14b14362db40238c4b240e043c019841b18ca4ad481284a117fa0c340794a21933e0654339866b018a2884a36814b0e0646e46328c6b0ab220243bb82ff02f230e40d486f1285e03944ef4ba9806e5082510c0c508262e924cfc19514d611844cf874114423bdc5a54a2194d6011c903841b25f22e924cfca6b08da3d7c0bc899e943f10749be49a588c23bda4cfd1d9202e2ea450e8b4a832b267c195832f024a06540b8846d019e269495f876f2869287601c8ace934b05340b88125143a2db4062816b1349287686591c90836128495a8c64943711b42074a119ebe1fbc207499f86560cbc092819508c2267c5088ef716e1284686591c90836128495a8c6a933f11840b88a111f123bdc190832f05fe048c4cf810f16ae2d4413e9474942305340b8832106060cbc18080c502462844143803f254a4ffa508c0c506020bfc5088087144251d45a8810f143e286c1be8a1c94430314181830116ae099c08782d9144151d6186827914f9284617f8a3b1422043c5ab830d16a151ce3f7915aa6bf3d7c9af5471a8c201aaa37cfd5170551b6195832f06020c140ce8140a8d70c0c17f85990425519e20d9174a8c701ac039946328ce2f22a34c3f50082400c196832f0ae23d4c219842500c5519e1fa804120060cb4181832f0602519c031842323864ad47a98bd7094215c413e8f0104da51a40a585e70c1a20fc7c1854b0a2951a63748be4a8cf1814339866b05fe03147ea8f7517ae2ed45e1870328cb1bc496e546397b65186181830104fe48f2a2ec28f204546fe18182ff237d516e5ae841d18b944ce3788a06977704a43dd4ba1a876310a4f4c42f2569193e155847f0be6196432744e18ac21382039c2a100d701cc035945b16a901ce5dd806b16aa00e45678c1700e627a42a4832b065e0c041828b7d033a05e402791d90e9e40fc3b591330a32194c5d080e502924cdc275850f184544ce1808305029605340a08ba0959f0c0c18283f7226501ae5dd8303060a043c035841b083a305c60783f700824be40178c23008a01740ad859516f901ae60783f5021e00cc1818305008200bc022806b0e861d047f3876b1ebe1fcc28c917d20b62e845be934f184529ae0b3945c9457119c20e80490df74b6c42143e980a250a2039c07313d22d545dd832b06420cbc17f856107d2059c0918ba10332043c56743e997760cac19782ff28ba2e840cc8173029a28ea039cc3306560c841f48bbb05fe5184619832b06420fa45dd86730cd60bfc0398c0f1faa47446118c2b0df61ba457a407394d630cc339866b06060bfc1828039016e00bc5be807328c6303c7ea91d1184630ac37d86e91455518e5358303060a00e4017846d008a069404e8f5f0fde303c7ea840f184551864e983d3180d2b3e0b98a1c94d70fd460749e986560c841f48c07177629aca308acf13d151865dd83d31865517e14089c6a32b033c8ca545d89f64c92535cbbb14d62b3e2ae8c3294d7301c195832107c22eec18082ff18660f4c5788b0306fe0df45358087159d516e0289429181d457e22f915f0df20f6aa2cc13f0b59515e2c49158a8ab13b46814007800e0034928542f82ba50baa29c5710c1951462a78f3ca89f07c40f59180a5d312ec974431386261644106544d8de2512e9c288410fee20a2a22c571288951269b987eea88f20ec9f652758b1249d2a22c5e92635510e9df8f46a8831ff43fa543f849e4ffaa1ed3f31a2950ee217943989424ad2974c0d525d150de7c194358fea103aa19c593251150c620e80492861506e0b9851909ea506a9acc159061a09e43759358a863481c8f892989dd7118c77549a1938a46ac4d0517f8dd245fa9acd35927e550be378851490e71a7418d43cd879a21caa16c03d0862315aa15c839230150a61fa803d2005207e3b9881ea84f157424448fb91ea07c447d54258ce21bf2a11c03702b20c340745421861a07f2a0fc3ef267d507641d9180a8371dac40b8544a83310fc2a25417a35601f264bcc95192e0cf2a0ac01303f9504e226844321e640ac29652e9894e) (ReplayFast.packedGroup 6 0x47625ebc0b921a92f3e05b92d697933e9c3114a498a9613b42878f8314912f0e0b191729777033c8ce4bb58ae2481206ec03301b921b63b58f5f10d92ebe20d92f8975b024c00f881c974b156420787f1207e3f949c04ba382e247625ced11d0c252e3e0618f92971b03d496392b0847b0c443cc823c96f74aec32840fd81f603f405745f58bea15ba5bcc4d5248d2dd675591f709152dc605883bf015d1b2636483648203126c08080d696a300fc90b4b4d82ce438a5a5c27d24352d2602392f495d301ac63047dd8fba3422567c3b10db928f602e847d0829288e0b1916a93830a24127858d041926fe21485ab0bc50c16181830507ee27024ddca47137631aa0a0c301060a058c0a049bb937628f45498c2b137e11b4040809900d62ba46468a2316e20c04061845d21ae2874532814b18f6494c5d78c4f07de1d3c06784ef0f7601c42f3909917fe0c3401b80f1094205fa511ca3d15d232344dd8a93185626fc236809900820cb41978065008e00cc04f874f207e01c43b58a2108ba018c21184010942288c0af8c4e944701ac5a48acf175e288c9924acf89de2b3c2874b4982c62ebc9208c4e95d326ec04c8041065a0cbc57491c300c62882574d0d900d526fe1478295137d2a4e5499130959f155c64c4a93818e01aa532c45d02c6435a51ec9bb0082474404c83f5065a0c0c1978305005e27ac03149bb94ca26ec5238b8e93d7116c51e49bb808226ec22d858b14f126ee1f4806b065a0c8417f8b71185627ac5ff825b046a02e44dd830d189d27ae020828106060bfc4f54a658542299253cc42f08052996a308b8e947b162c2128402944713ac9b44a1b8bf24fba509c28f1ec927ae2c9821293c30c0c1808c44937f0c0c1809023192926f622d858b0c4519de13880a586060c0491e406b948e19dc50e80a500d62f246358c5d08ce26f45c18179009e027461c87550f52427c1818301051e0a548118c70937b2f2401c82bb06560c8402880b720060f8461c83cf110d19de509806b014a27844df867705760cac19083e1065a096c339866b04e20a1461c89bd046a2ed41e786fd04c126f618082ff137626f41ba8ace8cef0aec195832107c20cb412d86770cd60bfc5a68b5116ae09cc1e789c7143609844f586210b3926fe03580a513c2284c04389be9427291c51149bf865e0c84091832d0576096c5e48bf116ba08d44df810f18ca284c535814d1749288e190832d00d60aec4f0825b014a0cbc5e48c6b17e22d7413a82350246043c51149e1807e28f48018a6505022782532c06b05760cac19083e1014a3e3c5e48c6b18720f3c13b945e94c70a0421c4a3d86023dea51cc093089242624f0c06b05760c0c1808b8c936728e404389b2937f056c9054439865a0cac181830104ce09b42ff82b884c30c0417f89d313c20e044f740a5948e01ac21c82bb06560c841f08a21008a1174196830306022a4c2f385ff137e029450e80510572099c138828104c2073c51e8a630fe23f94039860e94c7103c8d98c8e947b28f4574829516f528f60e78a79052a01cc8c088410fee2992130c32d06560c841978bff192e2e3c14a8a78814b01ac1e785ff08aa179c15d832d06422e8c138828104c2096c56780a516ea08d460040a580d60f3c1388321065a0aec12d8acf014a032c4e78295169208d45bd40a5879e0aec9bc83cf04e20c8419682bb04b62b3c510805d16f20fbc2358301060a0294043814916962d445ce88290106053c3f88a63177628f25a5c3cf05fe08d45a5814f061a296a5bccb65046a2fd24dfca930bfe179c523806b0872288415d8c4f18a62de45d18271050226fa5d1ca2106060c047c58b8d84ce029c06549bf96ae01ac5f589bf046a00d414a877d16fe017461f4b7998a6288402282bb065a0cac1818301143a014461f8b7f057221d414a82670e9e487c1388fe51c792a4e523806b08720aec195832107c22884022830306024264136826f04e20a3c54989bf143a01440e78b7f013e3d7c3f7840f1faa312a4dfcbeb00d6011415d832d06422d5c12d8235006a26fc163877d0f4a30fc7f3805d00d22dfc0d2846d1dc12a4e181830104de0a3c13682712132288402282bb065a0c841e78a9304b62b3c5bc8bff16a2427c3d087a91ebe1fdc4148bf500ba4a0c5bd4b79879e0c0c180826f051e011411a8b71213e1e8c3d08fe51ebe2de49418b4896f30c04181826d04e209bc17f82b5014e2dd450d918095270a3c5108a1d00a22a4c574cbff27fa38d484f4a939442014450e804514f34b440e787a10f523d7c3fb809f14c9291e1818301247d26fe195832107c20c041828a93137e2a6c04380cb014a291c0a08a79024e2e8a567c30105fe2a4c7cb8087137d286e4df81f113a510e65e18a1b0bce10e45ed830306022eb221cc06b15d22ed413984391442011418183010bd22f7c811828f056a2de4a34809f0e9e3f94567861495d3179c180909894372f0c03582bb1442286c5da8bd717b62e345a68ae9179e01745f2c0cb21352ba613b804106060c0417f931b105215c43f887f71ea608447f287a90456175c30882cd07120dec5744bd780820a34a354b8d80d6288402283f5265e2de450e8bcf08da2e347af87ef090e106c8124b8d860221d404f8bdf051e404250dca1b17b62e348e88b4c971b288401a94671719))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc5c7814b018630cc61b92b50942143c4048f5b0c0e209c0b68d7900a202b415882ad023649320ecc1d91dae4c6c99341d9a63633ec01981e91d7e30d46188ed108d2207c4528ec907de107402484ed0a964ad40c484a11af2020487b9291022204343f887ef0fe640fc3dd8f5f0fb23f9c287809f1692342492e80d9075a18c410b85670e5e1ed489481d8914b3b4498d881f1d7e13b42a592b51ea6128425884a9114a1fc481f92e90a1d38be95d8190914b11742a58c33186e4aec0c888a4903f377c768931b03d238bc7648edb1af24aa425b84690a96207c0b680b910a9207e303881f1fdd3b6e67d8e75808e11b40c091a89c5f377c7178bdb1af138be0f480b91da233ec20e931b1d7e4ad484d84b100de39d418d830d13a9268e05c8c96914b456c76e41e99d7e46cc717932f19f6043c0198edb1da2229475f8f9302963b5c2ac9303256a12842b081e91346107426380d11d914cbe76d8ed1114a3afc7c9814b1c5e10cc91a92b51d921284233932f1faa3b5c6218f8326871fd4244532f8ab23f5476b5119a23203aa994d41d22b53b6e76d8e2e914b38bc4528edb9da23b7475f842f23664ad47a98ed70942056c76d48a5a636229476b9327a5f23afa98dc42f1d7d22967688e2f1d7e2294981843119f54c0e2ac8ebf0066043c2118ec9256301247dc48a59da238bc2ac815b114a3afc05b8cfb0066043c95a84a103d210741218ec8914b38bc75f8d7901963f540bf84311dae12840ad88a526064ac4764530388f6310c9818808914b3b447ea8ed702fe128476e88a51012310a76dc5710ab2164c2c58e751db6456c3f8931f04f201ba97dd2d513a94bd60ac806e8f630d4c10187b08beb16a42fa48a59ebe11a427680b7114a35e2974c15f00dd4b1e03e8079257f01548d650138892404a95dc4ff09fa43c284dd09b1d7d44a620e8049006a3ee403691290b414a561a987b0a4fb080c7c34ae587220e0c572525586e24172552c23515492bae226844f0db90e161bb838b070a2baa8e2c057084e00f43c38079098e16f49ee46198c324bea801c463200546fe1f78049083a4a528dbcf8f21f645c28ccc041050a41948cbcf8b21f705a406550b3a6be45f2840c45d1ef302dc86b4f03806a08d47bc4efd807a109c02b807a9df305cc8cb4bff8e422ffa777c3051df13b961f793289d5f0abc9a5476980661da2363c3a10d8d38e601391c490d311e44344a6581862992364c043237d0eae1d586c8862709441894de989fa4ba241bc3e9106d360e0ee93ce83b315a40ec486780ba219a682c01b269d320e144932697a701ac5e94c519376320a627c15521f528fe3029070908f11d44234a1981064202501c475147d06fe0df8018936b1b5422b48a382f242ca37dc10f17bd15ae067815524a906fe77286fb0ad6341401e91c31dfa1bec2b58d0509da11a47728427007a06fc71c92b50942056c62188091ebe228c23d847d1e06360c452c17924be18cc05048a39c7231446279245236e360a2b5c1bf1c721bec77283f518a2313c21189b51b0611f49548a3d08d2154c7778efd09da11747a992b50ad6128426384c1188e056c0878c431432228c452880902d61edc27f9198936b1bec772842325f23bf40df8e39102f1564023817922fa1d2e3a58752837f3b944da8de902c63e4c0638eaf037e341440b8d83008e117402086fb18a2313c2118a030fde3d7c9418fff051e3c0c3f28f6b06e2408a501ceef259e3bf24dac8171b0606fc6828eef1dfa233e52981811405205e7728eef1dfa152c27684690df6062405c8de910aa05b4303876b0846205c55941bf9dde3bf42a586fb1dca109c02b845d17862e3c061924d119e37a40d881bf1b0606044da4eef8df63b9473fc04123851bee77280411dde314462786fb02fe3f542508efd1cfe38e42ac927d25764d0c6c152bb9dca3bbc37d8fd502fe128477e8e7f1c72056c958c04f23994a962338a1110e949f677e8e3902b637a40b584ef1f26143c05b88091b063d7c5d14e7f88ba3f5477e8bc3285a37a45ed8d828df73bbc6828ee5085e409473f80330df64c8475746fb9dca1bec1d28e388df73bbc6828049083a119c37d8ee523663bf2179cf5f0fb20bca92fc47701023d7c3db800d22f9465e28c8553029a043c8cb51b18bd246c2929c3ef2739233e05e88cea29710c48a5524781860474920c435200148fe219902490db1fc443687eea47b00e48325217806a08d4036520b8afa515a8edc2850c55467602089eaa30f4504834513388c205a4821511d846a497a862c5590066043c7dc5057845641562c9900aa02b1f5c32d9015003641dc809c5fd0fc931ee63d8488854f404c02c82ab0cb60a9c9fc4f6f806a3dbc92e4c9788fe325a808c84124f9400e14285f90126115c00f813f04d93fdea08862a9f73119c20e8fb89f2f17a48ed91809ef70a04189867a9ecb192c7e490ac9eb3052c28a4ee187aa01ba71ec6e900dd161e2c38c469c6b12a42004c99a2d6058c9624c979ff617fc15a8025004e115c059813f204532560ee9410991b11e48624c7b8aae01ba638c03d20a931ae3748c658de201ba187c01d061d31766ea81811add1c4e32183c10e25314e012801f00f130061dc826c97ff1c6438f8b1497fb1f844314bf588c62f0a5efc15b0b292f6e0c086071eb2) (ReplayFast.packedGroup 6 0x794196832104b619dc6078a2103620cb4181832f0602408c15a8063084a16ac06892b5098a178a33bcc0f085e19dc1388c0f183a26ec6178a9b23c2460254dcc1d10821fdc96792f9184519de05286730cd60c0417f8c2b183a01ac6078f8b1e0205a40e08c070e060fa613c8ab883632a6c33b81b104e20fa432f46778cee06c254dd46118a2267c0d88271172201ac5508a9a972331444cf81b117ee09e400c4b77a5ce3bda550c0c71f152a6e5f882791871170623e805d2552170420c4a9781763e2a0d8ca97036209f40d8830306023e2c16c8266952f31840d88a9700d6031c4cf89bb0c0a19cc33582ff0dfa30e463a8bf10dd64b7254bc06b074a06c250dc28f04dd284e38c89528d930a5423c81cc836306c42eb8a9b036217347a98c6084c3187c38c8950836306c45098260887311ac41c87fb1ebe0a544348eab014214fc0034261952e10e41308b6b046a2fdc3648c6084c3286c1308b88943706c4196832b01320ae450d865e953706c45094a9783623074509c9bb0c0a197a33cc04f08e60a540e644398362197c30289bb19123074195832106020bfc05283e30032187c1e88a9715360e0455043e993c210e2130c3e918c106c632d81b114262784196832f04c20fd4510845d008a018c23d8425204a034425b91b300d619cc18186790602408c818828f09d614040a0816d16ba07646018b9116ee2e0e11a846d03992d76234855109123d342a1426186060c045c18b5d18ea11b4023855109121fbc7af826096ff0a3c9414a1393c206c45b58c890cb630745c48a13008e2dfc04f87550f520b241e8801896ff11dc5c449e58fde433a130d45d250506c632b865b00720984028913907d202dc5749005251e06c486b4261a46a314413081d916fa305c60e846d00d6436461186e90aae12243f887ef1fca3d7c3088f670bce0a3c9f74261a46a3144339866b06420c0c1809023051e458c37e81cf04c231dc6448b8900323d9c1e892ea84c30c0417f806b21b2030c5bf8c3f00de324c13086f113be0dd44f24c3fa73a30fc96c8c4a96ff2e445bf939d87a209829c0c3c3020a3d5433884be89271f5c00d842501a211242fe84010806124c878537d875a03d43d9537b8892180c3f24dd39ba638a29bcc65d0b390e9e1a686b886cb0e9c1b24b7b8be62dea9afcf5f0eb13f160ad8fc4a45700e404750d5876a0ecc05642e7849a0b9a401c01f25cd198e430885b104a200c2bc866309493b9601c8ff285cf423c1734ead888a114c31543a988b6101a1b3c3a906cd02b602880ac9d53006467e841d1dbd3886014826e9ba7153c2a58e2697fb2ff42104d6d9c86154c7894c0b88c6188a604cc09037e05740ab8dbc981306fc72e814f1c1530166048c051c86053c6f94c099dc637840a88e30980b05740ab8db4956700fc51c4aad82be00622b6c56d085216d241bc21714cd09ee13d904c8e731ce485a81be8e731bb43758f1a8e671c6455646cb8da648aa361c41b287105f605b88368223006460587871c423a9c7c981631ba6033c041935f19da00cc86a8ead09da052c6048c0508d2152c21792b50942143c3618809101a35b47ad87d90fd61d748858607156603ac1d4817d1d5204441f780491a123b94399821b0d961ce2884c11d22114da608e91d4a6bf1e1c7108c0b21b23ab47538f9314ca052c6e980cf26be35b40bf84a100321b0e27788270a961b0a9b3d37328554d7e3c38e21285a3a9a9a7c11d00ae10ac92647879d4e10bc3c392f91d594d2e21192b4a63705e42a7874b1d051e1e00c87871d4d46a61fb885508fa400a3c3c7871ada15646058f8b04e2117421791e51ea606fc2b893292351444e84392c68f0f1e1c7548c7b809e42ca3c3cea70846056c2ac878719da011c08786528f0f3a9c60587870216056c753855909da05e40d48779256a40fc8894c0b9d4e302c63d87f1207e4c6c75680c302fe3884250930382b6310a758d25506e200a47ee4c7b9d6235b400c846d263631ec756506f82b64732758c0b7181538f63748dfa98173a9c9818ced1ea600646058ea91c7a162c0df4e3d883a4c6c756905b0fe240fc98d8ead256a12842a584ed1c7a1432605c01926063d4c2b892b50d3e1284020845d26363ab46058c0713d606fc25490f10a9613b49a58eb108f6064483787d70dae463c1218045051e4b3c6b691f725054d2e994915b04e21fc4780903f26cd4cbea0e9298a64f17f4516531ba3663a9a981c42f1d4d4ba60b39064a53f05b45a451ef808e04f28d4cc971d61228e23b88a2a253503400c509b9f923d8284ac46105164a7c7c0c01f04613da613a8f6881fb00e405b8092817f05e4646405b88fe014402d807700f22dc407e80be9ddf3eb43264edd8546425251cc28114711b5636a87109db7052c8324ed7861a00dc768d41501e13b2618680049d7f087c15c4ddf8d46084a39bc2fb05fa1cda6bcc47f1f0133ee14291fa986f15648f7884283ff17e413541f7806a01a2002c1ff000a07da61ac6db10392bf657e837516292e7681f8fe5173930ce9ef883e9863199c337859c86630cc4191825a946f06043f448a588da21b497b46178dee185c37c8a36903f052c78047b5816e3bba1d5d25128e50ac6027861883d31efc1d541d983b23afc21881e903b2436476b8ed10a963afc5328ddf019e)) (q (ReplayFast.packedGroup 6 0x187c4a64c77887e183263ac4ed0dd245ba629c331218130fe14285f908fe0ad4982826b004a00b405a813f17312dde14284630bf218ac01f81dd16ee402a617c235006a14ca615c467083a210a611c6cf205530762308096876b0ed40ce4bed842e0afc11d46c587a209cc16446658e1643bc31e843f0b3e150425b93dc8acb1a1c36285650cc92fae236809d23ee4bda57cd03f0f76484c2884ad785163fca301cad71cfa006430180bb018a031c6ae8cdf102e384a301c60308ba39da4fdc54b09da27ea301ce770c06384c77b8cdf1f260a840a581631aba2e4c6e246038c0639e400c8ad71cfa2fb45f581a10ab239dc0208f8b1f26108c775827102d63d4c0df857126521f9495d93271d01180e3018e7695af2b5c8738e1295af2be40628cdf04fa2b5a57ccaf91b8a059c7c98e7695f3439c709846115f23bdc66f4af9854235743618e7695af39dc0208a97269a35743618dc48c074bf48f2801908ba180c1d28e13054235740278ef719be10bc97c810f006639f42ac8fb88c070e940df86030542117477b842f15ae4be4681803718392b5e95a84a115f2013c56b906f19992b5e57c804f07de107495a84a1010218642a584ed20b638ec3f8865b207e4924286860904fa2b5a514c54b09da28a260ec0491c6e043c2a98fb895f30e9422e8d4b1dee328c0248035021e3ee42ac91b31b01180e30191b9226202ec0638ca3143e352a301c04f010217a4233804108ba0aec19683ef236610bc7a992b50afe163c254831b237244c4063827d237605ac301841d10521f7401a921f0fe2489c14786351fca1eeca278af909d61ac47d192c920fd180e2338ccd1a062d6420787e50fde180c1b88f5f241209aa173c24d05ce314c125807c982f095c603c27d27f5300e32d8257019243a408d46518a8a0a3c3838650885b015c216807a97e309d40884be784ea2ed611a81308a0312642804baba82218a25ccc5f908c6115a099c18114a613d40994b97a122294a5cad0850911084e72281bf04e638740ee803f04e2164c80592050426094489a4b93a192294a5c8c0cf0e612df6438880896ef084c1a98a9b8d3a0c5a42fcf5d0425090e54d8db10486217c6d782731b652c962fc90971f36118c2c683b923ce18aa2c3cf530b0e4ad22ccc5f908b6425c0ee85990086488a2d9c0610b661052552c2852609279e14080fc8487090c6d7885fa5fa36d2238c5c32015090e1218dbd08c611c46df8cfb1b6911c61218dbd153636c42388235196647446da44719b722a6c6d884711a660a5416387a90fee217a238c4711966090c3a68dbc90bf456c2a88dc08e9b118c14280fc8a67011c92e874d1d5511c601a8db908e21df46db4471848636f48ce8db484872a6c6d88b99172a11c420d8533196608d46da83f5008211747a985711b7210746db92f90fca36ec1218dbf0a964ca2121c603153636c4121885f1ed611ec8188d33008a1b6c2368a1b0399255e276848d0dd215348ff883e8a6711c420d8db91b6a4ad47a98fd5094215c46dd92cf0a961fc498f815f1b65120e21c918088e336d454d8db1154a36dc2388cb3006a08d43be8db888e336e4238845d20ce15c45528db7153636c45c98b9708ce120c05b84871a661fc43fb87ef009e3f943c487a91ebe1f6490f860f23b210342988293052217ac07c85a1106a1ef4119800506820b32241ca9b1b6210cc6e083e71b660f444f3447188ba419c2b88433256a2a946db83ef008211c45bb8d33016e41d40288db90b9a01dc8c08957098e20e44209251164a1fdc299848296ef2a946db804f153636c414a921f1b712a962128f530ae22a9465992351b724cbc6df4aa5884a3d4c95a845d153636c401a823516ee36fc55281311a652a9654d8db1147a16f42db8aa496ef15fc2b8869f084a0fd45cc8b950486124c23d8d3308ae497486387431b763f942468dc0953736d454d91b919652b260628412953736d497e8db508ba36e45cc8b95153610746db8ac91b7e405423d85ab092628b432d82a9215a192a564ca9b1b6a36e48d98dbb083a36dc8ce8dbd08363d4c2b893e11b812a6e5bb8ac91b7211ac6dd8a9b1b7a2df41388db30de246f49c24b7d953636f46dc8dbb1b6a3c040a592990fe240fc71e8dc096ef36bc6dc82a11a6611b4023803505762e4c5cb822fa44e487c2439221045e08dc3f78f5f013a0eb407a90da959346cc6da42a788fe0a9a54dc1031b69148604093e68a2f148428b4a938d160e24188435786ae1a5c92c8f86820f041c9384a398daa3f1c3144a2188d63f3a4cfc0bb1f1119ae12b8fd687d312845da411b8236015402993ac823701dc03c824902350c0e196867718720c0c06383e9061a2fc21f4c1b105fe276a197cf5f1d050c0e4cf8676860319dc181830104fa2dda196c67704cf2a4c13342d18e16506a133c2a104ce288422e832d065e3bdc031426780820c0c18082ff143a0c1451c946104fa44c41338b6b17122f4c16a82d1205e2fdc1f486c317550fa662886730cd60c0417f8a6b0e060fa400c46c3a1961b0c8e44a398ce619ac17f80c7225a3e544cf8c510e0631fc00c946517ed19de180867717ce30740358a9b16fa303c02180b914712a6e04c867714c62f9a33bcc07148e30ac33b81e50ce619ac17f8c1d00d643640618c230e062b2437889de8cef) (q (ReplayFast.packedGroup 6 0x168e39188eb244a23c21acc261232244fc1ac80a504c246448de8605059e114422283fb07ea112c1fb85a30362195c30f8f5113a223b447f898d1336175c391895b12fa472430b9415081625c426684c1115a259c07289251f5e4a543698253278e24e28e4c3f507ee1ad462f840b12e127461a4872113122644340856313a1168e22984450c4e4ffc4c94359814a0984167861b23920984310858908a60fec01683f9063b3e8c13640a584c246441ac82cf08a611141fc88e125ce4e7418e86b1244a1b3431380a51fa10c764a7860512a6253438f861b0bae170c4a28947127e252434085630aea208c40a882d10b61a0435c831d069e168c450840b099a250a973c359192609868c88359059e4b9c9d693e72416195c9f792e504c14fbe16792e727ce4eb49f793ff2843266c38e8998a7df464497382cf06b24f9c9f7920aa82b0fd41fb8eb5281b0f4476f52e7a3220d6416788e125ce23ac9f7c65725c946461ac93ef11c2114c016826904de46449fec61f11d5464616792e7040e23ac32b91908dff1abc229844507f6112c36990b90dfd4fbe22983fb005a112c9f7826f27fa1abc2ea85d127ce450c36986fea7fb114c016826f04d20d6416793fd04c2081c8c88657129909864a7895304c225329fec453005a09a416793fd27fe266c4c9871d0c3e26629ffc7270e42267430f8996a7fb114c0168fad04dd4fee1868e68a7f30b3c4a8894f0e322b2c4a953e788a611142ea85d10c454f869e78ea727bf0f5471853cf87a20f4c71153c786ee3aa29dbc8951f3b1c9c4494359a37a114c0168f9d06b24bd29d6c453088a18a42e68eaca73b114c22285d50ba2189a7ced1bd1f3a4c529bec9bb18c13e769be91bd059e0c8c1ae88ed07ce23ac22280210cae187c7ce88f10e3e024c0e588e6a6fb0b3c47788eb0cae4df4476871925c223c29bed1bd06ba4c52993c7270e5225f298ac453005a4bd68b192f507c54bde013844b016206e405a52f5876209ba7c6c3251f194b9e477871d11e14b660e58890a5931ac4366876295270d0454952ab92b6257438c895ea4e324544845259a4b223ba932c2d922894936926898ea197499486587eea4b3238439388eca49b26343938948a44724fc4ad872712b946f632e82cf08a60fd422591bd0d624984639921d8e16265a16fc2df1121484e228844509b21374293520b932a264c393894ca3ff47fc4bd51bd8cba114c22291bd2815482644a81c312fd47fe4ca8725132546f61fa82bb15d246f28e4c9970e42264a8dfc91f0e4624a2574c30315d146f68de8453005a09fc13651bd8cba11141fc86d31fa2454289ac9970e3a2652419c8330b41221634e821087db039c4a042cf859e0fd478c42cf87da076444280c5059e114c1fa802d07ee44d47888d151b26107402491b4a26b0fb413e81d887070e0c1bb837b12050e0e47b838312a1221e44388f706fa246a443c37706ea23d2442c3ed22690b3e2228021004e112c05d80b101263e24167825f110e2214037837b06ea22544398882a36b09a48c9c28f243d0fb61f683f51c92464c15d83ed07ea0fdc78891b500de0f9c1e78887237e23dc8de8273127e3a3c20e88b51a2946fe037808702b222f28dec3f511ee09cc74785cb16ed46d615d83f51e460fb403783e7079e09dc44392f511ee021c45e5193a36a464a436c55910d946d615d83ed00de0f9c1e7894ca3270fb41fa8e48a2df4df43c9823aa19f004c0fa48a981ca22a21f6c3f5219e030c68a803307ee0fd478890cf0172364c027916f1e32119c229844507da410c140816302d237e46278f1ea2df45bc0ec83f707ea3c4478c90cf1d1e02e40618d931a2a013c20e9315242d45be06390cea273045c9e350cfa19e44d60ec8445004246d2867c3f51e320fd401390cf1a2a44be08e8435249943a6115810b00e9433e010901d0066433a86dc235237d433e03783f51e3e1114010809307ee3c44448877d1f8608d444a8e8f0de23e3c79150cd9bca0842865cf5f219919a6334942488df11bc0278179013a43068c5906ca17f21d48fb929895bb2be43f841db864a0c5c0ed4adb95b62b7438f8ad89c4338840a35085a56a3d4c2508571276e144a81dc42501a140be7f2903f0aae1ba49e9912ea0571b3485f50158a4a1192381c6d30e05245648b87271229034e02980d28f331a0c35c46f38d1607ac18887990de50b6e1ac82db07c53dce0de8f7287c30d6416d83e08de70af43795005895a14aa7efc1cb25253f5e0aa8ec29187039445f48b7916e22e40f888c29f9700a48114641838e3dca045cf911f5a4b8436b86430c82022c81d4fb986a20f8a113c6b3044e0cf27aecfdf1f953abe22d840090db11b4436848887470e8c10b8345232519862f986570c9515ee7578c5a8aef15dc330857a9e9b12d42744ddf8aae40442464dc1a5564b3a6dfcdb11af136f627c86cf0a5d36ee5998b350e4e2c426dcc657243936de7af85e90f6e00347554db58d6a1acc2084b3d89ee13e487892888adf116427b84f921e20ffc259844d08aa431c2d4856f004a105259dcb3b167a1c9c58b4db38cb248720ccc3270646067209bc323064e06dc09b81989b6313dc226920a9b5f09e4186803723020fcc078485f8502077442f900a9a670ec41d9902299f70d441ac8210996712d42c88dde9927) (ReplayFast.packedGroup 6 0xd6c2e5861d014a08ac1ab91bd03de3e341f380f507c606c413082cf08a60fec1fa802d07f24bdc1d99163064e0ca413680bd1f460d64955857704e6240c47f8719120915de1fa83f71d0a3a1c20e8ce0856f03d415b40bd8042009c05e91de81eb0f8c1ad8657036207bc07a80a5045646f41678451088a0fec1fa844b07ee1b7c30f861b0bae4bc40f58bf31d0e3a3430b8f8d1d1216d42ab85e1083648543fb87ff27190f8e1ad81b108a600b41f1861f0dfe09b21f1c35b0d5e06c41f186bd0ec50f8e0f791bd07c50d6e30283f526fa114c222835b0c4616242bb81ef0d5e46f43b183e386ba114c228835f159e0f8a2bbc35b0aed176649188ab01c223122bbc1ef237a0b3c8ff844500420f9c7ed81cb01210d6e0f791bd088a00841ad83e708cb025c0e0809286b707bc8de8453005a0d6c1ae92f486b746f40f78f8d014a08ac31091fd0c0a114c22283fb08960fdc2ee84650b6a455c1d991631f720c8419f835b2172248c4c183f507f207c43478577102a216c2ec89650c4f1a6c25a45d981ca1ae44564465814a08ac31091fd03de46f4229844507f6112c1db86cd1f720f8c190835b2172119415ec923115603944b241ef888a0a1401083f501ea23dc052822b0bae025c130894d0cae0af448485c512921aac0d88605059e114c016826d0bb2251c31581ef0ac615dc91294110da61bfc5f78e8d1046254c9a69015129e1c2474489410d02128c39f45d987f60fe42e4861b0b12253c4a88fa31425175e016802110a517161fd83f70c7e3d421e4c1271bc1098613082b704c246f407a80a50792324c4a3822b07ea00b4010820f11ee07bc73443c984c2029411591bd07ea00b401083c90c3e083c73492f103d723ec0f581ef12410f261fa91bd181e304c1f38ea7089611141fd84532172098407a80a50456189c138931507ea3ae436f83f71d6a00b4010835d19f61774734859f0b8a33bc75b8d0902be0c343ed87c7073909861fa91bd1826303c229802d07f23f44130862121d509861fa91bd181e304c1fc8fd107ee3ad407a80a5059e09841e48951129a17242db8eb7129e493420e867f04323eea2e7c40b0996250a1e4d1bd014a08ac1fa85d708360fdc75a845308a200840138eb7083a33bc03c807b06b619044278ace84c3162407a82cf08a60fec01683f901ee09841e485c90c3a0c7495543c9859e03d407b895904c30fd48de83f90b120b3c1fd85cf0b96264c4ca8719132e0edc7d18fb9126e248c1c08ea681ef24fc2ec85cf241503d6052822b237a0b3c1e2826101ea03dc1e486890baf0fd475b83f507ee3ad420e85d68d13176490585cf12b117662e585c92445175e2e28cee8793098415bc2851d5903de1fa91bd01ea0b3c9e78ea681eb0b3c1fa83d107aa38c405282c104c2181416780f7226a1764a1085d30b7e172407a811382262674391897e82271ca438e898081eb044c0dd80f48227225438e889681eb0f241ea834504560fd40108027056e22544ce895d131e236c0e486a9043222bc03d806701ea2d6c08942b787920d1411583f50042009c38e889712be26444c488dd03921aac10c86870ac622c403d857500ce03d440a8b5b0f0503de0528261078a08ac167845308a211141fd83f500420fe4013802b01ee188c9058995112216242e787291f4625644bd8937038606ec0e488c50286235c455807b024e019c65d40f7814a0b3c1e8826104560fd41fb86570bae174c07b872912ba171475440f784c2029432b82bf01ee4b9448b40f7814a098432b85d70b9216fc16783c907a20afc30280f7121e25d44b987130d0e158c36c857512661f5441140f784c2029432b85d70b9216fc2e981b10d620b3c1e483d1057e0d148de83fb07f21d9c34b84dd0ec63e8c26584d10d824b94483889d1216244c488890d05f203dc344848f0d560ada3b3c22b07ea008401383570ece01e41ac476784560fd40108027039201ec1ac45d7859e0afc1e292e524e1136e394872b13310dde99389990e5625fa130c0a5237a0b3c1fa826109b60bfc34e85d70ec61b34369876705823a9c1bb89390e4224f23b3c5d911fe187c4c945d98e424ffc48245d798260f4461e44db814a08ac1ab91bd059e0fd426d83591d4e0f5471885c58042009c3b344db814a08ac1ab8261237a0b3c1fa83d11cd20c3449287211252248c32b8fc684c3098417f86ff212e3e1a130c6910d5e029411591bd0c0a0b3c1fa835704c2136c21a937d0ec60d6436683d127f646fa130c0a504560d5c16791bd282a0fd4010802704c2137403d835907ea0f4475b8cef1cd21074186891c86b33a9c67e82351ced0d5e01680210b1a0842130c6910d5e029411591bd0c0a0b3c1fa8021004e4df43b186ff0d9a46fc1ab893304c20dd403d8ea7023a4f7a1abc3f50e4624f44cb83750c3e3a9c160890484c30fd41fb895512660dd475440a5a37a181416783f52322098405283590d5e1a441ab85d709a2131426a937d0ec61bfc36691bf0b8a168c47345c587ea112c2ea85c50cc2226c90e8ee68baf0d5c2eb88e30baa25921abcf870b1a17649fe83568bb349f49ce45d78d5e505434883f50bae17542ec85c5125a1d8c366899712b2262c391840b12f6132c4b7492d981e0f4461c489b86ea50544968935081624c22ebc8df0b46239c26e80e51135)))) (q (q (ReplayFast.packedGroup 6 0x25cc391902b131107ae07b81c10a0602d416782b7130e248439387290d1626144b9851f0996258c4b6848f11161294043880703d61cf454942b781ee0d1405a808b014a0b3c1fa8c31038e482c04482b71332508449286eb0e26245437988ff057b021c44942b7859e03dc05a8727124e0b6c7e0890281ef022c05282cf07f60fd415b82bd0ae216740e386990d4203dc4a789512416246c38c8725011217342db922d12a61bac470894910b221847d9821905be20b43ef85a52652107a15ec2b70382140c05a808b014a0b3c4a382bd05ae25442918525128a250434682e111c2170c2ea8949129e1c7c4a9922512120d4410e891b245a2164331882d03e621bc47b862f06af0b7432f42e18116251c04580b503820b5c4a8852512821a342918945056e140c1a8891b03e20d5c170894e86af0fd415b808b05ae254405a81c10a4625141a8891b03e239dc05286910dfa1b4c49590a9110d0d4604580a5059e1a747c386fd129e1b3438f895285af02941fa82bd0112022c30582d711ed0cd61e086431d7d0b5e05a808b21510ade04582b7128e07940e08503016a029416783f505ae254434382bd01121bac30588f7066a253c39289450a3e25041a8820311c2198c1d34351928e079401680211236084434285c30f5a25244128108866b0b5c15e82b703821144222802d00420cd4293869522921754108433587ea0fdc167808b05ae254405282bd01121bac76f85bf0ba625242e7893e85af0adc0e08503016a022c2918525128a250416b894c85c3198c91642d78116251c34681e5014a0b3c16b894f0e3e254c33186cd245a1bf434e891a85af00b401085d521990ade0e080b50116029416782b70a461a6437e89450d9a254c38f894d0b92253a15bc08b129a022c4a880a5059e0fec1fa83f907ee022437586e71dbe30ec2c880f70b9a17242db88e1129e252438c8725069a08642058953128a250c7d19381099a0b5c49541c1856e022c0e080bd12a10b7e20d808b014a0fd41fc83f70b3e102c2f0894318621c5216bc8d3171a228215ec08b12990ade1fa82cf014a1ce405e82b7016a022c167920b02de0b5c15e83f527c105be16789990e422674045920b08a600b405740b19206079416789990e42267435883490d4e022c90581b107f600b401083f911de083c10582c10d421d8c7d185b70d8224ec92682f907420e0c10c823b0f261e5c3df87b30fa63f841b283d724e205bc3218acb11b502be1348453005a1c4c36c826c804f009c22580af0162190c56542db810e225216bc4db24110b5626d897f24160b5c16a81c311290b5e1ea83d3057a1e1a16ac3f51c624f3c15ec2e311290ade05e81c91f0e07241148927014a071c4c383f511de07c474482b7059e13742a6897e856f0fd41fc82b70d2a12d215bc8af01ca25a20e3c3fb07ea071a0e4c1c9005a00846f28211045317544ca41c98b9226520e3c6930b3904262b18578817b029438040b58116029416788bd016a02f446381090e521c8c46588cd0d2248ba084c109117202f46f288c68213230405e88c7016a0fd41fc81091132071c4658691096a230a0e3c0b50383029416783f50e71042605e84dd118d02f605a808b117a029416787270e561c8446588c1119a48bc34d869d117e22e407288990ac223040e4887c816b022c45e82cf08a20fd4013844b005602f408488c70e561c8446088cd118a147435892251ec61b340d888bf016a050c4598763040e1a7445d88b906ea37846bd80e502e2226443e81c91c61042604588bd017a0294167810911821c8c81588cc8213022c45e80bd0a3a137445f88991bca039445c40bd859e1144222852d119614bc39384d1118d022e04582b725b2022c16780bd0382042411481c712f6265c292871b132908a604580a5059e0fd438087391329071e15b80bd038206f40458de50579070604582b7017a06f405282cf23fe1c0429287c10579042697082b706be0aec18180a520560d741db8445017a07040de81b5059e11441fa8109098a149c39c889482131ac40168027005604247d2833d048e08a205ec2b7011602942288445038e1c04294869b0dfa1b3405e81b912f6265c29c88d6817b071c0528701017a0ada0e3c44500420244167808b23fe379415b81c70bb10ade229802d056e09a404583e705aa224215bc3e701160b7a0f7c02d00421a6444240f591560384491408b811607bc1f3408b81ea022c1ae82e1262903d6229802d01ea022c016835d08a6458c134408b8116111401084648117029404587010042407c17080a50cbe022c380855f04e20fd404483c508a6114422283fb005a00ac1fb82b7038206e429481430d363fb4140859d25e234cc13782db051e17142f0841b066a0b5c7538a3f00310cd61fa83f71baa28fc6f842d787ea0fdc16b8a3f02a6495a16bc3f51d0e054c45b42b7814a022c38080bd80424072045c2e1014a0b3c2298445005a008432f82b7017a022c321809102c642ba15bc4450042072c0e2809084c3190c13741ef85c2114c01680f585ae09a205ec0bd01ea260438c897e81eb1c7c392899c817b26644cd871b12f902960f791bd08a600b4052835125e902968de81ef1f1a03d41ad86570362114c01682b70c3a029405e845308a20fe419a83b707621b747e840bd857209a2052c2b70b12) (q (ReplayFast.packedGroup 6 0x9c07280af01ea136449380e712d103d607b8027029602bc0728127014a0fd4084808901e9049e22884450a5a13442974109804e0e341fa90b481ef009c07288af01c2249a072cde5015f009c0a5808b059e02bc072894f12a21c644a980f7040e009c0a5808b01ca0b3c0578951129e1c944a2871912a603dc05283f52416022437486e10dd6114c016810911a609849fc41099256052c228844507ea049c1b38df30f8a14bc3ba81610346134c45040e5814a0b3c04580af2416009c0a58453088a00b401080e501ee025c04882e30cbe190c85740f788a200ac07b40e5a8421c9c390899c815f009c0a580a5059e114401580af01ca0bfc34e8135028e4b24084872105c224f44cb82ff0d3a4b240a5844507ea008404b809105c6038c9f081bb11b9042617f869d2592009c0a5808b014a0b3c222802112a61c7c4a280970f622384380831b069a140c28e81e5041225044a387990d06198a072c02701160fd41fc80e512360424073862712810426167808b004e05bc08489530e3e251428e83ec82df06c44a641098d9a1ac43b1869b07d9039616783fb07ea0fe4395872101ca1a6c25a851d05c225ec35886cd03623f3207bcfad028d0396013814b08a20fd401580b11ec6050c10380b501c62464073892e81c70de41e440b591a2039c46a40b192d6039c49440af804e022c167894f016202f428e8967015e0b3c013808b129e02c428e896725be038c45640b185c225f435886cd062206c43b1869b0d3a259c057c0e71249009e04582cf08a611141fa802d016a070407b8027015e02c408485230a4a0b8435886cd02de25f418881b1244a1d8c0f7824f01c905be167808b016a070407b8027015e02c4084852305c21b3429281e50a060d24395897b12c21a0c7da82d70cc61ae2084c1e5005a008490583770a3e042492c8211260e16dc9268219057a1c9c4b489270d06299c1e8819a8213482c2e685c3249a042441588150e7a216c0b78925152626620b7c727245a249a084c1090e4e25a44c385630d0615e2084c98513321a1c08440e5a7c2483485740b181ca0b3c07b80af014a02d40e081c706ee022c905802707ea00b401080b10d42083c0e4889507ea0b3c05a80f7015e022c05281c1038e482c1bb802701ca02c4010802d0d42083c0e48f9c81cb02941fa82cf015e022c05a81c101ee071c9058089004e0814101816f0e4e261430588fe816302941fa82cf015e022c05a81c101ee071c9058089004e07941fd83f924b20d1407282090b6e02c492687270dc20864a1088ff1f460b0449c823b0f261efc7ab40e5a41600b401080e5041d07260e182e327c103961bb83f50abe4f8417193b6815f009c0168021015e03942e490cc81cb03dc0e080b5014a0b3c072852320560b6a072c0af004e079407b81c101160b3c01680211bca08440e485b92426262c49188ab11d61a2410c834107121a2c033823c815f03dc167845307f600b41fc85d505be44d4057927d0d2e0c72057c2cf0baa03dc16f85d1004e07940e08503016a0724394892312f6260c3478a930a3e132c3d7896512de201424784a4804f009c7c3802701ee070405a808b014a0b3c229802d01ca1c9c39081c724160b54057899c838f071c16740e5804e03dc0e080b5014a0b3c07281c78a461a747de82e081cb0b3c1fa808b241603dc1bb80b508a600b444981c3010e4f8416c8268804f03dc0e080b50116029416783fb07ea0fe40e3857101ca08a490583770112147c35281f313322494a10860b0dd63e8c47f8087004e39dc0f8925908a600b416e41f381ca071c2b88229016a070416780f706ee147c352808b24160fec1fc87270e42249c4ce8fa312760dd40f942dd85ba0cd413741f387ea39dc0f881f311de0d5c481422981ca03dc0e080b5059e148c114897b06231cac4c94229859e03dc07280b50382148c29281c707ea0c44395892506a207c40f9822911fe0d5e16e816927c10d46170844507ea39dc1e983751c2a24e49068206862306c416782e10d621b343b1867d244a247c4be890f0622239c0f882bf106d0c46912890f03621ac436687630cfa02942e18975043a170c4ba83410d72216442d882d0f5621bc7a7862f06ae23e2170c2e113021c844be42e18e561c8c4cd422991ce1cac47640e581ee070405a80a5059e0394291822920560b7c2ea88e70e4623c216fc0a5205602d40e0852301ee0b3c16dc9970e4625ea114c0e50d2202d40e08523038e03dc05282cf03d619cc37e41eb8d221abc1fa876320561b4c8df81f11cee0dd44998723127903960e380f7059e039449383410d1e08a447781f1132a16fc4c782190ac615e4415873d0f360c441e8823a81cb071c07b81c1016a0b3c07281eb059e02941fa80890dd6071c30580b505b623d4043888285b70fd40f88e7683d71a1c3948503124625ec26581f10a3e25bc5498965091e21343d740e581ee0b3c39481c1016a07ac491897b0a3e259407284dd115507ae0e3868701ee0b3c39481c10a0602d405283f501121b842ea88df11ce0bdc28f84cb11c62394356848f094a2004403873f0e7a15cc54941c781ee070405a808b014a0b3c16d81eb05be071c4c389210e5225cc28f84dd1152258a16fd20b24b217344c3872713090b6e1fd83f50a460adc9e282d792e61cac4c242b7838e) (ReplayFast.packedGroup 6 0xe341a59299289642841bc438d883a09e41a5837925310e0e04091d90a7a00aa1bcce3706ca352a1a5c2bb083a2f745f0822f1aad0b9617291b306950b961a582e51c890dde0a98b9285cb0cd42308219006a0b84233841d06ee0b941a88484863b15446ac42e5851617cc6dc865d00d60c74172437785c2119c20e823b1a9a121c0408467083a0fbc3f78f5f0fb23d9c8ec8d09246e391c318853d0f6d0d9604083ef0fde3d7c3ec8f671a1218c48c64237810200d40248467083a0fbc3f887ef0fe63d7c3ec8fe71ece4764684923700da08741d680f9046e1ef441a85a10ace49221afc5571c910c760108049083a1fbc3f98757063a3f9c22686470d9a01b4115835e85cb2f341728d4c86970b8419a8219006a10743ee88290efa167c3f7822b0696196c1b283751cba10bc95a85e309a2152c59343758516038a1b2c65b1ebe08ac2cf8e450516118c3278db91a9a3d9c18e828f0d9a0d7e7c882ec869720a43f78f5f0fe21f741f7835f0542040c6aa8e5d0696398a1afc8290fde3d7c3f887dd07de0a847218e471a9a0d2e0408f670c62492211dc2a10669086610c833505c243f411d431d80923d7c3ec9283272e3422155c06b055508ee5db8bb30576012420e88290fde3d7c1508d47243e476401987dd043a10743be9221069645ba10cc31d08c20cd415d82e11c2a0a1c01f8f89269a02ec12180831a9a00cc0678049083a0fbc41487dd0efa48843f8821906961cc411d85690e6a1e5218ec2e1066a0c7420e84671c2a0fbc7218e451f42391c15085e91a9a02044fd40e5807e0a2c2f2824f1382446c2c6820f1bca03921a9c4ed20b6152c56e434188c60a2c422824f190616342fb8340866b0d4c19a91b31c450d6e2c9885e86a70b8419a835323664c8c724835b1c8a20a43f88e311fca09dc9f6435b86b6391a1acc3d105990d462a88e48866b0d4c170835106b24c8c71580211c520d7c7168bbd17722efc22e841d00d608bc19a8d4886bf04440f7944c86b30b841a9835106b200cc70890570ef90d66170835300660d7c1a880650efa08ac1ac836506cf40b45f24365883a10bc95a84a11452057c709435f86a21df4414822b0fe23f941ac835f06ca4e2497e8e1286cb1df411590551c3d0d7e82a8e1c86b3415470d435186a2388c1ac835b8092107470a902d20b2464c6a643599c8620a43f88fe51c8a391c9c48e3086af155c0ec4353a3ca0b8418e8351806a4c8471143419f5e083218ec2e31c29039607285dc862347c482d42fd861a276a174c0210be611fc22f8dbf22850b861708e4f05d2385c01a8e3f0622106c7a992b50ae212842568e4d0a960bf4276850f102220343c7875d01e638ca155c0210082404c22e82ab08fe0c72188ce3f085e46cc95a8e4d094228a417ec15f1c6508be023846d006a08ba170c2e106820a2c0718e3e85c3394417482fd083638fc7a992f923ca15c47268e4f06220b849944311a3ca393c1a88e1685fb0ba470b82fd1c9e38fc8f1831106a309e47194341868238fc20d82e91c2e38948f28f53256a46cc72785710942393413a89571ca50d36010845d24fe40c427c84f7218e43c4259920486870a14071434185d2385c7128235006a0bf471f92271a9e00847128e4f1c2e09d45e8806b08ba478c188833588fe0cae15a85ff063b115c18cc45d008210bc3f28f530dae463a188d32d1ca20c06a0e848685fb479471f42e9a5fa38fa172c0bb054d0b8e2c68b7685c3155c72942df85f60bf439742dd8d460d4c18c42db89fe064216bc69f21250b5613582cf86e21f92079c27901db0c349aa8ba8800703cc00180ec857b47dc05f42b789f64682130c9e3135e0dfc4ed423d9f1a4382114c34d06862a7421b8af0844b0b94629421f804242b44da8f5484232ca49708b0c84131074781420580ba48a423e828f27aa1062101c427255107ce0f78e6903e309dc73b41ef84f22fc20f5cd2b1a5221a467a41c9809e04f20e3ccc31a52335c4528cac8347070c0d141c185d23f620d1c5230ac1066e1b8816a82df09dc10941618a0a1eea09ac21f06620ae2093c2811649044e1a28bec82130e2c57240f78b2642da07ac2830b310396112856c81c7116c8fd40bd88f616ca05ac30116a902c600f913a815f50042ef40a580663bca048c46b284d022e01a8d94805b053483e402b87de4e6a013c18104850086167808b004e02bc07a80e5004200ac01684d1016100b61678021005a009c072871d124e024407088ae812302bc16780f50042022c26e802a805b009c05780e50116246c07080e7114213644a0402b8226254c4a8871b1289008607280f5015e1abc013814b01160294167845308a2111401680210d2202f4015852901c6136404887630da602d42ea85c9042209bc07b82b703d6168a07bc91b01c2228205ac2db129902460d882db02dd00ae07b80bd0a3a02bc26e869101ca009c0a5808b014a0b3c228844507ea008401586fd0da6051c0488a17016a4f8405d819681ef157c05e40e3817a03940578027029611442228529123e136407088a6816b052c015845102860fd450b80b501c62464070889e81eb022c07b80f512a202bc013814b014a0b3c1fa81270e7103de057869125920cac7b040f5815e009c0a580a508a211141fa80f509b214bc07b810901123c6c285896481ef))) (q (ReplayFast.packedGroup 6 0x34c93680210072059c9a684fb04c6034c99b870506d6008c843857a887b013c2338243229e3d7c3f78351091105be71883d7087a39140b78e47096b10e49f68e48887b0f5c01c828520ca4d34121814b1416391a06fcbdb0485005e00b843d01bd107e0a58413874e05fa1dfc0ab01960efc7148111082638ac378841f08ba10cc91f90671ba64ad47088571094207bc25a851509732044406878f0eba3b5a25ac15f0221112e22e8e2902221bc42f48433247e419c95a8e110ae212840f793290c1a20e441e92530f16141c25a441f877e388a209d1d11c450efe1df80ab0196112c1f1835f0427132c252846d0156084c0398e3302de104c20d841f1ea5104e378846d090e104c3f84073807201cc20d8f53256a15c425084b902de1bc430a884125fd12e6236845d00d62f143f292bb09da152c5ca83710296051c95b814480e711b422e84870fe23f9425c816f0de201cc30a44b988da121c3f787d9081a14c435587f1207e013c90f829107de02043178bc109da152c4fd84b90bd617b40bf84a10a1a1bbc8954213837e393c96782130fe21fbc7af8f67051e4164218817f1ea612842b884dc8997129422e803900d639345ec8e371cba05bc265841b1ea64ad42b885930b1e12a43f28e1b2142185441c883d1ebe1e2c7b38ba9051e074c92a44cb9c6e11b424387f11fca10c47a9857121421852252c0ab1aa6352c6aa816f26321bc4209d03f1fca2ac430a843f0ae24814250854b0a190d7e72183d71c6211b472284130de21fc481f8fe5156210fc1af815f0a2112763788ab1087e057c17943e3893a132c1f18e511c66129472643e38996117405583e309b605bc22e803900d610cc91f9067256a15c42c7857f094213743a791d91ece21d40b6828f17c61f942548eb089bb3f949d9878900e238740af8ed689b7117471d81bf247e419c709857109a309d424144cb88ba02ac6a98d4b1aae35549c48277107a21043c587f72532106c91f9067256a351c2b884a102be12d65d480131b5d127624e8e42894b0fd4727449d815635347188e4707ea3912225c0ab0196112c8e884631c62195c88d8e1504e60a148348589061a0c6c561448f8fde416a225c0ab019647441eb8e43089638fa232c7f10fde01c47af80f100123aaa225ce4710ea3d7c3f78a211c910f5e0558d4c877f02ac065824307ae03a47128d4917b638a2074c3bf048602ac22584ef08a238cc0748e4e88a709dc378908488a3090c5ed84ef1a9603a46aa444b815638dc6a9845d048648fc8338e1b0b1e065c0b5831b0302054c1868a3a888b21c43f743fb8dda155c841929087af0f5c72183fb1c7d107e2b88ddf1ca50fee2338243180a38c472286f107f6104e1af848887f713bc3f8903f06be1442179c467090e1fc43f7903f05e614421fcc66d10390fde99680ab07da39447198e4d1c9e353c1fac43927110fb622e824301060fbc1f184ef07da0fd443a82950e9e1d5481f876b00561ea40df821318120b2421992b50942144c1bd910c87eb352c9cc8d5487db13bc71d8e6301d3055c13b80e887c7354c72f8e371cba09dc833857109050f5e05583bf01950f260ec83c194421bb42ab9082877f00e40b59064876f0efc7e982b8876730d4136432b9c6209cc70a42c58fc64482055c2a101560b1422e832b192d0e9e2508a28874311fc1a64383871200121bcc0212576404c22b432b80da02ac16280b700422d3c22e847f00d60caa1a5c2b506310b16055862d066903a63788431210902ae16280e91faa0d2c05580e9058a010420983791f163e4c0a58271008201ac2198383071b1bc4276908487072f14855437997b20b8603590aa858b03a41a5806d1996336417091b319a903a61a580ab265a01b471f8e231c8e333c1f785e9007201441bc8e4308c239ec07e90d71c62090c13882810296033c0418e15006e0c3427a93bb0fda483c3d087590ee603a4885919b02160dec0b68075058a02b21bcc03907de2f3403583792156090a1bcc5e926e620e45588e30869702ac036834b00823e2c89d828119ae387402881bf00821174219906700ee01e42e6931105f90d2e19a874d1c890cd60368cce85d301c43c4817a815701b405b8ccb19b202ac66b8ccf05c233545d7806d016e0b8466a8ccd04ee4a643f88fe523020b962b8928885c34b3c2f487f11fca2ac466640ab80da02dc8f28cce814f008401f8f9b212e07745bb80ab014e2e6401786db093a161216fc80d0eba000a11dc4b1063508c62fc8baa843300842f984631af2195c23f82e91b62169c605909b0cc101b619a834b00da0b8410c865b006a01241f7827d04620a8c76e81d3003e4d341218207010619342cf8d0917221f6a036c33506960b9410c82e1047601b211bc03500920fbc11b406d86f2010422e862f006a012420e83ef00da020413e8edd23760e0c82d82378fde0b7c3f782370fb21aac684438380d62f640cdc19b0fc90bb611b905a80db0de4020845d0cb600d4024841d1aa6352c378827920b61fc43f987c71fce01b413e82a31dba46ec115836302964e8c17643799a9a18bc20e8e4317962f1c11b93ab1c910a9e1ec801b08fe02ec32d82a701261124930434b85ca086419a82e108ce10741bc823b06964a643f887ef1ebe1f6491b8383236635321bcc2e504320cd4170841d0476) (q (ReplayFast.packedGroup 6 0x182c03681fb08c60a2c32c806b054e156423383ef23ca28ac652808109da460c3a7815b15f107ee03684670cba47941508a2b1a2633841cb81fb144234520fdcca516b62d7c231828b05761fc43f787890f8e3d7c7b389f1051e17e48a8914503fe056c01b862903f63aa21cbcca5009e2d6c5af846305160aec233884317d61fc43f781750f121f1c7af8f67051e056c01b85f922a245140ff862919fa07ee2b881d306c61b7c18681fb07460e5a305c2111f56182a153c28b054d182e03691e50b3b343c20e937f0b3917de18680028bbf1d346bd45a388c617e47be4599879e3b82108c21100da16642d145a5856a09a22ccc43523a2195c2f9806b0b3216942ef8d6f0222013c0ae813d0bcb16548e684b709c3128408584e08bbf01ac8e884350cae17cc2cc85a50bbe17dc0ae8273079e17922fbcc7b1af5179632b85e187ce422a2efc5591abe39dc0ae846e8b4b01ac21a86570be616648e88eb91b1a169477185dd82b211ba2d2c55d1e3d168e8f285a30ab216947348cef006a176608792b08b4b15648f285d90b4a056c61f8ca508de33f22ecca2b19c1173e26984c713fd169661591f104110846108806d00d616942ec8467081d09268e88c730072118c21a80b700a241d407e807704924dbc2e78ee68bb3474478e8eb91d1217646c68875052a1d543d492d11dc517668e88c670072118c21a80b700a241d407e807704924dbc77185cfa35a16ce1e7830d21aa274a2d2d1d10fe21fbc7af85a50b661d348c18d6e8b673d7c3e3803923a2173c3a685b3254a41940a58d930f8e0f546bd85d784e60c34376839c8ba735ec69d84ef0782364a2d9c5b31b21173e8e88e8d254a1d346af45c59af60f9c1398acc8b673d9c147828520ca3b9c0ff814b079e09cc1b1935c8b4b1fbc7af8f1d1d7221d43a68d8c842301b48f285a30ab20844615915b1a25084603691e50b461fcc7f3821113f233ba108c06d04221fc481f84630bf20a1431486df02b621aa108c7f70ffe01b42ac8211083a344c68a83d50e161cb43768ea884231fcc7f387f70ffe156423185a50412344c68a83d50bf20a142b0870b04221cb42e591e88b4b1fcc7f3930d19c1168e75c8e891a1e10741048fe70fe616769df8f1e8b3311fc9308585807202dc02d415182ba054465c457b84564a822bcc6e50a2115de0418f7e8adb09cc1e7815920a5158e186828f072a0d8c14281fe8a3f26c443989aa81a717a4040846707de27ea010c02101a514760108dbc8a2f008461145158042145a07fc02101fd041e01081068a1700845cc44cb804235e2259c0212005115e010915888a30084818444b80421b3a100c021040111160108456805f008401743f78aa239821f6c9fd0fe10f8e3f792ce87af4f9441d8a20849b0a3c0e6424b849a00ec9e48335004a092c847435f8a96398219ac25723a90bce96a9416847f095c28540738bf2441a036c073047e3f5403641298f122ea2055c31b13a901b60398129047e010473d82431f26052c055806d193a2ebc2368445090d08fe71f807308c204a419a90d702964b5c12183d70477013c109c0cf02df42448a7407382520d7c898807281d310c40bf807d84762752039c0731c4a0d7c0b7807d01d208fc109407d80e638941af816f047e0f8c1fb407382520d7c7c9814b1f1609c422e82f302de00e4055806b07da08fc03e8281089601cc5df81111c221bc421990671ba64ad42b8858f173a12843a785150fca12a47b3881102d60dc4147878f20ba074c5d4444b86be05bc71484cb01d101ce039845080fb08fc094835f1f26052c7c5827108ba05bc72e81bf086648fc83392b51c3a15c42c784a1061a0c6c276854b0a1e275c40884d30f1e01f4115800487db0bcc1af808102de12cc1f6844b1c590fb6259860506be0bcc236816f01560fb2259c16f007204a489d835f05e611b40b780ab1c560fb61f183ec86bf12cc094816f182e0d7a286c70125b912ce094816f06be0bcc71f80391dd6390c027806b179a38c47228e470de2095c13e92191dee05ac259841b0a173ddc03c807d053e4afa259c4492596487c3f8828f1fca413c9c282791c291296a249298877f4e4c77b435f9c4608fc1af42f382520f5c89883d70156352425283d723a205ba11fc16f007204a489d416f825202ac0368c9d19a2335466791311f26052c9858cd7199a332c0b7841b033713b4229416f8de2416c17987f1087e3f94558412983361184036816f018a33441f780ab193a013c6668129199e010413e91bb1f420a8c2ff934d029633241218037019e13d450c412d8966163c902412983361184036816f018a33440558c9d009e020415d8cd9077e01045d7827d23764d340a58243019e480466b9299243e1fc43f7829705323f94038876b0f121f1c0158f5f21fa04b4664812904f20c341ca93ed047e05ea0cdc16f018a01b466a8b4f00d6142c66b8ccf08ba01042868cd904fa3b740cd91ba8a1b333c66686f10bd243f466482790c2221043fb8a2119b5142e0b78103077f05bc062833482df05bc05583bf01963f547114507852a487a0b7c3bf0156032c7ea816e8a0b1bac2a890110c29137643889e489b715443629019091105be0b78e3e887b0c6c7c391ab095e13a20b7c021077e02ac065803900d605bc1eb8bcd087a059c27d934d04c6) (ReplayFast.packedGroup 6 0x2f3c99f8dc6849309241bc91b31a2600e415080b7179e014421a8ebd00ee37dc0858ee7079e00b2124c24926460bac8d9861c85d746cc75e4249a3663a320f3c0f300da09240f3868f08c2177c34b868b05d63bdc34942eb852a21d43aa87a925a206fa0f6d1b31be9079e079824900da0bac35281e700d63eac145809908c246cc32e8b610bf2168c314857d090242e20f3c06d0b9e46cc14286c100723b949a6814b0ada079c0ec8dd50aba2e8c0b88a6883cf0a5443a87550f524b4416482cb1bc207b40f386e28d83179414a88750eaa33f435cc7a925a1173e8d98d131f5646cc01c8ee70b9e0a14832934d029637dc7928ba302e2157486046a5a36633847468fab007239a414a88751cee1d541e787a9059209c4772934d0296371c04d855d1d1d0bae124806d05d61a5e01a841d11450bae20e804f23660bac747469180e2022a124c24900da177c34482a10d221a2c7ea80b7011210d483a81bf05fb4b5417e46918d2610740248691037d1a4e8d98eba8d23485c3a285c48d1f46cc79044b9a3663aec97184b88d1746cc6884689a366363a31fc10f0aa64ac22efd1b31d15171611a92a08adb16640ec83d30221122e7d5920119490926036868f00da154c036863f050a17e4230806b0916106c97c824901fa1a442408b850c5649d4285424988364be431f828508ce01b40358249194a345438582a127c2506c2f283e71d5232ec0ac827302ce293a245c28508c2122c7d58fd5086a03f42ef8d6f1b260f4c2e2448b850a01ac124848b05421a2a245c2850bf211842f2848b0fe21fdc3e387ff0b320f9c2b686df0c5218ac2c585890b9633f418d830d15d9092634482488c7f01b420e80490c7e1a4c34ac55309711a4e024841d05d607622b6d38f0ada01ba348c28508c203f477284810a36142a347d1b31abe3a3c3a68ce1083a012417543e1a1aa0f82345d1b319491a261bc8a971a2518fe20e80490542481c7f387f3277e47946c945e5a36633ba124c3790b9e46cc1248d128b9f479475e44b9a546485a1bcccaf1faa3642175d20723e24efa0fdd447012107262f281c8829347647b3816d051e3f2c0a440f383f603ca170c7f11fca18fa079c06d18f60b841bc82eb01e6173c22e806d08ce10cc83392b50ae21a2495a84a108ba156477b811103de057425c942e8d1312842b88559091209d43f8868582b64c7a2e7c45d00da156423385cf0d0a3bdc6ad4685974a3572170c37900da0bac0798c7b05c11a0e13c86818de2156420787f1207e3f9488f467fa16601b2170c4670cfe1a041708d7b286e3dc2170c2a1182602dc01c82e08d031a0423383ef1ade34ec0628257268e301c6c8468188ce0fbc05b82a100a237549a38ffb1d7919fe2338ba51af6156423384890fde2e9415d80b70cfe13b4317939524a519fe02880b71ff63b9a33ec039016e014483c9029051e05b416390e9035119ce95a864f894219060ad8a4886f301b463d82eb01e60de4305845d00da15642e786411dee35da320c64100d9173e21992b508ba419c01c80b700a241d403b85bd0b9d190621992b509421174833857108ce103c3f880710f1203b40df460b88ba359c21990670c164ad21bcc2eb01e60de46c782a11d750de60368467081e1fdc3d48379086a363c83a822b258206fa1bcc06b04e20de422183b1886a00e46c78c6f24890de607e8d8e85d701b463d837883c3095c027806b243e0a3c135826905d60ec401281e118b503b601b827301d90de61bc80f28c4f0f5437a437980da0de4313864108ba10cc83392b51dee193c3058d748c9f1174036906708664ad4305827508ba419c2b892cd0fe23f9430a90a31b01182e01c80b700a2182a320cd8d05423ae477192cd0fee1ea4950822b26d9189e01c8d65016e0144744845d0866419c95a860ba0ea01dc2de85cd098e28244fb840b14010de601c8da5016e014478d845d0866419c95a907500ee17342698553140903ce079834598f601b216ad18323963dc2155c5ff04fa0a8c16a4211868a3db408940f380da08442ac8a2b06f2189c079915b0fe23f94155860b0c82328c323c279270d19067f282a10c7f07bc9c381108c1701b42ac860b22b50aae2338c9f054218fc66e40f380821174036855908ce0aac32086730fe2210c20d92b5080612842b8864f0c8e13b40ad80370a1e2044406878f0eba03cc651467380d640fc32786431ee2328a321c5ff08ba11fc32146638de2409a327ccf9054232ba320c06d08ce2e94651806d0c82191e22e806b08fe17fc321c2b526ee0c64228464188ce2e9468342ab993e2d4c675864105563372320c4670c7f2e9466f4627994a01b431382a119dd189e233861f974a33f21bcc06d042228ac6888cad00da156403583791a5e456c3f8903f02b6189c20d861e8c4f056c1d3c42f074e4ad21bcc04108ba2dcc23f862708364ad420184a106f22eec66146278ab2119c24287f1207e056c5d0461fa3464ad21a5c47f0696114230ec2a11b2108460368c7b042103b60ac80ec8563107415846178c2e1074a214617809e4b6a108c06d0422185c50f82a11955185e0368a1f19ea32ac6878d29259a1fc43b5804108ba01b4035860b1a5611fc5b7842f08060de49c1460b8fe23f9413a91e32301084650f8ce683f708447d581fa872f1bb453041fb8422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378424ecfe50939043637a845d00821bf4027850707de00cc9918b9b173e373c414921f244e48843ee87ef09da148414882930472043437fc5eb10651bf62338cb5198609d424387f1091a331a37accbb2646371a2f8c40903c244f437945679ebe1f647b385310522159c2d088310be10fee0df83fb1e451bce8f283108ddf11744d146e783ba08c2371c5f9050a2eaa0b7c04f02dd1ab635681108dc349e488546ad861a10d497d93688613030c89d42fba1b2407c65241d5985e119c01a911d046a3dbc3a187410fd20bec0eb81d50f123d7c3ec80051ece48dc684830905261ab407c88328db310240794311881207841a980b903121b6402483110dc2375408884ef02ae0f22370d2990fe21fcc3b58fe7242e371c73b82850bf202c4277815720be442a188c6e1062230fc75e46e1987e3a32188c31104111b660c48cbb19fa057c2778c3f1a261b3e1e08d148d9b0a142fc80b11fed1a9614285f901622eaa1a9c353194a35bc9918d5e86a70a14352835306cb0d9494c435386a61b3473b4353850a0204231846707de1b34746865702be0d4a366c0810d83119c11b84868d4b33bc35290bf1a251a96040846308ce0fbc32b854b09da416c3f88cfd02be2be234bcf8f01960fe61468f8f014e17e40ee83f88d2b09d413981be8d230a8c76e82070c991a3e82c8df68d174eac0ec4689883a343a2e7c63f0b9e3a2231fd3231a1d12367f2848d0e7640ba30ec6f127a62ac230bc0810bd2119c1f788750e9e3d7c7f287ef271212240b0938519fa09c4061922a8bc3030c1f845b5a89616d41eb8c648b6b512c39c8f1e8b3b3a342c0d3932085138e20e92990fde3d7c7ff8eb8892f107494c87ef1ebe21d46c7435b807e09ec87c835a84f700fc230846700da1674143824f133e3e249a685e103ba43fc82885910b024c446f28317064e0c9419180630b6a00bc08080d70ce2125c852827b051e0b647b385e31ebe106c3f7940309c51786230899f1b2250c465245d98cba03922cec2b100d90efe20e8ca4868320a467742b1807e0a049a68467143e0ac2177cd111df237d2173ca1f19f9078607981e105de01b41df8fa105ce48fc1b342e785de01b41738341205a35ba1a0c467174a0d022bbd0e50aed0d068168d7a85df01b4173834125fa00fc03585cf083a319c68782530b3a3ae406282ef055217622ced059051e3d9c3aa87a90b39176621a92c68b9f013c945921e86834bf41a0459da13e3b8a1a0d02d1b190b9e036834105ce0efe2338a1126390bbe12982870cb603141774341a5fa40b488d8d8e85cf4bf488d8f1a83c303cc2e781e10681092e2ec83e9285d078603692fd0bc207842ac824b254a456c3f887ef207e3f947af8f67051e0b9c12983bf201615c42ec811085cf1564173824f201615c48bf85d900dd0b9e50f8cee849717840f0846705ce16cc1258ebc85cf013c8628d1283c3178401f8f1d0b3a319c30b8eb9050e03147c4844903c2106c173461790ea3d7c3f780911e3d17866c68d910bc2092c2338d6f0bcb2e946bd45e18ab2456c3f98fe713f232921a0c5cf01e64bf42f085e500da0d047908d111b1e4a9475d824b850e031412545e59e360d0645a83408bc301b402490c5083a019403683410c2e36921a0cf8f0682032a2e7c0f300da17842f292fd0ab228ac2e7915b0fe240fc7b8937119f9173e15084670b9d179697e85e10bca0b8c9b88d108bcb28ac03645e1a5fa01b450f93711a1d17663788c770cc5173e75e85b3974a3b9a2c2c46308ba3c6a0f3c47f08a104661868afa81e703cc08c81e68abb02dc64b411980da31ec08c42b199fa32ec24585e4823301b410c806b0562119c2ae91b308c204641508ef7194904662a991b303de0c0424481190fe21fe43e3877f0b0a35ec0ac830d079e41b41ca816d06c64cda2c2cbcf19fa0564186943c860346cc2f28c13060235ba08cc553236612243f8876b0a3204622aec0350c7d122e2a9848907b341cc9b042b180d646cc6af8bf308fe154c8e78ce10066176210cc06d04320ac48d9804f23061d3c3a887530ed63f9c820851913ea07b434592d7018a3aec791817926920de60ac81be85630ac48d991830e9e1d4c3b5904106f23eac84a851919750de60bc855307b200e41bc8d1487b315b41d8cedb03550de62f2934902b233f210cc06b04320de41d883d9054e122a1d8c6890d1611fc7ea83b087b301b403591b305d6195c6b78d7b04e60f3c0ac85e086f301b410c806b083a01241bc855d0d120f649038d050e8606fc34881ec8abb0a9c84a91e509733be469d43798092107403682190972012420e806d00d646cc17586951add0c0621a8584843301ac8d985df1abe2fcc10c42eb8be6195c10c847f24c107ee20d91e083cf079c079806d18f607ea124c279061a056452641fb80da09242f4943103f646cc23383ef05d64cfc01c83011ade34ec0628e7a86030a845e78dd485d717941508ca483f701b412482eb08ce09d40fd804125f212b494b841b0ae20c020fdc06d04920baca1885e908ce0fbc035933f04ea17a4230811909f607ec6528b8500724b3424087f1088a3f947fe84a706f107ee0b384611ef233f40fd8d1486f312bc83141199a7632ec5d380b70072014421a8077023246ac6f085b322250bae2f4846707de46cc6af943119c2) (ReplayFast.packedGroup 6 0x102403680e9031e3e54018869317ae3e5486c9198831f1024036803101d2063c0889203037d063e074840900da05a4230818f169600c475d80e900620a146b781d781724a1a0c7c153047500c60c7803101d21024079923f05762f94816835a831f03a40eb8467031e121c3fb87a9006207b41738de101d2075c23089e7031e119c24387f70f521024018806d213e0a3c0eb8d3b009e141c34742e78062119c24387f10ed6102428c806c83db102403682e706b64a2c84f418f831e46cc074418f831e075c0f6806500621024177806c83db0194018806b05761a5a0c7c0e903da075c0c781271be9063e074818f03db50cc0ebc409006203ca0c7c0e90062063c36c806b08c20a040eb83f901fa34420ebc1271b1d063e018840900da2e8c9a0874e806303a48d9803081eb1aac01b872f0e6e075c2d088350f7a0c2c1198005059a15c41a38d87080d00c6074816921b2118401890430de900c601880f52646063a07ac08308ce00c424387ef01d243641f780f5194a407c05c801b1ff613d49288d1281eb119c24387ef1ebe013c8a7403181d203d40f680e907f603d46fa80e902d245c407a84610ad241941428031003e02541188dc70172195c11a8d3b0a6637da2b4c0e901ea436465d420982a605ba07ac0e902d2118407a9043008211841fd80cf037e054c2b482090bbd15a60a980cf17ae43640b78cac87f72f5c86c82bb23310ba6346857481eb03a40b48461208603a40b482e901ea02e404481bf02a626ba07ac2e901d243642338d111b1e3a2c01980f485d303a48d280e902d24364832803105d2357c9908ca485d303a4142816920ca007c2fc90ca81eb08d451b40e98812078407480f505d2030c7c580ab07f60a046e643fb81ea0ba40618f8b050202ac07a82e901d2033c5c7814b02de50b46b240e981ea0ba406180ab03ca0fec0748de687f7033c07a82e901862e3c0a580ab07f605bca168d8087f7079407442e981ea0e9407a80ab05d2376c660932325fa3732174c0ab01ea0ba41fd8569031f00cc02480cf01060fbc0c7456988ce33d46738281090e3e2c3f780b91ebe32ac7b38875051e416469543fb8c0a07941fd93230222054c11d807c894b10bc76a94451ea50fee01b80cf08ce340c0a9830d090e1fc4038943b01e10ba607a83a501ea02ac17491e51c150fb605c8f8e85d302ac1748d291da6033c07a804108ba02ac0df815304124bf474f42e9a3ca03d2104c235041209cc17440f58812078423380ab1be603d410d84870fde033c1f78ee302a60fb46c6862d26ca3c721f6c16f1be5086e061803922763c6a07ac0ab1a1e03d410d80c70812035c744827d0c0a3b8c1868279138a16d496a8c071e39086e0558d0f006601246f98083019e0fbc75c863f031f20a43f887ef0fba1cc42b4821b07de1e0441a93bd0b4103d60558f1b0b0a03d406380739dd6007c145807281eb02ac6f98083019e03d40938e8881eb3ae401990db046a08240e98749154a1ea41478ee304e60b1a055c40903c203d41d280aa81eb10240f080f501561024063818f1bea09f406b8dc7053b15dc6f0418f815603d4204818f01af031c7c48449050e00fc15081dd2202207414e86710cce217c12790511fd60c5c193825501ae172c017900100c5063e8768155019e13bc1f7818f009200cc13e82a107da0fec6c884a51b1d0fee1f784ef019e05541f680c702aa13bc1fd84a51dce3a342bbc2790de20c34209c9c510e627320c7c155019e13bc15d8ae907de33846888b61006e1294689818f194a013c13e83ed854617fc50c417b86c607fa07ac0ab0516118c20481e1018e4b0a055c0ab0812078407a812702f6033c0aa92fd09de119c1f78ebb094a491c75e8cef009240b42ff887f1add05ee97e8dd481eb05ec07a92fd08ce37d424387f11fca104c69d804f07d9104e8168df7271237821f6c507243e0a3c34740f59f1e030c05c80f5197634ec88d80490a0e37da0bdc46707de49dc3b58576821b156403640b3806e057c139830d219e09cc186817a815710240f0810d0de602cc06183ed08ba044420980ab1b850fb606186ad1cd102ce05987091b86377465b83ed1a6e02e47c98111029601f21f6c08101a61b0203ec42f256a12c4186831b00fa297405c80871aee09e455e40b387de39a475d8cef1baa129475e86fd1ade02e423f82b50166416c0b683ec8dfb0fbc2528c0d182208ba379c10d0812078437991d10df903a618680e88dfb119c7348dd50dfa4ebc6b746fd87de013c01b85f18bf20a14627410d8812078408685f10e4e1c5406186fd08ba50b469a80ab1a711c5637a845d00821cec05c809304e2325c38a8cb51b9e3714a268dd08e2b1c549918cb88e7734d49918c9a8e4f17c4086840903c21bcc8e886fda75e34ea2f8c10d081207842f887090df9104e0aa84128e2b0c3403e4713863612c4350920480fb10bc03e92b48e1305541d346fd88ce1bf49d7815509de363c6bd84870de21fc481f85110aae364a37ec3ef0dfa33847458d5f094a02e43ee8e8d0b3e17fc23f8ffb056a195401290ae8dfb119c243841f07de1fc43f9876b1fce181c886820902da0d8c6888849094a344a20fd32319490ba618682e90e85043620481e117b617c408686fd083e2e3a055d06708660c342c780aa8dfb119c6fa84870fe2)) (q (ReplayFast.packedGroup 6 0x16dc2e487610eb21d744ec89dd0f523d6c3db880d221a18c428986c7059105062c58cac816b4ad42508f530ae2119c1f7814103aa02d466e8ca1196e055406781111b5e190c67c41d59ea615c422e822f1bbe07544d1821d26ce331a0eacc9b03aa328a0a0c1891942062465180f989da0502066c07d08364ad47a9840903c2107423380f9137603342c58bdb1985033602781630199063e2c58cf6819b3c04250869f08ba010414281bf16e633a40af92bb0fca00dc18684a904c6455492a80cd051e03c49af809e81f303e403e841d031e2f6c65b418f81f2063c03e422f83de09dc66f421d9a0e33140eac4ef0281063e20d841d09da05045ed8cb88283057c22940f980fa106c20481e102c63c041388f530ae2119c6ef816300de3c0413880f582be0e32069c07d006210240f08163238101f603e80d3006210240f0818901ea03646c640f5806210240f0818900fa034c07a8cab14ca363207ac0d3006210240f0818900fa35d4991807d01a600c42048d650312078203ec0f501f201f4069840903c200c40b1916b0312363c0188189018e058c6bd827902be47d207cc07d01a600c420481e1031203e45fa8d8f006210240f0816301862fd40c48d7b0de2418207cc0f5006210240f0818900fa034c20f8d6e81eb00c420481e1031201f40698d5e81b3058c0638f9280fb034c20481e100fa00c453281630312010406c90651959036601880d30812078403e80d902c63e4c06381890082419401a93211aed03660b18189008241946b3407d8062058c780827114ca0624020845d08ce01f424387f1091a32c203ec031031229940b18f0104e2036401881631f26031c99186050222057c03e40d98082117464f88290fe212346b540d3881207840698031009e058c063827d2436023c224801f2369034e0c780f501b203e40a080d309c63b52069c0d31d79050675c862f0102050473440f981b203d40c7803102c63c0413880f9094a07541b28081028107560698e7281f3036407a862f01f23094610822f1cdd03e63178303010203e40a0c2370d1503e6020845d00622fa43f284ff20b61fbc7af80dd86e2052206cc0f5031e20a43f787d9081a3d7c8ec80f90fba1aac027921f05260a443f98fe70a0e4c8c1f780d917f600cc92e853d0a4208e437f40d990521fbc3ee804f243e0a443f98fe70fe24c8c283808107de49242f585a1105e1cd401980dd24421cc406c8a2881eb063c018816301ea05045328f0119ba33d413881d519f20b8494c41d588ce18bc1ab84850fe21fbc7af87d91ece476429883ad043a0a6c3cf811110621bc40af886f173905060c78eb90062058c73481110de20c340af8cef0186147a07ac18f0062013c28380f50282299469581d51a0d050607a804f031e141c78e804f0a0e075477340f5831e00c41228a6501ea339c0ea8cde81eb00c40b182451e0209c4532804108ba119c0c784870fde3d7c8ec816d02821f6420680f90a621fdc3d487f10f1201c43fc804f243e0a4c148850701020fbc1768b6f05ce03d2176c03102c63c041388a650082117423384870fde3d7c8ec816d02821f64298840d01f21fdc3d487f10f1201c43fc804f243e0a4c148850701020fbc0ea80f516b20b9e06691550fc9091623384870fde3d7c8ec816d00620b9c2e780390186091421d42e7831e0b9c01c81d519f90b9e0c785ff0062119c24387ef1ebe47640b681410fb214c42cf804f243e0a3c0b181d5187a33f45e180c30886111c21d8655030e052401183bd210e40da0eac467090e12743f8418f83aa00c40b1818f05da0b9c8bb8ed306ca3b62173c2e7009e02042838ea50d823d12176c18f05da0c2c75d42ed831e075404c82ed092e3c82176c18f00ca0bb4617831085db063c03281d50062058c04c9065003e2a941478f670ea23f9c88e83531d41063e0ea803102c6063c0208a6505de013c8bb85071a5d0b9e018816322ed0756317803102c60b9c1a080411e0209c483281bf03aa3b4c6168c2905da39c20eac3471d3e478c0ea434782be0e9a1a0c2e70062058c1a083471e3618bc6368c6905da3a2a1a3c06520ca007c552828f1ece1d447f3911d06230c4474443419d760b9c185ceb900ca0c42173c03102c6063c0208a6505ce0bbe8328cf685cf00c40c78a65008218bc0b1808108ce0fbc83281bf1a52057c2a5905b09da1fc43f787b7207e15e42b3418f831e111c2318d110062058c23384870fde3d7c8ec816d02860916011912e831f00c45e18d110622343a095cbd701e500c62048245007e03a417390df006201941ad82451f420b9a018c245007e03a4230840900623e2486f818e806304ac0188cb7025600c4122923f1ba9091612282e7806204ac07491b31ba909160748461081203cc0b48b4a82570fac095420983421b620c7c0c51f420d6a095c0e908c210240368169169603a48d980e9081201b486c812b010600c40c784f507de3af4122834083db17ec7e6418f8062063c074840900da11844d18d6e831f033c0188209022104ae095818f03421024079943301d104ae074818f03421024079846103da267c7c480c502560b9c77c8cac825711840d0840901e63e240628b5102960a1c5d181710e9e1dac067812b06c63b741ad42e7881206842ec80f283db063c0d0840901e600c40938eba831f) (q (ReplayFast.packedGroup 6 0x11840b49043010a10740698d110812035c37a80cf02de054c75440d7883a034c031846119c209d42af81690812516c5b0846709f606cc296869b094e1b7c06b848901d3154468a40d78fe21fbc7f28f5f0c2a05242b883710cf6169c8b240d388364be4031408580c600c406980f1010a2f3c0958d6e810b03a4031808517ae102403680d700c60d6c10440d78062018c06b80f108124364036811102b2059c01c8c1d04e24b5c2b6814481af035c074c0310812062c03680e90411062e06980f1006206246b740f180c600c40b380f121b2118482186d881e3018c018816708c2410c0958031081203c40c480f28257018c018816708c2410c2048063025602147ea8062828b43640b3843514a103c6069841f1abd035e031803102ce3e4c27d846101ae079c06540d780c64c4c01840d38812018c018809901ae0504031803102ce035c91e80630062059c06b9171081203cc0698063006213ec23080d70be611140788a6b02ce0a1483292871fea007c3829305037619142d18c132281050627d84810a1503c6031803102ce035c91e814101ae00c4031804f08ce02640b38461050a03c406580948283035c018806302ce45da078c16721b245c41428ff50e0a05b404e87511ebe3f9c3f793e91a2a485c747408580c600c40b384fb0109035e03184610062059c82180d681d34d4c03140d780c600c40b384fb08ce013c24387ef1ebe02740b68145081203cc230855f277214a2069c0630062059c27d8099010b3e4c82380ca80fb07747cd909702720dac01780550571018e042806300fa10240f0924708364094344408580fa1024074808503c202ae06381630f9d021620481e101d206240b1806300fa02148e08d8c810b03a40b1807d0bc2018c0428d0f1d72138c2e78f1c810b03a40b191c100f9018e20481e100c6491c03e406380c601f420481e10812031c3e7816301ad018e20481e101a6021403e80ab00c610741df83ed1a2102ae069808500fa02ac20e8d1122e203560b18126815701f40558163009e119c2c0828f013e3d7c24740d388120784031808503a9018e042807d0156058c0c490430b02112484c83b900c63afc15c9051201602d619293a480c7058c821844921320dc422381870b0207740c480b5007e10241578063005e03542c09043089242641dc8a63170a08540ef8f7b250102d60278163243e0a3c2c04097818a3e22042c07d204a106c069407d881201f420e81e1010a025c687821b010a025c03e840903c2107468780c326d23c7c74486051dc64b5439c850c812f01f420481e1083a021404b80b5171e052c53291d11c1608ec07840b5a3ca34a204bc40903c20e94204807d083607840428f530082025c0618f8b04e22e3c0a58a65256a1a7c18d845d08ce50b405a811d225e4da40a093e3008a0884029822b04b20c340888d81189a312c85e81cd0fca4dec1b68a1a8283030c0a09368816b373411d8d64812f01f4042841d19ce340c0f7808500fa107420d8f530ae2119c2828d2c810b102403e81e1083a02141d2809721da031c64c8d10812f43b4063841d08123384754830d04f21bc413e8412810b10240f080b5031607440c58085016a102403e81e1083a33846778d11077e118c05c81891d5209cc18682850bf2025c4e2418b810a02d4204807d03c2106c0c5821d018600e43028c5726d235ec96a8222843b4ebc6af418b883a33bc1df81890dea055407c8cfc810b02d4204807d03c2062c04281d1818600e489d80c3037e3a2c04482fd26d1021620e8d1108c61074677840919c2013c23383ef1d5209cc0af830d050a17e404289a9138a058c04bc31b0cce2eb2042c46319c200dc04c82850bf2025c00f8085260a09b452683b9062a0c6c19286a120d20ae204bc28508c6025c2f881631975062e02780b508120784233821d0072030c0c5912f00460764374855709121fc43f7903f1ebe02740b6843b1baa0554925418b816a08740f8840900fa0784061936925aa106c20e818b03a107c60f781f083a34da4115811d27c6013c040846707de19e40e6828f045e13bc0e8836304de408c2f387b910822ac477341d182aa443416287710ede05b43d487f5059a0744244422f8c0a371c6f082238de214320c5c0c326d209648978053023a0c3c01c8163178610ec91586170886111c224818b264a051c08d822304be1ac432a8c72843b02d403e81d588123aa40c7c15f01f31bc4066c4ed0a96420c96740b5819a03e405a80f1881201f40f080c31f1609c422e91730296299420d92b509423d4c2b8858b037e182ca168037061a03c46a141418b9a276a07cc40900fa078405a80cd01f2106c7a98a650b162f6c6ee40f1819e4424078822b0ec21e3c00240f980fa106c20481e1016a03340618f8b04e23d4c22e8a650082162c5ed89bb1762046c08e91090fca4dec1b693e3045609bc33c82b31c1d033603e841b256a3d4c34f840903c202d418d80cd08ba45cc08886f101863e2c30282710296299420d80f909de421207cc1110a1a370a066c07d0812078405a841b08ce030c7c582711ea615c46ef80f900dd02d603e841b256a12847a9869f08ba010420481e1083a119c1f780cd016a063c0a080b906363e2c7c982710296062405c81a1134644ec6978ce9037e330c01b830d010613bc06789db01e2) (ReplayFast.packedGroup 6 0xd060e484630a963ad4142827320d236e42c486df06820c6c036815f061a4abc4e281c3158108ee0e4824504760dd4785423b8476118c1458db30dbe07241228c3f065a0dd41a08a2300d90d060ae886b10123d7c7418d88865b479476f431780ba28f42648418848b195c1228463229a0c5c01286e2862f11ec2d5866108321b5c28043119f163c040b180ca848b195c231914d09fe11ec2f992610c0a26ec27e8244861f0f442a8901a861712dc2a042478882017c1234309896e106c068430782be5022123d189048e1afc4df430388da3d7c3f5865124d10c060ab887085fb155c68f417b8e9a48d40bd42f18ff21dfc3f781790aa621c40d58de1079e37520bdc17b05e10bee0cc8fe885e307248e88f0882f747440e48d8900723eac89e806d039211b40bd8e6b02f2154c832814b1cf241b4820934282f7118c89e82851b7200e4832814b1f5647440e4806d0dbe3ad414281790aa63b7c13983cf20da1de43bb87c71ebe0e64934828f02f50bbe23684dc85db00f421884a91d5d0b9e15483dd05e107863f8903f03c1081e15a88211ff6081c81c42af88c60a14157816301290abe23186a483a7057c1e886ed1bf61f342eb41c98392074a153d095055d074e0e982bb058a0a9c01583751b1508be690815b19a5072602781d306ea3eac01581c905ce08bc78942e783a645ac0b1823a8393118c0e9828b1b66196488b909503910b860ac82a38aaa4cc211dc659054609fc3488edd040e40f45bd823b22490b161968ae8855f117c32c915104fe36cc0e4cedd03920a8c11dc6cb2601074e88d81d2844350243e684de83a7074c015845f0476088427d84cb17162e24162845f09f6132c0b38d631ae62fd496b8ee51aa2006418683cf02b20a6c9498a5a8537117c18d86a30df214ba110c23b0056088461f8d72844308ec110802b187e0a6c6548d511a7e368c08783d500590a6e0b486570525088611d802b003243643a68d511ac634fc0cb817304e6088211dc02b013208ec157829b183e19dc162c28502ce117c04a80cb0abe461a157c02b0476013c04c8dd9229e1d3c3b582af0cae0ac622f8285052608c40b480cb01610abe86c85191c4d08ee22f823b01320abc0b382b1019645b2158c6570056157c00c816714d60a142d191410d5e1ac45fc8c8b04e62b6a157c23b053700e497442918aaa177211dc09908be17cc32b8291047609c46dc86f7052643ec5d6423b8132195c11d81690527117c1429065003e08c2148c02b21b20a4400c82731c32372c74e814f0aaa11ba148c09921b208ee0cb802b004e088610d83e7050a29fa013c179004d074e01581d306863c4a0e9c1d30056088411d91e51d6d08ee015823b050a038c5ed8df08477446c0278657005608ec1488163050a168c2c480190636057c9574291a3ca08ba13dcaa504df007c832422183a600e4184802b0442474402784731be246547204221a3a200ac5fa801902be3adc1108e4084b30f542ad81aa83a700ac88d825904f609bc231802b07de08ec01b91e51a1a37c475b80490106033c11a81d30e8601a408789a31c81074e01b85f30e62074c14285a484f700ac8e8862d1b150966015825904df47946c5425988c6195c2f9802b08fe132c93084fd09fe479463082459fa2168a11dc02b23ca3a1a11cc181058908de2318073a2d6031c0b18072845f343437d8e4084470c1c1ce42218a9e11ba10ec9a726de26aa10dc0190ada4234713421988c603f210ac58d1ff1083e2a88d9284131bb40df41e18a964f5a0edc4ef275107567e4821f0c95074622d906683930a8c7778edc832b013c0d081c88317196c15d830304ae00f4a008c0282df15c488a4149a4924c620a2c54b00c504ae78e8fcf1e4903ce7f2903f0de22ac40af819481bb3d7c1f140d38aa20762042cf5f0061018e2a88f1e806313fc06e402b8812018c230802b0062021401f8f8921be03147d0827a810b1024069808481e3118406bcf812375034e031840902d203ca042c0f30056438c03140318056018c0208085050e4d345d78030810b018c01584091f2a03ca015c08501a600ac20d841d19de102403190d901e6094c83a80f10256035a078c0850056034c2048063083a33bc86c806d0222056433b830101ae059c11d8dd481af00ac06980850812018c20e8cef21b203c2015c063081200ac86c80f301ae11849a989e7023104ae0b3811983ba0a0401c8253041e41442c8831703b60c8c15c93c1214a4132078d2ad01e500ae06980d7010a107403184091a2603c401f835b05f605a42af9171183a3444138802a81e3021420e80d701a6344c204806319c203cc0788d111a2a04648d283be8233102414a88750eaa1ea43628ea881e3034c042841d00c6035c20480f30abe05a46708d1308c2119c1f785e904ea00ac65280b903121bd40419211095e0c6c94d8ea88057018c2308081087221d49c2874f0dbe4fdc01540d381a6021206bc0850836018c20480d721b203cc8b4806301ae43647ea8063081203cc036846701e235ec9a9848b1a7503c6204834481af021420e806308c210240698b6128b6035c30285f30cae446c10c8d1519c205a42af85512282188c37c8ea90636046206bc08501a6102403180d7276201b415880f281af0214069806308c210241df80d701964a3407940d780c6)))) (q (q (ReplayFast.packedGroup 6 0xaec2a880e5091f158420843b1817609ec1ea82bb0aa2039407184110ac20f9c4f680cb00724b343fc877f076205cc0bc8d451b0a12360b3829382b229b213dc55101ca01b413d80fb0525122e36a87110dae1112149c27b0e160a4c05d43f98fee1fbc42587eb07f111be58e828514710a4e15d80e501c6353414a83e727c22c749728ade84f703940718e4681f708f48ad40bb8526154407280e301761c2c07d8e2307ce15b458e912715962a2499b81731ba903ee15080e301ca154414980bb0e16117c7d5828b147203ec13d83d308de05b4979836484f735ec67e8179021e2a3c51a819927e103ee1458fab0e16117c2a8806b00da35345e68ccf0506090c0b38de91fea2d4453b915f0e0a047c0cc83bb1f4e067458080fb04f511be54782fb1639116e08792a68177117c7238ebd1f560a2c689810f1df237dc0b3809501763644023830b8ca6056477342938aa20394071856106160a84149841187ce15b4588429381c60a4c716430b8aa201ac185870b166e1ac438b91270e224b941e186670cde2a2c1b283479fba00a41ee430b88d215446c88f1d1c8e3af40bc8fab1a261d2c80b423d88fa017438584690aa208f2149c70b08d21544036805d08fa122411ec7ef047a280c3f5828f0b3e16b4927841884f7038451a423d88fa01742a884750e161fdc3f78a0310961fac2cf90ef083210fc18541bb80563ad2072c0e501720aba072c1bb0822038c072870b068e08f40b4801907a209ec0b492e5050a0abc1498b1d1fea06e4382423d8e16122c071801907a2116c972823d1639116e57192e115bd0d1e0dd84111d6d03960dd841101c63b3c0728e9b068e05a486c8d25003208d413982850bf24194149801f09f60c348bd829b15210d1e0718f3b03a600620ddc0e501c6116c385846f03760d1c2a88d7b07a2157c21d4347a1b205a42348551052a107c24487f70fde1ea47af8c8d0eca05b424683d109b60b2465a8271068d123686c816919720a141a3441f95de3ffa0ddc4111ade104423790d902d2116c385855108c6038c67782831baa0a14157841f1fea06ec869446f88b60394237848f0e1615446c6848d1af5123e23182950e1611a424784db052a3b8c6e092cf1bc21fbc5e18f5f1ffe33f2247c5511d1239dc246d2cf28824bb2237c45b082211bc6ba811109da057c1e0446f8822116c234855108c63ae496787ef1ebe1fac9218dd5178633bc023848b013d116e22d80e302d218144dd8c73261e168a22dc0e50822038c75e846f08b5122e147848588c60a142fc85a30c5207fc3698fbe88df3c740e98ee688b73a8496787f1207e0c1c740443b966e4b84588441f966e3f1c8814411818e0aba1bfc30d16010dd67e38b368507294c060c0c1248508566c88d1314a637da05ad09705063e6c1dc8ebf0572411405a9146841b29cc584837f15f507260e4820d0e561c8c5a1420d83922c7438f8b1881cb03940718375212e0a0c7cd83b91d7e0ae41928215212e1b4c1418fbf15360832144c4bb08210396072824f06ea0a248a9441d941a27b41c489da882715442a68f26881b11347b241f1857607c21a4c2830dcd08a61a48228814f291c05343dd8ce20f72203c5531ccd0df600e837c84771ac411d418b8866062a16bc6b505ad0ece22a83b2862f11f418b43fb88c216121fcc4750cc90fb622f90b887d702046db43a3857e0e8a1eec66d24a902be21480ae877f10942b7419f807e217a071d11b01c503fe07f819e877b30dc03643ad8032292477643a79f5a0ee4326439980da392a1c6c11d09cd0e16785815f1dbd0cb61e8832c87031ac436b867b09321254272437d8936041a0dec1c5037a139a083c107097d0dd614192b886bf26b42a0435b86be15441ad436d804e501c6a84365804e35340b98d3a868b2ccc1a28b34867b11ec05e8db506790d7e0bd94511cb50d6e2aa854d1ca90d5e2a98dd286a72cdc59a871d16210cf68c491d706790d1638c8b36865b2c14579838116350bae55587331551087e1e1821e85632cec5ff8b390e3a2c4a153c3d1162109161228afd16150916122838907022c0a122cae706f62bc211dc69b1f51072659b8b330e422c42084c1c91572042457a837d160d07261e28385157105ee2a9835e81c70cb40bd81c9050a038c784417b854e0724122823b02f6338c1a283571d090a9e0bd8245039208ec15882a706ae342a158c23b0cae18144dd82eb048a05ec0e4834505620724122823b068a195c0bd84fb02ce0d5c1a98ea91d6a09cc14d828527990d5e11d860513760bac0bd919886a7059c1a280350c0a26ec17584691d6a08d46c491dd0fd20a14036816d068f3fd48694345a40642541ba806d06873be46f7430f9df234f2180c30f1b2509162f98605137608ec1228c3f02f6118c8a6923b09f2118c14283b3175a007c065816920c909be139830e848b118c8a6847b0be619641458db324c242e42d88f64847708ec0bd81c90be609147498ce31cf230fc6b0804708da0d0c3f78f5f0602027c7418dc9051e01b4142826902c609ba1a1d05b083645d4742434189424d2a196c463229a11ec2f986570b563d9211dc24502f6072411d8d19039205ec2f986571a16162c8ba89bd240a106c36f81e18942078211dcc3f048a0724196823b06820d0c785434186860d020f0c1e120b5) (ReplayFast.packedGroup 6 0xe1e90290dd0a5508a6434853f191905ee0bd91ed002e10947a9858f0ae24ad422e80bd063608a41c3838f04ea4ca47a44387884a4ad425092cf0fe240fc7f2861d00dd08a62b8854b070e08a41c78275046a32ac2418d2a871f3594750838d9cfa0dfe13b848284530d3c114837f1a0508a64e18277152a021c11443878ae208ac1a7838719ce1344695438786fe09dc0988f4886ff39f477f827502610d3e6b28d811b4e0c3413a80050f2246020bdc409002e05bc212817b0ac23d4c95a8a3d25522c9c2de85b9098e2a9c5998a33069e1aec0338bfc86fb4ed41f4861c85ef25dc4bc925085db00ac2a58f3285bb4aa48d785ac855b057c5244017802e3d02117c10f005908a654c8a4b070e0e4c9ab41f9861a3a5a0cac45d05d903ce86a8f72809305e4999401781e6012400b8425256a3d4c2c7857108ba03dc8d980bd1a4e05bc0fc84ed04523c04138819508ee3d0c1f5942a832b358c0ca8da0845313b40a58453003107e674b8f3b17ce36720b7c4251ea6163c22e80f7008202e47c9831b0559005e0b78425256a12847a9858f0ae2117407b91b3017a3cf474e8f4304ea005a0b7c42508ba03dc95a84a11ea615c48d9816e80934bf402441e982b22852024d33501e646cc0248d271e7a3a74276842f1ea615c40ca8f430dde10bc7a985710afe4ad427681951e8646cc020845d1912322c7968da3188e404c5ed8e0902c64aec1b88e210e02111432486dc832b11d40084049885e4ad42508f530ae246cc0b7804904ea3a72024c42f256a12848d98f530ae2065422e80411e7a01242bf81f908fe07a45fb8bf91c32311c8098769088a13fc6e541f9885e4ad425091b31ea615c41bf8f3c83d308d42508e5b006a056c0878c43102220343c7875d223101267958e9b1cb2012411a815b021e310c40781f6832b065499a801789da11d48c0883f1f0600449818e18802308d401a80170021065674b8f271caa08d4024810f03ee1d0c0ca801882df33946698d21045e07e4621413d88ea1fac3fd8543224646c2008d1811f2e004441e40f381e60c841918a1d08664ad42508f530ae248fc01e91b3065a3cf41be8057007a10cc09e916727ba1acc2dc85bd18b6396c2a781791516099499983c30776216459b81e9161104f623b8433007a015c16e9235096e1ad425e84c5098e10b4843839f027a386472c82750bd205ba09ec54f02f204f4545826516662bec025804d076a2194353822905ee1ef2079c0f3285a2e3c00c923f0866030c17990d914ca4ad47a9803d225e4da425480250ba2041c1c681b71e7a3a746d18e090e021bc4186818115090dfe1be840d009e0ea472d437d9aa2358c1c781f9902220343c7875d01da00620cac0710f1203b2079c4331ea615fc95a923f032a07e4276837f06fa09d45fb8e9101e6358a1bec37d1ea615fc95a83b1081b0e640bc933300310ec6250804f07522f4c07943a9a39a057400c40f3809e12845ed906f17aa090c6238031003203cc3a7437d89da35440ad837c832b10cc8d992b509423d4c2b8923f03f213b41bf83b1075209c413a8f011d2238646b1814b03290ec67958e591b42056c0ca43a989da460441c883f1ebe3e0c1c78081017e494c1cc438fa60635421bfc43308ba420407e814b04e20df684286f1003107e68d98f3c82df0a5401e8433085a08ac16386c90f461e8400580010f121fec0fc816f0c710b7693782dd00f509961328b32867f00a41be42658c4a1aec9168b31067e3e9c57d425f84ca097ca2c84448643117406182ec817b12a407b84250b5611ec81d80bd1b6a13144df825b06420644249840c855b11f402e83df060a48a442a886716e20ab47f881b50b7a44e20eac5ab08f617fc0ea432d80ae130426984170b7a10b2191c0390f690bee13a932885db419c8e291f283c3418c91941a381760bec0d180e305f63f1c05d93090056154459b870b0b161b7c071919d22ea4814798841b03c1068e17686211f16068c78042ed80820ea42678f5283a30bb42c181d085f702ec2fc89bc84f711e48e340bb81ca02ec13d82fb06460f9c196828506db059c27d845f1dca02547fa80cb0e0a02a4285432d8ada0064142845f01c628e499c85551d9e381c9cf851886470bec13d855501760394071801907a63eac196870b0542117c071828b1472006419184fb02ce2d447fa829b0e0a06647f48a7115aa0e3c57b43238032038c0ac836d032e0dfc191432d9a4a0564196437f88be28e4521852321110dee25b859f082d0c8e1b6819706464b84543432386da065c54642fb84f615540728561082209ec05d801907a603942b0855501c6118c1458a3906463cec3858b17054236740bc82fb15190c8e071801907a61554191815d1f56038c692832d865a0a846d0432d82f23a0c8c582a286471c2c21d427b817603940718e590e1609ec22f837b1c4e00641f3821b163a1c5c89386d51f8e0c8c196909717910dee07280bb04f6117c0718e590e1600641458a390bf2168c31486990b1a386418d837e84f715841ad80e31cb21c2c21d8b37224e3f1c5848b3506f6006205dc0e501c602ec15d846304f60f541d8870b07ce11ba1d8c0bb04f600ac1ea82bb0aa2039407183b1092a10441f392cd0ff21dfc24b8ef126c21234700449788fa118c2fc82850a2a18a224ac0bb04f6)) (q (ReplayFast.packedGroup 6 0xac742808901863b7c1f5843505e50fae18682751e1651947e189c487bb094c80590510b964c4480043d980563c2a1e5c46d259e13b41f587ee876b15441ec411da46a197a08dc0c3007244ec78a8f1318c6030c01c80e50362047492384351d0e046c9f18f190cbe1ba400c870105e60f441ee40c181821d92072c3cb23a20f2c07283b4879b00ac78643cb87960f341da934f21b2030c0158f2f037e1c043768a0c879743641da80c3079a4d3c0158701079628343758eec87f300ac6b843e9852a0fe21ecc3f909110f3686c83cd1e720ed400c86ed07b10f761868d3315e90f6686c8701018628321e6c0c3076a436400c870127a10f2e6358a0c877700ac6cb42c3879608cc16143b5815e030c15743af80563cc21d5c2950ad50ea6067815310b90e7e6b981811bb10d7e83d89f2862f4ca418b8a48865b11dc2a784ed1ee20cb440485e924bd0cb60bc84ed1ee2057440488131ebe1fac92f877f22fa27c405085450bda06ac026870d075e0f3218bc271103d08a600980ee815f005c0ec40218d66105a00bc0171e46008400b8229015e39246fc806f0aa60f64966429395b2021c50240af804202bc00b81671c920f9c2cc829300dd0086057801702d2008405c81891bf226bc0a9806e860737bc0a98ede804308a400b8021005602bc0b4846106050c267428d89176a3c3a181cd151b2601bc788827720863a3c11a81d502623c92178c97907550b1e95792d514890086057802108c2279c01080af21b211841148017058e065c1b28303259a31243fc877f0aa60bc48368d7a860738c413b828115010b1e057935300410b061ef8c5e84c7154c7244021845202bc00b8021016e118486c8bcf21ae03f40a582710056098c2a992cd0fee1fe43d4877f0cfa11f476f93611bdd098e191806c804308a401580af21b2005c0f88021032e0d941608a81010e29041319235058e0c0c72442c79a9a35ec0a78d3a84c701b476f814f1bdd0086114802b007202bc86c801709f6059c9a6826300420b1c7248d93060703b479242f7991a14fc1f542c782ce17fc936923b00da362476f817902b22902160c19706ca26da15fc2bf162103b62a980ec857b011c859420784a610b2057c017015e3c8a0e5d1ef061218620e1cfff23ee456a0dbd2351e4103b615e915a815f005c78f8229002e081c05781b7259e1fc47f287ef08d20b1c065902d0386072c0768ee6839709dc34093891c8d070e01583dc836f06dc05b82c6836f00ac23483b108d206dc2f28d4c836f214414092cf0fde13b42a5846907d217fc23d9099060605e41b28139062e38c2057c2070452005c17b92cf0fde13b42a5846906be06dc23484ed259e1fbc1af81dd0502152c531832d111e25e447e81cb0386252c82182c1089223a4057917a865b11a427692cf0fde0d7c3f88fe5065a02bc1fe8d9086bf3d7c0158d0b076a011c1f5809f25163c3a0dbc0b910aa28140db83f0865b077414092cf0fde3d7c01f84ed0a42179c1349099051e37049418045008e00bc67e8cbb02720c5e13b815f14a90bde06182c7911e0cb2103c229002e081c1cf92cf0fde0d7c1d480ed05660b1a076c4ed0a960bdc214831701da4aa2163d2cf0fde1fac3fb87a90a9611a46898e8d04ea08d4163828f08520b721d4c02b1e210d7e01583dd259e1fbc3f58f5f0fee1ea43f88fe509da11a41dd835f07d10e7e96787ef005613b41d48099016e0c8c447888d24a20e7a1d4d2cf0fe23f943f7802b09da11a41ee923507d20ea41fed3891af50fa61f585b31c8d0f7623483b180da2e9476f43939bee076c773420789da08a42a58017259e1fc43fb87ef1fca1ea41c983b1076a0eec05c82072452223c446828f0756344c1e1cf691d190eee6528d5f04ea08d4163828f21a236443238d7a876b00ac6c481890172081c6f7888f26e63c3a1d8c02b09da152c061888f111a0eac1cf83a9864648d46c8439f9e1e18b46c44393845200ac00b8f11259e1fbc276846907d61fac7af80171e4a0d7e276854b08d217fc83b85ab08f60a3c32592830e0e01141af433da0164c44828432d911a052414083f11396052c30480cc856b11ec9c542b38bfe0ad483b4265a1862122103c0b90312081a114c0171e3102be21480af04a206f682c82b3067904f611483ea81db167c25b813c802f06f4076801700563cda0dec0ed002e01040de81950186470c91f845d0082041c13241bd8082470c00b80ed084a3d4c2c7845d256a02f40de84a11cca19047a341bd82de34c47a392cf0fde3d7c6d68fff1e9505ee02382350d2a1b22083c54b0aa63972076c17b1faa0cb40bd801708664ad4250845d20ce15c491f810700da4b3401587f100e21e243208eed01da3a4a083c433256a12a422e9067247e01045c780c3023a44249f182f30ba2041c0de806f0e021072196c04123860cb21c7c26307b90cb622e817b1dd215c40ca80c302fa010400b923f246a0e3c132d1f31dd2109c2048065065a2c9c21087e110c6099426c85d11df90e3e2a585531c36397c2688d5282f746cc0bd438382d23c04138841b07fa121c41d838685db01b432789e882f7005c0bd92fd08d200ac17684890fe21fdc7f287890f520e3c68c8e9304ea08d41668eed085e3d4c2b883830c290e3e23484890fe23f9481f837d00dd05ee02091c302f5) (q (ReplayFast.packedGroup 6 0x2b5a0c3c179030e08e2120c5f92815061e31992688047017c0c38022845b163c87892bb20c60dc471042178fde1fac0a3420b8296108c10592b4830f061c21292b50942117402091bb02962922108c4231c69061e1508186841712845244187830e11ac1d2806d081e1fc47f2903f00560434105824b1af9082e23583a500da103c3f785e90471072e1438aa0830f0b140c341a38b161974020917505162b5c902841b07b6052c25086df0779061e1d2806d020600ac2178d9918fa011c22e804125fa4ad43f28e950942043c0ad86c31bfe06fc18680030eb209f49bd83711ebe2dfc13540238542008a0b0c6e90199051e234854b1fdd008e011805e8277068c0374023874a008c467813b1aae00ac6cd85590066043c21192b509424d448d39184827704ec77c806c82770b14089c47b0082109432d85ab1b6a091c8098fc880470b14089802304864c6c6a280e31a85008e011806d1456043c1f081428047010409d931b004627ac73141439b36038c6cc413b8082008c4f58daa8227044c020845d0a0605ac8dd411380821174162811300da050c378815f028e11b402391ed02762f8c70f937b084a1f9413c827d1ea60dc42b8826b0a962e740c341478276355a0a1ce3b027709f42ff8edd01ae04ec516411380660b142ac815b1456043c0a181470de2072c02390f708364ad4250942f10160584404880d078e0c347af8fe7250601a410b879d0225072e020845d1b362e1c1554147821e0f846be4143821e15648f6814307c2051c186834102c3056c16f942e828f3e146b44143821e11742118f53256a1a7c25483e11b0a2e040c8827d0fce035a04ec7f1207e3f94125405f8396017c04e80c7028604940a392c51a21051e0e5805f013a050c092827d08d6140c30285e919fa055c378816119c209e4323883926e61c04480414384fa031c65d8cfd0156058c670916b2436023c6888447003a1bc43238279028e20fc1b1815f061a41241cd409d999e33f40ae84ed0d9d017e0e582c500be0a84063809d0286082c108814b02ae45ac0df4211818e027410584ef258a06fc1e08f2284174b146fa416184fa031c7c481dd156611241b1881d2222199c41c9453033d050e04e80c702c2052c3e7827d0286055414e4161813a174c0b0827d018e082c5c9829c8417180c6e384ef07823a3a0b0c047010217a4063846b0a0600fc1438f8908920774880881d051e19c433392831966067c3a78f5f0ae23f943f7860d22b605842848888830f1d3c116414382aa371a07cc1551a750276063816322d602740448c6f04fa486c0478255088e112400f818704d20a7c835409d8bd2058c063846b0a0600ac13e921b011e110c2238449003a006c00f814304d205b414780f9070a082c023809d243e1d5420d884b27861052105c15f1af503e643c887b0291017e15082c5039603e46a6804700be090c7e2821281f30b140e5805f0972011c7e2810f0b29017e150805f01f204e6722865d0176392207cc0f9008e017c235840f0fde1fe47af877f25060a3c2ac8503027219742424139837e0de408781af07a63c8a07ccd7b0812043c0ae85590ff21dfc0d783d31b25017e150846b00be037402390b31c6209e41eb40dd9a9a1a0c6bd405f81f2037414782e704fa04e470a806d179a00fc0ee824f209e017c9ed93c10416113c2c88fb70cf610a49e585b7051104e60a58299052e17a42358559081e1fc43fb87ef0fe61fe4038884b1ebe3f9c3bf909d13e2084202fc27d007e0774826829f027200bc02f8241201508460238033021e3bec0348211035d0b9e06e828f008e16048598e1481bb011c06e40f99a9a35ec0ae80f881bb037494141cb8396344c154c02b1f0a342a11cc4ed24bd072e15082390396031c17382a919323c82154cd910552233c6fb42a9818e058c77386f105523b9a173c0e305ce00ac7c28f0c85cf072c06382390056196c18f8f851dbe1bc413c827d1dba0b9c8f389cc85530794186815f0a3d008e23d8023085236d20e5c2a10552072c2068f20839700ac0718d8f1c8a072c78642a985420aa472388171b210aa61c98f8500d9008e32d85ab08f61104123802305520e9c7e4864d08aa4aca1c9c2a1072608e4236802b1f0a1a0c76f439380563e146c442398542105c210823900da00ac15e8d88847310740558239072510860158e84882f0a8420b841d0842038c6c78e450397011c0e544218a063a347238d911e4245c48f78179008e052c25b8c59239a165420d84e0883b10740718e8b0156363c6fa81bf02ae2e4a20ece8d24623c8220bc2a1082e10ec20e80470396108221dce47057a3642210cfa11c2910767d08d5e882f0a841c98239063f058c18f423984fa3e8476e831f1abe371c1b1814b08da011c11c4393818e3a346c887cf0156152c1c9814b16fa37da206c65d01763c92204ca211b250f5e1eb8e4887d7509c79243e1808e2f7a08ec3e70e024082079cab714b2021c4e7407580a20f84079807480fb05742a7811c807745c401d807d02d504760bc90c1017d0396072811d02350f762e185cd201a110c774411d8862030c7a985cd2211046e89e811b1d6e0394015811d1d690bce23392628237436408d42b7a81a3c420b2c45f0abe059415b8de922064504257916082374d3c06180392276046c07280c307ba) (ReplayFast.packedGroup 6 0x11f40c382c51826388c2a9847d1d7a219c21485a9255212ec22b86670df21af40ec8711047a02ec38593e107ce4efc2e18aa30562019c2668a2e830f02e42599034813b052c2b681ae811f3af40478e23025e0762047c47d1d7a02e40c49035013a37540b684b709ea023a06bc01b000e00d475c81bb01ae3af46b78ebb050a304c16281d901a60a0c6ea816582ca0db206bcd6f008e42cc71181690abe076430280811d7a1c2c2a8865f166e0a0c17886d525ca449c6ea84eb1c4100d68d9801b006a001c06b802b10ae3b0a01ad1b3006904ee8218c5520a104e609780ae81ef109423e8459080610042c784ab01ed035e8d980d681ef10946da83bf03c103be22e90430502465a06bc01b000e35d401a802b1d86309c020845d058a40ec24984b704221f94516866705b613ac6ed8181011f2d740ec40358036001c0158ec3006a467476940358036001c0158ec308ba00d407b8e6e806b3b540158ec3006a10947a992b50ae2128408881ef265e460441e830d0eba1e2c0fe80050026019c077401b8542006c04782a90036023c0038d0f1a26035c65290e7199e05e42a9846d08c22d6c5af85e922b642cc3f887ef0ff2002c000800d00961e247af877f2656028465d8cfd02ce2d44670815904f20c340d583a303e9044e0158d0a81af344432e80bb1a29023e00d8007011e46cc06b40db8056346a06bc02b1a31023e00d8007058a01048e1811308ba03dc1d2808f233a34a2047cce71a563354a028d0304f2036a00dc0070036023c09c83d908c2035c0b3816900da00ac1a14139827604e47ca806d00560104150827d269a0c3a09dc2c5236600ac63c804108ba09f476e8aa100da1b0c1678dfc827300ac1508d96811f3e1400d40738082117423d842304223d4c6da81c680370a84003801b00e6023c099c02b1b11023e02383d921ce19fa039d1b3077600ac798807323ca3cba039c02b074a01b4019810f2442106c7768f53256a05642b884a1204a093c749401b800e081400d83fb00e6023c6c88f21008e480c723810f0aa60c2a047d0e7011e059c5a881331b1e35341458ff5021e1c140cc93f103b504ce09c810f1d061d4c7af90410fde05e42a981a902b20244791865d0275041632e80ba811f439c0c3808f021e011c2a98ef90ca605646f0408f808e090c10981531c6101ce00d83fb040a363478d804700e6390c0878d6d0ca60564771401b840a006c230808f1b2217a48738d4d020a059c5a88d5f0aa64b343f887f9021e3f94038877f02663ff46bd84a102b217da099cd4d003a1c140b681a902b235ea082d0e7030d023e23690e7011e391c0bc90171ebe1fbc1f5408fa1ce011c2f4808f216611840b38b5108da020470a827d237638c400e801f061a09e408f8705053e449c0b68199033a405c18a81050e9e23cc55f8ac70a761eea047d0e708da0d9480b8f5f0fde456c02390b306a1006e6c6801b057a390a00dc0c7026637cc05581631d1210a413e921b011e3b8c221801b061a09e420a89a1139627242e18067137104ce06780c704fa2e5c099814b06c6486c401808e840b01048e18205041646746d2420ba5fa01048e183a5048e043c211845d0082100425091c3233a3a7c0df830d02b2082a123d19d1cb908162118f530ae2117402084010942470c1028da7048e354c0878d8102b2093c97e8d64849f09e4186918107e6000a123c0d9154235046c08287019e42c46d78d64840b108c22e80410802470c1d282051cbe3bfc12392fd1d41091e0ac810f09420c34105c003065e1d62102c04721664bf402091c31c6e108c7a985711c3609e41ad932883b7480c6a681db09f6059c6af8d7b053607a20edd203030f12e46a6409da552106c9f5820480431ad40104023804e2d22003c007004633bc0158cf108464ad425082ad19d9008e0038023013a061c0dd86ef05d9068e21790f107fd061e01180070376001c011809d00563b1c0d18dd7005613bc2818fd7030d068e0c482ec813b008c00381bb005635c404e8e751bad02760158d7105e6011c0158c1b0082117416290b3259e01b43f7842f0fca058c7af8f530ce2027c147822c8047008c782809c825f08f4048409d825e001c0118d6f008e11ec2d5842901a212dc2ff809c804704bc00380231d79061e1e481108047001c27680230221036e06d9328825f001c21292b509420ab4088409d88da152c276809d07c5043625b809d9ebe1fac04f854100bf0a3c9ba402382be0f22003c05f0046001c150809d0056329c0c38cbd19fe13bc0718d1b04fa3b74550836300da043409792390cc5061e65380e31a362d9c5b180d900da33fc0b0c15d02c20cb204ec02b013a0bd468e8cbd2262031c08681871a36456c3f8903f03b633fa0c3d12d0345027601580d9021a01b417a8d1d19fe061c68d809d22b5061e06c81a282af3d7c0c340078046017c15082c5000e044c0ab41c78922166c16d4157995e11b40ab8d07074a33642ac809d081d055e1058d2e800f4674003415182be056c6664007848e001c6518c9b195a1bc40ab80cc800f091c1d2854b08d6140c24487f10fde40fc0038151181233340ed8242800f152c27685030a1e144425092b50836071c378800721663332123c0d908d6109495a84a10a96140c24487f1207e0ab4666945502b63c1a105c0410416))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac16e4183800e154c96687f70fde1ea43f5816f051e0b7474485c51dc505be42587a9000e00848cf83c28023001c0158021236610bc97e8f53256a15c4250810100221bbc1cc92cd0fe21fcc3c48fe70c8200cc8258e9280234ad42508f530ae2001c015802108d205bc05c81891f163e4c138814b075a060c7988e931bfa13d40084183800e066c010416f80560e642a986410056001c0108f3105f63a4a080c42f1ea6163c2bf92b508ba010401080070576181402e847d07be219c18292a916f21f942db84c70982112c83f80af070215441a2402f820200ba0b2cba502ba40ca0a2c145061209d42104145800e00ac01082bb007e4a1424181310502077487a414388d6001c01582bb0042050c05c81891bde3b7c942808309de4e641408880828711ac010800700560ec209fc021000e12243f8812ba07e3f941be40db87aa3c42060cf0501674b3c78e40678cbe02ba010c02100ce036c0158067004247946854067805600840338f0d2366001c015802100ce3c3479780b325fa03040158e951e6a4b4c0a185ff0056117463e89bb069502ce015802100ce3c3497e8007005600840338f0d1e5e02cc060c41b256a128415681be816700ac74a8f2f25321fc40388789037e08d4020845d0165019e015802101c6019c06093091e1d030603380212612001c235802b05760a147888551083e36240eb806d1df20db46f7406785c6001c01091e500563c2c7428edf03a63c42010c0670042030473f8d1081a3124c06840c180ce00846948d11037e109495a84a10559019e03380210256001c15d813f2332030209fc007057646da060cca519c2001c0718d13052a11b41428d150aa2030465d8cfd269a059c13983d1003a1c140b692ee8257038c0338021000e0aec0958f8f22e2032c0b1919d000e32946898d0f075632ea095d19d00ce038c0108007194a2d7c5ad8d131a1e33840408295259e1fc43fb87ef0f121ea47af92691d5633f40c2818300160004006804d04e60b0c8c68783061a057c5d485ef102a0ba423241158912456c2368cae80cf00840338d110082470c03380211a5234440b78cd7084619ca033d19d0042038c6898067199e04bc68a40d5a6d6456a044c28f05b90086044804123860224020845d084a10042508f530b1e15fc81280d50042001c4dd82bb022a11ec2d585ff0fae40ec7b584511b6a496c02282d7098e131405e83190db61734147928104da09c40df915d02560d8494183c525d5045600384a1022a3c040a581bf025604fc11a8695026229247a2413f94923a7a08ac271037e04ac08a82ad1e8904ae1568da4822b3ffc0988f5f046a1fbc9678e9e81ef118460e90fb0125022606a80211b1e11b4044800701ee11840a281d5083e3c8207bcd8f1e3610a40a292cf03861fbc08a8f2081ab03dc01f805d03ba00bc140812b020247b406a4101a69a0402095c05d08fa4aa420c85c70b76402a07cc47d04bd03de0108007137606fc09580f903ae03dc72280891d160c3408783cf046a1a544d08a95044a2b4207cc12b08fa0f7c01089bb000e03e434a8e8b084a05bc780845d00823d4c200816b257641fa095c0211376001c13880f9025603de02080f6825711840df847d01320aec04481e11e42005c1e8870b0916283c58e80b9252503e601081bf08fa0f7c4dd80d5084a05bc22e8f53147a4aa42c785b70082100418d87e520fe130436d835b0526083206ac0990042001c78d81e11e4208149674021937604ac01040619b1a03e469d92cf09da1b82010c00705760354003813f01c6467414285f9042e00cc15d806108c6082c20d8021044e3644773837702ca37da113c23508d2089c09882732252107a113cd7b1b260c3413983d10e16154416687a30f4e1e243fe800523d61cb210bc4691abe3a347478551083d082e1058235042e14cc773826f1e49085e6bd82730601082e6af8e8d1d1e011c2a88b74827f001c8ce80e3031a08d409f8d8d1e3a082c771413f81c6085c09f8ee703a63c9210bcd7b03a6364a0c6cd5f1d123a3409fc54b038504ae4dd83df08fa142c0c683df014e467403380e3042e04fc3d487f7025504fe00382bb027e0a3c16593e10b32392210bc0e3000e08d47468e15042704bc747420581120aec102420b84e604c2102c23d002d04ae234812a83c302241598d8e828b0aec0448551002d04ae095814522b5076e23d84610bfe11440ee828124760eca08acf5f01a711ec2ff84410b563dac0229283051e0452068c47b0b56110421480d301a1071e82c8e9280bf1bac1e8861105921cb42f3805e831b49d40c641bb842e416a030c28500c103ee2a880fa80c317e4012806104da45e498241a988c61b320cec5f923b5063623e83df08be17e4142862b27b20fb206acf8f22e20354065413f88fa16b4142850b027e07fa0c3c6a90d5618f2086c09120e60a8a06bd14505b208c2069c0450219019e05c91a8806b3e6c16c83488037154c18e4007806a006c0038cf519de010401591c319e100d600d803500563ad40338f05006a006c03380071d7206ec6b7846d08f6110406984890fde38e47af8c5d202d029e0538f8e80cf00d400d80670375023e2af816910aa063402e847d16e248a42308867085216bc2d48227022e49ac35f851709d1019e00d803501ae001c75c808f1d76) (ReplayFast.packedGroup 6 0x1746528021000e02f413b8021000e11b424487f1005e00143fb87a9011e344c05e847b0ffe3f942d5805f1a2902f6017800519f9023e002802f0042001c1fa8cfc80bb00bc0028d0f011e017405c887680bb023c05c8021005e001468985e909da11a423e805d000e0aec30288552452211c0b6828f0e1602bc2e084b7028e06ec40d841b10964f0c51e408f805e001c0028ccf004211a430f402f805e0014010802b017a34640478549018201b423492f907064a22060c00526b5023e002802b017a3464047804116d22d940108007057611a424487f10fee1fe43e387a90efe030467f827701de338c1a6927f025a113406881691e02347c26d85050dd60f441478571059a481494e84ab02a619ec1c78cbc81a30aec66880cb26c239ec65e40c1800a00ac05e8d19011e2da45b283a0817b152c01580050042001c3028cff039e04fa047c005005600840038d1d011e346405e8549018201b45eb8169194e3c041388439095a0e1a060c0bd000a00ac9ad40bd800a00ac68e8021011e34640038cff04ee0b94994408f8056001417e802b000a0bd409f8cfe805f040401740898fee1fbc4258062805f01048e1802e80c73d7c09e402f800a503c031802f08f61174002846909121fbc22884eb01122dbc5b680d0811312243f78005027e2d645ab80d080c700142348cab0a9604fc651402f800a0084003806308463d4c2b8802f0a9634ac1bf8d02805f0014657802f1955018e0028469000e0aec010860509121fdc3f7884b1ebe018c0448d2b05ee07aa044c0050042001c09f83cb1a0d018e0028caf1956108c01740618d3a1c0a008c27702c90016003802b00420aec008800500c23624234804700c63c442a884890fee1fbc3d48f5f25060a3c82c8e851dbe4a14033c23506b1018e003802b1b1200840a28f0e80c300140088007057610a4033803f00c616ac23d81df1ed636d414481db0bfe0a0453181bd21321afc128831306c6414433d835506e20184659846d01a613a47af854924f5018e033803f0022001c15d828101ee001c0338011000a022402381e5004242cc04781c30796018a047c0b31c8e1fbc7af82152506058c147859c811300fc00382bb0502022407b8d8c811336440108007259e1fc47f283fc80cf10a4002801100ce16ac23d808908da023c2ff80d324763d7c3f784890aa244a41bb8df8811f10a423680d31ebe1fbc24492cf00c5022600380211abe364c13a84690aa212243f887f71fca1ea43ff805f1af5019e0028011000e00840338047216602240478275046a04c4723855f0042001c15d86050cbe3c942a8825d154e0cc43e482a71dcd023e0088005042e001a044c021000e063413a823502623c740c78ee680cf0044002820f0042001c6af82751b22456c3f88fe51b264fb46bd4005802200ac0338469236610bc97e8f53256a15c42508089011e001424492cf08263cca002c021000e011c11a827500561fc43fb87f31fca1e243d48fe70c2a001416681f7071203841d6408f88d200ac6cb854b027e35f2044c02b1d26152c09f8e7880cf46cc21292b51ea6163c8f6845d0082004400380210576019c2d5847b0fae0a246da8045017a06c40c8901306320a3c04780c10aa236a40448ea28183001c008842500ce16ac23d903b08ba4ad415d8f530b1e02f46da81b10512064427593170b9a47b4262857f05ae1b4436b808f08d212243f780d11aca36a411a82ea811f11a495a84a10042152c967813f0fe240fc63a806e811309d45c14067884a3d4c2b891ed0022001c0108067005e022413a823502620d3a044c00700420e346b24067802210948f680890082117410884691ea6001c0108067191e369c7508c91008e09d411a81cd051e3bfc1bb8e0d02c608b2033c425256a128400380210576181496787f1207e31d40334089a56a12847a98571000e008415d80cb1f163e4c138814b149202242f49181257a10e46a940899cbe369c0878553008e194a017d2b509423d4c2b880210a960c5a008c007005600440178089007e023c785901f1dbe0e642a992cd079e1fe43bf845a811f0224008802b005e050c8168f0e81130044015802f1d0a0224785800700563a1411a802104ea023c03680b90312075c0b48edf06060c3410e408f8056001c96687f70f52036c1664089800e08d40108275002200ac01792cf0fee1ea415b82cc805f017421492a9011e022401f828103ba00ba044c08f007e0c1421492a90976219c2d7847d00ba00ac00882c1011202e442a8ab316e23fc414083f1026e045c35f83131e990226047842910ce3c1400880890a9635b2044c59f08d2008424487f70fde212c3f580c11c8e390c04491b081830084003846905761814060812f015e16dc23840c1800e00842d98f1c811f219c78284290056004416080210c0a030423080d50172075c0b4808f01f20bfc0d882611871035695484b70b3e11a406a855104c5035624487f10fee1fbc7f287890f5205bc3f5828f0b5a05b42a385430d5210fc27984f101aa391c07d8e4881ab140c003802101aa09d411a8ded0c22183c95082cd0d0e15cc31340d584263a32060c42910ce167c78280070022008415d860501aa02e4914828f02de1fdc060915b0aa2019a06ac469000e00840c18e471c2a390c13a82350a964b3c06a87ef051e)) (q (ReplayFast.packedGroup 6 0x122408887f90efe0b840ec402b804203b402280210002001401c811120ca05e40a5802a80971fdc3f7884b0fd6506405e40218042011402e80050072020400080e3000e391c70a8e4317962f1c7118295259e1fc43fb87ef0f121ea47af8eab191a38c4195800b001a012c026818520ca0b0c0a4814b0f7a29240668ba90946159202ec001000a00e423680e3050a41941b6814b048621c417787ef091201bc0ec83a9080d00be376811c805704340ec4011876a0012000c0070002004400282bb01ca39140158f0d0646363c07681b680230004003800500723aec062866b07990006002802f00ee0044017800500ee0004022802f00ba001405b83f880bb0014129900b0b2241447f592408023023c0174001800a00bc02280e500020174035806d00ee05e496687ef1ebe49a4147802b20b20042036c00500ee01b2035c0ed00d501de01c820704a60cf2035c46d000a039404483cb07ee122202ec099005e0114002806b02f24b343f78f5f24d20a3c140905900b901ae04c800501ca01b491a805e800301dc0158005005e094c0228039000e42cc75a92cd0002002491a82070fe23af4085807100d6118409d4077808a001407280071c4500be022802f00f601fc00280e5018200ac069802b08d20014072800701a20c8c03b40d1800e03746c640c1800e0304002407f80f600bc02280c9000e00146b78eb900fe001c2f4811103e64022064c00501ca01b41918d4880f7011401780c901a200ac0038005259a1fc43b5807b06462f3c28c8dee80f700ac0028039000e362403d8d7a81a7001c0028d5f06463a12068c045005e03240688461000e00146b7855d1d79034602284690bd2001c0028d6f06462f3c75a941f1ba9032600280e5000e030603683231a99004600280e500da3cc477880111d8d00be022800703e600ba035c7ef08da001c04481571d7100be002802f246a11b4003806b0aa605e424487f90efe030475e93631dcd03063f88fe508da02249c281110dd60762035c00501ca001c7118e47096a38c2017c46d000a0394003806d0aa605e4017848900561fe475a877f26c501160228005018a00e433582a1000e04ca022c005018a00e4335825700d601b485980451f3d02f631b837b0a8d023e00282bb01ca001c036802b011e01de03b80111dbd023e00282bb01ca01b496687f90efe1fdc3d485530056001c76f909f26c20a3c6f781670b0101ee96687f90efe1fdc3d48553000a10ac02b83cf272208ac03d810b254d00462ac801080ff18b475e4077800e0f62035d0ed0009017601c805c80bf00e4140805da69a046202ac0c508c23e22017c00700563b7a010c005000e046c0648005000e01fc08d400780aa0014003862d000a0084072806d005600bc7ea817f0c9e365a017c055005e001c071800500420394036802b1faa05fc3278f2e805f015402e802b08da001401080e500d6001c02f802f00ee2e944368c411bc617fc84c843106e2161a03bc0bd005f017c0f2805d005611b40108007000a01dc0178eed02f20f3c13b92ef051e071a02fc45d00ba00ac2368021000a00f4047855900be44142008571094202f45d284891cf21fc40f78684817b017401580211832044460a8160811f117402e802b000a00bc7498eed086209e496690b3220a1fc40058571025101de7ea8ec280bf10cc002405d800a0084072806d00ab001491a800680a710c401e82570cb61adc19a857f280201540298121235a19ec80982a50e1e0dbc3808aea805f3f540024007800a3f54003802f000a0a84072806d0aa602dc22e8051007a10cc833807900ee4ad426985cd140900be003802f075e001c01783bb00ba00148dc80e480bb00bc003806d00563bb400280211d860f3c8e8802b1dda008476182951e5e09dc24181fb20e100be00291d1005e0014003806d21da0392017c021000e00ac0178ec71b363cd42368ba51de100be01580210ab2001c002802f1d8a36648ad82950fe21fdc3f780710f523d7c6468eab008a0004004815b086205fc25080eb02160694807822b059500be01080070ab2456c3f88fe5207e092c22e802b000a48fc8338571265207bc73c4021a3720012003c00523a2023c02e805f00423d1472e800700ba017c04780211e8a3b4c72e8da5017e00bc7af80af0fde0242047c005011e474402e805f004200142138e2b1cc6041c0be802f22b6005c1f48d54811f156402e805f005e123a003c00702710176190800480430084234805d0c0a017c1ab84890fe240fc01780af011e3b546ba8e290ac21c2c0bc8a8b15962cda047c605005e02bc0028427256a128463a405f800a03140ca405d8576008402f84690c0a00142138f53256a00bc2b884a1015e1544994805d04ea48fc6b280ed1c35017e23482bb0c0a00142138f53256a15c4250802f015e15442b0805d0822397a02ecddf0dd23f3c13887f11e0240fc7ac402f800a109c95a8f5300ae0f742db900f098e4f72010c17d0009001e0028427147a080c02b85c30b6e1012002c005005e044c002802f01d200bc002805d08c20084652846d000e11ec24487ef0bfe11447af923b1a2a13ac65d914f030201145ae84b7056900867828007800a00bc01080071a2611ac02f8ca5011203a408a405f805e001468980fb1a290176002802f1a1e152c01780051a1e) (q (ReplayFast.packedGroup 6 0x13c039803100464c4c07180df084602ca06fc03108ba008c98980e3256a3d4c25484b1016611ec6da8e2f03620752059c0b3018202f42a681f2809f00c4011931301c6013c097845d02c6410c00c8713028a057c1868019025e04fc3808396809f008c03980e5009e00c404c831104e210bc07a80188193074c00c407380620364011404f8062008c9898a6501b2058c2178099062209c4099809d256a12a47a9812d02ca013c23992fd00da08d4126822c80e31f444f440538dae1f92011c2050062014c038802301da01cc4678242810b05545cb407388ba01041088423256a12c423d8db517a6064495d8f52804701cc011874f0ed64c6c0fe407380e2006498d803108464ad4250812d021e05640398e83033606fa038c071073203b406f80ed0062019427681cf01da00640af80e3027a1bc4018806f0e2609e418680c913d212843e88513010a2022064cac513be021c530407181c600c400c931b025e070c019810f0e9e228c038878908364ad47a984a10ae240940d2806c80a70814018805308f6108c6da92350122060c04e804108ba4ad47a9815b042212842588c43032220247ad92bb0319014e10280e300a602440a3809d01920b5400c4053840a014c01880f103b603b2078c0e301e2050c09d812f027e056c0bc825923164762078c56106b6038c00c870101e1014e018817f096212a42188f5301c6099c56480c500a508168d9803083df0f9c0ca89c6839b11dc276809f0e9e40fc28941b383de0062078c19507ce078458a403181c604740e680f1006204640d98139022e15340f988cf01d107ce374816300321c040af827707a229d452b89b11fbe29ba0d9c1f3101206cc08b41f381323d6c18f80e9030a181a0d9c307003100c62af816903f21184088810d0062046c23d81b3035900c608b8461022204340338a53006203a2033c7550f5204e42309043003202240f9806683f32d340d6c1ed01d103c60e681151d064c6c3a781190ed6146407480f10272045c08781791d06462c0d641ed86ee00620a6c0cf029a2e5a018c1b30062504a0e6c1f9024106ce0e681b30bfa07b20fdc153003107e60fc81fb01ca045408d8139022e0a4400c41fb823a26940fd402f827604f400c83cf025e00bc09f420380321c041f381e1204107f628c80d28093012400c41fb818a43b4380801903c215841ad8a0683f348d409041ef84ee07bc03f41eb818a0272095c12b07a2429a0f4c3770199078637586f10251062e0c580e483bf039404741db81c604f40ed806f01ee09d422e843320ce4ad42b884a112ae03ba0edd23f039f3e841b341cd89f611120e3cc6b041103c60b380f080c71fec03141c3a30603020dfd35f000506f6072812083774e243788c3280c711e403140d784fe035a00bc2bb002d06de2be85f4833b118c0ce41af9f8e1c4436b8526829f059c00c81e901e7118418d869d0d464d12015c1a102e2053c0158f5d01e506ae11a806e834b09e4186822903f90006000839e833700040fc41958002086a0c7c001155906360008cbe830b0004933418380022daa0bec0011e7d05be0008c8482cb00046404019800200620b0c0011cb1055e0008c86829300045ea41478002348a0a2c0011d31050e0008f28827f00047a0413d8002395a09dc0011d9904e60008eb6826f0004767413380023b2a098c001183d04be0008f38825b000463f412980023cf2090c0011a1904760008f1482370004784411980023c4a08bc0011e3104560008e40822700046c5411180023182086c00118c5041e0008f168203000469240fb80023cea07cc0011e8503de0008e2681df000472d40ed80023952074c0011be103760008e0481b7000470340d58002372a069c0011c0503460008e08819b00046ec40c98002345a060c0011e4d02f60008ec081670004796409d80023482048c00119a5023e0008cf281130004743407f800239b203dc0011d3901de0008ce480df000470c406d80023a5a035c0011d35017e0008bf680bb00045fc405780023682025c0011aa101160008d62804300046ce401b800232a2008c0011b3d001e0008da2800b35cc000c00500ba0044010800101c6001c6c84011808a006c96687f90efe1fdc3d4800500023eac072806b00220d6c2b0803920ca052c14285f90646118c21a86051376038c2cc83e7082206bc085842d1fc608ac8bd85c30baa173425d82cb03c62c3c274819d0c6a08ec58b40458002001403583231f56039401080071a99006e002806b06460112008c04b000a01ac191802100023eac072801b0072038c02f828520ca4d340a580110ada456c3fb87f90f521dfc04e81ab021605cc2168d350af634e2008c001000a0a140718fab00d60c8c02f85f9009603941f3843508d600846a58d591a8e004438583d104e60a3c9fa8ad4809700140358323004200047d580e5003600e402b843508d603240ec80910e16012c0b992e91a6d01ae00280010e9a001c010813280bb1d3400040458042000400380051f5635ba010c001000a22d4010402b936629ea010c02100560174022800101c6001c75e8f1d0ab2000407180071e3a02cc0bc87f90efe165c773405d80560114010846d00ba154c24487ef0ff21dfc0bc8001000a00e40d080e3050a41941b6814b10e241b46f5405d808a0084236855302f2) (ReplayFast.packedGroup 6 0x25400f81bf01e6451416c8a5e803b008c0be8035003a09f409d8019052a00ac072813d02861ae43aa402b803a09f409d802302fa00d40bd8146803b0004097803503ca026401580dd02ce4d3400e8039023e1c140a3836b007604f408791d3029d00ee011817d000204bc01a8b4d009900ae000812f004605f401a802b0072051c01d813d21ce01360bd813a807705340a3402b800204bc067802302fa11e423080350126307400c814b02d20c3409e802b028e471c9af80a4805700040978169027a05c401a8019061a052c092802302fa079404c80c502760a541e786950056026c1db854914fa10d421e4035800201340118035025e05f4230803f007604f4140934d01ba01540a1827b0276025c0a34055809a00d4000812f050200fc9a680dd08c2410c0a590c88077013401a8001226604ba01ac0351f1e00fc01180990076031c05a403b80463e3c04c803b0bf2118c0d9403b9f1e030c01d4035807e008c04c803500aa02d201ac28d007e4d348b881691f1e118c04c80350195018e3378601103901863a988190eaa212c23c870b0aaa05e4a0c90ee809b000404c802300be051402e806d08c201342af90d900ee07b406a84fb241a440c98985f9088a12bc25386f700f6120433d80bb0c364f62026c02300d601bc0bc804d00fe02fc3a9904100de0064170807a809b01bc0bc8fab00ee3a0c03d875320820b8400c4049821e03aa023c70b0315003608181048003000400680c71932011c0068001074a0472023c019009a011c02485e90002003406380812262022413c918d10724f9408b404d809217a4000800d018e11e40e580ab00321bc47c48449031e0a1c6c181dd06c62074333819f0ae2183441c911101d1011e000800d018e02641d28047007e0a1c0558f89003203a422486f1030a360c64a81dd1f320ee407f88d8808f000400683a50112006413c86f1061a09f4480887311e500360068027009211e402382430c0e1dbc3a9804d202e0242026c00d0002140c5648114808f00340008503008e05ac90c4047801a0004281827d009a05ac780400d808e003400082bb058a048408681ce801b4c6c006404da6360482023c00d000246e408180472636051a023c019001a01242f48060801b0064000811523ca04f4378804108ba057c0a482bb058a09f48dc8091008e1f94217937b06e24ad413584a1051e0732000c04d000203dc006931b011e00e40bc8131058a006402484790a060a14832816b00c6028414781ff02720dc40e8406382be1d4c82082a303b1013600680010032008c04c804d0306012403e806e809b000400c804d03a603ba026c049052a01343c587a525a1013601b830d079e05741398049052a11e496892ef0f461e840b8817702ea1f1c7af87fb073a0e5475581870dca0be41b4800b009a1f0c0fa82330f09003600c8001001a04ec02485e901ee01867b88239101100360308839107e3d7c7c1800d028604f2006c7fb00920a542f486f110d2057c7af847901020032030c049004601f4068400180320124072800100c2018c0a3817b028a01247ff874f1fca008c97e80f080e321cc8ae862a80c7018400c806303860ea4024406382c645c403080e50032008c04c82850bf24194188801f154a300415c8325062a057c957808880c3000407280190132077c09d81e9050a0c4409c400181ca00640248479013218142f486f100c2077c0af80470002058c0388f5f253e018a038c6f1107204e49d3831080c704c4162804908f2140c0408f5f231a027c464828f01ea01c409c406180924e240318838801b13b48c68511001a14e4051400189da03340008ef5221e0fbc4048139017a0d04289404980460124035806102fa0064096816101f2036c0b1916b026e2fd4080823502be0a1413982c6825b008c030817d009201ac0bc854f02ba04b409b83cf04e6165c3bc87770f8e3d7c2b18d00825b008c030817d1f5604b2030c023009201ac00c82790de213b4018815f085e4212024c18f0322018402480231eea041a030c1910046012406380c5025a0582024c605004603e406d8503013204dc024816102c60a040ee9043003211243788277213245ec52b806120a1064601180f901b605f48b8816302c24c6c080914b020d03e601181070046064401180cf02aa209c7ad880901f1073e21a803904fa031411f41bf850a118c7f98ee5012a007c0df41c3a3ca03a20dfc0d7019506ce42280ca80773eac01d41a5803206cc378815f061a184c41e875d0f163b420c8d1e502f906360de90ed0241062e02382950c75060e01f80b482df1554168416580623ffc09c4143804602fc0be412da636040207cce3d01f100c6018810681eb199c3378371068d02ce9c490070cc5013e00c804f02ba047408382770165013e00c811d024207c40448107046a013a078c11d2712041a06fc14727120402068c161271204f2059d3890de20f3c027883f04560216824822320a1013e9c483cf2675008e02780e30166037401180310316051c06791b3010a04ba059c0b300621174020802301ca013c21791b325fa100420184a10ae200640d981e101a2037c276818f2109037e1bb809c81a3034c4ab80d0816700c41d2802280e7034c0f6809c809f00c4071804f00e605bc6288143008211742118211256a3d4c2588e2e80e7)))) (q (q (ReplayFast.packedGroup 6 0x11c2e68089027208d413989b8803f006401d802305420a142fc874d08c603dc048806f00520c34139801f18a6065455d402da3ca008c0c48008805306ac07b400d801a0044011d1e500410036006804525fa008200ecf010041005e8d98008801b00840068013a3660072006c00d000a00c400d85e9085e015495a80230942006437882790092057c5d48613018e004c41e80170095008e02a878b107a006437882790c250036018801b046a008c2818019001a0082011c01d2366008200bc75d0051003e7b88809101a003c3ae9422801b00749c4842f107a01543c5800c802b15543858374801f005400793a080170064001c1a10012002c0018077008e11648fc800b095a011a005c00b0342008a005c1a10006002c91f8008801700c405b806d02b600c4150807f00be017400b84a1034200e4004843100b645d4035814509da06ea001c00b034246cc00140239faa0022005c047006202dc023803100a20a8400b81a10072002c011800308623acc6388f8b20ea17448e885cd09a601d4057862d03261c5c0e4402380624204004400b806205ac84080028013008402b80030112002400581150232008c0868021014e013a011d3710041002e00180890502045400180890042118401f802d09424d3407e80228013000c044902d0041000e01080570032045401684a10006042c01084a1001235fc090400380320024090830d02b2000c3b0875d0f521dec01083cf034e05b405b804d015900261868159006e09cc11a810f0012000c0fa875f00161d1c034402d822a005c0908033021e0064030813900ce00b40448235061a00240fa800b002601a43ad94228013043c3c6878f0ebe1d24a11800903ed00b600c80170242043c09c83cf005a03a401f810d00420a0481680a7269a013c08c406782720434010827704e60474053808880c7153c28c817306bd0186150802080af0a8409c40018002015a025c0010095011600080448037000400d401180020042003c001000d00160008004809b0a3c9684035a4a6046a00bc035009a00e401880b702fe0a840728051022a04e4044810700c6018473d80e90032033c3a684750a3205bc3b680170eba4a3c085942280c700c4150813904e209d410c811c80c305fc018803500c21d3408e4061820e00c4150811901ca04542f49009003101369b88030806b18b4018c001000e00040188011006a10d400c8001009a03940258061008a01549ac406180020134072804b02b21bac002827707aa402c2b88615010a20fa01ac001086a00c4008804d01ca012c129804500aa00d40034031800200e489d804d000a03940258019079e038c05a8045007609cc0184055800215c47a98112809b0314024c0012262044a023c121008e47940a340478002006c1508047013a023c00084ed003602e4048801902a2153c37893330cc60f3c059827702da20441328100808f011c04e4025804a3112023c0191f26052c27686f1008e50ec289404788ba181440888410002006c1508c9701be023a014c0330091008e090876901d100860008112803b0004010400d84f23b22000c001003a046497e80190002007408c806d0e26066c00682790002007408c804701da05e401180fb08ee02640148133226246e413e81eb14fa043c0cc93f1144900a61e7802880630f9c013401d809a011c8d98031022a04e400e8116809b01348d989a5024101360198461008e003402688a31d06106c3a792f90ed61464074816716a2022413e801901e60922026d1b30229011e02a804700c201347ca81f880c34364873808e808f011c23b800d0046000407d80d30bd20604030809d269e0064060815307de3bd2030c001008e019403940558046000415d80e500aa018407d4055808e46cc0d682bb0379011e00680230c0a000402a865f015e011c09c93130265011e000805501ca0034011806301f602742f4804680c7000402a8163001a4c4c0de806702c901860068001013a04645f392fd00d901565a680d9023101360008139236604ca01ad359003100ae5198a350a6a28c2014c29525dd009e0ac830d14b6021c55d401f80e22a4200ec0bf052a0182006c035003a007c0008027001a04a2013c001003e009c076802301f604cc05f801f000204cc01180fb052a009c07687550f524b4400c4027846e0a140118001003e03ec0f280990266039414a809d046a006401d819b04e62ad409a8a90803f118c01180990052009c14285f9148e419404a8ff51dca007c065826918020ae419c855f005645549068141036e3f32015c55f0bf20a14832801f148e118c031941124d5009e0f2803b050a00ac00c816702d200a404c830d00aa0334013804c80ab006418681e5007600ac0b38169005205c402a83e7032a2a0a02ac099032d013613983cf14fa3d7455d403ba2ba21cc0ce402b82ce05a40a580290046058407b8a0b048500a690180290056059c12180191f560ddc048402b8052480c14580ef1e0202ec1458463012a2b5c00f92648053026401581e500320c348f2801902ce0a2c231802301324b1406b802903c600ec0ce824122ba4de40e0866702120dcc0bc8a8514fa0e2c541403b85760b149018fab0df21bdc28d85230a4a142c01d867b06760ca409192728077127c25d8480805700640ac830d0516480c23181e515ae) (q (ReplayFast.packedGroup 5 0x29dc02e81fb01d1012625690f30a3a068a022c03d000a0bfc0ab81110e1612b45968b0101ce29da00ac005007a0024256900521e6147400a8009095a1acc0d14043800a000c023403f86a62c7438d8b1a800f05a401e8003000a011c0048029039216e4003401582ae00545e940138a4e12b40888fcc800b00fc004845900c2004c59e8004807f118401b8068807b46cc08b403b843e3eb402b40238b9a008a01cc00f08b200bc2568031080100ce54f8729155d009e032803e8047008c01340318862009a017c03d004d00b60188026804b01b4012401b8d62006a011c03b00f10046029802c801f0634004400b809e003c026800300a217a4011804b0016011403a8033085e0042011c04f001601ac022400f809e002c03880448017013c007800b2366012c031804300920b1422e804100a61f9480984ff0889003e001800f009d004697e8f53256a00e42b884a10021003e22e91b3009a0144025800b021e008c01c800f00310096039802e8003009400040118022069203ac01103bd00be008802e80e7004410140718dde0002037c011015d01b6008819480d72f5c0004069992e0002033ca3d000101864f0800080bf3fec000405d8312000202dc85500010166410800080af2124000405580b20002029c47f00010146008813a809f004409c404d802204da025c011026501260088130808f004432f4045802203da021c011019900fe008825a807701440004039802201fa01bc0b9000100d60548000806302dc000402d85a60002014c01107cd008615880210e4a1c7c3958b22804300843918729168d008658f871b1641007627684f501a5006e000805303cd004e9bb800080230a84000400d9b76003439487251631003658d872b1681001e90284d51ea500160f380018042004c003800101c6004400680050bfe006c022828121320d8c00e814b003209dc110401b804200040718011001a001413a801b046a15340958018801b003402583a50041003600680310002038c28187010342004400280cb07ce42ea006c01907a60574018800101c6140c38081a100221ba400d810f001a00a49f9830d008a0a1c513833315a500a60ae800101c600443e588111c790036071801104f23e840224001801a0002013c01b008e04845eb800b0121006e018801a8047164c0218a78803f00d40834003805a0064011874d0bf20a1415081270076007c0d08029079e000c058941107ce07bc4e9839113dd000e1e78003004e08bc06a4027879e000c11a827303420c340138225152100a6001807f019a022c99e8758803f0a1401182a10e9a00b48f28019003e02e40eb82af0352) (ReplayFast.packedGroup 4 0x1e0008007002206e400b4011800200dc0008007006a002422e80150022007a003c001006e001400e8fad001615841ad83e50006015c972804715c20afc003401d803a004602c85bf0021007600e801f004b00dc000401f800a158400180470025007600080370051005e1ae8fe8802b00ec245400780662a9a000c003000a001c7c58009023a046402e86e9003a03a42a6808302aa14444048f5b0c0e44340b6836300b6000400f40078016001c00a82811f2603240444015800a001c7c981188003000402f4007800a052c138800b00060a04046806900321c0402383d1000e00540e38b1b038a153459a4015800a000c3808019023204bc0cd871303c22bfa003c00500060092002c461000a157c00b4005800a001c0d7848b1f8e12b4226800902d214b2003c0070056009c95a8014804f019c0018005007a011c01c84ad094e041c08d870b167e2cac2058b2f097e0cfc2628055064e0cdc2ed85e30402009a015c003000a00f4023842f0012041c00a870b0986135426b8b37165e00ac0e48b430a6e1c945478b45036a1f0453b80e1160100560018005007a011c0048107241a1c2c0b480e90032054c53b4013807e0d4c39487231689001e00186b3000e19c433a84f70cd2004a003c6b3000a00f40038043002a011402481070e16))) (q (ReplayFast.packedGroup 2 0x260008071022d001600080050251001e0778001800a00040018700800300940148005000e000401b8560800f00140128007001a3eb400c835b00120914020845d086e44da006c007004217540094007800200dc0038029002a004400681b100060024023804108ba006a00ac0050ac20082008c0050ac1) (q (ReplayFast.packedGroup 1 0x1bc002800f006200bc01680231ea50016000806f008e001c0008005001203bc09f810f1f620062003c0070b32002a003c00700120004001804700dd) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36016 : (runProg 6 (evenMask 217) (s36016,get4 s36016 0) p36016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h34 h38 h47 h56 h70 h74 h85 h94 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s36016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z913,(R (R Z4879 u8 8) u56 56),Z913,Z913⟩,⟨Z1760,Z6394,Z1760,Z1760⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7368,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3991 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R u70 Z1127 70) 85),(R Z5218 u56 56),(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z6608 u104 104),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u57 Z2948 57),(R Z7520 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4363,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5649 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2325 u111 111),(R (R Z6831 u94 94) u104 104),(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7722 u94 94) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u47 Z739 47),Z4672,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1507,(R Z6128 u94 94),Z1507,Z1507⟩,⟨(R u116 Z2571 116),(R Z7122 u94 94),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3479⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),(R Z4933 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z6469,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨Z2797,(R Z7423 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R Z324 u8 8),Z4080,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1177 85),Z5371,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2117,Z6736,Z2117,Z2117⟩,⟨(R u121 Z2981 121),Z7555,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4448,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),Z5751,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2369,(R Z6857 u104 104),Z2369,Z2369⟩,⟨Z3271,(R Z7766 u34 34),Z3271,Z3271⟩⟩,⟨⟨Z777,(R Z4736 u8 8),Z777,Z777⟩,⟨(R u27 Z1554 27),Z6246,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2616 u52 52),(R Z7150 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3816,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1016,(R Z5069 u56 56),Z1016,Z1016⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6500 u94 94),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2840,(R (R Z7445 u34 34) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z387,Z4164,Z387,Z387⟩,⟨Z1212,Z5436,Z1212,Z1212⟩,⟨(R u108 Z2250 108),Z6773,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3105,(R Z7652 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u69 69),Z4520,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1395 27),(R Z5869 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2403 47),Z7062,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3351,(R (R Z7816 u104 104) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z817,(R Z4789 u8 8),Z817,Z817⟩,⟨(R u91 Z1597 91),(R Z6305 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2679 116),(R Z7306 u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1072 85),Z5125,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R (R Z6538 u34 34) u104 104),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨(R u57 Z2916 57),(R Z7478 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u10 Z471 10),Z4272,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1242,(R Z5568 u56 56),Z1242,Z1242⟩,⟨(R u108 Z2271 108),(R Z6796 u34 34),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3160,(R (R (R Z7689 u34 34) u94 94) u104 104),Z3160,Z3160⟩⟩,⟨⟨(R Z695 u6 6),Z4596,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1446,(R Z5992 u34 34),Z1446,Z1446⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),Z7086,(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,Z3418⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4838 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1653 u94 94),Z6343,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2697 116),(R (R Z7343 u34 34) u94 94),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,(R (R Z4894 u8 8) u56 56),Z927,Z927⟩,⟨Z1765,(R Z6451 u94 94),Z1765,Z1765⟩,⟨Z2762,(R (R Z7376 u104 104) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u70 Z288 70),(R Z4015 u8 8),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1134,(R Z5264 u56 56),Z1134,Z1134⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6626 u104 104) u128 128),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2952 57),(R Z7525 u34 34),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z560,Z4380,Z560,Z560⟩,⟨Z1318,(R Z5689 u56 56),Z1318,Z1318⟩,⟨Z2341,(R (R Z6838 u94 94) u128 128),Z2341,Z2341⟩,⟨Z3213,(R (R Z7733 u34 34) u104 104),Z3213,Z3213⟩⟩,⟨⟨Z752,Z4692,Z752,Z752⟩,⟨Z1513,(R Z6138 u104 104),Z1513,Z1513⟩,⟨(R u116 Z2578 116),(R Z7128 u34 34),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4980,Z985,Z985⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6481,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2803,Z7428,Z2803,Z2803⟩⟩,⟨⟨Z335,Z4100,Z335,Z335⟩,⟨Z1183,Z5400,Z1183,Z1183⟩,⟨(R u108 Z2145 108),(R Z6740 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7634 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z634,Z4468,Z634,Z634⟩,⟨(R u91 Z1382 91),Z5773,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2377,Z6871,Z2377,Z2377⟩,⟨Z3280,(R Z7773 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R Z799 u8 8),(R Z4753 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),Z6258,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2623 116),(R Z7162 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1025 116),Z5081,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1892 101),(R (R Z6504 u94 94) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2852,(R (R Z7452 u34 34) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z396,Z4183,Z396,Z396⟩,⟨(R (R Z1225 u8 8) u56 56),Z5443,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2254 108),Z6779,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3118 57),(R Z7659 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4536,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),Z5958,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,Z7070,Z2435,Z2435⟩,⟨Z3357,(R Z7842 u128 128),Z3357,Z3357⟩⟩,⟨⟨Z821,(R Z4803 u8 8),Z821,Z821⟩,⟨Z1615,(R Z6310 u34 34),Z1615,Z1615⟩,⟨(R u116 Z2684 116),Z7311,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3602⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3868,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5139,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6557 u34 34),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2933 121),(R Z7502 u34 34),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4299 u56 56),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1247,(R Z5594 u56 56),Z1247,Z1247⟩,⟨(R u108 Z2275 108),Z6803,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3172,(R (R (R Z7696 u34 34) u94 94) u128 128),Z3172,Z3172⟩⟩,⟨⟨(R u70 Z712 70),Z4616,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1473 u21 21),Z5996,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2503 57),Z7093,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3441⟩,⟨⟨Z885,(R Z4852 u8 8),Z885,Z885⟩,⟨(R Z1657 u128 128),Z6356,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u37 Z2703 37),(R Z7350 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3747,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z933,Z4904,Z933,Z933⟩,⟨Z1812,(R Z6455 u34 34),Z1812,Z1812⟩,⟨(R (R Z2777 u38 38) u56 56),Z7399,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),(R (R Z4036 u8 8) u56 56),(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨Z1154,Z5314,Z1154,Z1154⟩,⟨Z2086,Z6668,Z2086,Z2086⟩,⟨(R u121 Z2973 121),(R Z7531 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4400,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1329,(R Z5734 u56 56),Z1329,Z1329⟩,⟨(R Z2353 u38 38),(R Z6845 u34 34),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7740 u34 34) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z761,Z4708,Z761,Z761⟩,⟨Z1518,(R Z6166 u128 128),Z1518,Z1518⟩,⟨(R u116 Z2582 116),(R Z7135 u34 34),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨Z995,(R Z5032 u56 56),Z995,Z995⟩,⟨(R u108 Z1859 108),(R Z6489 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2819,(R (R Z7434 u34 34) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R Z349 u69 69),Z4120,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1188 85),Z5415,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2157 108),(R Z6747 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7641 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z643,Z4484,Z643,Z643⟩,⟨(R u91 Z1387 91),(R Z5839 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2381,(R Z6882 u128 128),Z2381,Z2381⟩,⟨Z3319,Z7785,Z3319,Z3319⟩⟩,⟨⟨Z804,(R Z4766 u8 8),Z804,Z804⟩,⟨(R u91 Z1580 91),Z6284,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,Z7295,Z2632,Z2632⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1030 116),Z5092,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1898 101),(R Z6524 u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2856,Z7459,Z2856,Z2856⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4204,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1233,(R Z5460 u56 56),Z1233,Z1233⟩,⟨(R u108 Z2261 108),Z6784,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),(R (R Z7666 u104 104) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z675,Z4548,Z675,Z675⟩,⟨(R u91 Z1421 91),Z5974,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2443 47),(R Z7074 u104 104),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3385⟩,⟨⟨Z828,(R Z4816 u8 8),Z828,Z828⟩,⟨Z1621,Z6316,Z1621,Z1621⟩,⟨(R u116 Z2688 116),Z7318,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3614⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3881,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1095,Z5147,Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R Z6562 u34 34),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),Z7509,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4312,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1251,Z5601,Z1251,Z1251⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6820,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨Z3178,(R Z7703 u94 94),Z3178,Z3178⟩⟩,⟨⟨Z726,Z4640,Z726,Z726⟩,⟨(R u85 Z1493 85),Z6018,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2541,Z7109,Z2541,Z2541⟩,Z3447⟩,⟨⟨Z898,(R Z4861 u8 8),Z898,Z898⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6362 u34 34),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2722 u21 21),(R (R Z7354 u34 34) u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z945 27),Z4914,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1817,Z6459,Z1817,Z1817⟩,⟨Z2784,(R Z7403 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z300,Z4052,Z300,Z300⟩,⟨Z1168,(R Z5348 u56 56),Z1168,Z1168⟩,⟨(R u121 Z2102 121),(R Z6706 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2977 121),(R Z7543 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4424,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1357 u74 74),(R Z5747 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2362,Z6850,Z2362,Z2362⟩,⟨Z3265,(R (R (R Z7747 u34 34) u104 104) u128 128),Z3265,Z3265⟩⟩,⟨⟨(R Z773 u111 111),Z4724,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1524,Z6236,Z1524,Z1524⟩,⟨Z2586,Z7142,Z2586,Z2586⟩,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3810,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1006,Z5059,Z1006,Z1006⟩,⟨(R u37 Z1880 37),(R (R Z6494 u34 34) u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2829 u56 56),(R Z7441 u94 94),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u70 Z381 70),Z4140,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1199,Z5431,Z1199,Z1199⟩,⟨(R u47 Z2181 47),(R Z6768 u94 94),(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7646 u34 34),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z650,Z4504,Z650,Z650⟩,⟨(R u91 Z1391 91),Z5850,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2392 47),(R Z7057 u94 94),(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3331,(R Z7805 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z811,(R Z4784 u8 8),Z811,Z811⟩,⟨(R u91 Z1590 91),Z6301,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2675 116),(R Z7299 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1035 116),Z5104,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1936 101),(R (R Z6531 u94 94) u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2889,(R Z7466 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z460 10),Z4247,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1237,(R Z5490 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2265 108),Z6791,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3144 121),Z7685,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4576 u56 56),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1425 91),(R Z5988 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,(R Z7081 u128 128),Z2450,Z2450⟩,Z3412⟩,⟨⟨(R Z852 u21 21),(R Z4833 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1629,Z6328,Z1629,Z1629⟩,⟨(R u116 Z2693 116),(R Z7335 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3642⟩⟩,⟨⟨⟨Z190,(R Z3977 u8 8),Z190,Z190⟩,⟨Z1113,Z5197,Z1113,Z1113⟩,⟨(R u37 Z1974 37),Z6580,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2944 121),(R Z7513 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4344,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5616,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6827,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3201,(R (R Z7710 u94 94) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u47 Z733 47),(R Z4659 u56 56),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1503,Z6110,Z1503,Z1503⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z7117 u128 128),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3470⟩,⟨⟨Z906,(R Z4865 u8 8),Z906,Z906⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6372 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7361 u34 34) u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,(R Z4884 u8 8),Z920,Z920⟩,⟨Z1761,(R Z6398 u128 128),Z1761,Z1761⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7371 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4000 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1128 85),Z5236,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6618 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R (R Z7521 u94 94) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4364,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5656,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R Z6833 u94 94),Z2329,Z2329⟩,⟨(R Z3209 u94 94),(R Z7730 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u47 Z742 47),(R Z4680 u56 56),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1509,(R Z6130 u34 34),Z1509,Z1509⟩,⟨Z2573,(R Z7125 u94 94),Z2573,Z2573⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4937,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1846 108),Z6470,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2800,(R Z7424 u34 34),Z2800,Z2800⟩⟩,⟨⟨Z326,Z4093,Z326,Z326⟩,⟨(R u85 Z1178 85),Z5372,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u10 Z2124 10),(R Z6737 u94 94),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2982 121),(R Z7556 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4456 u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1379 91),Z5752,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,(R Z6860 u104 104),Z2371,Z2371⟩,⟨Z3274,(R (R Z7767 u34 34) u128 128),Z3274,Z3274⟩⟩,⟨⟨Z778,(R Z4744 u8 8),Z778,Z778⟩,⟨(R u27 Z1558 27),(R Z6250 u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2618 u52 52),(R (R Z7151 u104 104) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z5072,Z1018,Z1018⟩,⟨(R u101 Z1889 101),(R (R Z6501 u94 94) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2841,(R Z7447 u34 34),Z2841,Z2841⟩⟩,⟨⟨(R u70 Z390 70),Z4168,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1222 u8 8),(R Z5439 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2251 108),Z6776,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3106 57),Z7654,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4524,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),(R Z5870 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2404 47),Z7065,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3352,(R (R Z7817 u104 104) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z818,(R (R Z4795 u8 8) u56 56),Z818,Z818⟩,⟨(R u91 Z1598 91),(R Z6306 u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2680 116),Z7308,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3593⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨(R u85 Z1073 85),Z5127,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R Z6540 u34 34) u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R u57 Z2926 57),Z7486,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z472 10),Z4280,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1243,(R Z5583 u56 56),Z1243,Z1243⟩,⟨(R u108 Z2272 108),Z6797,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3166,(R (R Z7691 u34 34) u94 94),Z3166,Z3166⟩⟩,⟨⟨(R u70 Z699 70),Z4600,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1447,Z5993,Z1447,Z1447⟩,⟨(R u57 Z2490 57),(R Z7087 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3420⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4845 u8 8) u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6344,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2698 116),(R Z7344 u94 94),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3743,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,(R (R Z4898 u8 8) u56 56),Z930,Z930⟩,⟨Z1773,(R Z6452 u94 94),Z1773,Z1773⟩,⟨Z2771,Z7385,Z2771,Z2771⟩⟩,⟨⟨(R u70 Z289 70),(R Z4028 u8 8),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u70 Z1137 70),(R Z5294 u56 56),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6628 u104 104) u128 128),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2953 57),(R Z7528 u34 34),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,Z4388,Z565,Z565⟩,⟨(R u10 Z1321 10),Z5691,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2348,(R Z6839 u34 34),Z2348,Z2348⟩,⟨(R u47 Z3219 47),(R Z7735 u34 34),(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z753,(R Z4696 u56 56),Z753,Z753⟩,⟨Z1515,(R Z6140 u104 104),Z1515,Z1515⟩,⟨(R u116 Z2579 116),(R (R Z7129 u34 34) u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4989,Z989,Z989⟩,⟨(R u108 Z1853 108),Z6482,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2804,Z7431,Z2804,Z2804⟩⟩,⟨⟨Z336,(R Z4108 u56 56),Z336,Z336⟩,⟨Z1184,Z5401,Z1184,Z1184⟩,⟨Z2148,Z6742,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7635 u94 94) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z639,Z4472,Z639,Z639⟩,⟨(R u91 Z1383 91),(R Z5785 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2378,Z6872,Z2378,Z2378⟩,⟨Z3283,(R Z7774 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z801 u8 8),(R Z4755 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1566 27),(R Z6262 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2626 116),Z7170,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1026,(R Z5084 u56 56),Z1026,Z1026⟩,⟨(R u101 Z1894 101),(R Z6510 u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2853,(R Z7453 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z404 u104 104),Z4184,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5452,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2255 108),Z6781,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3123 57),(R Z7661 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z671,(R Z4539 u56 56),Z671,Z671⟩,⟨(R u27 Z1402 27),Z5966,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2437 47),(R Z7071 u94 94),(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3359,(R Z7852 u128 128),Z3359,Z3359⟩⟩,⟨⟨Z823,(R (R Z4809 u8 8) u56 56),Z823,Z823⟩,⟨Z1617,(R Z6311 u34 34),Z1617,Z1617⟩,⟨(R u116 Z2685 116),(R Z7312 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3603⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3873,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5141,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1961 37),(R Z6558 u34 34),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),Z7503,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4300 u56 56),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1248,Z5596,Z1248,Z1248⟩,⟨Z2276,Z6804,Z2276,Z2276⟩,⟨Z3173,(R (R Z7697 u94 94) u104 104),Z3173,Z3173⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4620,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u85 Z1487 85),(R Z5998 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2516 121),(R Z7094 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩,⟨⟨Z894,(R Z4853 u8 8),Z894,Z894⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6358 u94 94),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u37 Z2706 37),(R Z7351 u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3749,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,Z4905,Z934,Z934⟩,⟨Z1813,(R Z6456 u34 34),Z1813,Z1813⟩,⟨(R Z2778 u38 38),(R Z7400 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),(R Z4040 u8 8),(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨Z1156,Z5316,Z1156,Z1156⟩,⟨(R u121 Z2093 121),(R Z6670 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),Z7533,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4404,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1348,Z5735,Z1348,Z1348⟩,⟨(R Z2354 u38 38),(R Z6846 u34 34),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3259 u128 128),(R (R Z7742 u34 34) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z764,(R Z4712 u56 56),Z764,Z764⟩,⟨Z1519,Z6233,Z1519,Z1519⟩,⟨(R u116 Z2583 116),(R (R Z7136 u34 34) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3789,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1000,(R Z5038 u56 56),Z1000,Z1000⟩,⟨(R u116 Z1860 116),(R Z6490 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2821,(R Z7435 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R Z350 u69 69),Z4124,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1189 85),Z5417,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2160,Z6764,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7642 u94 94) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z644,Z4488,Z644,Z644⟩,⟨(R u91 Z1388 91),(R Z5847 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2383 47),Z7053,(R u47 Z2383 47),(R u47 Z2383 47)⟩,⟨Z3321,(R Z7786 u128 128),Z3321,Z3321⟩⟩,⟨⟨Z805,(R Z4770 u8 8),Z805,Z805⟩,⟨(R u91 Z1584 91),Z6293,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,(R Z7296 u94 94),Z2639,Z2639⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1031 116),Z5095,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1899 101),(R Z6526 u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2857,(R Z7460 u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z443 65),Z4212,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,Z5462,Z1234,Z1234⟩,⟨(R u108 Z2262 108),(R Z6785 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),Z7675,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4552,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1422 91),Z5976,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2444 47),Z7076,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3386⟩,⟨⟨Z830,(R Z4827 u8 8),Z830,Z830⟩,⟨Z1622,(R Z6318 u104 104),Z1622,Z1622⟩,⟨(R u116 Z2690 116),(R Z7332 u94 94),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3616⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,⟨Z1106,(R Z5174 u56 56),Z1106,Z1106⟩,⟨(R u37 Z1971 37),(R Z6564 u34 34),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),Z7510,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4319,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1252,(R Z5604 u56 56),Z1252,Z1252⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z6821 u104 104),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3180,(R (R Z7704 u94 94) u128 128),Z3180,Z3180⟩⟩,⟨⟨(R u47 Z728 47),Z4652,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1496 u94 94),Z6020,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2548,(R Z7110 u104 104),Z2548,Z2548⟩,Z3449⟩,⟨⟨Z901,(R Z4862 u8 8),Z901,Z901⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6364 u34 34),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2729 101),(R Z7356 u34 34),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3755,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z951 27),Z4922,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1818,Z6460,Z1818,Z1818⟩,⟨Z2790,Z7405,Z2790,Z2790⟩⟩,⟨⟨(R Z321 u8 8),Z4060,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1170 u21 21),Z5352,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2106 121),Z6732,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),(R Z7544 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z608,Z4428,Z608,Z608⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z5748 u56 56),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2365,Z6853,Z2365,Z2365⟩,⟨Z3267,(R Z7756 u34 34),Z3267,Z3267⟩⟩,⟨⟨(R Z774 u111 111),Z4728,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1525,Z6237,Z1525,Z1525⟩,⟨Z2587,Z7143,Z2587,Z2587⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1011 u52 52),Z5060,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1881 37),(R (R Z6495 u34 34) u94 94),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2830 u56 56),(R Z7442 u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u70 Z382 70),Z4144,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨(R u108 Z2198 108),(R Z6769 u34 34),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7649 u34 34),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z654,Z4508,Z654,Z654⟩,⟨(R u91 Z1392 91),Z5851,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2394 47),(R Z7058 u34 34),(R u47 Z2394 47),(R u47 Z2394 47)⟩,⟨Z3337,(R Z7806 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z812,(R Z4786 u8 8),Z812,Z812⟩,⟨(R u91 Z1591 91),Z6302,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2676 116),Z7301,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1036,Z5116,Z1036,Z1036⟩,⟨(R u101 Z1937 101),(R (R Z6532 u94 94) u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u116 Z2892 116),(R (R Z7467 u104 104) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z462 10),Z4248,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1238,(R Z5503 u56 56),Z1238,Z1238⟩,⟨(R u108 Z2266 108),(R Z6792 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3150 121),(R Z7686 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4580,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1426 91),(R Z5989 u34 34),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2451,Z7083,Z2451,Z2451⟩,Z3413⟩,⟨⟨(R u65 Z859 65),(R (R Z4834 u8 8) u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1631,Z6338,Z1631,Z1631⟩,⟨(R u116 Z2694 116),Z7337,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3644⟩⟩,⟨⟨⟨Z191,(R Z3979 u8 8),Z191,Z191⟩,⟨(R u85 Z1122 85),Z5208,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1996 101),Z6590,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2945 121),(R (R Z7514 u94 94) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4348,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5634 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),(R Z6828 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3205 u128 128),(R (R (R Z7711 u94 94) u104 104) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z735,(R Z4660 u56 56),Z735,Z735⟩,⟨Z1504,Z6114,Z1504,Z1504⟩,⟨(R (R Z2567 u34 34) u52 52),(R (R Z7118 u34 34) u94 94),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,Z3471⟩,⟨⟨Z907,(R Z4866 u8 8),Z907,Z907⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6377,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2738 101),(R Z7362 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R (R Z4885 u8 8) u56 56),Z924,Z924⟩,⟨Z1762,(R Z6449 u94 94),Z1762,Z1762⟩,⟨Z2753,(R Z7374 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u70 Z284 70),(R Z4004 u8 8),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z5245,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6620 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2950 57),(R Z7522 u34 34),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4368,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5659 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2332,(R Z6836 u94 94),Z2332,Z2332⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7731 u94 94) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u47 Z744 47),Z4684,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1511,(R Z6132 u34 34),Z1511,Z1511⟩,⟨Z2574,(R Z7126 u94 94),Z2574,Z2574⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4953,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1847 116),Z6471,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2801,Z7425,Z2801,Z2801⟩⟩,⟨⟨Z331,Z4095,Z331,Z331⟩,⟨Z1181,(R Z5378 u56 56),Z1181,Z1181⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z6738 u34 34),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨Z2998,Z7564,Z2998,Z2998⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨(R u91 Z1380 91),(R Z5764 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,(R Z6861 u104 104),Z2374,Z2374⟩,⟨Z3276,(R (R Z7768 u34 34) u128 128),Z3276,Z3276⟩⟩,⟨⟨Z783,(R Z4751 u8 8),Z783,Z783⟩,⟨(R u27 Z1560 27),(R Z6254 u34 34),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2619 u52 52),Z7160,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3547⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨(R u116 Z1019 116),Z5073,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1890 101),(R (R Z6502 u94 94) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2842,(R Z7450 u34 34),Z2842,Z2842⟩⟩,⟨⟨(R u70 Z391 70),(R Z4176 u56 56),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1223 u56 56),Z5441,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2252 108),Z6777,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3110 57),Z7657,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4528,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1399 27),(R Z5871 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2406 47),Z7066,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3353,Z7840,Z3353,Z3353⟩⟩,⟨⟨Z819,(R Z4800 u8 8),Z819,Z819⟩,⟨Z1606,(R Z6308 u94 94),Z1606,Z1606⟩,⟨(R u116 Z2682 116),(R Z7309 u94 94),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨(R u85 Z1077 85),Z5136,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1958,(R Z6546 u34 34),Z1958,Z1958⟩,⟨(R u57 Z2929 57),(R Z7487 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4284,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1244,Z5587,Z1244,Z1244⟩,⟨(R u108 Z2273 108),(R Z6798 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3168,(R (R Z7694 u34 34) u94 94),Z3168,Z3168⟩⟩,⟨⟨Z701,(R Z4608 u56 56),Z701,Z701⟩,⟨(R Z1469 u21 21),Z5994,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2493 57),Z7089,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3432⟩,⟨⟨Z883,(R Z4847 u8 8),Z883,Z883⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6346 u128 128),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2699 116),(R (R Z7345 u94 94) u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3745,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,(R (R Z4899 u8 8) u56 56),Z931,Z931⟩,⟨Z1787,(R Z6453 u34 34),Z1787,Z1787⟩,⟨(R (R Z2774 u38 38) u56 56),Z7386,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z293 70),(R (R Z4033 u8 8) u56 56),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u70 Z1140 70),Z5297,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2064,Z6662,Z2064,Z2064⟩,⟨(R u57 Z2954 57),(R Z7529 u34 34),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4392,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u10 Z1324 10),Z5710,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2350 u38 38),(R (R Z6840 u34 34) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3233,(R Z7738 u34 34),Z3233,Z3233⟩⟩,⟨⟨Z755,Z4700,Z755,Z755⟩,⟨Z1516,Z6146,Z1516,Z1516⟩,⟨(R u116 Z2580 116),(R Z7131 u34 34),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z5003,Z990,Z990⟩,⟨(R u116 Z1854 116),Z6483,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2805,Z7432,Z2805,Z2805⟩⟩,⟨⟨(R Z347 u69 69),Z4112,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1186 85),Z5402,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2154 108),Z6745,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7637 u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z640,Z4476,Z640,Z640⟩,⟨(R u91 Z1384 91),(R Z5813 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2379,(R Z6873 u128 128),Z2379,Z2379⟩,⟨(R Z3288 u56 56),(R (R Z7775 u104 104) u128 128),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4762 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1570 27),Z6270,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2627 116),(R Z7171 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,Z5089,Z1027,Z1027⟩,⟨(R u101 Z1895 101),(R Z6512 u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2854,Z7455,Z2854,Z2854⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨(R (R Z1227 u8 8) u56 56),Z5454,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),(R Z6782 u94 94),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3132 121),(R Z7664 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4540 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1403 27),Z5970,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2438 47),(R Z7072 u34 34),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3382⟩,⟨⟨Z826,(R Z4811 u8 8),Z826,Z826⟩,⟨Z1618,(R Z6312 u34 34),Z1618,Z1618⟩,⟨(R u116 Z2686 116),Z7314,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3604⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3875,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5144 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1962 37),(R Z6559 u34 34),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),(R Z7504 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4304,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1249,Z5598,Z1249,Z1249⟩,⟨(R u47 (R u37 Z2278 37) 47),(R Z6818 u94 94),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3174,(R Z7699 u94 94),Z3174,Z3174⟩⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨(R u85 Z1488 85),Z6006,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u121 Z2529 121),(R Z7107 u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3445⟩,⟨⟨Z895,(R (R Z4855 u8 8) u56 56),Z895,Z895⟩,⟨Z1659,(R Z6360 u94 94),Z1659,Z1659⟩,⟨(R u37 Z2708 37),(R (R Z7352 u94 94) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z4908,Z935,Z935⟩,⟨Z1814,Z6457,Z1814,Z1814⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7401 u34 34),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),(R Z4044 u8 8),(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨Z1158,(R Z5323 u56 56),Z1158,Z1158⟩,⟨(R u121 Z2096 121),Z6702,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2975 121),Z7536,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z596,Z4412,Z596,Z596⟩,⟨(R (R Z1354 u74 74) u94 94),Z5736,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R Z2355 u38 38),(R (R Z6847 u34 34) u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7745 u34 34) u104 104),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z771,(R Z4716 u56 56),Z771,Z771⟩,⟨Z1521,Z6234,Z1521,Z1521⟩,⟨Z2584,(R Z7137 u104 104),Z2584,Z2584⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R Z5053 u56 56),Z1001,Z1001⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6491 u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2824,(R (R Z7436 u94 94) u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z352 u69 69),Z4127,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1190 85),Z5418,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2168 u74 74),Z6765,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7643 u34 34),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z645,Z4496,Z645,Z645⟩,⟨(R u91 Z1389 91),(R Z5848 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2388 47),Z7054,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3323,Z7794,Z3323,Z3323⟩⟩,⟨⟨Z806,(R Z4777 u8 8),Z806,Z806⟩,⟨(R u91 Z1585 91),Z6294,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,(R Z7297 u34 34),Z2646,Z2646⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1033 116),(R Z5098 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1901 101),(R (R Z6529 u94 94) u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2858,(R Z7462 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z450 65),Z4220,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1235,Z5463,Z1235,Z1235⟩,⟨(R u108 Z2263 108),Z6787,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3142 121),Z7676,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4564,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1423 91),Z5982,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2445 47),Z7079,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3388⟩,⟨⟨(R u1 Z833 1),(R Z4828 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1626,(R Z6320 u104 104),Z1626,Z1626⟩,⟨(R u116 Z2691 116),(R Z7333 u34 34),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3619⟩⟩,⟨⟨⟨Z188,Z3890,Z188,Z188⟩,⟨Z1108,Z5176,Z1108,Z1108⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6566 u34 34) u128 128),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u121 Z2942 121),(R Z7511 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4320,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1253,Z5606,Z1253,Z1253⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6823,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3181,(R (R Z7706 u94 94) u104 104),Z3181,Z3181⟩⟩,⟨⟨Z729,Z4656,Z729,Z729⟩,⟨Z1501,Z6022,Z1501,Z1501⟩,⟨(R (R Z2562 u34 34) u52 52),Z7112,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3456⟩,⟨⟨Z904,(R Z4863 u8 8),Z904,Z904⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6366,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2732 101),(R Z7359 u34 34),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4924,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1825,(R Z6462 u104 104),Z1825,Z1825⟩,⟨Z2792,Z7408,Z2792,Z2792⟩⟩,⟨⟨(R Z322 u8 8),Z4068,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1175 85),Z5366,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2109 121),Z6733,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2979 121),(R (R Z7545 u104 104) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4432,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1364 27),(R Z5749 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2367,Z6854,Z2367,Z2367⟩,⟨Z3268,(R Z7757 u34 34),Z3268,Z3268⟩⟩,⟨⟨(R Z775 u111 111),Z4732,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1526,Z6238,Z1526,Z1526⟩,⟨Z2592,(R Z7146 u104 104),Z2592,Z2592⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1013 u52 52),Z5062,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1883 37),(R (R Z6496 u34 34) u94 94),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2831 u56 56),(R (R Z7443 u94 94) u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z384,Z4148,Z384,Z384⟩,⟨Z1202,Z5433,Z1202,Z1202⟩,⟨(R u108 Z2205 108),Z6770,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7650 u34 34),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z656,Z4512,Z656,Z656⟩,⟨(R u91 Z1393 91),Z5852,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2395 47),Z7059,(R u47 Z2395 47),(R u47 Z2395 47)⟩,⟨Z3339,(R (R Z7807 u104 104) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z815,(R Z4787 u8 8),Z815,Z815⟩,⟨(R u91 Z1592 91),Z6303,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2677 116),Z7304,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1069 85),Z5117,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R u70 Z1938 70) 101),(R Z6534 u34 34),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨(R u116 Z2898 116),Z7476,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u10 Z463 10),Z4252,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1240,(R Z5505 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2268 108),Z6794,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3155,(R Z7687 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z687,Z4584,Z687,Z687⟩,⟨(R u91 Z1427 91),(R Z5990 u34 34),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,(R Z7084 u94 94),Z2455,Z2455⟩,Z3415⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4835 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1640,Z6341,Z1640,Z1640⟩,⟨(R u116 Z2695 116),Z7340,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3645⟩⟩,⟨⟨⟨Z192,(R Z3980 u8 8),Z192,Z192⟩,⟨(R u85 (R u70 Z1124 70) 85),Z5209,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u101 Z1997 101),Z6592,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2946,(R Z7516 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z546 91),(R Z4355 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5636,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z6829 u34 34) u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7720 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u47 Z737 47),Z4664,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1505,Z6122,Z1505,Z1505⟩,⟨(R u116 Z2568 116),(R Z7119 u94 94),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3472⟩,⟨⟨Z908,(R Z4867 u8 8),Z908,Z908⟩,⟨Z1752,Z6378,Z1752,Z1752⟩,⟨(R u101 Z2740 101),Z7364,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z925,(R Z4887 u8 8),Z925,Z925⟩,⟨Z1763,(R Z6450 u94 94),Z1763,Z1763⟩,⟨Z2758,(R Z7375 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u70 Z287 70),(R Z4008 u8 8),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u70 Z1133 70),Z5261,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6622 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2951 57),(R (R Z7523 u34 34) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4376,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,Z5661,Z1307,Z1307⟩,⟨Z2333,(R Z6837 u94 94),Z2333,Z2333⟩,⟨Z3211,(R (R Z7732 u94 94) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z751,Z4688,Z751,Z751⟩,⟨Z1512,Z6136,Z1512,Z1512⟩,⟨Z2577,(R (R Z7127 u94 94) u128 128),Z2577,Z2577⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4964,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,Z6472,Z1848,Z1848⟩,⟨Z2802,(R Z7426 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z332,Z4096,Z332,Z332⟩,⟨Z1182,(R Z5399 u56 56),Z1182,Z1182⟩,⟨(R u108 Z2144 108),Z6739,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7633 u34 34) u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,Z4464,Z621,Z621⟩,⟨(R u91 Z1381 91),(R Z5770 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,(R (R Z6862 u104 104) u128 128),Z2376,Z2376⟩,⟨Z3277,(R Z7770 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R Z798 u8 8),(R Z4752 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1564 27),(R Z6256 u34 34),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2621 116),Z7161,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3822,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1022 116),Z5077,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1891 101),(R (R Z6503 u94 94) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2847,(R Z7451 u34 34),Z2847,Z2847⟩⟩,⟨⟨(R u70 Z393 70),Z4180,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5442,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R Z6778 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3112 57),Z7658,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4532,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),Z5872,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2407 47),Z7068,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3355,(R Z7841 u128 128),Z3355,Z3355⟩⟩,⟨⟨Z820,(R Z4802 u8 8),Z820,Z820⟩,⟨Z1609,(R Z6309 u34 34),Z1609,Z1609⟩,⟨(R u116 Z2683 116),(R Z7310 u34 34),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3599⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5138,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1959 37),(R Z6548 u34 34),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),(R Z7488 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4288,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1246,Z5591,Z1246,Z1246⟩,⟨(R u108 Z2274 108),Z6800,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3169,(R (R Z7695 u34 34) u94 94),Z3169,Z3169⟩⟩,⟨⟨(R u70 Z706 70),Z4612,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1470,Z5995,Z1470,Z1470⟩,⟨(R u57 Z2499 57),Z7092,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3437⟩,⟨⟨Z884,(R Z4849 u8 8),Z884,Z884⟩,⟨(R (R Z1656 u94 94) u128 128),Z6354,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2700,(R Z7347 u94 94),Z2700,Z2700⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,(R (R Z4900 u8 8) u56 56),Z932,Z932⟩,⟨Z1788,(R Z6454 u34 34),Z1788,Z1788⟩,⟨(R (R Z2776 u38 38) u56 56),Z7395,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),(R (R Z4035 u8 8) u56 56),(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨Z1148,(R Z5309 u56 56),Z1148,Z1148⟩,⟨(R u57 Z2067 57),Z6666,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R (R Z7530 u34 34) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4396,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u10 Z1327 10),Z5733,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2351 u38 38),(R Z6842 u34 34),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3252,(R Z7739 u34 34),Z3252,Z3252⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨Z1517,Z6158,Z1517,Z1517⟩,⟨(R u116 Z2581 116),(R Z7134 u34 34),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3495⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,Z5011,Z992,Z992⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6486,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2806,(R Z7433 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z348 u69 69),Z4116,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1187 85),(R Z5413 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2155 108),Z6746,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7640 u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z642,Z4480,Z642,Z642⟩,⟨(R u91 Z1385 91),(R Z5834 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2380,Z6881,Z2380,Z2380⟩,⟨Z3317,Z7784,Z3317,Z3317⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4764 u8 8) u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1571 27),Z6282,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2630 116),Z7293,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1028 116),Z5091,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1896 101),(R Z6522 u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2855,Z7458,Z2855,Z2855⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4195,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1229,Z5457,Z1229,Z1229⟩,⟨(R u108 Z2260 108),(R Z6783 u34 34),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),(R Z7665 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z674,Z4544,Z674,Z674⟩,⟨(R u27 Z1404 27),Z5972,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2439 47),Z7073,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3384⟩,⟨⟨Z827,(R Z4815 u8 8),Z827,Z827⟩,⟨Z1620,Z6314,Z1620,Z1620⟩,⟨(R u116 Z2687 116),Z7317,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3613⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3879,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5146,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u47 (R u37 Z1969 37) 47),(R Z6560 u34 34),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z2939 121),Z7506,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z483 10),Z4308,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1250,Z5599,Z1250,Z1250⟩,⟨(R u37 Z2285 37),(R Z6819 u34 34),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3175,(R Z7702 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z725,(R Z4636 u56 56),Z725,Z725⟩,⟨Z1489,Z6008,Z1489,Z1489⟩,⟨Z2537,(R Z7108 u34 34),Z2537,Z2537⟩,Z3446⟩,⟨⟨Z896,(R Z4857 u8 8),Z896,Z896⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6361 u34 34),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2712 37),(R Z7353 u34 34),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z4910,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1815,Z6458,Z1815,Z1815⟩,⟨Z2781,Z7402,Z2781,Z2781⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),(R Z4048 u8 8),(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨Z1167,Z5341,Z1167,Z1167⟩,⟨(R u121 Z2100 121),Z6704,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2976 121),(R Z7540 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4416,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1356 u74 74) u94 94),Z5737,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2358,(R Z6848 u104 104),Z2358,Z2358⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7746 u34 34) u104 104),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4720 u56 56),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1523,Z6235,Z1523,Z1523⟩,⟨Z2585,Z7139,Z2585,Z2585⟩,Z3510⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3805,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1003,Z5056,Z1003,Z1003⟩,⟨(R u37 Z1879 37),(R Z6492 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2827 u56 56),(R Z7438 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u70 Z380 70),Z4128,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨Z2170,Z6767,Z2170,Z2170⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7644 u34 34) u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z647,(R Z4500 u56 56),Z647,Z647⟩,⟨(R u91 Z1390 91),(R Z5849 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2389 47),Z7056,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3327,(R Z7795 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z807,(R (R Z4780 u8 8) u56 56),Z807,Z807⟩,⟨(R u91 Z1586 91),Z6295,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2674 116),Z7298,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1034 116),Z5100,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6530 u94 94) u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u116 Z2886 116),(R Z7465 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4240 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1236,(R Z5469 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2264 108),Z6790,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3143 121),(R Z7677 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z681,(R Z4573 u56 56),Z681,Z681⟩,⟨(R u91 Z1424 91),(R Z5986 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,Z7080,Z2449,Z2449⟩,Z3390⟩,⟨⟨(R u1 Z840 1),(R Z4831 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1627,Z6326,Z1627,Z1627⟩,⟨(R u116 Z2692 116),Z7334,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3620⟩⟩,⟨⟨⟨Z189,Z3891,Z189,Z189⟩,⟨Z1110,(R Z5189 u56 56),Z1110,Z1110⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z6570 u104 104),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u121 Z2943 121),(R (R Z7512 u34 34) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4328,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5607,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z6826,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3192,(R (R Z7709 u94 94) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z732,(R Z4657 u56 56),Z732,Z732⟩,⟨Z1502,(R Z6026 u128 128),Z1502,Z1502⟩,⟨(R (R Z2564 u34 34) u52 52),Z7115,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,Z3469⟩,⟨⟨Z905,(R (R Z4864 u8 8) u56 56),Z905,Z905⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6370 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2734 101),(R Z7360 u34 34),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4925,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z6464 u104 104),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2794,Z7409,Z2794,Z2794⟩⟩,⟨⟨(R Z323 u8 8),Z4076,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1176 85),(R Z5369 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2112,Z6734,Z2112,Z2112⟩,⟨(R u121 Z2980 121),Z7554,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4444,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),Z5750,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,(R Z6855 u128 128),Z2368,Z2368⟩,⟨Z3270,(R (R Z7758 u34 34) u128 128),Z3270,Z3270⟩⟩,⟨⟨(R Z776 u111 111),(R Z4734 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1553,Z6239,Z1553,Z1553⟩,⟨Z2594,(R Z7149 u104 104),Z2594,Z2594⟩,Z3539⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3814,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1014 u52 52),Z5066,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1885 37),(R Z6498 u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,(R Z7444 u34 34),Z2839,Z2839⟩⟩,⟨⟨Z385,Z4156,Z385,Z385⟩,⟨Z1206,Z5435,Z1206,Z1206⟩,⟨(R Z2222 u111 111),(R Z6771 u104 104),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7651 u34 34) u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z660,Z4516,Z660,Z660⟩,⟨Z1394,(R Z5865 u56 56),Z1394,Z1394⟩,⟨(R u47 Z2398 47),(R Z7060 u104 104),(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨Z3341,(R Z7815 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z816,(R Z4788 u8 8),Z816,Z816⟩,⟨(R u91 Z1596 91),Z6304,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2678 116),Z7305,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1070 85),(R Z5123 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1939 101),(R Z6536 u34 34),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7477,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z465 10),Z4264,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1241,(R Z5538 u56 56),Z1241,Z1241⟩,⟨(R u108 Z2270 108),(R Z6795 u94 94),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,(R (R Z7688 u34 34) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z690 10),Z4588,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1428 91),(R Z5991 u34 34),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2474 108),(R Z7085 u34 34),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3417⟩,⟨⟨(R u65 Z866 65),(R Z4836 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,Z6342,Z1649,Z1649⟩,⟨(R u116 Z2696 116),(R Z7342 u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3656⟩⟩,⟨⟨⟨Z193,(R Z3987 u8 8),Z193,Z193⟩,⟨(R u85 Z1125 85),Z5211,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2000 101),(R Z6606 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2947 57),(R Z7519 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4360,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5648 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R Z6830 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7721 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z738,Z4668,Z738,Z738⟩,⟨Z1506,(R Z6126 u94 94),Z1506,Z1506⟩,⟨(R u116 Z2570 116),(R (R Z7120 u94 94) u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3475⟩,⟨⟨Z909,(R Z4876 u8 8),Z909,Z909⟩,⟨Z1759,Z6390,Z1759,Z1759⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7367,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36016 ok36016)
