import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s35042 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 1026919682631073924) (lf 1144031962425442390) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 106115288670369) (lf 1116998268757999680) (lf 106115288670369) (lf 106115288670369)) (node (lf 16846266603) (lf 114361021104176) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205152082650513412) (lf 3285391) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154436111) (lf 16107503656) (lf 3154436111) (lf 3154436111)) (node (lf 745551) (lf 103363220307976) (lf 745551) (lf 745551)) (node (lf 1153054011597390000) (lf 8707709976285125509168) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7822230220957885309060) (lf 16913031292) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564823) (lf 1080959578281459736) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 103363488743436) (lf 16443416773) (lf 16443416773)) (node (lf 8658067517) (lf 129756331606096) (lf 8658067517) (lf 8658067517))) (node (node (lf 52229017165839) (lf 900818890849321012) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138605) (lf 9371972895929856196636) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664186958) (lf 129751902421006) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3318163))) (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 1144039662764933220) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 1144050660901109880) (lf 1728707) (lf 1728707)) (node (lf 132507057823949) (lf 140750642741316) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 147337511018500) (lf 3187075) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176731410574) (lf 11677728814) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432077) (lf 9445732839631948070920) (lf 14027432077) (lf 14027432077)) (node (lf 8389566565) (lf 130853695766576) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 6862963500321660567580) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 122055186694156) (lf 122609976533143) (lf 122609976533143)) (lf 2089087)) (node (node (lf 53328528793629) (lf 954865384912748602) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 1134999473396383784) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 6493974571253223391252) (lf 53332689952801) (lf 53332689952801)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966160048162) (lf 16107372568) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 98530627489893313900199942) (lf 81372987424776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 2097280) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95668115988618) (lf 10604339230) (lf 95668115988618) (lf 95668115988618)) (node (lf 106114751766697) (lf 139650460008506) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412361) (lf 81373255860236) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298276040562678857908) (lf 108864805060676) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 101715631349909) (lf 1134992877333479452) (lf 101715631349909) (lf 101715631349909)) (node (lf 16778756283) (lf 9150395794262824747036) (lf 16778756283) (lf 16778756283)) (node (lf 136353670561944) (lf 108861181181966) (lf 136353670561944) (lf 136353670561944)) (lf 1153061708313116862)) (node (node (lf 864779649745649816) (lf 1116998270033264704) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325087) (lf 1080969475228434476) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 8191237155624174780436) (lf 64328745918533) (lf 64328745918533)) (lf 3440927))) (node (node (node (lf 2617368583) (lf 3424613) (lf 2617368583) (lf 2617368583)) (node (lf 15906250925) (lf 126454307012636) (lf 15906250925) (lf 15906250925)) (node (lf 44535120437257) (lf 129751499767816) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144046262788374702) (lf 8781541979780278698016) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 138552827412566) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 1146892) (lf 14295916691) (lf 14295916691)) (node (lf 8523833403) (lf 8781713136357328388164) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946329101) (lf 864785695783780396) (lf 1946329101) (lf 1946329101)) (node (lf 35738221912093) (lf 9298059818845317169180) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389402709) (lf 8191237152325639897102) (lf 8389402709) (lf 8389402709)) (lf 141304359002305)) (node (node (lf 15369412771) (lf 963886877818667092) (lf 15369412771) (lf 15369412771)) (node (lf 96718788228421268288241696) (lf 9372080991117006307372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143297191) (lf 8707863083279293595668) (lf 131407143297191) (lf 131407143297191)) (lf 3309873)))) (node (node (node (node (lf 286727) (lf 3522881) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 126456924258400) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 1135039060378615872) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68726792478821) (lf 130853695766576) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 110511187370119) (lf 3391859) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679555) (lf 8191237149027105013768) (lf 1679555) (lf 1679555)) (node (lf 2056437) (lf 107763951239216) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 783709907374686232) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 8412426952121298173980) (lf 4362543157) (lf 4362543157)) (node (lf 1098995421161226388) (lf 107761535320076) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224768237) (lf 129757271130206) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014166282383) (lf 107214464090164) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 9298275991627431346204) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612375) (lf 9445795893325266255886) (lf 140202699612375) (lf 140202699612375)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3260747) (lf 1335435) (lf 1335435)) (node (lf 1333096278779019272) (lf 138554572824700) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 11953940565910847266882) (lf 7231754255613330292744) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132507057627309) (lf 130855172161606) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918820095354028164) (lf 3416479) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 26941189365801) (lf 102266661453876) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062963875027648652) (lf 8781713103371979554824) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7852564533) (lf 8781532987974186729532) (lf 7852564533) (lf 7852564533))) (node (node (lf 31338296188949) (lf 774704907143184412) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711688377) (lf 774704904257503260) (lf 16711688377) (lf 16711688377)) (node (lf 14430150809) (lf 129751768203276) (lf 14430150809) (lf 14430150809)) (lf 14093884496544365527102)) (node (node (lf 35736342732825) (lf 1116994971498381370) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 7379481350381815316524) (lf 8523358271) (lf 8523358271)) (node (lf 8657838113) (lf 8707583860102396117012) (lf 8657838113) (lf 8657838113)) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3195229) (lf 13221568645) (lf 13221568645)) (node (lf 4094042157) (lf 86871887822876) (lf 4094042157) (lf 4094042157)) (node (lf 127008023060679) (lf 7305577260705321746440) (lf 127008023060679) (lf 127008023060679)) (node (lf 13503516619794991923246) (lf 96767761055776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 11543863340) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544936) (lf 136352327729216) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 184724396580942) (lf 7231790286609372577804) (lf 184724396580942) (lf 184724396580942)) (node (lf 1693423836756607032) (lf 8191291225207982391364) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 101715631349897) (lf 900806796221415454) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 7822257242551085383708) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007707) (lf 8191075022739054264334) (lf 1007707) (lf 1007707)) (lf 70927023841377)) (node (node (lf 105563922088088) (lf 1144019867797536832) (lf 105563922088088) (lf 105563922088088)) (node (lf 17114325151) (lf 1080973873275011116) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 7674737328758622568468) (lf 15906676963) (lf 15906676963)) (lf 3326241))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 139648446742556) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614661) (lf 7231844327605877866504) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192107217) (lf 8781587015776552484896) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86321931657349) (lf 1138784) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443220149) (lf 1966176) (lf 16443220149) (lf 16443220149)) (node (lf 8043744303020015894674) (lf 6936696424625011425292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980598971) (lf 8781587036667273412678) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 1116987274916986924) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810925) (lf 9298113862040845713436) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567320846489043028) (lf 9445615749340171108366) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141304224751857)) (node (node (lf 12148088965) (lf 131955623551060) (lf 12148088965) (lf 12148088965)) (node (lf 106115691421873) (lf 131953073061934) (lf 106115691421873) (lf 106115691421873)) (node (lf 130857387475110) (lf 130851816718356) (lf 130857387475110) (lf 130857387475110)) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3227973) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 136348770959456) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933327044768) (lf 9372081002112122585152) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1639378441399517228) (lf 1540156) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 900812293645844612) (lf 3252619) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015240155279) (lf 109962706092076) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794243) (lf 8191246156226359771144) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 8191246178216592326704) (lf 2056403) (lf 2056403))) (node (node (lf 10268893319) (lf 900803497686532120) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 6346436651858344083484) (lf 4362543145) (lf 4362543145)) (node (lf 1540282755446259734) (lf 7674737324360576057356) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 141304224719037) (lf 130857722298476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365592719) (lf 131954483036212) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 774711501327269928) (lf 139100905971869) (lf 139100905971869)) (node (lf 122610177982622) (lf 107762072190996) (lf 122610177982622) (lf 122610177982622)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 11342766217) (lf 1144050657881211000) (lf 11342766217) (lf 11342766217)) (node (lf 112713432342661) (lf 76974940848136) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127393965) (lf 130855843250256) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 1369121227842879528) (lf 16107601972) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5436465167) (lf 5903597691702104670220) (lf 5436465167) (lf 5436465167)) (node (lf 16712114389) (lf 8781541995173441486908) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428900450345598984) (lf 900827138327379996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9150449853405299277976) (lf 9297933718055750565916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711852233) (lf 6493920524759159963662) (lf 16711852233) (lf 16711852233)) (lf 141304358887615)) (node (node (lf 10625612834976808796184) (lf 900825487919087680) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 6862999537914772619308) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 8191147083631627206676) (lf 7181475939) (lf 7181475939)) (lf 3277077))) (node (node (node (lf 1220741) (lf 3162463) (lf 1220741) (lf 1220741)) (node (lf 7315365933) (lf 98966515908636) (lf 7315365933) (lf 7315365933)) (node (lf 963880284776317062) (lf 87970057289736) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140203907735787) (lf 7674728328156437577760) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 1080969475564880040) (lf 16107765832) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14027423944) (lf 9445399575458545303564) (lf 14027423944) (lf 14027423944)) (node (lf 16712114361) (lf 9445669822222513602628) (lf 16712114361) (lf 16712114361))) (node (node (lf 6789122479188201341064) (lf 1134993976845107230) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846151899) (lf 7305703364793423233038) (lf 16846151899) (lf 16846151899)) (lf 70927023611969)) (node (node (lf 811043) (lf 109960491696200) (lf 811043) (lf 811043)) (node (lf 35738222010401) (lf 1116987273641721900) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906676933) (lf 8781541973183208931348) (lf 15906676933) (lf 15906676933)) (lf 3457321))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025420) (lf 16107421726) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912455614601) (lf 8707583853505326350344) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507191877809) (lf 8781650066171335786528) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136316053) (lf 15302418532) (lf 117110136316053) (lf 117110136316053)) (node (lf 516153) (lf 16644964472) (lf 516153) (lf 516153)) (node (lf 46734814781461) (lf 87970325725196) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 129755660517446) (lf 16846250171) (lf 16846250171))) (node (node (lf 87971467526284) (lf 954858787842981934) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115557187765) (lf 9371909845535072895004) (lf 106115557187765) (lf 106115557187765)) (node (lf 1567320846488993820) (lf 8707754993589701623822) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 1157564759124410608)) (node (node (lf 15369412781) (lf 1144030862913814612) (lf 15369412781) (lf 15369412781)) (node (lf 141300197744817) (lf 864790090944610356) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255283307) (lf 103364830920736) (lf 8255283307) (lf 8255283307)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 139647305891936) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 1135043453861691488) (lf 680003) (lf 680003)) (node (lf 139104396091627) (lf 122058944790596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 136350985551916) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925259) (lf 8707800026287440527368) (lf 1925259) (lf 1925259)) (node (lf 8389599349) (lf 114361021104176) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546503) (lf 107212585041944) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 1080956280014962716) (lf 8120639529) (lf 8120639529)) (node (lf 14967038103) (lf 8191291194421656813580) (lf 14967038103) (lf 14967038103)) (lf 1153060609606975676)) (node (node (lf 999903581619609742) (lf 1144013270727770164) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9298023808194401697948) (lf 864783493874843688) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338129) (lf 1212436) (lf 6510338129) (lf 6510338129)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 12416524425) (lf 94568200896536) (lf 12416524425) (lf 12416524425)) (node (lf 8412670170696942895236) (lf 6493893499862860808200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368015970476) (lf 130856782774366) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1216014783430770703) (lf 10201686040) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132503030849709) (lf 12483035194) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862223) (lf 78074720927756) (lf 7449862223) (lf 7449862223)) (node (lf 16980549813) (lf 129754989428796) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520954929289) (lf 107212853477404) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001528627387) (lf 9297942725255005323292) (lf 138001528627387) (lf 138001528627387)) (node (lf 136353804878024) (lf 8707529813608332689422) (lf 136353804878024) (lf 136353804878024)) (lf 140203773386943)) (node (node (lf 88521357631641) (lf 107215269396544) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 7305757411287486660628) (lf 15504007331) (lf 15504007331)) (lf 3424537))) (node (node (node (lf 1006706695) (lf 3342687) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 116558702215196) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 108860778528776) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 8781532972581023940640) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980732527781374738436) (lf 13087752250) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387172460931514421) (lf 14227865684) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5839167571) (lf 107761535320076) (lf 5839167571) (lf 5839167571)) (node (lf 8523849851) (lf 9445732872617296904260) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537319477261) (lf 92368305651752) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 9150449837458353291292) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510305309) (lf 8191201123528620867598) (lf 6510305309) (lf 6510305309)) (lf 70926620958785)) (node (node (lf 12148088995) (lf 1135017066589290568) (lf 12148088995) (lf 12148088995)) (node (lf 35737953509409) (lf 1135039059036438572) (lf 35737953509409) (lf 35737953509409)) (node (lf 61029808365639) (lf 8707800032884510294036) (lf 61029808365639) (lf 61029808365639)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 3288719375) (lf 102265856147496) (lf 3288719375) (lf 3288719375)) (node (lf 13490495625) (lf 8191147077034557440008) (lf 13490495625) (lf 13490495625)) (node (lf 141303419117745) (lf 140748226822176) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7822122132367603810436) (lf 1966275) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 139654620758136) (lf 1564857) (lf 1564857)) (node (lf 12544308434414017740820) (lf 96766418878476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8658067579) (lf 122059750096976) (lf 8658067579) (lf 8658067579))) (node (node (lf 846764701413179532) (lf 1135002772938129454) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139100906021045) (lf 1134992876326617116) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001951) (lf 122055320911886) (lf 53332690001951) (lf 53332690001951)) (lf 1157564758855909568)) (node (node (lf 1026919682631073954) (lf 1035945571368353878) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197728441) (lf 1135006070466150452) (lf 141300197728441) (lf 141300197728441)) (node (lf 909419) (lf 129753110380576) (lf 909419) (lf 909419)) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 1135012667535917120) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943843) (lf 122057602613296) (lf 16040943843) (lf 16040943843))) (node (node (lf 9740205152083657170950) (lf 3309935) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (node (lf 876623) (lf 8781496930589865377800) (lf 876623) (lf 876623)) (node (lf 1007715) (lf 7305793455477668479024) (lf 1007715) (lf 1007715))) (node (node (lf 1237015) (lf 17046790270) (lf 1237015) (lf 1237015)) (node (lf 1368215) (lf 131951596666904) (lf 1368215) (lf 1368215)) (node (lf 14295802005) (lf 7305793435686459179020) (lf 14295802005) (lf 14295802005)) (node (lf 8389566573) (lf 130855843250256) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960982613844549654) (lf 954862086377865268) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 106115557138589) (lf 1117024659453181980) (lf 106115557138589) (lf 106115557138589)) (node (lf 105784551419033653416149022) (lf 130851414065166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3416479))) (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 1135033559263707238) (lf 31339370061833) (lf 31339370061833)) (node (lf 1859779) (lf 1144052859924365436) (lf 1859779) (lf 1859779)) (node (lf 132507057823917) (lf 122059079008326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 147337511141389) (lf 3219847) (lf 147337511141389) (lf 147337511141389)) (node (lf 8781505959783715618958) (lf 16107552814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480325) (lf 129751499767816) (lf 15906480325) (lf 15906480325)) (node (lf 8389566549) (lf 140749300564016) (lf 8389566549) (lf 8389566549))) (node (node (lf 13745439023113) (lf 1143997877564981272) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 7084324429206577840156) (lf 16711622837) (lf 16711622837)) (node (lf 999917328870719638) (lf 8707863078881247084556) (lf 999917328870719638) (lf 999917328870719638)) (lf 70927023726687)) (node (node (lf 35736342749209) (lf 963872584167505978) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 1144006672785342504) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329633) (lf 6936696429023057936404) (lf 70925010329633) (lf 70925010329633)) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966965370924) (lf 136349643374616) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 98531217785703672605851654) (lf 5903624711100845686792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324271) (lf 130857722298476) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 783713206178758790) (lf 13087522846) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030833321) (lf 109964048269376) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513262256791076936) (lf 5903624713299868942348) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2039929) (lf 8707755023276515573828) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 1144021518205829148) (lf 10805780629) (lf 10805780629)) (node (lf 16778772667) (lf 9297969746852769595420) (lf 16778772667) (lf 16778772667)) (node (lf 1794139) (lf 114358739402766) (lf 1794139) (lf 1794139)) (lf 1148555359906676926)) (node (node (lf 88521290514584) (lf 1116999922857476160) (lf 88521290514584) (lf 88521290514584)) (node (lf 17114325179) (lf 9150449846254446313516) (lf 17114325179) (lf 17114325179)) (node (lf 1603345246266892386) (lf 107762072190996) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3178785))) (node (node (node (lf 4764852231) (lf 3457381) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511117) (lf 16107405340) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477224663142154308) (lf 130851011411976) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1144046262788341934) (lf 8191291205416773091360) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339626131) (lf 14228217940) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622741) (lf 139652339056726) (lf 12416622741) (lf 12416622741)) (node (lf 14698602707) (lf 129751768203276) (lf 14698602707) (lf 14698602707)) (node (lf 17114833147) (lf 8191291226307494019142) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878293) (lf 954857688331354156) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311917) (lf 954848889352650780) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510256157) (lf 107761669537806) (lf 6510256157) (lf 6510256157)) (lf 141304358969585)) (node (node (lf 12148121769) (lf 116557561462868) (lf 12148121769) (lf 12148121769)) (node (lf 96718788228421268288176160) (lf 1080962878292787246) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 130857387704518) (lf 8781650059574266019860) (lf 130857387704518) (lf 130857387704518)) (lf 3326257)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 16107266144) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 1144046259633373248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792429613) (lf 107764756545596) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 110512261243017) (lf 3424627) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585039) (lf 98967589650476) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794253) (lf 107761266884616) (lf 1794253) (lf 1794253)) (node (lf 2007267) (lf 8707746005082144538672) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 810731505138958360) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 9150296715071022415900) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 8707745985290935238668) (lf 1761367) (lf 1761367)) (node (lf 141304224768189) (lf 130856782774366) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606352326799) (lf 1026919680415924276) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472861) (lf 9372062967922403770396) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612319) (lf 9445804900524521013262) (lf 140202699612319) (lf 140202699612319)) (lf 3383707))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 10920724719606218145800) (lf 139654083993726) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953868501719538221060) (lf 7305541231908302716936) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104127590605) (lf 122059750096976) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 105565196386356) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 9445795890026731372552) (lf 5436465223) (lf 5436465223)) (node (lf 7852433461) (lf 9445615774628938547260) (lf 7852433461) (lf 7852433461))) (node (node (lf 31338296188937) (lf 783712106397941788) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416524441) (lf 8412490002516081475612) (lf 12416524441) (lf 12416524441)) (node (lf 16711868617) (lf 130851279847436) (lf 16711868617) (lf 16711868617)) (lf 141304358985967)) (node (node (lf 53328528777241) (lf 1135009370007896122) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 7822203208151649861676) (lf 4228341807) (lf 4228341807)) (node (lf 70925010214945) (lf 7231916391796985692180) (lf 70925010214945) (lf 70925010214945)) (lf 3326223))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 3288702989) (lf 92369446043676) (lf 3288702989) (lf 3288702989)) (node (lf 127007083520135) (lf 8191020976244990836744) (lf 127007083520135) (lf 127007083520135)) (node (lf 13503584176538449985582) (lf 8707655924293503942688) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161191059) (lf 13087637548) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320616) (lf 138551351017536) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 184724396580936) (lf 8191020978444014092300) (lf 184724396580936) (lf 184724396580936)) (node (lf 206716307144760) (lf 114362363281476) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 10805780617) (lf 954849991749959710) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026781) (lf 837755299040804892) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087635) (lf 87970459942926) (lf 6376087635) (lf 6376087635)) (lf 70927023841345)) (node (node (lf 105563922071704) (lf 1144021520621748288) (lf 105563922071704) (lf 105563922071704)) (node (lf 9371810785588751483038) (lf 9150485875051465343020) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789637) (lf 8191246162823429537812) (lf 15369789637) (lf 15369789637)) (lf 3375401))) (node (node (node (lf 13355786375) (lf 3424615) (lf 13355786375) (lf 13355786375)) (node (lf 15906349229) (lf 105563719991326) (lf 15906349229) (lf 15906349229)) (node (lf 13490512069) (lf 7305631303900850290696) (lf 13490512069) (lf 13490512069)) (node (lf 132507192107185) (lf 9445669802431304302624) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339658901) (lf 786499) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 16643981408) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 7231844329804901122060) (lf 1744981) (lf 1744981)) (node (lf 17114816747) (lf 122059079008326) (lf 17114816747) (lf 17114816747))) (node (node (lf 103914654638221) (lf 1144008872681259052) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810909) (lf 963856088607408156) (lf 68723570810909) (lf 68723570810909)) (node (lf 1567305452923551772) (lf 7674737325460087685134) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 141304224751809)) (node (node (lf 15369412777) (lf 131955624009812) (lf 15369412777) (lf 15369412777)) (node (lf 106115691421857) (lf 1117024660661141550) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071983720075411622) (lf 140747421515796) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506485)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260741) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745419427) (lf 136352529055840) (lf 11745419427) (lf 11745419427)) (node (lf 9445602263833815416992) (lf 136355548954720) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13429788191944845590572) (lf 130854501072956) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7379454317793297612932) (lf 3375481) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458762415) (lf 116559775957036) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315)) (node (lf 1859795) (lf 108863462883376) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 954846693215076376) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 6862945485923151052828) (lf 4362543129) (lf 4362543129)) (node (lf 14967038163) (lf 108861046964236) (lf 14967038163) (lf 14967038163)) (node (lf 141304224653501) (lf 140753327095916) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771900802154638) (lf 1116991672963498036) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100905906333) (lf 1080958479843557416) (lf 139100905906333) (lf 139100905906333)) (node (lf 139652943790238) (lf 108861583835156) (lf 139652943790238) (lf 139652943790238)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 1144052853146370172) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 8707493781512778776584) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298240007368016167116) (lf 140751448047696) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1215997190170861574) (lf 3441023) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369129474381430828) (lf 138550545711156) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6375989319) (lf 6936615359831718608908) (lf 6375989319) (lf 6375989319)) (node (lf 16712114357) (lf 114361826410556) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954929301) (lf 954848892238331932) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 6862972507520915324956) (lf 1531963) (lf 1531963)) (node (lf 14295834777) (lf 6936642382528994508814) (lf 14295834777) (lf 14295834777)) (lf 141304358756543)) (node (node (lf 10625756950164884652056) (lf 954868683447631936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 7084360466799689891884) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 96766955749396) (lf 15504023779) (lf 15504023779)) (lf 3326229))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 102265050841116) (lf 7315234829) (lf 7315234829)) (node (lf 1035937878814244998) (lf 96766150443016) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203907735783) (lf 8191237162221244547104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 12080734260) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564863656) (lf 136352864600136) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131955422757064) (lf 87970325725196) (lf 131955422757064) (lf 131955422757064)) (node (lf 17249018041) (lf 122058944790596) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 9371783744745506291740) (lf 68723570860085) (lf 68723570860085)) (node (lf 137453853434066) (lf 8191147080333092323342) (lf 137453853434066) (lf 137453853434066)) (lf 70926889590881)) (node (node (lf 1368227) (lf 109964249792584) (lf 1368227) (lf 1368227)) (node (lf 35738221944865) (lf 1135001672419639340) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547845) (lf 9445624759837960749076) (lf 16443547845) (lf 16443547845)) (lf 3522857))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 8781370829800298774536) (lf 13490512009) (lf 13490512009)) (node (lf 141303419347153) (lf 9445732852826087604256) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117108525670533) (lf 15436636262) (lf 117108525670533) (lf 117108525670533)) (node (lf 516119) (lf 16913399932) (lf 516119) (lf 516119)) (node (lf 7852433477) (lf 8707583855704349605900) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 130855172161606) (lf 16846119099) (lf 16846119099))) (node (node (lf 103364831715476) (lf 963865987097739310) (lf 103364831715476) (lf 103364831715476)) (node (lf 106115557187757) (lf 1026906483659112476) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 8781541969884674048014) (lf 1826911) (lf 1826911)) (lf 9482770506747171700928)) (node (node (lf 15369347205) (lf 1144030866671910996) (lf 15369347205) (lf 15369347205)) (node (lf 141300197744801) (lf 1080969475765305396) (lf 141300197744801) (lf 141300197744801)) (node (lf 893035) (lf 108862389141536) (lf 893035) (lf 893035)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 139651063988320) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 1144050653250650208) (lf 811075) (lf 811075)) (node (lf 132507057873069) (lf 1605700) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171595) (lf 3473785) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 138550008840236) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1053962173263921290) (lf 122054918258696) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 8121131109) (lf 122057602613296) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429708439) (lf 1035911486507892760) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 9297915703657241051164) (lf 8120639513) (lf 8120639513)) (node (lf 14430036119) (lf 114358605185036) (lf 14430036119) (lf 14430036119)) (lf 1153060609606910140)) (node (node (lf 999903581552427150) (lf 1144021519816441908) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401632412) (lf 9150449844055423057960) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838175) (lf 129752305074196) (lf 8657838175) (lf 8657838175)) (lf 3260685))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222793) (lf 98966247473176) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172895966150788) (lf 7231763262812585050120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298226494919463764140) (lf 140752387571806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911367) (lf 13087473688) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783081) (lf 16107651130) (lf 106114751783081) (lf 106114751783081)) (node (lf 6375989263) (lf 8707502790911056789516) (lf 6375989263) (lf 6375989263)) (node (lf 16443547861) (lf 130854501072956) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780631) (lf 1035935127148740636) (lf 10805780631) (lf 10805780631)) (node (lf 12752224443) (lf 6862999529118679597084) (lf 12752224443) (lf 12752224443)) (node (lf 117661972889752) (lf 96766553096206) (lf 117661972889752) (lf 117661972889752)) (lf 1153061709118554334)) (node (node (lf 106113677910173) (lf 1026926277485690944) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 7084387488397454164012) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 103364025614356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490073))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 59927477723149) (lf 117658213859356) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120453701) (lf 114358336749576) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 9445615759235775758368) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371454885892) (lf 12886040640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716799950966136852) (lf 138552693194836) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107603027) (lf 108861046964236) (lf 6107603027) (lf 6107603027)) (node (lf 8389615723) (lf 129755526299716) (lf 8389615723) (lf 8389615723))) (node (node (lf 2214830093) (lf 131952670761000) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977645) (lf 9298023790048298139676) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389353557) (lf 103363622961166) (lf 8389353557) (lf 8389353557)) (lf 14167680482238421270592)) (node (node (lf 15369314467) (lf 1135017070347386952) (lf 15369314467) (lf 15369314467)) (node (lf 70922862469153) (lf 1144046258291195948) (lf 70922862469153) (lf 70922862469153)) (node (lf 1612349146651181094) (lf 8781587009179482718228) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (node (lf 14027399305) (lf 96766150443016) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011731837104) (lf 8781713116566119088160) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7822230220957885309074) (lf 16644137080) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515687) (lf 139654889193596) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 8781442889593360089100) (lf 14295916741) (lf 14295916741)) (node (lf 8389615725) (lf 8707863116264642429008) (lf 8389615725) (lf 8389615725))) (node (node (lf 1302559) (lf 1144009972192886830) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 1144000075715575836) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701855) (lf 8707863079980758712334) (lf 69825498701855) (lf 69825498701855)) (lf 1157563659344281792)) (node (node (lf 1026915284316078212) (lf 131955757768790) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 106115557105825) (lf 1080969476167958586) (lf 106115557105825) (lf 106115557105825)) (node (lf 1007723) (lf 140748226822176) (lf 1007723) (lf 1007723)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 125353654517856) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 1144019866924875840) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846282987) (lf 1441840) (lf 16846282987) (lf 16846282987))) (node (node (lf 9740205152083657170948) (lf 3482023) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4228243471) (lf 138549740404776) (lf 4228243471) (lf 4228243471)) (node (lf 876635) (lf 7305793433487435923464) (lf 876635) (lf 876635)) (node (lf 1007699) (lf 7674728336952530599984) (lf 1007699) (lf 1007699))) (node (node (lf 1677910035) (lf 17047249022) (lf 1677910035) (lf 1677910035)) (node (lf 104465954029718) (lf 7895918118056491204636) (lf 104465954029718) (lf 104465954029718)) (node (lf 16443416725) (lf 7674728317161321299980) (lf 16443416725) (lf 16443416725)) (node (lf 8389500989) (lf 140751448047696) (lf 8389500989) (lf 8389500989))) (node (node (lf 88521357582479) (lf 963869285632622644) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 1135039057962696732) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 140747018862606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3449251))) (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 136355549110392) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 5903588682303826657288) (lf 1613893) (lf 1613893)) (node (lf 139104396091597) (lf 1622086) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1206988891270258692) (lf 3375485) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176664227982) (lf 136351119769646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758931085) (lf 130851011411976) (lf 13758931085) (lf 13758931085)) (node (lf 8389566517) (lf 107764756545596) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143619768329) (lf 756690508633669660) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526441) (lf 7379472334386467536924) (lf 12953526441) (lf 12953526441)) (node (lf 14430150857) (lf 8781650055176219508748) (lf 14430150857) (lf 14430150857)) (lf 14093889002893577404478)) (node (node (lf 53328528793625) (lf 102263910301754) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 9298275998224501112872) (lf 4362592303) (lf 4362592303)) (node (lf 8657838161) (lf 7674566191972782178324) (lf 8657838161) (lf 8657838161)) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966965354530) (lf 138548666662936) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 98531217821732469624815622) (lf 6493920521460625080328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291503) (lf 140753327095916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 11275427880) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 12885688384) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513262256791076936) (lf 6493920523659648335884) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 206716776947828) (lf 8781541999571487998020) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 10268876937) (lf 783713205909569566) (lf 10268876937) (lf 10268876937)) (node (lf 1548349) (lf 7084387479601361141788) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 1163278) (lf 778331) (lf 778331)) (lf 2105473)) (node (node (lf 864779649745649816) (lf 1135012668542779456) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 9298023798844391161900) (lf 12819226783) (lf 12819226783)) (node (lf 1603345245797105732) (lf 8781532965983954173972) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3211553))) (node (node (node (lf 9597689991) (lf 3539301) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 136349911810076) (lf 130304812916909) (lf 130304812916909)) (node (lf 1477224663142154248) (lf 140746616209416) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1144045712696983726) (lf 114359947362336) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443187381) (lf 15301640288) (lf 16443187381) (lf 16443187381)) (node (lf 14430134419) (lf 140746884644876) (lf 14430134419) (lf 14430134419)) (node (lf 16980599019) (lf 114362497499206) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878285) (lf 94567328907308) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 8412670146501176623132) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389402653) (lf 8707745986390446866446) (lf 8389402653) (lf 8389402653)) (lf 141304358969537)) (node (node (lf 11611218053) (lf 116561319559252) (lf 11611218053) (lf 11611218053)) (node (lf 96718788228421268019740704) (lf 864786792409727022) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130857387704486) (lf 9445732846229017837588) (lf 130857387704486) (lf 130857387704486)) (lf 3375413)))) (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 16106913859) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 9298276011418640646208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639378441399517284) (lf 108864268189756) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 756688309476966532) (lf 3473779) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524477583) (lf 102266124582956) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925325) (lf 8707745983091911983112) (lf 1925325) (lf 1925325)) (node (lf 2007251) (lf 8781532981377116962864) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 837753102903230488) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 9297870667660967264284) (lf 3825639449) (lf 3825639449)) (node (lf 1540282755446358038) (lf 8781532961585907662860) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 139105067180221) (lf 140752387571806) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365609119) (lf 1035926879670681652) (lf 122608365609119) (lf 122608365609119)) (node (lf 103915996946589) (lf 9372080982320913285148) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579551) (lf 87970862596116) (lf 140202699579551) (lf 140202699579551)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 1333096279248805896) (lf 139654084452478) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 11953940559313576148996) (lf 7674476113383164837896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127590573) (lf 1704016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453707914) (lf 3359103) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737416622121) (lf 109963242962996) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376005711) (lf 5460875833932270125068) (lf 6376005711) (lf 6376005711)) (node (lf 16980582645) (lf 108864268189756) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598996) (lf 878297595318222876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622825) (lf 1080958479038251036) (lf 16711622825) (lf 16711622825)) (node (lf 14430052505) (lf 140746884644876) (lf 14430052505) (lf 14430052505)) (lf 141304358985951)) (node (node (lf 53330676293661) (lf 1144016569262653498) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341791) (lf 8412499018511429255212) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 7305703368091958116372) (lf 1859683) (lf 1859683)) (lf 3195157))) (node (node (node (lf 1155205) (lf 3293533) (lf 1155205) (lf 1155205)) (node (lf 7315267629) (lf 94568469331996) (lf 7315267629) (lf 7315267629)) (node (lf 127008023044231) (lf 81372987424776) (lf 127008023044231) (lf 127008023044231)) (node (lf 13503584176538181550126) (lf 103364830920736) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161207443) (lf 11678081070) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328744) (lf 139650862661696) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178579145) (lf 81373255860236) (lf 132505178579145) (lf 132505178579145)) (node (lf 206716776947768) (lf 8707800059272789360708) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 12416458905) (lf 107212987695134) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 8412553052910864777244) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255168603) (lf 8781370833098833657870) (lf 8255168603) (lf 8255168603)) (lf 70927023808609)) (node (node (lf 1335331) (lf 954873081494143048) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 9298059827641410191404) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 108861583835156) (lf 134706081079493) (lf 134706081079493)) (lf 3408169))) (node (node (node (lf 10134610055) (lf 3457383) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 117658348077086) (lf 15906218125) (lf 15906218125)) (node (lf 110514274869385) (lf 8191075019440519381000) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419363537) (lf 122056528871456) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117108525703317) (lf 1597536) (lf 117108525703317) (lf 117108525703317)) (node (lf 16443154581) (lf 16912449632) (lf 16443154581) (lf 16443154581)) (node (lf 5704933445) (lf 7674566187574735667212) (lf 5704933445) (lf 5704933445)) (node (lf 17114816731) (lf 8707863110767084290118) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386137229) (lf 810743599766863918) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 9150548916650155622428) (lf 68723570745373) (lf 68723570745373)) (node (lf 1567320846489042972) (lf 8191246159524894654478) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 141304224686273)) (node (node (lf 15369314437) (lf 1135023663659057236) (lf 15369314437) (lf 15369314437)) (node (lf 141300197744829) (lf 7084387492795500675124) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925227) (lf 8781713109969049321492) (lf 1925227) (lf 1925227)) (lf 3522869)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 138547794247776) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 138554572243040) (lf 565315) (lf 565315)) (node (lf 1639378441399468076) (lf 108864805060676) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 900812294652502150) (lf 3408249) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221903) (lf 11543511084) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925339) (lf 8707754990291166740488) (lf 1925339) (lf 1925339)) (node (lf 137455329886418) (lf 8781541988576371720240) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10671546515) (lf 963853892469833752) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 7822176177757792567324) (lf 8120705081) (lf 8120705081)) (node (lf 14430134471) (lf 8707754992490189996044) (lf 14430134471) (lf 14430134471)) (node (lf 139104664527037) (lf 140753461313646) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999887088878010510) (lf 1135006071473012788) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 7084401006900703232156) (lf 783718700582027304) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139652943757470) (lf 114359142055956) (lf 139652943757470) (lf 139652943757470)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 1144052856904466556) (lf 12416589993) (lf 12416589993)) (node (lf 7822338331541218279556) (lf 8781280757807751200776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9298240007368016167084) (lf 1818718) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1216014782356905990) (lf 3506559) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1369129474381414440) (lf 105565599039546) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7449731143) (lf 7305550241306580729868) (lf 7449731143) (lf 7449731143)) (node (lf 16980549861) (lf 122058407919676) (lf 16980549861) (lf 16980549861))) (node (node (lf 84122774184073) (lf 954870333855924252) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228358203) (lf 783712103512260636) (lf 4228358203) (lf 4228358203)) (node (lf 16711852185) (lf 7231790287708884205582) (lf 16711852185) (lf 16711852185)) (lf 140204578824415)) (node (node (lf 10625756967207516225564) (lf 963875882702389312) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 810742497369554988) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 8707655917696434176020) (lf 15772459235) (lf 15772459235)) (lf 3375385))) (node (node (node (lf 1613957) (lf 3277151) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 105563585773596) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 103363220307976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192058031) (lf 107762877497376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 16107839692) (lf 96766418878476) (lf 16107839692) (lf 16107839692)) (node (lf 140754200461496) (lf 8707863109667572662340) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 18143888187405) (lf 864783496760524840) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 864776896805077020) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510305365) (lf 96766553096206) (lf 6510305365) (lf 6510305365)) (lf 70926889590849)) (node (node (lf 1859747) (lf 1035937874786959432) (lf 1859747) (lf 1859747)) (node (lf 70922862567473) (lf 1144008871808598060) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260036) (lf 8191291198819703324692) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 3288719399) (lf 139648580960286) (lf 3288719399) (lf 3288719399)) (node (lf 14027399365) (lf 7231916385199915925512) (lf 14027399365) (lf 14027399365)) (node (lf 141303419347121) (lf 129753110380576) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117110136348821) (lf 1966219) (lf 117110136348821) (lf 117110136348821)) (node (lf 319511) (lf 17047617662) (lf 319511) (lf 319511)) (node (lf 5704818709) (lf 7231916387398939181068) (lf 5704818709) (lf 5704818709)) (node (lf 9372081034554964132026) (lf 140750776959046) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103364831715468) (lf 95666840535086) (lf 103364831715468) (lf 103364831715468)) (node (lf 106115557187741) (lf 131951865102364) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701915) (lf 114358739402766) (lf 69825498701915) (lf 69825498701915)) (lf 1157564759124410560)) (node (node (lf 15369412741) (lf 117657073090646) (lf 15369412741) (lf 15369412741)) (node (lf 106115557171377) (lf 9298023803242437673012) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449960547) (lf 122056528871456) (lf 7449960547) (lf 7449960547)) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1117018065000661092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1144052852273938528) (lf 1614019) (lf 1614019)) (node (lf 139104127639781) (lf 129755526299716) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 139649520484396) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432133) (lf 8707863076682223829000) (lf 14027432133) (lf 14027432133)) (node (lf 8121131093) (lf 8707863098672456384560) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642887) (lf 131951597019160) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 6420241642551826022428) (lf 12953526453) (lf 12953526453)) (node (lf 122609976631495) (lf 8707800028486463782924) (lf 122609976631495) (lf 122609976631495)) (lf 1139548161054703804)) (node (node (lf 1318945) (lf 864793392365174842) (lf 1318945) (lf 1318945)) (node (lf 9298010295745849426076) (lf 9371810772940340330536) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510338081) (lf 130851816718356) (lf 6510338081) (lf 6510338081)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 828759099802173576) (lf 105563317338136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630279) (lf 78074452492296) (lf 1630279) (lf 1630279)) (node (lf 9298240007367613317292) (lf 1933420) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 86871016292486) (lf 10470121500) (lf 86871016292486) (lf 86871016292486)) (node (lf 132503030849705) (lf 136351925076026) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449731087) (lf 8781289767206029213708) (lf 7449731087) (lf 7449731087)) (node (lf 16443547829) (lf 140750105870396) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 1116978478823964700) (lf 10268893321) (lf 10268893321)) (node (lf 137451705696443) (lf 7084360458003596869660) (lf 137451705696443) (lf 137451705696443)) (node (lf 136353804877976) (lf 103363622961166) (lf 136353804877976) (lf 136353804877976)) (lf 1153061709118554302)) (node (node (lf 106113677910169) (lf 1035933476740448320) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 9297996777246626889772) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8707709960891962720276) (lf 1876069) (lf 1876069)) (lf 3522841))) (node (node (node (lf 4764803079) (lf 3375461) (lf 4764803079) (lf 4764803079)) (node (lf 12685025453) (lf 10469769244) (lf 12685025453) (lf 12685025453)) (node (lf 40136939708425) (lf 122054918258696) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144046262788374758) (lf 8191246169420499304480) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 83418980840616371656237060) (lf 13087801408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1387172460663054356) (lf 14362083414) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 14430150867) (lf 114358605185036) (lf 14430150867) (lf 14430150867)) (node (lf 8389615675) (lf 130855037943876) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093911069) (lf 1134999474403246120) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 9371810766343270563868) (lf 35738221977629) (lf 35738221977629)) (node (lf 6107602973) (lf 7305793436785970806798) (lf 6107602973) (lf 6107602973)) (lf 141304359002361)) (node (node (lf 12148121763) (lf 1144024265844047944) (lf 12148121763) (lf 12148121763)) (node (lf 96716463925156082222497824) (lf 9298276000423524368428) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1612345298024710182) (lf 9445669795834234535956) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3178801))) (node (node (node (lf 9740061028098481635332) (lf 3211631) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189316623) (lf 117659019165736) (lf 26941189316623) (lf 26941189316623)) (node (lf 936859236700815496) (lf 8707655911099364409352) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1085498367919390896) (lf 9445795903220870905888) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7822230218758660702340) (lf 16644595832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 1080949682676662296) (lf 1515671) (lf 1515671)) (node (lf 14295916693) (lf 7231970430594467725324) (lf 14295916693) (lf 14295916693)) (node (lf 8658067565) (lf 8781650092559614853200) (lf 8658067565) (lf 8658067565))) (node (node (lf 18144022421519) (lf 837768496066019380) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 9150611967044938924060) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909938719) (lf 8781650056275731136526) (lf 52232909938719) (lf 52232909938719)) (lf 3162371)) (node (node (lf 1026919682362589316) (lf 1135024763170685014) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 141300197728433) (lf 9298023806540972556346) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040960235) (lf 107763951239216) (lf 16040960235) (lf 16040960235)) (lf 3440955))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 125357412614240) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 1117024661869101120) (lf 141300197630113) (lf 141300197630113)) (node (lf 1941613) (lf 129754184122416) (lf 1941613) (lf 1941613))) (node (node (lf 92919001325703) (lf 3359091) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449468943) (lf 139649252048936) (lf 7449468943) (lf 7449468943)) (node (lf 1486246157188972610) (lf 7674728314962298044424) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1666398940121808978) (lf 8191237171017337569328) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 2080579607) (lf 711652313336627224) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 711654509474201628) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 8191237151226128269324) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419772) (lf 9445804936808404729936) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606352326807) (lf 98965375418420) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557073053) (lf 1144046257217454108) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424395685918) (lf 8781713106670514438158) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 1333096279248805926) (lf 138554572365948) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 55531042054213) (lf 6493884492663606050824) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104396091565) (lf 129755660517446) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774704907278172292) (lf 3391869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 139649654702126) (lf 1450033) (lf 1450033)) (node (lf 15906480269) (lf 140746616209416) (lf 15906480269) (lf 15906480269)) (node (lf 7852564565) (lf 8707746011679214305340) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143619751945) (lf 878294296783290396) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 7822194192156302082076) (lf 12953526425) (lf 12953526425)) (node (lf 16711868629) (lf 9445732841830971326476) (lf 16711868629) (lf 16711868629)) (lf 14093889002893577273406)) (node (node (lf 53330676293663) (lf 131953878720570) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 9372080988917983051816) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 87970862596116) (lf 6510223393) (lf 6510223393)) (lf 3260687))) (node (node (node (lf 1122437) (lf 3178845) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 7231790284410349322248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538450182222) (lf 7231916398394055458848) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5570207763) (lf 13087604776) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607913) (lf 16107700288) (lf 132504104607913) (lf 132504104607913)) (node (lf 184723389923400) (lf 6936642381429482881036) (lf 184723389923400) (lf 184723389923400)) (node (lf 1693423836756607032) (lf 9445624786226239815748) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 12416393365) (lf 810734803673841694) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026805) (lf 7379535384781250838556) (lf 35738222026805) (lf 35738222026805)) (node (lf 745555) (lf 129751902421006) (lf 745555) (lf 745555)) (lf 70927023841401)) (node (node (lf 105563922088092) (lf 1135014321366990912) (lf 105563922088092) (lf 105563922088092)) (node (lf 17114325167) (lf 9371810775139363586092) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 9445615752638705991700) (lf 130307497681093) (lf 130307497681093)) (lf 3277089))) (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 138548935098396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477224663142137864) (lf 6493974564656153624584) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 141303419363565) (lf 8707800039481580060704) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136283283) (lf 14362894422) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058197) (lf 15435874400) (lf 12685058197) (lf 12685058197)) (node (lf 14698569875) (lf 6493974566855176880140) (lf 14698569875) (lf 14698569875)) (node (lf 16980599003) (lf 8707800060372300988486) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 131952939196460) (lf 88521223348365) (lf 88521223348365)) (node (lf 33538661785629) (lf 9150539909450900865052) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389304349) (lf 8781532962685419290638) (lf 8389304349) (lf 8389304349)) (lf 141304358904001)) (node (node (lf 15369347241) (lf 1035944471856726100) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228420168508112928) (lf 954858784957300782) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 127008761233574) (lf 129752305074196) (lf 127008761233574) (lf 127008761233574)) (lf 3391797)))) (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 16107724896) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595480224) (lf 9372062987713613070400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1639370194860933164) (lf 122058407919676) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 900803497552822404) (lf 3539315) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221927) (lf 105564659515436) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679499) (lf 8781532959386884407304) (lf 1679499) (lf 1679499)) (node (lf 2056419) (lf 7674737344151785357360) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 864774700667502616) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 9371657643955939688476) (lf 8120639541) (lf 8120639541)) (node (lf 1540278906820018198) (lf 9445615748240659480588) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141304224719085) (lf 8781713150650979549278) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218043535) (lf 131953476067380) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 7379472340983537303592) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652943790294) (lf 96766955749396) (lf 139652943790294) (lf 139652943790294)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 1144050654123114616) (lf 11879653543) (lf 11879653543)) (node (lf 11953940565910645915652) (lf 8190984947447971807240) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497500845) (lf 129756331606096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 12080382004) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747535) (lf 78074720927756) (lf 7449747535) (lf 7449747535)) (node (lf 16712114405) (lf 8707755018878469062716) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428896601853558792) (lf 864776899690758172) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 9150359765465805717532) (lf 16711622809) (lf 16711622809)) (node (lf 16711868569) (lf 9445795892225754628108) (lf 16711868569) (lf 16711868569)) (lf 141304358887647)) (node (node (lf 53330676293657) (lf 1144021520219095098) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 1080959579623637036) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 7674638249566820237332) (lf 6913040483) (lf 6913040483)) (lf 3227925))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (node (lf 4094009357) (lf 95667980976156) (lf 4094009357) (lf 4094009357)) (node (lf 1035945575462789314) (lf 8707529810309797806088) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132507192090855) (lf 7305793446681575456800) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 115458788458643) (lf 11677491246) (lf 115458788458643) (lf 115458788458643)) (node (lf 1080969475564880044) (lf 13422559304) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131955422757064) (lf 8781316788803793485836) (lf 131955422757064) (lf 131955422757064)) (node (lf 17249018101) (lf 8781587035567761784900) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416393353) (lf 1116979578335592478) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 9150422815860589019164) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070931) (lf 7231916388498450808846) (lf 14967070931) (lf 14967070931)) (lf 70927023808577)) (node (node (lf 319523) (lf 963880280748900424) (lf 319523) (lf 319523)) (node (lf 35738356162593) (lf 131952938844204) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443613413) (lf 8707754996888236507156) (lf 16443613413) (lf 16443613413)) (lf 3424553))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 10603986974) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399367) (lf 87970057289736) (lf 14027399367) (lf 14027399367)) (node (lf 141303419363505) (lf 8707863089876363362336) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516071190661) (lf 15301959780) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675520925844) (lf 17046683744) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5704933397) (lf 8191075021639542636556) (lf 5704933397) (lf 5704933397)) (node (lf 17114816699) (lf 8781650087062056714310) (lf 17114816699) (lf 17114816699))) (node (node (lf 846764701413179532) (lf 900815592314437678) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 95509714830349899516968988) (lf 9298122869240100470812) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1567320846086340636) (lf 108861181181966) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 141303956250817)) (node (node (lf 12148121733) (lf 1135023667417153620) (lf 12148121733) (lf 12148121733)) (node (lf 106115691323553) (lf 9297996781644673400884) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449976939) (lf 9445795896623801139220) (lf 7449976939) (lf 7449976939)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 138551552344160) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 139654083887200) (lf 581699) (lf 581699)) (node (lf 132507057873125) (lf 114362363281476) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 900812294652502148) (lf 3424633) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384938639) (lf 16107536428) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794187) (lf 114358336749576) (lf 1794187) (lf 1794187)) (node (lf 2007157) (lf 8191291214212866113584) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 83572212629528) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 756690505747988508) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 9445624755439914237964) (lf 14967038151) (lf 14967038151)) (lf 1153060609606975724)) (node (node (lf 999903581619609750) (lf 1135014320561684532) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9298023808194401697964) (lf 1080959579355201576) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1144036915530088606) (lf 122055723565076) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 11879653513) (lf 85772107743256) (lf 11879653513) (lf 11879653513)) (node (lf 8412634141899923931268) (lf 9445363544462503018504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855504637150434525356) (lf 129757271130206) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1216014783430647814) (lf 3309953) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302181903) (lf 8190993956846249820172) (lf 5302181903) (lf 5302181903)) (node (lf 16980549845) (lf 8781650081564498575420) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893333) (lf 85771235885084) (lf 10268893333) (lf 10268893333)) (node (lf 1414197357364871227) (lf 1080959578549895196) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711753881) (lf 81373390077966) (lf 16711753881) (lf 16711753881)) (lf 140204578824383)) (node (node (lf 10625756967207516209176) (lf 105562445185088) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 1080962878158569516) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 8781442893991406600212) (lf 15772475619) (lf 15772475619)) (lf 3408153))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 109961632350236) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575395639430) (lf 107761266884616) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203907735727) (lf 8707745996286051516448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83417800140907063963435012) (lf 12483387450) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864341) (lf 139651399532616) (lf 64325255864341) (lf 64325255864341)) (node (lf 16107839688) (lf 103363488743436) (lf 16107839688) (lf 16107839688)) (node (lf 2056315) (lf 8781650085962545086532) (lf 2056315) (lf 2056315))) (node (node (lf 2214830101) (lf 954855489308098600) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860077) (lf 1080969474154692636) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402715) (lf 7231970431693979353102) (lf 8389402715) (lf 8389402715)) (lf 70926889394241)) (node (node (lf 11611218083) (lf 131954818244680) (lf 11611218083) (lf 11611218083)) (node (lf 70922862567457) (lf 1117024660526923820) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 114359142055956) (lf 1892455) (lf 1892455)) (lf 3195179))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228259887) (lf 94569274638376) (lf 4228259887) (lf 4228259887)) (node (lf 114912455598217) (lf 7305703361494888349704) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057660081) (lf 130852622024736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6641530511650192507012) (lf 1966147) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1396149973103722518) (lf 138555109113976) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 7852433429) (lf 7305703363693911605260) (lf 7852433429) (lf 7852433429)) (node (lf 2072701) (lf 8781713137456840015942) (lf 2072701) (lf 2072701))) (node (node (lf 103364630315148) (lf 107214061436974) (lf 103364630315148) (lf 103364630315148)) (node (lf 139101174472891) (lf 1116978477548699676) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701911) (lf 9445669792535699652622) (lf 69825498701911) (lf 69825498701911)) (lf 1157564759124345024)) (node (node (lf 810742502202294404) (lf 117660831187030) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 106115557171361) (lf 131953475715124) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255299691) (lf 1310752) (lf 8255299691) (lf 8255299691)) (lf 3522871)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1135032463510175844) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1135043461646352504) (lf 1630403) (lf 1630403)) (node (lf 139104396091621) (lf 130855037943876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 147336437276676) (lf 3539321) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071953480082833550) (lf 102266258800686) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906513101) (lf 8781650052977196253192) (lf 15906513101) (lf 15906513101)) (node (lf 8121131061) (lf 129754184122416) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 1134990678310223896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 6641602571436743295004) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 9445669791436188024844) (lf 118211661586583) (lf 118211661586583)) (lf 1153060609204256956)) (node (node (lf 18144022470681) (lf 900822189384204346) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 131952670408744) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329681) (lf 140747421515796) (lf 70925010329681) (lf 70925010329681)) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 3959808045) (lf 10201333784) (lf 3959808045) (lf 3959808045)) (node (lf 56630687899719) (lf 8707502788712033533960) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1949806) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 13087506460) (lf 95667109314694) (lf 95667109314694)) (node (lf 132504104607919) (lf 138550948364346) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 9445372553860781031436) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 8191246189211708604484) (lf 16443416757) (lf 16443416757))) (node (node (lf 88520954912905) (lf 1116999920441557020) (lf 88520954912905) (lf 88520954912905)) (node (lf 137451705696443) (lf 1080962877084827676) (lf 137451705696443) (lf 137451705696443)) (node (lf 136353804779672) (lf 107761669537806) (lf 136353804779672) (lf 136353804779672)) (lf 1153061709118423230)) (node (node (lf 106113677893785) (lf 131954281373760) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 864785692898099244) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 7674728321559367811092) (lf 59930162520133) (lf 59930162520133)) (lf 3408159))) (node (node (node (lf 1543626759) (lf 3391845) (lf 1543626759) (lf 1543626759)) (node (lf 11879686285) (lf 125354795368476) (lf 11879686285) (lf 11879686285)) (node (lf 44535120453641) (lf 1114120) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913796782) (lf 108862389141536) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86321931657363) (lf 13422911560) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685090997) (lf 136353804124246) (lf 12685090997) (lf 12685090997)) (node (lf 14698586323) (lf 122055186694156) (lf 14698586323) (lf 14698586323)) (node (lf 8523833435) (lf 140750642741316) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537050976269) (lf 1144006673658003496) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 1080973872201269276) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389353501) (lf 7674728318260832927758) (lf 8389353501) (lf 8389353501)) (lf 141304359002353)) (node (node (lf 15369347235) (lf 1144024269602144328) (lf 15369347235) (lf 15369347235)) (node (lf 96718788228421268288241712) (lf 9372062976718496792620) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143526599) (lf 122055723565076) (lf 131407143526599) (lf 131407143526599)) (lf 3211569))) (node (node (node (lf 9740205143286557491204) (lf 3260783) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 11275075624) (lf 61026184060943) (lf 61026184060943)) (node (lf 647235) (lf 7231970428395444469768) (lf 647235) (lf 647235)) (node (lf 1153054011731607728) (lf 103365904662576) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7822230220957683957892) (lf 16912572540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564839) (lf 1080958478769815576) (lf 1564839) (lf 1564839)) (node (lf 117112149942421) (lf 7305757406889440149516) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926889492541) (lf 9445732879214366670928) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 34636831121423) (lf 864790093830291508) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021021) (lf 9298185919634883772444) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364418591) (lf 9445732842930482954254) (lf 69825364418591) (lf 69825364418591)) (lf 3252619)) (node (node (lf 1026919682631024772) (lf 1135024766928781398) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 141300197728417) (lf 131954281021504) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906726115) (lf 108863462883376) (lf 15906726115) (lf 15906726115)) (lf 3309885))))))
set_option maxRecDepth 524288 in
private def p35042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c4838109121201ec62f49118b66179a486c43f1925242618589b113a21d5c3a881af13b2275c4ee86e306861cf44cf86530cae0e8c1a389d512de081c15682f7173a0f72483c50b003e00ac228890f1f46245c4888751123a248c371873d0ca6246c21f8fa11925201645487e68f731bbc39f41a385fa0be404d819d0346064c4a54307840e08144f389711f8627a217ac78b0fde0bda179c97d0daa1ee41798323065e0ca418382f9118a0bd4298852b13c226144da891513ea1aac06a89a30eae1d440d7834713fa27ec50082db0dc61f9c39e87830cae201448942f592fa1b543dc82f505e60c8c1978329060e0be4462801f002e024c4838527130a26d448a89f5139e268c3ab8751035e01ec1a389fd13f62804371873d0cae25cc15683dd04561f3e40388990f9d241e36a8323065e009c00b80fd120e261c4f1891712122742483c6d5065e14ec191832905fa0be404d8951120e25fc4858751020e26647d48946920f005c01386d506460cbc07e8329120e26cc48789b1121303547e54907802e009c36a8323065e03f417a82f305fa0be404d8751120e041c4a4894b1f5227c2483c751065e0c1c17c8fd3123a248c37183430e7a1cfc486863f0cae144c2c689090d2a241c1a382ad0b5a069c1ee85db1006219e45788669293041c06a89491f9627724a4c6e30e7e16347e5894892a3026c7d1810713da15844e289510ea2066c2c68a3293db27b43ab89b2939b26543ab897e92fb00a435980170fd71abc0fe47bb8052007c39e873f0cae194c28c8fb28f73231417c830706520cbc3f587bb0a62149c4e789b5122a268c4fa807b07460d1c3ab8751035e27ec4fe8a0102621b8c3dc873d0f0a195c403891392fa25ca3ddc8c50fd60cbc194830705f21eec48989e1136614ac4e689e300f61d5c3a881af13d227b44f881310dc61ee41a1873d0f0a268432b880707460d1c4b8897d855a0f723f5c323065e0ca418382f9121625fc4c2852b1302261c03d87570ea206bc4c78995133204c437187b506861cf43c5897d0cae1fbc1d1896d040a0bda3ddc32905f60be4462809b0fd61eec4da89a31f9208144b982a50caa27ea3ddc8c51f9e3f4c06a8027002e0c8c19780fd0652007c29580931f9a005c00f832f0a56024c46287eb1f9e3f4c06a86ab004e0c8c07e830705f61eec34785e51faa1d5c4fc86e30ca6289a7eacfcb13a127e63ab87510f0e1ba451947eb9f9e009c00b8323065e03f44fc47bb85f20d0c4628fcf1fa60354355830705f6026c7ea8787134a3f24505820512ea195415247878ea206bc4d6812d068e1eec16d87870fd53f5617c801706461b44014873f0a261a542d981fc9fa70cbc19482f9121e246c7e8c9171f461d4448e89230dc6194c39e4fcf804e005c191832f01fa0ca417c82071f9e3f247e889a385f2268c1a186ef0dd228043a589fc93f3007c00b891b13f2035429580931f9627527e8cfd1121a3e8c37483429fa3035419782f9003e005c29580931f9627444cf875106861bbc4ee4fcf865e0ca400f8017136a243c29580d501263f364d88fcb80f631327e4c6ab060e0e8c1a382f70fde1e2c3f282d89f8f04b417b8f470f693f167a78f2c9f87086432a85e89f831ab436a4fbf877a1b8c7dc873e9f7b25ec4b5823f13593eee37186949f73125c04d802b0052007c00b85911ee606f40c94fb7878e1d0414783049f6b052c0494fb3843a0c127d8cd8d1f5f056c6604fad8eae282a7d5c7870f753ea62c6819a9f4f1bbc34a4fa586b60d8c4ca4fa3922e247c3ab890e9f4301ec45c4f9f828a024a794c6ef1e513e7643388af0f693e6e43388af0f953e6612985f30c213e5e457883a85431b8c39e429f853e0bfc1504f9583a608723d8c8810f611c7e38f86890e3530863748340983f1adc38e4b9d9e8e200a209c2150b721792207c41305f2103a5cdcb9d17321d345cd4c07980e307c3a58c209f2732dc0b28d589f231aec2ea4f8f877a1cfa7c6c32b04793e2e0268f2e9f13059c7c3c099009602a2201c40307e20c127c2c51708a13e0e04c826d094e01340554f8190e6204644888109eff0c9411e8f7d85fe102a791c04f1e453dee20f84529ef3026402784a5015527065178a110ea227027bbc325065607227bac25f01553dce087810d0b22125c0194f71813602fa7b7c2191edb16cc2f24f6b85623da63cb88a30fbd3d9e04d80bd017e0244047811b078a0cac7954f6589421342797c0991e5d3d8e45087d48eff02843cc877f102210b27b0c31d08193d7e3cd87d99102212a3c0c7810fb13d762fe849a9eb719dc26a4f598a9e1a527abc6690bfa18da3ebc8a30fad3d5613f80b69e673ccc3eb4f538bf209ec1204f518a1a3d3e343883d1e9b22a44444819914220627a5c5f30c1d3d2617b87e51e8f22bc3f74f45846e02427a1c12703653d063ea88a10f293cfe03180b69e7b127c33484d29e77120c1204f398f2a3cde45087a09e6b04e41824f3391461e8a798c87710ae1e72797c4a101553cb626c850c81d3037c07480329e5708441824f2987860d0a793c3c30dde0cfa792c1db03da00ca791c4a5086d3c861d381a707c93c7e32d85eb843217aa78ec2110bc93c6e29181130a813c662d785c29e2f01cc22b43df86120d1c1ef4beb8b5e176a0f2c2ab17d5075e0eb81e50065) (ReplayFast.packedGroup 6 0x50c4b7871f0e3623d249bc9590ac6255a48ec1651b751c6e01480170e351fb606981a3128e274419383bd0fda247449b8305034627344e880d3128e0ef44ae81bd1342125c014801f1281257606981a30fda247449b8947139a27441de89a1064e125c04d8029003e064c1828941843a273c3a0873d0b221a3c28b85e2926f04ec09b891a923b24dc3a989409237247448d47ed8346251c069895d013206fc0ba834512e11eee24b86890e7e1eec2c847e78d961e0e44a87830fce0b723c4c7890fd925f61de874092f31b8c39d491d8132055c48e496f870a0c744b5c6b905dd258e1a2895092c32544469495582e222f2494c8af112508ae18c822a8fa322143e849178dde0d0a487c31d08150de604c82c506f209c23c2c69f0d950de601480171301034e06988e885e70c740fe40d386f2068c3a680d305e625cc4d5896b0712262a2d6c6270e3d0bce0d1875311fe034c1bc8029002e1b8c179896707121c7c38c862d0d7207f2179c0d30dc6068c3618029002e16b429e86b705e6243c38c45ad81a61b8c1bc81a30f0a16b435b8719071223223c2c3bd063a1eea2d6c029002e16b438f871b8c4e07da2d6c7850712258c2b1892881a7068c3ac874d06f21b0c0138017128e25844df89c90c4e1b8c38d8717072625f435b80f70a7a034c2f481c486f3068c4b789a306f20f764e4875914310de60d1896f128e1b8c2d68959122e26dc50582af063225544c386b90e321c5c1a283790722187c4d28937140a0e8c0d4869b07b9201e40388979132225a4aac35b12a116b60d189470eb226fc4aa85ad12fe25441a2834f184226722d6c3190dc6125c35c87170c0e187c4dd869b0d9622543c1885f0b8616b42d78695137a194c39e873b0792144c2c8496f8346263c4ae899f068a25bc4e8837112f127464d58a190e8e28524d5c7530e9a28ca4bcc9cd11d21d4c4d589a1047e25e24d0c09b057e26824e7c029003e194c32b821c939b282c3a98a26931f068c4cf82470052005c1c281f692db25444b6898e933f091c47487530e9a26cc47f82470052005c4cf49b5848e00a400b8a33133f267c38f49b38932123c5158a270e3e1b8c31b86b50e3125d611f8974936323a43a6890292e71d3451582c512d51e161c5839312e50f761ee88070f0a225c36549a38e9a1d3c4db492f861e1a7c49749a18cae0a7a4cfc61f03f508ae11589958d9626363e888851135262e04c8a2b130625aa4c2c31d05dd260e31382709303188c0fe492f85b61f9c3c188950d95243e1c481f681a725fc487892f01a606ac6c6497d870a0e3c4b9c9610eb225924b6c657047e25b24b8c38312dd25764ac875312b925be4a889870ea626524a8c3190d3e252e36582d91293201444a4947928e28543aa89b6928f1d4c3ac89c49247043c1e4819283330eec0c94195832a0c040cc491d82c2334a48dc0991f6124560d987971227228c3e245e9879217a2486c6b90e31242e35c86e30e31241e3c488088fd70edc19d45e98136046c7d442f38052005c17941a3834623ea179c3850e3e187c31381fa83472314015801f002e0bcc28581a30f6a1fac29885350d6211444c0890b01261b544c3807b05f60ca4486897f131a1d442f4898f0ca626623f5c7b503460bcc46289870fd61abc36a832912fe27343a8898f1332187c443c6e30e2d1fae3da89871306142c0158027092e13a424c802913161fac29b890b0212221c36a82f9065225fc4e68751131e266437186950e7a194c2dd48878d121ab44e689950e92263c4cc83bd0e7a1cfc31f86530ae62634436cf2d040e2fac420c8410fdf221443647eb8f6a261c4c1853b065e1b54356856113291ede357891105f61b523dac6b306461b520d1c029002e0b540d187eb0da91e2e3c589148a1f22a43db41a3918a0c2c16a82f30a16125c04d8027002e0be417e83290da20cbc483853101fa068c28789b3136e243c06a81090fde272444386e30e7e15cc2c88f2d032620ec0ce878b0f6a04b2443c9b3136e15844e247ef8a16125c39085770b1e377a287c50b004e005c16a80fd05f2244c28789e301aa36623c3c78b110e1a1a287c10905f60be4185850b035e1d443f7850f06861e1c4f489f10ca624223c3c1af02121aac06a812d0f0e1ed439f878b0ae6245641d8f2c8a1f0424347891b0bce136406a843d025a143c7cb87b48fdf1d440158027092e13a418589150d1e246c35580d50fde3e9c4fc491b93da1b8c4f847ef8eae06bc18586ab01aa04b43c387b50dc61e2c51189ab0fde081c4a349158056007c22b8027092e13a424c80290d2a16ec3ab807911fe123c38b85c70c3e135423e49138056009c24b84e9093200a47d189171fa2246a0d1c2f30a1600ac0138497120e14c4274832f0da20ca4462830b093200a400f891308ae24540d18fa3122e246e3a8891d12461b8c34a85bb060f187c38b41a385f20c2c084891b13c60c1c0d189ed0ea204c44f887b50dc61e2c1a187ef1342251e1d182f69237042435580d5025e1ed43db878b0f0620ec3f38f2d05b60d141a3859b0676269248ac9b3136e243c06a8109025e1ed43c5883b0b363cb2489c9070da20ca417d82d50052005c0fe8029002e24442d9846b0baa07dc3168623144e3eb44df490985f60be439e868f0bc9241e197832905f20bcc462801f002e)) (q (ReplayFast.packedGroup 6 0xfcc202830494333cc43084a158912114c6928d7d1e1e378c01e8161013e1e7c400884f0ade1bdc3828eb707fe1dd43bd8a150cfa17947b8868f05221d0a50ac48f043202fa505cf0b091211ac228851b0a2a114c25285df0bc212342478a1514321b4c3678a0b060a1a546bd8cb707e6288c330877705261c2c6a9827104b22f22511ccb71af61234245866f0ed2354c37a8259067235641388705179928662a0814d060a0fcc3bc86551af2278c0614a158e561cc434a83050d9e05342a04a11895612b426084af096212242d38e5d1ce235242358071140a114a505c48d091e1b4c18287310532030c330848d09161da436986cf060a1a541e086f4940b3dc432a8ad093fb12b476949fb8ef6195c3ba49f9895a128c7698a0513fa128c26089f913f6199c5684a05894612b4500ca01095612c424585a50b4e35a476389f11cb528062d28ed893fb128c25689fd1da51f8642b87e093fb128c25584b1091a122c4fc89fb0cce1cbc2c9865d089235740c585a71c9d27ee25584af0a2e3b124fcc4a3095e12c424585910b1e1cbc4facd670b4e062c72c49f18a2e27b60c5859093d320dc42784c5090215aa4d0c03f1341279e01e8155013d278e0c28189060927861038bea93bb169c26549d990ae21da4ebc4a5015d275602a84388ca3194424d47b987861ee24e8c04908f210e24e7c32d0479271607589bf86420bba4dec66d09a91e863d088a10f1926ee0a181ca935b026c4d5c2fd05f2066a4d3c94711f520ae4158486933b203c417498f807e24a6050891f898a240e3cf8801106d23be1e0833a917302843cc80810f2322443c8472991f61d4c47446c98536086432e43a1917223fc4d683a1033a0e2c20783a1033a1d844d589a6874322e40ce84970136263c4df81950b1e0e844e28a15123e28cc3a889bd1d450e864df819d0136125c0ca898f0b1e046c0c983c107420bfc4ce85730932068c751851711b626ec31f86610cca1da448888ef1206235c47d869b0dc21ca418a86c9115b24a445649bb833a26fc4ce89bb1199273630889c98f46270645188709377026c4dd41a38e8a068a4cec09b133926fe4c784970b26269a48fc91f138926f62978774937735544dbc2871d4126d629f853b0ec626c6358895c931f263c46d49ab892e026c2c9858f0a3206624c5c3bd0ece104245cc19d013623a44c589ad136222e40d288c113560eec2048193070e0dd418188c911ae0a6c4d9c23f119926c64d3898b11d226c4294856111c526c624b8fb9077a163a4d3c19d013606544d349ad935a22f24c5c09b033a23a437b849711b61d5c4c7898b035e3a8c3ba8195117214bc2c749ad8132056c66a49ab813626a617e82f90325200e40188af915e22b24d3c8c11c06026c0c08d3a934b0c0420849a3933e0282407c8a3101d268604f842b133f1e7c4008816933b0f1414d83030325266640e88910f49264e42888a110592026404880b1155263e0ce802b0052005c00f809b131606542c683c903263dcc47481af1171262e46081a711d1261e0a2808e9303035416d47f9915e1fe248fca15035e247a4bfc3c5053525ee0f5839492eb0aac4664973863e08f24b8c2110bcd1c6e1dc871a9237246c45e496d9bee056c6704969872605d238dc20d05760a6a0d1c1a311e917a60a5808e83471c6c0698029002e17a41638389070a25a40d1867a92d31c6c2f48385071200a400b81a30e3617a41c2838901a60b1c19284990052005c3408969047a07fc10682110d6a221c332494b8d3e252a4b4c48f12cf11ec26849598a2e16422f4c5e912b10c1e35a830692b325640694965841a0a6a4acc96111f5252e187894a9283050c07b4917878e195c10682a48e371c6c3da896501a625044b2871b01a60c7c35c81e305de308424b83dd058e103c205814306020eec1dc8593122e03d44b3894f8d221c6248bc4970b263ef44ac894f0e9a245a4acc9a90e9a26924a7c9691422253c49e835512b1259e16385410a7a148c2398f7e92cb034c38d81eb03c6126424786370e3d1c6e069871b12c30cb47e0495f878e197a38dc0d30e36258c1928a2512be0ef420582c112c1258e5058a250eb226fa4b0c6f7141628943a689b292b70bfc17c823c8e371c6c06989418fda17a447d47ed864a0ef4163840a8e3725040698029002e0f74163840f0fda06fc2a08f7f08f61c6c34047ed87ba30844ad87ed0e3d0f761ee89c092bf282c3a68a2a92831adc069894111f6257619686d492b70c9424b8a111352264c49e8a2f06a22894163840b0776253c2c989598af6383a4a0c6b70e321c7c37187ec922f25d44b247ed8052005c3f6874d0e3628aa3f6c029002e282c38dc61f0c4e07fa0d1c61f03fd034e0d180d30bd3250447440d3834623a43a6871b0fda034c19385e912b628ac1de86e3122e1cf420689a7068a0e241c2896d12cd17a60d188e90e9a1c6c3f686f701a617a44ac8385081e26d44b949598e9a257c4ac8963133120ee34e8f2d0d961eee494883a8bd30c9c7df83bd0dc617a439e84110f7619ac38b495998421d34193840f081a0ef41dc89ad12e608fc4bd4957844e0bdc7a387ca8e3723a40d1871b12831d6446d493782163cb21eec9a307b91c6e06981430fda068c4b781bf0e360d1445e89410a52258449b49419f7e26c238dc0d30fda) (q (ReplayFast.packedGroup 6 0x3e6c1134fd79f02183a7b9c45b007e3bf42634f4d806e3d323c9c8010f253d367558efd905e3bbe3cb809e9d57117c26340979d6a167c7594095812a005404b4e458e0a15b26c5c05d0951080617b86871e9a1fc20fcc201003607e205fc09b00de0a5c05f4d898d6a1c7269cceef096612d477e484d909a184a3fbc2f710161fda66bc7771ee61de2489c02d01f921260db8913109130fe20e849d08692f2666b815b1be1270e3c7879791461e5a060c0c11c2121de20e8055086d21d61ed8ebc88ff1bf475540c19c4a030423f84b3096e35e223fcfd908fe054c73e847f0182389425b8165195d1f564dc89cb0e9a270a23fcfd91b16030471284b5096e360c3ea84a11f1226f4268845910ea362469c870108fe359423b8877187d11fe020847e90ef116401c847f08ea359223fc48108fe13d42b7842b1097212c440881290eb3f647128d8b01821f5425084d11f12120c12b84b70e0a184443a8881109612042b784751ac613d469b47d58182389425b8d8110ee389406084b70fa921de71284b7096a3f646c580c11b0619b44de84d71fae39123eac257195e120c051879d10ae21dc7f986108183362c7ec8e2509660a9c3ea8153018238d2487c16519bd030604d818b0182070c0e383b91fc22f2426a84d10ece243a5e4c48b0b2616443b3852d09ad1f5671287d5096638d25d3c6ed0e7d21c638286108fab3f646c5809b054e062c50080c1017a09cc00a80230faa128479784d509a2091c5e482991f7a195c2ca852d03920f342058f7f063a07f42de88711c792e965d28ba10e9a2e9a800cde709ea3b6a438c48310e2183a5e4cfd91b161f54250809b031602f426a806d00de0304153867b1fb2362c25084d1144607245e483c7121f14b42ca47d59fb2362c15387d504e2243c1248a96921f026c0c580c105323ef47f080bd002a00847d086570916165426881770a4a050c0e4890f01f93ef67de848b13793ffe7b482b28fab389425a8f111b16026c0c580c11c4a12d412b87050faa34aa7fec5bd03f91f56241861110ee215c3ce886f11421f5413980a5000609027fdc0fd02ed3fe6032804501193fb639882990cc137ee7e88150867f0f0419f4d8b9fb2389425b8d8b1bf539f62508d7f813235fa6c5cd8b02ba352a6c5c1530136362c669c15d02ca334a722c66d0e5e1ddc3bc86ad0e3a1544295858e9bf73f647f68e7d094226f4153840f1bf63fe41e984a1137a1c7c722870115953fe61538fd91fda39f46fd84a1137a1c7c20783d31fed37ee7ec8fed1cfa12844de871f1bf639d41ea84a1054e26f42078ff78e0a2b2a6fdc4a1137a37ea7f7c4a109a93ec65668ac50e9a2b227d0c0c10cae164a7c9c5a90ad939f67d08fed1fb239f41e982491fb20a9c7c9840f02ea3ec273eccf304aa0a9c7c9840f0e3e39f41ea87011fdd3fd62d48c029f433fb47ec8fa107a6095c1538f93081e1c7c0ba870516b53fce37f8d849f43095c7f68fd9054e05d47d0840f0e3e1c145ad8ff187aa37ea7c9c66d02ea3e4a7f7c27117893fb671284b51c7d3fae1e982b29fd3052c0e44fe782ce3f960a181c290d722644354fe382ca33723f1c8010fc53f860e381c3064e102a7edc0151fb53f7e26e8694911322243434fdd804607ea7edc02303ed21c643888a319793f6671284ab1c593f5e397866d091612344fc8fa90cba061c10c8a229fab15ac7e9cbcd105d1eb643888a3105d021645187ac8107021400080829fa30c042044fcf8f361f1c0db47af91221eba41fc899107d3f36106829c9f970cbc1824fc980ca010c04847c990021f227e1c60309353efe34a833b0de9180e30286030d293ef60c589f89f73026c0604fb383fa0b8c1824fb184e22c8a777c8391dd212e47714839895e12b4777450f8a1e20e27d6c7390b253ea63368fa38e5e19827d0c66d1f2709c45964f738d5a1c7219ec6e906793d1e21186949d6f09e41594e71864e102272ec59b0ad9396e17180fc9c1f288c0e44df3827e023a6c6c14302ed362e2508d7f809a02a26b4c0651ee1356622c84d09aa7095c12a8d148f3f20043cf4d4d824201fa692c4ad1dd51f1e44087c6997b1f7c1594bcd914621225e4c14d060927d604c89f4946705742b64a01813627d603280bc93e300dc05044c1890627f2229c9f508a612b426084af096216942d38a01146601c44f884891ce62e762358f8493e33c3424589f09467122c2448d8b1afe145c235858f089e194c56849f588a612ac2d28ef4895300dc040445388a612a425584af0962169c2458d4113ea164c3978e2893eb062c6f944a9895227d2517c66f0cc128ae28b858e93eb114c28b8453095e12c424584890b22163c39789f5094a32f4235807108a127d625784b113e927e639785928953114c4fc84a88e171c2c3888694944f01ac2368f7a8953027425784b1097e122c24485a70952145c235858f089e11443978733043601c40398d4d060a0534508c6d30a7d27f650c80a088a727e425584ad098212bc2588483090212fc4fe8a1108a63bac0388d78942b140c07c4a0b84ba0b22229c4531dd52816382825b02ca184479880a288a71294244846b08a2114c28a851b141613ac29385030a0228542ef85e10d2a1cac51187750ef21bdc3858a050cde35647c98d7b1aa6095c2b78a258c2221364ec884c9447) (ReplayFast.packedGroup 6 0x3cfa8a5c30305391ec640988170f621e4c8a4c0d9000e01fa8a3c6ef07861cf2854c0412151451643d8706a287099c055514180ea179422747a7830216743d345c78b8e173434a513f979a422a243c7d9090d44f63d189c1226544ee84591010f56213a89cc649226f220c3d4513588d610d2899c5ef0c1d44c60a7813d060944be3cb89e6a16f423485b512d89721fca80bc0bd202e3dc2895c29705320c12894c0652051449e0c781910609405e1e29016a24b011c0328f44a117167484551238f1e44863cb9026a23f0784019511d83a60c1285fc155217e43d272dc1471cb5446e28d8304a23301b40378304a1f7128c87d5117a1b6126a88ac2071f362782889c0532223128c2818434a21f172c811510d804607f2885c147026e0c12884c5f304a609147a080a2a20f107c7ae47a7a20206cc3e387a69f3f01147cf5105808e023a881c0750609440625d8181016943fe28984e8a1fb02d479c809ea1f7174484850f980b201fa87bd0df013d43d6093807ea1e7166c2b450f1808602a2877c4a704da02b2876c99f206943ae3d8879aa1d3437479f50e783b200ca872c18b1401438e0a59028a1c3028486fc99f085943763d187970141436e30085ff0d29436631c849b0dee150c2b750d7888609cc2eb865ea1ab092c2fc89f121a71e7c41550d18f3e433e12589f0a19b17e43fa50cb883a128c24d50c9843e020250ac053142921de2518876a18f145406584e8a02300b40fd48778ba221da4ccd01105dd040622189991e7d03ee080801901f5431603888991ee20a344f18401218705340e545db8b5e081c2ed86a710d2217c2e150c1877e0cf285fc9c3013d42462fe8261212142f60b084f5134142ee3ca90b99e6e427285bc41d086e10d424d85c70b9a137c2a88694a16b3ce479f5077809241da859c479011d42c63878694911f1e743ca87811e6e223a857c009016d42b6251846d0ba2408a855c049029641da854c4f508553d361308f4ca14f42743d187970145429602a85d10875428e3bd87790dc61d0a850c3c30dde1d0a84fc5c310c6209284ec2791e7d3cee79d88a8a1371d7438c5099897a0a1c4545097817a01b418250958a0610ea849c5fd212319ac31b504d897a4132847c14b0119423630085ff201713ec28086949e9b011c3358237059a402c169828f1e6a3d32845c5450ad53cd60a48f34a113148408f5087902e42163cf809ea107146c08f508188e60242832c0490a06419283fc6b70e3141f609084eb01b141ee026825f014d41e627080cea0ef11b4035808ea0eb1cbc2c750738de60cfa838c30520df045408c8032a0db3cdc05a506b8d761422834c6090add419e010808ea0cb11e421a50638dfa1842830c52908a1417e28b844ea0bb09e482d87a3016d416e3eb85f304f21fd40088240a0b3406c216505788ba10aa82ac14b01291f6e3ed8240a0a7211c2b55051a01202323edc7db1055413e252804f0151413602c8f54a097222443450498a16111a823c5451055411603882730185410e0e98032a08313fc34a503f880e19bc168503d82c200f4052503b80a610ea81cc611206f12142b645cb8b96174c34a503589ea10ba819c9070d0d40c63978776a03b014480e502f809201ac2368090a05b1fc44595029808e40a2815c5d70e42191a814c2370119404e1f79012a04f00dc04f5007852a3dc27bac18706093d9e02c80b49e9b404c0464eab84b227c269cc13302820c1245bc2951f7122a602c80b6914f01c406148a384fe3cfa450c02d01ed08ee2f7827f0c9508ce119823b0609226603880bc912301643ca8f37016d223e05b80090481223601b9006911701947b3477f807e1dfa442c4ab1e9921862558eaa90b702647ba442b882a10aa217c415085d10a620a8428885b10542164447882e111a222c4170889110e20b84428883105c22043df87460f7a41ccd39101712ac41c47d390161f4a3dec80b0f79209e44c88268fe322643f84801913221823edc8010fb51ece40087b28f5720043d547f591461fd2421c85b1085218e44288629047221441148899152222243dc8a9114d217e454885e8ff722a43fd485790ae22da3ffc8570ffd2076448881c8fe722843f940139142004a428c8a110f520a645088508d0f223c343482791161a1a412c88d0d0d121e41484868feb209c24347f3904a121a17bc7f505ed1fc63f982f68efb1fc417b40138efa004a812c09b03293cfe25b8f3ea047012421b49d1883a27424ebc09913ad275620e89d48fdb1d9c3f64457883e115a227c41f089d030e04d80c29e2f107c78b44e9884213a2056c099015902be04c80ae814f02640534435883a10d222ac41f08a9114620f84508b77108c2dd443b883a10ea21cc41d087110de20e8436817b026c05e40ab813202aa054c09901513c8e3b4896081a71d140694881883a3c8a42ac88110a908762f0821ca04301ac09f8045203f11cc047501d860a050417180f6a037203c3c75019851a3e5280bc28d0609220e42b8882a02b1c8c3254ff3827e3fca809c4012011404602881faa01f018c20b878f0f46206c03f8081016a02dc220810907620814803500d8f1e1e8c03f80b5024205ec0e1500980ce4022805c3ef05260b42804c06906093fce7f980f8a00f12a403f9005862e255a801c5bd0c293fce010808c9f37)))) (q (q (ReplayFast.packedGroup 6 0x10e2973c7050bde28628dbc4af215226748db52e5805a074c80e52e38b5e1772970c3890e3d05fe0bf8f66a5bf01c42ef8f7aa5bb12bc26452c7896e4b1a96dc24b01414b662f785f7213d435e0318f371032435c05b52d783f607e40ea82e90d294b56253826f01594b4e250885aa5a305742ce85451c894b3e12685f309924b363d6860ea59700ec230842aa41f35a48b2920ea59300fc215504b8b5e17c48258beaa2c315144148f370b3a44040c0805722c14b1e40c8f3700c6482405a850b24554b168da8beaa58711bc26852c180ba110a95fc2590141130612c84c0a57b10ac4258568a57702f40e4806d00de288a95cc68b0a114ade7a48980a56b128423884d0a10b15b4842884ea567127c33984cea563062c44c4b9d883e2e724b9c1fb03fe08444b952af80e23e1620f8f84a55b1c4c31a52ab87ea4aa611a82d2a44b489405152a7894243c2881c07322054a962528434a5470c0c11e52a18a16048429e529f9e024a7622d8ef0a537118402c84b10f2a1e6479b8791016e02d4040925f020e0ec41029299862e3f1a21dc04f087546ae8d5807ea51711bc94552979e3614e294ac05d08ba01fa949c4b508814a46016801b01f9244e028891303fd4a3e4ca8226a51b116487b528b8a2e14e2419c8330989247e48f809ea513107c24d528780e21142942c46119454a0e193840c9af712dc6bd528190be225293fc4610989443600a910ca4fb12bc263527b80a203f401681fca4f30d2455552778a1649d625b9208a4e712c4262527194ae29642138a5ea4df1a74363526d87921d02935c5cb24cd49a65588ac7068e2aea933c05508752ec61b0836706aa2fb2591cbb106a22c7c1a38b2286a32ec41a583511765499613091c29777094c1278eb897632c845d8835d17752ef69328bc517720d1c5de5265a4ca2eec1a98bb2a4cb0d341af8bb0a4c73c9c3305261821e066a086c111021a00ca92fc461007601fa92ec03f0141496e25880b6a4b320b426352578f2e20bc26352558cce470a929c99f014943de01f90f6a4a3045c019524f8bbe115a926c0590165492e43d88b0a49312c405c52478962131a8a7c4950916199c31948ab8d3e453a3c4c7891155491601f89a30855490e25584c6a4830164040523f80a203da91ec0c901ed1dfe20a877ea31f0acc7ec87e1231d48ee15987dd1e7d48e679b8f3ea2fb01448be80f8a46f40240494d7b896635ea224c5230892150291ac66d099d48ce275922ea46317bc25787f2a0db01648368794a45f132c30784590b7a10e2517c72f145d161e0bd850b0b0d48b612c8610a45705ec2c852298086023a913c16123de48967af856aa44747cc22d9221905e203c854521f80d6114290ec545095a1fd290bd217105d486e2938450a433018c22152178f2e485612980a0a4270f1414e5211807e46b2907c08f01220834898520d8086450a50cca190149482e1fd82cea413018c2205207809211b444552058e0a15ba901c475009e10d2900c84b0add47fe1ff81caa3fb06340e451fb8856212c2b551f9894e3e1a8fbc903099147d601b8059115202d4254807f0762041c1548205111947ce22d919aa3e317cc12251ef807a058404f51ed80ba11028f5c99d085547a601f809ea0d3105401f84f502c2027c3ca87990f361fcc40887d920d210ba8a1c4a72285479e23980930a5e11428f2c207045118f63da81f68c6b18d4246863ca3c719543e7c2190bc91b9e019821306090f963e783e48dcb1b94373849aa223014c23591108e4b0ecc39251e1802a008c0ff51df853206247dc51dd84f6090a8edc45b0989476620a84610efd475e0cd91d580e23dc28e9c6d90e492606351831306be26028e8ce750dfa39e28e7c74b07520f828e6c6530e81472e328873ca393127481151c787222712403c755062a1b1c40383e0a38b12c4263919f016d470e2fe8638a3831b8c39f4e5d8a8a397288ac7990f2e204488a842ca37f000404f51bd8cd6197a8ddc5990985464e8c98860a373056c77e919aa36f1694261485b809a216a8dac1cf041209023e6c1d1039e1f3288ac05d0f1e206c03f808108860c5c88a516b80ba15148b547e98fa21fa23e6c2270f9a170a8d9c18b039143d624a86368f9b217c3e65041807243d2283c507208146c68d78903233546be01b91ad82b6027a8d5d199098904ee0a6813b060946a6836878ca34f25bc0fc51a5831602f28d1c18b038d468679c9098a33f1eac41b519d8fe620b28cdc5a7098946663c98836a32f20f4286519580ba42fe01b90bea3272074418519193b2463e41a84c6a31b3cc4050518b920602828c4c18b116d461e0c585928fbb3cdc3ee51858976060405c5183801245727e1c41f1f85460679b916ca2ff17f4330517d81920c128bdc03301c607fa866c4b5219945e63c98080a2ef405c8bac18f017945ce407842c8b8f15442a785c6a2e31e4c415516f8be61fca8b6c063096e02d28b5c5490a8e00ec22e844100fe0424215842d0882110c27985af1ea145a63da853ca2cf17cc3fa51358a0644d28b2c9f5078a35a28b1c19113e945862c1850b08a1457e13f80b8a2bb17cc1268240a2b709e48acc5f30481222e0358f7b111611428abc06b083e11cc7c24f55897a3d528aac4f52152454e425908aa2a31bf42d48570a29f0c3c363514d850e) (ReplayFast.packedGroup 6 0x42a2a15c03f2853462c26345198b1a14f209bc06d031e14640648137023d39ce2cc85a51ce5509e0b08da6a84b3e1464d542382b6422aa10c4b523d9507e173891303f2048410f8082a83b116464b845d255e3b92896c5450bf244b2a0dc1272082001c06b5419846a4fda0a7d129029e01948bb54178ada15c42408427098950562578de8a8270454087923ea037118402881f903fe087c016923f01fe0484275808320364b2aa08c45b2485503e11c808ca81b00fc21688170f3e4b6a976c5a125d92676215899d0995502e0ff802d028648faa04c03f25b5501e24584950c75501622c8f84a807240c96d5401905e4bba9ffd1f7013d4ff628a8694a7f7062c7dc53f9803a00c40fb53f785be07e29fac343072d46f69f98456a12f278c84b4119852a17f48de90070cc20b341678fb902320f241928f2aa7e7046c18253f18e26470280ac4b920294fbe3918af4a7db10b49f5c99d23754fa623d93aca7cf16f437b8634a7cb0b9c0fc53cb92064cb29bfc48327954b9e12d92e6a0b7093482d4fa181363e82669c97919a52ec6350937e87c31d541f0435197620d428f9c4ab23e5479e03591e6a41312dc9044949861e25228dec295237942260399088a17b105485e5035808240d29dac4a7276943061dd90c0a6e30c3c9b852fb808e4bea9b3c3a926cd486625b92188dc30ebc37053e3894202b23c2c30f0f0943fe2a790fea26b014c89a4fd79fae10b29a9c38326a54a9602792a48877129421d51c78d72471a9f0c6af12b909162fc8244a7bf2be4566875515f54f5e9eb84c6a7bb0fec1694999933207e29edd01303954f6603584711e894f5e4ce842ca7ab0f6c15953d387720a8a9e8c5450b054f3e25e93cd850e02da321c6430b094f2e2a285990c864bbc4c98584a79334e407b495f92be19729b6c04726d94f1e2d98f1ca78b11cc7cf52ff80a24bfa876c03f21da47ba9e1c5a509914f0669c923ea77f10544d053bd894a216a4ebc04f13ad408e2369022a39311dc8e453bb80ba497a9dcd22123354ede255845f258145560ab9154a76b09bc05553b38b3a4ec62a29226a75f213c3cf91eea75b127c33b84d29be701146f94f45808e3d129d5c67109ad41262eb90490b214ea64cf903ca74f44c404953a5a65a240c99f45e980ca17a28c1c82d1e6e20bc3eb827923064bda7adc49f1eb5403602c900ca747041c44653a181c200ca8ddc4ad23754e462569390a73f0164880539d8a8a15b27a3c4211e8d4e6e2378f64a29309b431d49e9890213123d9c5a708c200ec27a812702ae27a43c987b322914b369668860a057145c82f902b0b294e660388b9ca12b105c2a284b30fe520ce02990948ad715ac25687d9106542de85b8434a72f12ec8b050a5894642929cac04908da10d29c9d0a902594e462d084c4a41311749044859830212ec2ce854510b14e3e237938d8a2e14ea9c5c4b123354e2625d80b4a2f345e440b53878a8a44b29c2c065200d43060de928286fb0df48604949a6e2252445540af894e02ba821c41f00ea410a219c4330a11334e3a087b9077a0e6a5e4ccd317914e0e2bc8936a7031afc07889bea6ff0d8c9bec60b0e0d4dee34d937986321b1a9bbc31b24dd0dde1bb8c208d93126404d86c9053d4dd608d819aa6e714d407b4f419e824562404c3bf05350b6e35282da87c30c5434c834d0dba0f844048706a6e31a7c16c536f81d605ba3fcc7f9066d4db611b81faa6d71b7419b5369878e1d029b3c74b26cb1b643935363877e0d0a9b0c38f0e3d41b68369026a63712f498d48078d32201a9afc70b0ee94d761e391c08dc31b843935123806e01648918080a4cb19ac9324f3b8f2a3cdc3ce87811e750f9618883e5044d4d6e19182eea1af12dc86b53598932123c1308638a6af09cc1685355a342409a9a9c6bf01ea26129a8c7ad0c214d3e1df833aa69b002c05b534b84a60292853c24b214d4d2647688e9006537ee19381bf1bf54d1e23784d69ed30acc7b480a4930f01144c353458e6606342c9485990b2160a9a1c32b06094d061c3840ea67f056c051533d808e0b7c11c81f6a6770ac418882b2a67305ec92653378a36178418247dda09a09fc3ee5259a5ee3cdc92c533584f24cce97b87dd8fba0ac2998c27905614cbe2508f88a65b169c264532b809a09a40554f4382ae3d0a994c06f053947762fc91dca64f195433e530d80ba117c986532580e22264228817b0a16160a986d30d10c1193603888350c9a220c2428646a6374c6c05b53238a16115a7e9cfd30ad94a66454820500b202d401b807f020e0ec494c519d852a47520bed19d0985017e02f817d01694c860a28094a35346a403f531f82f604840e24ea79a16093c753531d865e3f027eec0151fb94c6e3d488830c954c6601184131ef54c5e3a8864aa62b12d4960531388e24c460358f7a90b321643d580b4a61f12c402c84c7261b4664040530b88be21848cc8d8aa613010c797530784fe3dae7b580a2a60b092c685530382d6098c053530182d6029a97fc2e703ed4bf60b483ff073d4bee11881d303ed4be67af80a2a5ef09e405b52f5846e0b4a979c5cf0b921a52978d1f723dd193641a882d110620a42c2858102f6142c061845704e6175c32652ef8b324bb625684c888a7131c22984caa5d70ffc1fd867ea1eb122c87a52e98092)) (q (ReplayFast.packedGroup 6 0x20bc437880d0006130ca6494a485e7016c67082f318a6016c67082f31d3e439402185e908e63a44a5d9488a96b10548b35489a1ca380a179d48905e652d4a5e8415297e50bc62e84ad296d52fe9588c58a97b439402185e908e6202ca5f54b598c2105487280430bd211cc7768ef7237644b441642f3809a38f4a5a82f3095a03049588c9a81830304980c26926010bce71e94b5082a532c71e94b50ae60bcaa5ad4bd095a52d2a44ce3d298252242558415298e532ea5c8c5ca993158421554c7882a062c8d293fb00ae01bc14e83c70b2a164c28585430882459c40d54c5817e477c18e9096a913013471e94c109561054a5c82f399364fec13991a50046062c05f91df049a52242de909702763ddc17954c384ae1c1430a54c1a1ca12aca5fc415297238d2a5ed4b529771054a5cc545296f43fc8dd54b5a1ca38d2a45d16710a513c6a45882d106220643c884f085e70bcc0e45393828605a417380fa9f3b27847ce939290db00ec4368080a9670424796486da3da110c9dd810910d94b662fa92d8a963145c2ca42a18ec20a82a57c0470292503aa56c3b9081552ae1dc829c80b7016c71654a98bde4e1a424c59d25a20574424516b882a20648b587f2a8b305b41739459294f00b491f548d8bde12d43f954678bde12d43fa544b908624da7a8c4f309da3d423d8c03b024e42a427a81570f61349603f80810242087c93d427589fa09d202dcd252896016c67054158b32130c90e882ea54320bc4ee524f8a8a43fe8b3882e9f372784103812b1f35016e02d8e0492e73cb442092c48de31bc41a0477d8bc2115a2edc05d095600ec417882d1062203c40c8791259610b496085db0101016e02d8df68d8342a46d34275819643fa0c7c54522cd016e62f8e3d031e277401d85f3049a3f5c2df85c1105e20d441887e111061e4402d84af0ef9016e01d85f3049a3f5c2de882f101e4b2c275805b04ea52344e094a50e0a3aea13ac80f25962704a5285f3082a505413a44f1a3da4a849dd418f9c7a317c4ee818f007620bc407842d0b7a4b2c27589c1082a17cc12694a509e2016c360921d0e0a3ad2360c0710dee145ca338457249e178483187051d7a36ec83a81370a9e1544182869505c61b4c36044f1905e2704a5285f3101e4b2c20a80c104eb156c3fa418f809a09a44188791007620bc407842d0b7a4b2c275941f082a17cc0c7805b243a377a0c7c82f1382529437b824d0076203c21685bd10621e4486492cb09d6507c3eb82750a2e519c22b85e112e607348ae91f104e60ccc453818f060a0b7c0fc8325072d09d641789c1294a17cc40792cb082a016c2ad87f50956373202dc82f13825294126803b101e10b42df92cb0d4e20c43c887d7024e410427880830012016c111915d23e209d436e8888a94b17cc1268610a91f0f4ca4754a3843e07f2a50c4eb24f5527e2899074a93b01c4a4dc51708ad52662f78610a073095c382815d2071525e3828c54a92b1cd437a5493a92607f2a46c04d04d25232a49c02d01fd52462de8428a91f09ec12482b2a91b05b4173925f81fe46d601681fea0671fbc44d48a58bde093413d91dd0fe61844159933b0c961b741a684db2066473a3bec5ef101e4b2c3eb89c1082a093413d915d048651443fa861126760acc8da80090dba0e8c26d925f111204943be47f98ff22292a45c82f09d6203c9654f198d4e219e78c8beb10ce2172a3bc48b0b1d34966928e2ca8df0c0ca3b438d871a07f2692d44b28de33846928e3ca2970c048a554898be63d2c7eb948790de000ca42cf6322b9520e1dd8387081134966928df6a8ff07348ac54798fae45628b1c98d0d8d3a4625584ad1d2134966928e049f9317cc84a4d25a2c63f242558d249f933f2426388350fc2087c6b4827322cb09341584fc99f920194021808d027a4594a3c8d68a2c7483ca3f8d6922ea458c0219478a8f7010427a899ca8f30194a3c82970cfa51eaa40c4af09563bdaa3fd16322ea09daa3ec16d014d51ee03c8277011a51e4540853704062ba457885ab063208a44c686cca8f344c4046547785fe065a13bc23904620c1213ac27504ee1df2a3ac5bd048e3f5a5cac2af05562e52a39c10f06093fae12b8feaa8e317bc7eb546f99c251b6239920ea8a317e4a28546b856641160bd9044a8d300b40fb54678322519614c88a6a8c7095c4384f4b849a3d2aa30c07108c21164a1292ed18dd517e22d8d12a8bb09ec325545ba12a211c96850538a8a16740ab84f520a5516613492fe944b4b443828a24a8af27043ef52139132484c8ea545184f61922a25d44b28a151561dd8408a8a31164a288d1b241e514e772845d192d514622c846108b6324c689920f80ca010c907544ba8a2116403891d511320f14228811b1116512aa28c459289e222e023888aa89f118462f544d895a1684967544ba83a065aa24c2911f720eec167511f83ea447aa23c1f912de0b4a808c0192021511611a82e303f1432602b90c91fb9510e7af80a4a2eb01b48ba543d85ce50f2a20c24f190550f60b4943ca87f107c23e88e0a87b0fec1cf543b8916125431c5439860601bc80b543785223ee2a1ac0711132061480b4e1382ca384a6d1c16502c2368aa19c0a5133e10aaa18c2910312030aa17c54518b950b62cc85a519413fe609f8ff8823319ac08c53a9a752) (q (ReplayFast.packedGroup 6 0x3fcca8a55179a8a094c7f9803f275253a46eb5339814a1e5479b825d07f654048918121043e4ce41645515a7523132926c9f10f2a1e6479b87912499544e881852108ad3fce9ab82531fe63902a88c7052a213fce37e803f1fe6054ca88d51301493fce01f80512a2a317c11b8ff309d610aca888814aa2b27c4a89c79d2a2327647cc550f8c0e2eea926c05921f212a4090821f0382493416451a980b246a2a86c5450ad1529e17394a6aa1700b400d80fea3eb1e3c3d191f4aa131bf457955078962491c8cf80b8a94f529c97f5115807e4452a82c5ef2a071bfc0af8a18a7830b8c88143bf877e4f0288ac4b7222954064f889c321f1533ea6789f0a9f709749f254d787f6535a870c5bd21c14d5ea7d935729ff1164a7ec23720a953eea7d935708f653baa7dcd4504a653e601f94e91c5953469d48d36a6af35149ab94d10cf2325c33c866f04a63c0c8d089f0a99f12f402c87950f323cdc3c880b5016e533c03f54d19a8a4d5ca68518d807e4632a7bc77b0eee1b4c39894f5a2064cde22893371ef553c6a7881caa9a3094ca6854f3a2063e12a68d4f3080e5342a79c45929de38b2a68cc5f007e27c402c87950f323cdc3c8807f0102048410f94d0a9e3043c0e354ef8cf2135aa71c25d28794d5e1299356a9bb20b44188f370f2247d29abcd4526ae00fc15394e308c2537465254ed86be2a2aa6ec28729b9538e05087990f221e5479b84b1298e538c652535784a64d5a9d1c059016a4e8c03f54eb807e53a605094e78f2e53964179246a9c7016445480b500fe0a0414293a2a6af513c01f80a10f2e19bc258840726ae317a884c15f01aa0d1c03f80092211538625e94df850e223e44780a0a9bb12c4857c0a10f3a1e543c08f37215e45628f5d1eb098d536e0a188a0a9b30bec152525382ca494aa6bc25d05a54b9e0b292e6a9ab156c3f954d380b24712a68c1c905a249360bd82732499533e08383b1299b0a244465301807e4c02a65c4b322294d5e02c878f0f4612a4454821f26ad4ce61399339039102ce139817b0165532624484d49f27056c37e8f92a59300fc21692c9294316f4a5054c7895e50a29cec59d2739530610f82d503f1481627a8545240952fe0648196a977058437e8a18a96f11746c554b58a1614f272dc0511cb551860328a01030a477c0a5804704ee0232942c79d0d9f220ca28454d88460754019405b80b638b2265c5f70a9a1fca02dce0500b6132c2308459007e1054a30886d296a01c47bd8f850bae4a1495f879d0f2a1e5c441882f0d9e329464d84af0bde48c4a5d92dc8d9f116403884510a363e147bd8c9b0bc212b4264859f194e288c8ea865b0caa1b3c3bc528588b221b494254b58996118422c845b28c221b4649546180b6132c01f94b5257e1e5c41794b728c252fa3edc4af0fb552fea5b84cb297b116c2308c92a96f52dc6fb54bb8aea191aa5bc05b007e52d495f8797105e4bb4a5b94b9a2ae38d2a5bc4cb08b63892a5ac4cb08b6118402d803f1946092c0508797105e3bc48ab8f0925da39d2265c4cb1c095206257942aa317462c92146cf8a2a146c038852b0da61b3c7bd86030bc23fb4182547b93c6229a980c4ab2229132e02d8e3d007e4afc3cb882f0996096492284c70ac21302909c65b0b1d3f5e18e83049f0300fca0184c6911711cc4454db9895a3c3a6a6c04d260122960388f7b23aa086490942e185c203ea436c0470bd10bce7c09062818300248ac405b9c5a016c67082f301811f6e2f7864885e7118422d82f308b201342f487db285e326c25685e90b32105462c948b26491f6e2f494be85e7116465180430bd1030602d8ce105e6353443680c11a9a1f6c70484af1c06062c95891a527f601bc14e83c70b2a164c2858543296a206ca108e928183353443680c089e310540c740c1809a35343ed803b033a10540608f0b095e2292060cd4d0fb6062c95891a527f6030402b806f04e612bc93e829d1b720f1c1dc84f10b2a14bc0e448a58be6093493e8fd7105e20d441685c10b7e27043eb880f0fc2220c45292caa8eb142c991c17b27a13a4629981ca9a9b1f6c6a684ad098e20b441485991d2201c49914e91895a131c4168415225a3a4477b532391324754909817b04324c8c9e84d4d8fb600ec71b818b256246949fd948100ae01bc14e84c7077220c40e487911a991f6e02687da9d5f17cc7eb47db9d5e1f6c4368e9b28f6008c01d85f3031602fc8ef813b212e07247bb94c503fa51d40fb547ba34a3a6c436c4ad29751f6e0268eaf0c7e105406087db00e221b48c7c4ad297121b631f886d1dd51f6e7b88273231e12b42a287daa31f18fc0608e3490db017443640c18ae6062c95891a527f6015c139886d1b7203042634db9807620bc418880f0f2242a403f8121038607240b58167079a36e412b918e90db00ec2558861105e20b4418880f10321e44965886d08593abe7578015009646942128e37237620bc407900125953abe703863f00763a447578f09095a16648dd899d28f620b441884eb10521e44a5b802100ae01c403f8dcf0242059c07c54b789d602f40bd93d1296e142c7b884570caa2ba2a5bc0bf23be373c09d89e302ce522617180fa9d5f02fc8ef818b25624fec1399097027607241e683f7231e09247574e918bb621823edc24d0be610548b387f30fb6) (ReplayFast.packedGroup 6 0x37340bf9114a21334dc8ca8d6ea18b00fc05087951e6e491427594d100b2540488090bf02424e3c6ef417f80b212f40bf94cd016d40663cc88111ecf05043604949807e094c05082a712923d9c6a291151c493d9e01f80a10f3220443c887951e6e426481f8d6e9293020c9a3808304a622e401f80a10f321e4492284eb0efe16f409b87951e6e1e744ec86710cf2252402c91011a4a1ed494591a11e1525266c18d5b2a4a361245cc1411bed22de7eb81fc8f8f11bc2674335807e53ec17392ff0b7a00b4216923f102e04843c990f88107020c716413784ba507a041cc5f054e00fc129948123b2491405087990f361e5c98087910f5e1f1c3ec882f026e0cd480c90c50106097445c817b116e3d9c4a48d989ecf1ecc6dd48b7a3b20a9ca40803f01424c043cd87d90f2e20bc80c808304ba22dc45cc8a71d5a056445c48b7807e02843cb882f27221e6440882a729024c0471a8f67046a22da041c03f01421e5c417901927221e643c882a729024c048ec85bd2192020c0618d99288a38d47b3ce251ece449a862d4811c7d406601f80a1054e5204980814123aa397a7b3c071045e178480c433584a600fc19a81a51a8922e62d38705282d0cd601f80a10f321e443ca8f3702820a9c6a584b129a60a0414293a2826f094c01f80a10f2e20bc3cc88110f3a1e048ec85bd2902050413994d3066a0a3414a82911cee17cc120939100123c2c85f88b91bd2087c09b433581421e643c8879d0f020a9c6a585f30486090400481cf217e22e403f8d37043e0494a7d888d066a356a0d2c0a10f2e20bc3ca8f37096254047b381a524e53e4602882e729f64bfc01681d51f2203fa041c03f02aa049c4f390f70f3216f43c887af01065304a0d4137916e04dc182503f8bde12d48b54ff3807e532a6c6c0511ee2008c03781fd05c6449a4a4c155024e506c88481b0916f0b8c0a392c890a30ff416547438e8e25220cfc4b1105e20b441887971e6e1e448138f67033e43e215cc6ff07ae0dba119c7211f621d3c3a88aea82833fcc0a0845905721d0c03294310186061411947439fe60ae48ea814108b22144a5e945329de546a15cc14108b23fcc8928ff305220a54146814108b2214404e874329de135c15c951b05220a54146889900e23dec0c28f6f060a4314a22941902ed1d0e22c8607289e5074a29889900e23dec0c285e5060a04ec345868f080208d43a18f050da643143ba833107221c720a0cff302820a5405f91df23aa4fec45b867125ce123432f86610bce1a3c84b873f046a40fa45bcff3028222dc0c2829523be02fc6c6903f046a0c126c6cff302820a549fd885104a63c149ab8f0c828338fc7f9814123663dc47dc806f1b1a08d44f14d8d9fe621447dc8f7100de3634a8e82d09b1b10044f1414184a621447f9809d051a0a448d995270282101c9298d8d21461b4c84b525384ba4aac84b4141807e425c9d482351bd6535c0a082e31d7a494c964552790a2547633c8e40a367094ca408e2c9b1b062c8d98d8d038d0f961d483e490a3549c428845927563fcca8e885108b228040c28065286208ce1199054aa3b3fcc428952b1c7e3fcc129885108b2549ca8e827300e23dec7b795290572135aa95d1d52a3b3894a3fc45d18bd51c623d912490a33fcca93874510a20a5405f91df0ce247549fd92e7091a197c33085e70d1e1cfa973c67109a9214671f803f10a209749738e1090a33fcc12988511f7206247b8806f007e51c42de952b1fb9214601f94710b7a3fcc3a2829128fe1d04428825d25ce5472428c2732a5e02f4a9686ff10a154be3a28fdd23c20af415d87b517822f6c3a78bd6aa5b061405d8e112832405aa3fc291051a51fca95c235212d547675a84b92a3954a695888512a521bfc7085529a83250d2428c5ef293221bc42890151c69549e7168ff32a4e1164892944eaa4f094c7f99527052a47549fd9357285612ac7755527a9023fcc9ab95211e15549637f9498aa470974a0c528f86324a3aa90d1a527f601bc148813b212e10048d9551f910620d493e551d8dfa00fc20a85ef2932286443788730fe620442ae842aa8ff46940c593fb22ea0054011806f1fba0a440fe8305056e0c840e44a0b87f6282a9abc4ad28554ce62cf84c29fe73fcc22c947f27563fcc22c94fd2672094c9ab803f082a329c78a8d8513e217bc97384bd0f3a1e5475e87f313b2097430885571529546e653951988ba3bd24cfd03d133e40d2a8bd12d10dd4ce67f9845929fa317c129933913e146368c68614aa0b12ec3f955038dfa5262a3fd47f1c59533e3da81fca8ff3fcc22c935708c24db4a7e8ca6a6db094c01f80a126731e744ec86fd1f31493612e82ca937f1af44df50e38fb215ba22ac06b08a93fce87182531fe6545c92694d1275219c431f82a7007e2474052934709ae373423d911518994936a8b90e304a63fcc9ab82a7007e493499c8f15299e329c11b847b20a94ce69b6803f28fe4ce475d547f807e17bca818e10a6db00fc6f492e71b754ce62f99502a49b361469b8d832a0a356a871c25d04a63fcc01f8d45249a054c0528799102210b42de93392a2a08dc7ee90e2a49b545c12e83fb04a63fcc9ab924d046e4bd4164867104e64ea401f8de91bd617cca3886fd0c2216f4437936d1ec651fa926c03f04a60fec12e8d45249a))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc8f94df38776065a628d1f7014105fe173817e9377056c628417f80a205fa481d39719391e3602b8f16834340440cfc235045e0c120bfc42d085616f4275925e826f05a44dd401380261e340bf8fc7026e4ea401f80a10f32204421685bd29d6375c4b9819f2a2904de7e3817f0f1a004c85e8f67217a3bbc4818da7026e091c1fd92f4826f240c6d384b1007e31346f981a124fe054c48e856307f604da7e3c0131f8d05fe009878d0cee19ac33a901b1fe6491c417803f101e10ac85e803f0f2e027c258841502fe37a280dcd371aea360c8db8d849fe742f46eb4fc7a17a34da7b3cf5b1bad3cee2cf8e6c9ddf093c6dd4df3a9ba31326dec06b08e211426bec4ab23b5349637382170609068601f81a0826f04dc21545db895649fc255803f105e20b4418880f0f22176c216842b22d61a9c27692d8975305946de413780b2203440b8f370f263fca009c1371a8a004c81f94f8934301ac2388df292e711ec26b488da2ae39b217bc06b08e6024c0d2c95d0a81004e09b803f21c23514009813701a200fc0d28677093e067c05082f70f2a17f43e390d71925067e01f950113e21e543cc92451e6e20643c8819f04c219dc24f90930f8e426477941a59a8a04dc0688c5f034a38b217bc3351949067e01f9241062e016425b9209258245b479f8109040e0ec40cf82f72202512a0cfc31700b222a405a8205033d1f3601f816528860b0a3dec1691f6504b63de812c85871c0472e4105895e35f2009c137027a004c08294eb1e0211ec69284d70ce20b0c15e8f11050e2ea219ac5f91ecd041609e8d80802704dc09e803f082a0a9c6c08ca32a0227c402c87950f3249143c88811248210b418b86a70f9a004c79d810505020a1444641a593e200fc0d2929a833f041c1d88fc6826f093c7088335033e4fa409b4335826e091c212823712e504de19a803f082a056c4d090f7013e13ac2de87990f2204dc62f478d827a38f219ac335033e04f47ad8eb8866b067c09e8335046e406c02282471cea19dc16682d307d20fd48288135060a084c97f4335866a054c0b48c6f1a96448c87b821f0b7a53ea19ac19f1dde431424f8247007e0cd410f89bb18de49043c7878d101e3cdc21685bd2126426473b43358cee091c9ee833518dd431633b82471a960fec16782e7287a0e5438693629ddf04f473a89bb87f626ea0cfcd45033e240c71643bf902220c4923419f9a8a067c01f83bf1d66393486281531ddd431611b813f008a4f6c04643bf877e399480dc169027e3ece1fd81ca877f37dc1238169046e04fc1fd81c1059205ec1399506833f0efc6a28e2d1f66067c62f4fb3807e3bbea73809e83433bbc8fa419f896200fc0cf927f034206ac8d443bf877e38422acc5590fe50efe123803f05ce0efc6a58e6518de12c48fa8797101e027c21681530b7a406a1dfc2e7048e04f40b4943d07f60e5486287131f661ba461e8d752036187c97982d3059e032c11783be9f6738b40b482e7007e44242de842d102e20443c9883124e63ecc01f8335043e4902884c05128154316123803f19463c046c0901b096216f48b991f49fe743e4258931f01693ece2d28ca6917310ac0bfc5f90aba1fd209ec17f029e51c47f9817f029e04f401f88b927b243148848159014a1e743ca87990f022044216842b222a449440c8f371f6544967f993a91b9944567f990c529a144269d48dbaa18b05fc0a7903f846e349280cc18122d9053e716817f20324e147f9803f11720284a638797105e4e440a78f0aa03338b47f994eb1a89405e03593c49fe704f4a874beb859a0b4c1dc84032505210690c927522da3cfc1048beb10824e0a7d9c5f305712f2e1de8660971f0a34148913092930a3c4a4413d84a61dfc0bf825d171e44a42de941900ca04f480b4b8f84a605fc1538047046e09747d98ff30efe16f47ee81fb039a406478b803f01421e5440c8f370f3a1e043bf85c1248a01e42f9915905720a047728473171e479c1158bcaa033094ca758ff384a605fc11b877f0b7a53eca684fb384ba05fc11b825302821dfc2de8fdd1f663c5c7324fb384a600fca7481411a953d9e01f94e09e2f11ec7a24d8d82f645b2692c47b264125cea7d85bd21ee054c7c8494985260c12481d38b116f240c90846c1828231ba15cc4b700c6486493a914d00be44044b9417f8106317a060c051004601b47d9408381060a9c01f82530efe02842de879d0f2a1e643c08791102205fc06082b91e2e12a410f8f67217e373481f8de91fe619c414a80bf200e377c7dc82d1002a008c0368191116d0ae601f80a10f3220443ce87810f2a050403891d5200e09cc36085f322b2002485f8de9082a42fc2378f85270e377a060c08302fe00fc12980a10f321e443ce87ff0f024914275877f0b7a0a9c09b88b901823c5c2548d251292087c15c8ff31b1a056401f95109b1b3aec75a82951b1a3ee215cc2d51d5a3bcc0ac82b90ce20a5405f90071dea0b4403683f11fad3c5e00480571ee209cc8ac4949807e02843ca87990f222044060903f1c49030601f80a10f321e4492284eb0efe16f43ce878123aa09cc06091d505220a3420f8051013601c4803889900fe349409082e322fa405c9f980e31e2e104c019417f807e094c05087990f221e5479b8083054e252480c90c522120164a8090bf024a) (ReplayFast.packedGroup 6 0x4402a92c09520ce078c07b551d817e477c84b50c3880a430aa46c41729194abe23792aea45f48943ce879709d62764417922e87971ce41f783ca9d03094c1258e80a9d7116ca75518b807e116c8c5551ba0c24ba2a8acf8326ad16ee0ea85df0b754666263919921f154460b3907aaa1f11ac43b51ab8956117c8d5550792be0a6aa7dc65d12be2e9a916c5ef245952fe02994bea9831274a6054f988b242f28afc4bd22bd537e12994dea167012485954e78dfa1c1475e50678032419aa70c13f02d207021c6c38d03f5537632b83c70e79006e011801b0121534ea0c829ca9a30ee41e281c8a99b301ca668c238e9e308aa66c7471811308e3aa8c22a9970f149f950878e9230025eccbc117b21d2c5ed4fe9807e421c21742bd829611ec04a84d7057a08347f4886d05353fa61dc83c51fd1531e4d58f76a97f11d4a5f47a782ae1e9aa60c47509a152fe2818c3ea25f44bc3d1549987ee072a32cc659043242fa89dd42302b644ec427800129031e7c8d6547d82aa24544f354798a4614f2902c163240951c63cb80372429517e2d9900aa15f096413c90aea89f1f84159544b802a01d47b684369f0f05b47c354438bde518a9a7c6e1115a1e12931d34f24c550f68c184c6a84f4cb441793e98f2e4fa2a12c5a7265a20bc5e689c12071495638992549f27096499f879d0f3627643ec9063090a3e4a9eac24d04f2418ca2b93d48c1319a426a45b18b62182436d909e8b7308542dc85e6a06f028c3ce879b13b21f645c3d0370c252d163b786d48fd30b643f4822885bb0c3406a82dc96472e1c5c1874d16e90d465918351168a2cec1a48b3c968b0d6c1a78b44a83f014417381fe8223043c08880bca83b1d1c56545ff84662bba2ddc5ff0b75486e298921aa83751e43d154199ee20f1405e4faf9f5e509c6784faf82ae3ebaa0bc5d100aa07eaa05c16721e1045e2728117019d4e2602c9388a7d3092c99f5193a3264eda9edc48d09160ef41db86f4a79701c47bd53c5894a3e229dcc5d728a14ec693e882f28521f5c9d1c0031ea54e465c78012a71f129c7c45385a33e453296ac16b25a94d8e1258334a4b3016492c5357971e016a992cab9155e0d4c57653238b324ec2990c05925ed47ee2d38041277213d424091faa44712ac911531f808602aa92fcaf112962ac2918c45f24bd410622f904095572aac55a83531595485e242856ea3eb140c952518188b6004a832c4a51ef2413c83291f498b30a1c2fc824f111d2d6e1278334923f46043ca458388c2004a231c03d123d053e5ad83531689020e8948e2d0106344c5c7858318b1020e670808300e238b45ce858300e22e3c7c28459029e315a041ce2d0106338431f8463171e485c98f882f105a1e5c918531fa5da326a90bd301006e485c2d08ed2a4634854002803f24621514644530188c204f2231c05300e2107c04d8462a59b1e549084ccb80e208bc11a8ccaa3b71f0c0d950458b7a13ac21c502d82ba40b2665d127017930ae9c3879488c7140c23584391ef64c647b68f6f00660bfca5f88a6810744a45c78463095e020c6658c4923b630aa665c0832252118c6898583895e4f2c8d74083810601c45ce8ccb08c6020c5c7846b208a160c625504588d62e3c62d8c2f0b0716842a292dd00e23dec2eb92870a1612bc41a882d110620a43ed90450b05332e0388083173a4b34231808300e212bc23592871ef6142c2eb9301199616849768835105a220c41487db04e64c8c4535301806e169c90bd21725b94b360418463024e01c42358f7b0bae169c0ab92dd106a20dc3e48883036641143ed4c5b895e476a231cdd718b644a477284631a35422e2ce84b92115118e0388083173a109489484631df142fe2db85e49047208c412508b83664f4441487c288c705544f3879b0fb21e542f7938721164e7420d800b083213dc37d90bf0f0e20842314c478792229a041d129171e38b404192cd1852311c64289e700e21e5c41792ed24fa501464452cd971e31345c78c93171e01c4618813d13ce11643cb9425105e4bb2041c0831b86020c8948ec1010638b42578d0913ce1e5c41784c725da11649578ed2810738b45c7846101063382851c403214544a68948df6a3531e4494d5173a932276441a8860a2d700dc8b95129a25246a4980804b228645ac2528f791066091c2de8e2d1c7a17bc9665301896a38b422f91b119c145ae8b58e1aa59317442518832a53700dc173805100ba362c03f821f0242228645092fe9ffb012c7fe516b9c5a17e425a845d22d6466a939c2631ef145ae417882d1062203c3c8916aa4bf01744309199208146a66fb8d9923524ef47168b8f24be49cc22d8c8aa4e7497c25a85a7098620bc40790a918ad47d61318172a35338b45c791a923ea30c4666925f88be01748208791106249f28fad1a919e146ce4188860a35312d45c791a9236631348edc5a725e1476637b8570a36712d422f91b0a3532e3c6379427110945ce22f84b5285144a65c78c5ea24b117c765511588ba465262dcb8f18b5442618c8226a05b1c142b843d187a240b2870c04908f217a2862c4592649424e23c89868b5716ac264501b8f5a44ca7fec26328f93fce22d8ef29f8f517c68d4f678b4e16646774ba982c22ea24a7c68d129d3c5e391859f182d3bbe0e68ffc971f44a45c78d68916f)) (q (ReplayFast.packedGroup 6 0xbfc0e9928323a61d14037819916164e0c2bc8843116a1b845c587610ac22e22495d54920f60a3c15387eb27020c84177896f0d1a1a5c34486b324d655cc0a883ef080e04ec0cf8203164a24ac4998b890ac22dda499d28f16262c6c5888b1706ae1d4c75e492b96c62d9c58a8b690ea62632492c933127a24944ca892aaae705bc5c784592ac32c3c70d5549837e537e0758172a24b19e426a421b80e2086c22b4b47971e32e49c88d62964b0a9c55bc2b716552a7e81d847c9527074c0fd428f82a641ec14789b382863302147c153168d086e10d840282df05bc3f588d711ea0b1415f89b3119105be190816f05de050c14782bf02de271483d82c7054e2c9253ccb2b14f22a7c892899515260d5455b512595320d5455e4a9f953e0d545444a7994ee0d5453c4dbb840a4a3a592d381164a2f24595ca4b14b2293c5328995840a442418c869d13292c963b787b4926f12f42f794de82df0a3c35c86bd05da0b143f59381064205bc4ea907b198224dc5928b2b1c3524de4ea8936998333046dd81611a012cae595842716912ea65268a5306ae299a5a4cb2716920d5c5b44937a4e23a921acc359157e0d5454d435986da0d6454643f18afe24da147c3f105da1a34067828e926305846e1428f86424e041f886b90d661af41769577037a0fbc7eb9561033e101c26b816f20f6275434481212ae63d141478931056e18d45d48b232a92386a5d4ce1b161e44940a08ba8961f004c67049319e8a074c26b82cd03de00ccaba89312a02276a147c4d70e7a0a3c16681ef161d55ce19083f10d7a0bb40b793812aee06f41f78fd7033e135c090801500d2085c7ee82612ae555de0b7907b13aa3ebc5b055499bd63af4aa48f1282df06fc0a882371e8a3f7412f816e87e30c84177814307e12c3e83d9569033e5584aba82cd048e07c44ea8b0f19c155ceab98fd72aeb08bc82182cd16d607c421c5573a0f633845dd819f1fae0b34ab081f113aa2c3e0098b0f191555c65778add0afe29ba892cc3108c2346a1f8c3f1224911fe380847f1d7144961909283077a271436a912528a738440ae8df6a24b2c8c7204b61a4e2386a1f8c3f1033e0c84177814506420bbc07089c516c203bc2019043270255c40f889d509ae295c5b5d45316d64494760557183a60b340fd8217117e447a5b0c9c5168f41ec5e44b2596c22d1c1ab8b24aadf410c2f2556d8b2a2c1475a556b8c3e1752ab4c3bd1fad089618c91630449559e1dc82191fad2cbe5978b88aacb050c177407786420544070847d299201dc26a5267846e0c840a880e1045e07640f4841d24ce10e42358077891e00cc03b944907c533f61288cfc998355940b18cc0aacb057c48e4b2f8b2a2c145978b4f06ae3ad25bfc2ef0d1a033a5a9cb4b169e1d345a94b2b96fe2d341ab8b2a8437085410d55018ace15944f24b0f961e2dc60098d628437086c8e94b6ba8a6322a587c0372a012c1e2b3856515b126368848699131a1b12582cb05160e2dac2bf8b7a960f15ec2bc8b70960b2c1c5828577161d558e03780bcaac301bc14680c2aabf557452e856114b155765338adb0ac62bb241dc10b063220eaaa4c70502c613d45b453a196522cc42b08b26a53314b47bd8522a3a703bc9d05145841e55221d7c6dd075e474c458824d2289448e01d84bb224642f404f87990f221e5479b9298936b26d42c7555b829611e404a501f80d6052c80f55598a8a16649135229829601ac2399228aaaf195c14e55558c0a126aa40d481109d44fe89f84b1105e4cb272ec6fd1cb9458625d9160a4573cdc3f980b50a8648aaaa9cf392201437601f90dd2201554625b92750202142c24a9074aa9f004c68050df8076437c4f84fcfa35e056c7e751838962460c264554d8fae459c13d801122b9457e0c0915ea687019405f808f012250640889342aa973acc7528ead2a823402aa4c20b0065551e375873aaa8b1054896522789ea489aaa1c59b244d550622d813c9ebb026c7ae553f8d261a3c2a94b87979a27045c3553d8cf23fbaa9dc1811c69445e2a284bb00b241722e3c41d0b8e445aa9cc4a112cd54de8b6919f1af954d60c39533831a09daa66c6610cba08642f3539589464e52a65c4bb02b64582a41d3970f2a46ba9d9c3bb0815118e0b08462a037406c96e51ab80ba46aa304c49f0c1141a62a284bb20d12ee627a93b297670254048806922610dae2c885950aa253721b3cbb906d60db41b38bf486d72ee45e2836b17652ee61b0836506ba2ee23fcc6dd0ff21c1a9e3c2050552089a1f3c20d29950f8e18f830485e30f9c17883e297df2fbc1a7836906ce2d425f7d3c716760db45f753c786ae0d545a14bed86d20d5c5f64c2386920d8c1ad8bee980f520c6038c2318151156035846d009241dc0488529278e1152a5ec04908da01ac0494e81849e3a02a41c721299950763a7941ca8a752f4a2952ab8376520a739c5a71ce5433612e92aa87c30e8c1f04b45882e433211dc4bd047516ee2e485ba8d570ca45a242dd8d560b72807c4b7201d412e2e0904a8c9b12e4326517b80a245ea82ec24d20b954c615e8d68aa5f1bac24d51bfa68e194c2c744f389e6219a8b0d16110b21e548df48419e6e2064420552da2ae3ad2a95c473130d54a62bc8eb48203018c39786610cba09cc2eb8100aa4f12ec79b87f30016) (q (ReplayFast.packedGroup 6 0x12440194b0b975a109c5d54ab799c2094c71e45679caa05546e140af808e021c873408980ee0e0c1c085670112010c0574089864201dc1c2837107060e0404495690ace2adca03834516162c445248a6d14ce294c52f8a4d14d2297436e83ad0d421d249be924b0e4d2c4603b80890ace2adc4b64b0b87764fcc2c781968ff31fe453783ad15711fe65768aeb15722bbc34c87470ff1138608b80cf09c214e2571c0471fba024256dc49f12cd2ade1f58f348acf022403b856707d63f5a53cc15b1b49022603b838507060224496c92d2abd022655b8077070a0e0419082ff01121afc07881d3282e05442998529037a0ffc53c848b0b221424348873f051e38d256cc75314c92ade03b83810112011c54940dd82c247bc87580dc811307a403b838507020c843f586bf01e208c40a8853310ee29e404484e10a1129e631a863b09a217f4975493f822e0222495c46128551fae03b8383070a557c03b83851259159e03b832101c30b9c0a84089891e12248a24077864201dc04482ff081203840a1896e81c31fac0708567125524ce1d6833692572bb407085630fd74e0456d938115b21594070420f8af60ed49b240e1864201dc04482ff081206fc9c08a59064201dc04482ff081206fc10780e1081606f43f5892b0ece298a495ca5d14ca1bdc53c893e841f038403b80890fd60c8417f8409037a102c0df938114ce1d8452e8b09156d0386190807701120bfc20486b32ac9022603b80e112de2b8c1078089125624cc9c08b0994b21a745324ae38ed62b8a54fc90f099d29d603280c2841f083c044892b12663f5c1dd95690fd6297449fca6d153e294a107c933011224ac53240e1811224ac4998fd7077655a43f5938101c207c4107893f169a2c245c08b6516fa2dcc2bd8a79127924fe1078089125624cc7eb83bb2ad21fac9c08b11127e2d4c5858a74927f4e0449980891256083c49f8b118d361a9c5b3493fa7021facab48fd7077624cc044892b041e24fc55bca5314da299454fc93d14d124fe5b186a714da24fa53acb8d14ea2de449e8b88841f03840f88089125624cc7eb83bb2ad24e0429b852f13aa165458292711da50386044892b1266083c03b87eb156e4e045a48a9f01c215845a8823f166124f63a6893c956f4e049d08ab71cfd2c365338b0b94d21d1c5324b078552292a571c143081d2ade1258d00953f2ccc59c8357163929e634e86a3171124ee45786e0925706fc9b7484986320814114483b855236ea044c089238e43bc38f876d1266471c5314089926601dc044840f037e4e0452c840f037e29742b08a6681df1d4c3a48b8a811302240a2832100ee08f47eb8a23011203bca6f8933077655a41e6892b1076537c48780a890774e04a6f893b024247e441d8537109129d65bc8b0d0af62e3241dc121109214b4ab68b051e121c145c48b0d16362dbc41d8b68909349c4424492b83e2029a070cb4b12562de2044c3211446537c070893302a235fc2448a75009a0264044803303ba029a53ac32105de1af49c0893b16c129b652e8a490af629a24cac0a904e124fe5bb8b4b16f624f636288ad0dc121267528e551da6212476d493b887607c44eb4933a8a64e040a1896f125b054c583955c924b39fc0b28cd4921f122c2c9428faae20a3c53a857714d910c64878eb4812f025c75e428f8af215ec571420f87723f5a0b7c0bd053501de49683b91fae5524496907b057e0ee403b848b02de14b4070893b0332164410785370912123c14784590642084c373893d0862101c7db8b23124924b649682ff040601dc245816f0a5a1facaa480e1127606642c8820f0a6e1224247828f054e0c840e9822f1f2a474c019893d05de25bc0f784070d2e0b348e68933165d24b60b7852d0fd6552449d81990a6e0a3c15393812ad255b449682c5058e29e2496c92d00ee0384244848f041e0b347eb83ef03ba24f619091d30066011c0a8493b841e3dc41dc828d1fad085e0de8df2841f085c0b79549041e14dc14782a727022caa10bc3b9042e3f5a107c20f125b01dc245816f0a5a55a42c79549058241ec163828f08b24e040f58fd707760fbca248b0524ce24b2070c32101c22dfa0ccc1bd033124b670d80131a4124ae1ab8b28924f1d345c6477d80ea1df2492cb050b2a349c0098ed884371d4c5c24077925605bc0a289252182449403b841f083a11f203bc925218224ac0a180e1033205bc892809b00ee051429693810436447c54f4925925601dc9c082a7051e552449e816f08b241ec4968927124a24ac07080ef2a920a3c19083b9117a1b9a492d381054e0a3caa4893d02de116483d892b00ee24b4493852d0d8624948e981dd03a624fcab4956d160a16541278d20925b0aec0f580c32076558203bc92b028a050c077954920f605bc22c9381004624b416382c103d608bc81d8e1b00ee01c4587492d927a1b0caa4828f054e4e044968ab71fb924b6495814303e224b415f821717d524b69c0828f2a9224f436182a71655249e4938935125a1a74ab3928f040e24ea49fcb11164e265458e492d925a249c4ca8934927b24acaa4828f02de14dc5bb852d16da24f4ab48b8b0aee1fac5a7938116ce050c49f83bb161616549c18df5108616a445a86e0927f3f5c49ec28f0fd655240b78537169e24fc49e938116ce14b45b68b770286) (ReplayFast.packedGroup 6 0x2ef40528b270f2a261c40c80571c4e35ec22384411e22191458550eb9bfe11ec26b8bc721821dbc87590f3a65e3382875c14b039611ec7b281769bff431c0a58bc708f6135c860876f0396054c29394ef0ce619b404a821f2a6205ac023901f187e2cac6708dff21ce00fc05287951c6a551471f4dff9bfe35049838e28a1cf37f48538d3e9657439c5958d28a1cf094c1258e9ea18f052c5e3847b023641e48638094a18311ec5e3811b20f2052c04a854109ba53048608523218f4d1413b4bc7823611ec0a58095298225742a084dd218254cc2914bc397862f1a860d0210a11069683c82ff0602072470783bd1362430434684dd034943062c98522936314ec4d8853ea0f3122c26850718026416633b845909ad250697980cb1281413e38982e704d64bf259cc20d167140ae01f92be9bdf0734a51454b8a961e1a628c4b118a113062608dee982b304c60a875517fd402623985df26213f565768f5795d61d545624df98ca61dd26fac4ad0b3e37be8fb92be9b7740248824c1d9e6e17bc3f9800b1ea9306e84b813b2931301623e8ad097c3118470d4bdf983630743aa8c0497bb0cac196853e978b1874315849a97872f745e2874717852f763a7874b17b92f1e5f08bc70eaa2f7a697c31d064a07f266bc6890ba93326135941e8e1f1c243878f4697d712143064bb38a8a1bf48794bad896250f25d5c4ab08be466a5d2c11325312e6eaa78ea4971b0e9440349e98b76431c34a4569902620443ec883113d215a2591c5452a091af683a8ebc8ad716642a2856a803708dc591801b012a07dc35e89c48ff717bc2588253050e223c00180010ff645625c5c79725412e162c282730e4219825c0c46124851d963b2873c96ff0e1c2064b7d89ca115a5b9c54f09352d6623a887696ab2dcc5ac8b5d0e9a2d525b9cb7317161d445bb4b738e9e1d645bd45b18d4216c25b7d419032d2db624f8f5696d300ec82c924096cf0be41514b6580ea17847bd4b6388f2483a261cfd509852d8694292da96a7016492087a11ea921c609080dc8f7701ac2398f448cc717cc12888708b6f065c1e486630cc216dc2f3469d84964e8c96d43f18d3a0fc43dd86c6969f0ca436a4b4d877a2e9a5a5c2e700a2524a5a4c3c520e12ce61e29472916b1a941af82d8908715442c74131821204c21dac57f076a0fc49b2884311692cce3b0838508152c9e359935a823b0474928412f821204ba1bfc37f06792c7625793c2963703e407e82e702e92c262039030960f11749604b0588b2004a573d3970f292b8e076815095c317bc25e882a95bf435c3ca4add8bae1f6a55fc5450b324212553c17b20552a963978cd6950f14c43bd46cb80b21b2a448c89113e129f62ab948c94e72e6c5d2874b0eaa1d5c60d4a6f8b3a4f42530c46f279521a601b8869014127265508aa50e9a2a9a424c9f11e6244ca3e9c69910921d1c3e9889f26f1268e250932a926709fc25e933290d3270ca5b485f8b5e1716434885f0b89246ea468794912f3d2c4e492f690031d5475e47fb9e66496a3f5c2372ab51b760b5904e8d9b09cc365cf3724b5173625890ae8b8f00dca14458995660d1c55f45798b1a0f2408d873f0d22148a1d8c4610076016425884c7238a2c54987882d040a0c5c79b93c7016a1f2c1d6c3b1020e0bd2108c5cd0b8d03c62d285a91ca103862c48ba6815f2bac576874715dd01de03b80f106420384043c077010e14a458d4087810e07ac03b81bd033a02bc1c0838306e20e141a2821114ce29945298a4b14b6292452686990632042c1d686cb1076224c52782f52ace081c530421184222ae42b28abe84230844537856514e508461d686cd042215e457646cd95c215e636e89330ffa225c2bc8aeb15da29fc18c86990d9515e61d6821114fa2b7c5708319085f1d4c36640f1829601dc1c1838501e214cc49640f1810e03c40fa81eb01210896126825319e903c6190807701e20fb48044199807e268c21740f180ee0e0c1c08b3301e20b9c7d740f1864201dc04381f501e20e041c182250a5214cc3f58091033201a4ab48595160a15e420883b91c061fe65278b0714991fc6210841d0a11086e5ba821b1705089619080770706089415f8a62844b01dc0788079015e0e041c1838504491fae5c78b27082108965278a4b14ce2c245328a5d149a0aa4102875304491efe37a8f468d0b1d1c543457987d22eca15fc3b9057e1042078c1eb010d02be03b82e7010e14dc03b8321015e03c40a843378ace33ac0ab8cc881e307d40f58bb307da1ed2057cb1d00ed02263768f58810f1fac29a87eb01e213ac044807707020e0c1b88385068a0c840908b33010e0544294819d037a0ffc0574211821615e419b40af85aa02bc1088aed157e29cc5708579075a042c19bc1830f821efc41f87fb0a1a1a1449942118aca2b945378a9515ba2ae4575869b0c160eb408586dd0ff20cdcab487fd040620043f885c3063216bc53f821115cd02be52f8a4d14ce299452e860b0ea637bc06e8d2e810f01dc1c183810fd603c41c2814b0a662b8c48d9079010e076402380af269222fc2b28900966701340534b2f8be64f52595c24d19f12ca60ad8df881bb00f406e4b2787760ee453a4b2588ba04f2591c23715c52c761ff87b496370e0c1c2892c962b12c48cc4b138ea61d245ef4b11892e)))) (q (q (ReplayFast.packedGroup 6 0x107c4dc8493138e0adc32f87b700620b0474049c7932e1ed451849b9932e00c400e863d058a0b1c0fd43a5874a23724cbce41131323f43a992ea93030edc18e83710815035606a89011c821d1c47e4921863a0edc1b8840c9233124c24883b70f7d035672080d514521d2450740d59c8224644c085370a6224842958a170f6a27bc4ff89970aee042406a830d1e5a21142d4812c930318f448c898113b5246631e8e410e92281c72087490c7a26e4194872109261244244841d003a00bc4e385370a62246429587b513ca27dc2c7898901fa03546ef87230afe540437e90011bd2253449c863b0cd64aaa4e3ce410e9226e44e390af13c9271e720874926de109c4e949b98e4226e472043a5874a24024c0c7b5143e4dbc018801d084e27bc358895d03f91fa610383470fd10e967208757138e0e9451a8a1329ba1a244ae89ca874b271c1d2898092ef277c510842713e50e96720875726de108c20f8a3512ee15e41d289f7260a4f843da895d12e2281c4c486b114120c244f28209084e274c29b891902124ada982ce411396284a4c0c9c71c821d5c5098977129a26044e5d305140e18f64e5863ca60b16f40188e81803a533a4c0c3a51c821d5c9b78423083e4f843da895d12e2281c4c486b114120c244f28209084e274c29b89191302041c7a449cb8c461aba1d3c3130846107c1d38e81040a23cc4b888c686f70dec79349c7a74639024dcca351396271c3a489b89ec34dcc07f4a1394521d5c50747d594261f52357c423083a1aba518c031003a4df40ff4a139462286c3a78a1294631d643a88a308d5f1abc2ea48878d5a221a745c6b10fe1089611293051d153a9e1c28f609797124c1dcc3b9179533f6753825319f94ebe4988cd88bd7108c20f86550bd5483e103822a946b483c51a8751142d483e3ab874b1435353e907828704f6353a31ed3e10c794e8e3aa88fc9efb0bec7be4f478dc63d1a45ac30911694e86741824b1a0518f6018801d0c794e0629b808ca6fb4f840fb537b9dba0a1c6b1536f883a386a9adc4eb2673050c07e5333830243f2874c24b007e09e487452fd896e0cfa89cc32522714bae018801d004a00bc9a452bf8922164a8aad1551dfd089e1d687cb044d4af625b8f72845b0c6411652a1843e04840465299883a107c5b5943ea51f026c2a895548423128c108528583ba07bc01949a585fa26925a8c2872491053e0a7834706be2d4292bc72b0de9436624f867309a9228602882e704d605a445050d1a7c218f248ec03b08c24fb230ec06b08e644122b4c61d0ad21c4c028804d0ba21bdc2de8ccd1a12340427a81632402151448e45698ad21164028804d006a174437b861d199a342469684f52506247692b8d208c3b24742b4845900a2011c00e8035002e174430e862b0c5a187c2de8c8b189a10b40b084f510261f6486c491d8ad217442de891d251a386a48ec56908b201440f6804d006a174430f85bd1f5e05846e1891d085a535c40b90d11b654a0e2a2859b257940d62569338998737742cd8dd48a1f330c0ae850e957f2cac488865c8ad3014402685d10c3e16f42b48abf09ae346a55fc4d7157d375e68d8abf9bae43b4765456980a2011c02680350ba216f492b86f724e22afc6668d091a4213d481a84610b3215a255fd2831da62afc6e1528388c243b421693eb1bbd49c66188c8b21da313255fc161157d499e9d7856ea403480481a5257803a005c30e862b09361b94928c54f25e5492e2a892f282bf057c6e1520f9d1a09e46b34b7196e235525edcbd717b61d345e751f98a5613a28fbc2ff0e6217928e6c4bb0a8a41728e5d55313cd466626b84d50a5651da8b1c6270ed21c7a59cc32b16712ec62d7882690f70eec0dd840890c70c94163898a8d07182c350937b11362254431887b0b861a0c5d84da384d2275a661cda30a1e058c6615145975a352a287c50f163f056c58f450f9b4633a2116d163045913e61dd83b91f710e9e08383a705e904be26c812f0a1e13e289cc3b9057610423b5c76b169d36263168d8886ff0f041bf512586f623ba88cc0452a4943ae19282c10815439e0df8e708fcf049c3f346ab8d5e1aaa863d257014543068818456a15f1ac45a74f33aa5e472a061d11901851fa635487e88ecb1d943448b4e9d0308241d64dff863a0e042054dbb826601da663c21906092f1e4d494549657197410c8660963f055c0ae8cc68b7316e42f3842300650856182819f1f2a08540fb44c18dfa16942604217821e085a4dad04d04fe12f489c433f84b209e485785f3000600041208f3325ed0af672a81a5829611ec04a82bd1eee2c2c0d28dba857b0af419f847b0296025426b853f136253bc83c89b50ede072c0a98dbd0cda19cc10f9531163e05ac5958ce11c0a38fc9838d44963f389470884171c6a38fca8b8662867f11ec26b814b012a0af44d886731c790af623d814b012a0af4346833e94330d4c58f433f8236011c13b901f031a148a15ec17b08f6135c0a582bd2a622f1c336867329de430429387690ede1d8c0e58153218e37fc8758b0b1af63a0419f90e7007e44942f98a190e0a3ab2892c03f014a1e5479b916d1a89439e0a990e71c290cfe19f8eda9af7012461f4b0b808e407a19fc03f084a3ae404e814b0396054c293811b0a16148c3488693067e17541388e81153a) (ReplayFast.packedGroup 6 0x124c211841f058e0aec184420381161ae435a8031003a1fb41c481fe81ab1a6c187408b8116231c04580d5003a0094048808d0a66239404580d5003a009404680910a6e0b04107877512021d1403c86a304060c64363889b0fa2271c114420f8116007401280d5011a0244296890105821d1447c8767041e1584248858f13ee286c1da82171299083e045801d004a035404680910a662392101c08b003a009406a808d012214dc47e40d5858210bc06a88f90116080c018801d004a00bc46389010afe23442f588f3058a1d8c3b786af2692241446e88f1055e0c44465820f116621ac4f0863f05b60d941a68373117d0b6e10788b1100a159416d88be841f083c2bd936685b715844728e8b01a203d416d88d4858b2404018801d004a00bc16288bf0aca4d22162c2c511d90dce46c9125017a0a7a162c08b118e035421788f9120215fc468837311ba0abc465820313f61dd42dc837b11ba23f446c83a30ac2201c162914b11ca067430582fb15c516e61a2834d1e4e23621b9c74511fa240434c808b118e0c643638893115e23e41018031003a00940178767120a4d2410788c307ce1b8446c8373119616e41b6834506d222fc43d831d11a916e64a885610aca23544729353117d0dce244801d06e515fe3a28031003a009401782ad11ba1d9c3b78905269223f41d983190d321b1c44988af041e4d942bdc3e711850dce1b99125132915dea4b8ca2885f23e4160867325310f962ab87f281ab23e404582030846107420f88c71202035494c866d0bc623cc103842f1d263a2463d845d11c2237406a8745131a23f43b18537120a182c1f2442f8116231c4798207120203543a288f90ede263447e43e78ae615dc2bf88e6874b1a7c187431b8af6230a015c493003a00ac012802f083e2cac2dc865c858b0094162408b811623e2184c9710cbd022e0458900856f4cac0b941ab85fa4a8a045c4890116134423d81ab0c8a022c06a8673040603543a28423083e25c447988dd11760c943b78767047a0f9c47e8905041a0c6c36386d9085e23420d5c48901161344018801d004a00bc0d580d5079a022c33983e70846107c4b8830911aa07ac0f182b6861303543a28309116a201444a83a48c8b122404584d100620074012802f13724d22187c30f0f0622aa2bfc421083e10fe08d8522885f22b448b43e78846107434b86990d42175450e43a58d8e23f2098c20d1ee1022e098808b074a1c8406a8031003a0094017877503574d2429889ae82630e94211841f12e21c84249841d003a009420f88f311c24a6404781311672199446886450d663b72098c8f30e421084012841f11864afc5d288e7087e15fc775408b874a1b6406a87450846107c4b88031003a0094017876f01164a6404788f311fa4d2434c86c5112622bc107891711862ce4468408b81aa1dbc19283a50db21d14211841f12e2080c20e8031003a0094017847d011601e447988fd269222ec18d842f112622744578fab041e245c46188d107760f9c473857702621b840ce81ab11b210241ba88be922f191439243a581aa0e944e58917120a182c46e819d00620074012802f2692069c49188c28117107420f808a8c1700c400e8025005e182a045c08b08f9245e4e5890501aa1d8c48b88fd11ba23445c6836306be232c0f188d49397080c0128f71041a266c482460b91ba4d240d788ba874b1d9c48242c5a9a60a7a15bc3a50e8a240447988fd11e223744658699062a182c2d786c72502170a101c2031202035410289cb046e080a102c679046e4a62101c90101aa080c47e8205253219e4a644205803a009410242039202080c06a86c30d321dec115c8c7054e108c20f866f0cf2178c94c88f300f2483a101c0d50456080c47e422b803a00943b794c9253208169c08090840703543a288c7054e1a649bc889b0fa2080c16282b711a2081411580791397532494c4203918e00c400e841f221207ec1018207122223ca4e3c423083e081410388d11e3e23ca4dcc533135f1584472499b878e555a4cbc03b252926462108b7293130ef459949778cde2c224a9c4a7229124e61b18bec841f1d24107476b8d5a1daa23bc4771af50a861de82a081ab1bdc06a45db88b6176a49ac037201d040625b8100924317bc8254919807a52ea060c06f0181218e17e95128f7f12ac7b947b782ae47ea3b2c4af0b55020e0ce8082899712e426546b39fe63c0a31ec41728cd10ce35d84328583240406ace4113120e94857863d01aa1ed44c840d585aa0b041d2832901aa18f451683bd0d66540449c8b7f14611ace2b089ea8c7b0e9416080d50c7a1acc50d8ad70a6215844f946b38652262c43188e1077a107400e8025083e14dc0468b4f08fa1a24338873c8c7b0e9419482c10c7a116435987b710c61d923dbc63d074a0b0406a936f092612444bb899b0d6224843df4765874a0b04018801d13160b140fd46b3874a0b0406a86b305aa116431e936f00620074358897710c607f2359cb4f07490b061d2899701aa1244210841f05820c041de83bb076e24641f58a1b135e254c2c986b30a46266c50183532a510b0616089970652102c00e802f0eca0e1c6ff8f61070e265c74592eb0aca158449a4765932e1d941c18a308ecb265c16087650f6a0e723b2c98114610b0606a89b9145a0fbc4cb8765132e)) (q (ReplayFast.packedGroup 6 0x1bf49a8932c8f834e1496e476f8be609443b747ad971e38123c5c5a723051e26248932c8087010c0328d6913ea09cc0bd82b1254206ca3c1c4170956169c92784c88eeb0a4c898476f8e0a013c25292a5086e13ac2de884d20591db63828a328ed309ec8ae4767a25232a22fdc5fb0fe9020622d805d007646ac9db80811f3610b23b2cf3722991d8e34b875e8ec30f4c43a475f9eb2126a393c04326851c6e17392ff0a060514948471188f21cbc4fc890f0aa2153c88746e988f20124374470fa62e0aca31ec66b0c791c1e12780a28307060c517463d84ca1c348e144418b4a4ffa085c5ef00c612ac20b927d238a5054417882d051618f479b88190a8e45b408584408dd3140c0a289d1012a419c0f580fc8dcf419c50a46e58d2e154a00ec01d25091b1e00e928e8d8b00745e246c3803a3cca35fc01d20dd1aee00e8b48823b007408e410d803a0432359c01d23a51abe00e8f5c8d37007488f4697803a1b92328c01d0dcd191600e917a8c17007432845eb803a3c9224dc01d093503a600e80e883af00740eb4033803a00ca2f1c9fd14fa1e522e2c82d25dd16e6a8187ad163915fe23c88768af70f242b2c58b0611130e4e094a50abe459a249c04725fe008c0a2808c89231eb43314489819a4bca234c45b2721118e2a284c2889f4644331442f800645721dac26d0ba20ed2211d0b91059108658e87010b4a3f4a1a0c6f30681107e43e9450862f139c97942278b32118a104d1930412117c9868b15062e089a20ec72f157d030e89380c2830712544fc410b8216060c3e0883f0a190fc62d785c525890f9e9eb8f1923d50f7e7ce93d6876b10ec27584a713ae18ec0a991d8825b00ec255845f28224c349eb91eb232620b441886a709ea16bc40c87910b8647b44cb886502120c5c09642858956117ca0893d723d6464c41688310d4e16bc10388190f22170c4339421132e2174084878a8503059472241078d1a154a05ac059096220b44188f370f2202dc05a924121f20a14140810720090ea60fd81f903aa1afc34a43a789c61394883956e86ff1aec7ef437d89d64ba21bdc5ef13690dce8cf915e86cb05542d093fe86373bf43b2431995722b043a68abc862b1a3c66b430f803a0f1c6924309803a2e9ca97873e85e3065c06142db82b637da163cdf90ef50b0603891d504e62b7422b42a1893a11a4228944b089d08ae237928681170d7c045422981360a7a10bc0ff0a6603da0acc15904b6028a107c15b266508168dd8203aa8a20b2055c20d0cbd02a617e8fd081171a9445a87890e0d00c6759845b1d5900be38d866080570e3c2d640258dc61ab484d401d811600742448205015602a41c9802b092200c42108025005e107c46e934911f2189c8b182c511fa1d143af820f11aa080c45586e906fe0df44498c1f1186164c4688f9711ca4e0c1d388e7117614b478d420f840a23e40458489003a02a405582c50ebe241401588dd0726458c47e87450c4e00c4017802526921ae48e383090e3a22ec47286d7058e4dda102c20f0116081435682171c821da447c4205806200bc00e8025269200ac46e82a70116108c20e88fd0eb2390411488d50d723d1c3bc86750baa23c4102869b045508a601588dd11fa0c543ac808b1156227c4838f2107be230c46c837f117e06b41ae82f0841f23e41608e41054208a40458423083e1da43af82db061e25c418d802b01161244210802504060dfc0e48593041e2e9447e89051186239418c88e6840700c400e8025005e4d2447e890511b2080c9a788d4863700ac04591c7039207ac1bf8031003a0094017934911fa241446c820311e21a6c49e430f861e022c211841d0062007418d86b92ad607ea18dc30f27f10c6618a83f0861f022c114839313050c2607a87f0858f0ea444988af04061c9a160c02b058e237416088ec858f022c3568216858b0e4c2d642a185420b1410bc21711d90b1672082c5011623e43b488fc858b0a8404582c51c820b1c15082c51c820c24045830f11960a841628e4100561b0c0458f4713061de2187c30f19ce39fc387825b1c950c3e1258ce90e1e095c73a42c58d860b12184c08b045200ac305820f238e23b446e874501160c540d388e511aa49bc461889506fe201446c834726e10a8604586ad054223f44768e4100561d6446e42a184520a8404586b911a90a86045871102f21ab447e80d10e8a1a5c1874229845200ac15081cb011622fc21184210e162f22114c8ed1c8200ac15081cb0116007401782db0eb20c2407c82290ea2022c7a38faf12850c26720808b0d6e085a16dc02b11b90b16015808b1e8e1f52150c2a1006200bc00e802526920b1410b8e4101160b1e21184210e15085e01588dd01161d4410b42c58056237404587110d5a3904160c75911f90a8615089b3117d0a865e488be842f3d1c482420f81da1adc3f8402b8056022c10782a1042e23e2114c6ad11f9085e31f808b0dc6108c21086530d2a23cc35a86ad0d7223c447e88d513c240cc3c2420f920a083c4768e4101161d343b588fc841f022c3b688f884070f9c18d402b918e00ac47c808b054224143b68f231c82083c47e402b918e022c015876d1e46390447e821704063d1a10bc905041f1d34476402b918e00ac5e5820f064a022c2498423004a107c3b091c10822469438d8308841f) (q (ReplayFast.packedGroup 6 0x116c2559411105a3cdc40c8f3f243209f41f34767a43a50022e2d3870b891c9e8728ed28d3b1e5c3eb869c8c0b1c1490b8a0487cb17cc1f28f988bd312ac22f8037014d155e0068ce086fb16f41be4443806e117c255930b10c250a441682a92471029e12c942880371ea413c944e801b029c221855720f6097c026809d087a116400d93030019155e2f48557014e116c3b34557813a10f400684430bd2029c22c845b1d12181412685568c0b01342af455780c617cc255905d230642742ab89cc8bd3027421e8443076a00322afc5e91ac5157622d8e1a8ab715142cc8fd325dd11f62f48d44889f17a469b4443814e117c62f43f1975a34f21efc16d15490ae63448552814f029c04e843d001a3e0c25582b90dba12ac71e844f1c210ae670e844f05710ed67bc84792ab6079c44041678b4e37da053c4ab02ce029a104d16f101905f671b95211a8d059e02084f523d5029e0538d98821348848dd40a7813a10f4025810908b200340b3817d027e4464053417d88b212fc21e91f516d50426084809d087a00349e28e1a8213082425f810902fa4d5c04e843d001a36042558d4d089e356a104c09d087a00347f3817b22da3cdc416941082fb042404e843d094e502c0064109813a10f4084800c821752248be4109aa2206741da8425097e016c0be8d81187a3554085810882fb059c0ce83b5097e109421e847d0956105c1ef803b041219f45af930f23264f5c8f5855d040e13b42b1817d124204b2104c63f041218fc0ce810887bf31ec5d68ca2876b10f404e938f00190eae61c805b18e9042625584c7105a20648f6919310621e44417880f00764eec986810904460f7a104c03b00ba117c25584c7238a4f5c8f58209105a2104a9b410b813a10f40068167009612fc085805b014e091c8b9870505733534705410b88be027421e800d033a050c0858d3b08be49f441789c10bde518c69f803b261a087ca2c8d3c84a30aa45f2408184d64f92021c3c922fd00360068ce11bee01342d380430756097c040907b02a64ef442d848d04a247cc70d4251846e20b441b8f370f923cfc13982c9079a06dc09090290046019c0348fdd03ee2444ab4866481030eac12f82a71bee063c021863f0102275c0a982511756317a128c5f31bee018c2d3882f105a20c45e687d71e6e20643c883b50e0a09443b7902d170e116415c43b5894a317c70890411f0e3662040c4ab097e2dac8cd882f105a20c440788190f22386c2d3808118bd0eae6fb818f0086169c142d1831c09010e6fb8043050a2e3c6a24285a77a169c25f8b6b08fa2b3a021cdf70b4e063c25583ab094a010c22c845f110216f4142876f259e0ed473f4285a59e31ea021c4ab082e466c417828522ce381441789c10b4e0934a52855f008635121dac269263d0a16255919b0c7e38141428c5e87570eac22c845b076a1c9c6b143b5897e2daa1d5c18f1bee0ed470d84bf2a2a0eac6aa43b58956466c31f83b51d120a1464543b58956466c2d38607076a0eae20b84ab233620bc8b385470a9217cc41688190fae27042d394251e96529412685c10ab62674001800123e2090422183ab26d62ec43fe4043906e1f2441a87e100850ed64188791105a2064417880f097e016c0408c38850b105c255882f22ce17cc4e08f4b294a0934381855b105a2064417880f0fae4edc96583f0831f3e0c71e416d8aa2181424d400d801a37dc6a285a70f8238fa006cdf70b4e0a140068d2b076a3482006c4ab082e37dc2d387e9001a05b40c785ef25ba20bc90e93bd094a3a6ca128eb504d24c7c62e418f9bee1fa400693bd094a12ac750942526563aea0b6c4ab082e117c02e8bab10621e44820818f0bde50549de8e9b284a3ad46d1816d1b2d063e5d5882f179a1294255818f25a237a47c38eba831f4ef42528e9b1bc650947c38eb4801b181c2d384ab082e12fc0c787830bde44a496e87ed105e48742d392dd105e1f5c743878902ae09ec0064783897e1e0c76b9515193d063e30384ab082e12fc02e8bab105e20b441887d70f2241040c791290fda44b43c4c5a71d0e3704a128eb504d21e220c7cbab10621e444168819105e203c30385a70956105c419818f1dad20ce25f883f00b51fa66fb85a701b63e0c78483b5a5ba15145a2882e81b73e0c788400da5ba20d444185ef0c921f8441787d7010a270412692cf2a9a1da4a5291dd05660ac499d8003001a156c3f480da850b338425f82850c0e0ed42528833109a219602d8e1a909b12fc8948b8f18c520ce1da84a5050a181c6fb84bf0b4e2eac417882d1062203c40c87911c36016c3f6883e8f134b3c3b485bd039a507a1dac2851bee0ed43c4884d18bd1e26255878910d50ed64309231105e2f344e083b50b4e20cc2de88651b3221ae7c38e1090cb1c145f5876c906720cc6cc43b590b60ed2426c2b721e10ed625f8607076a364425f8607076a12ac7c38e0b284a37f21dac85b00b50a161428df7076a1d9c7c18b6319451d9e7c18eda876b386c5d5882f179a38f42d390a5211a0ed2142cdf7097e15cc2d38285109a129c3b3484d897e54542b98d7d050a20d465287e12252318c629922318823e1ca478c54907f0a9c0404807971e33e23f8c05b1a8d0a1601d828526191fb6894805a8ecf4d5c3b3805a87af1d8475183d71cfd1f563a58af48fa3) (ReplayFast.packedGroup 6 0x20c412391a91d7104b62ab837d006e117c2558885285205841258d8e814f094c99f400d814e117c2ab84c502a6057c006825d02fe1ff494d400d801a029c0968557088637f20bfc00d014e131409685da82bf155c00680a7098a108c096c45f0956155c95e83b10ac5029e006815f191602c42ab91810956155c22d92bd0ac6059485e815f04b605fc8748e7e801b04b469f8557014e113c262815308d2117c25591b11bee00dc02e812d001a17a441885ab0f2245ac254807f048e087c0908cfd294e24c22f4c1532376108c1fd91a31c3116ae053844f08be12ac2ab91b11bee13140b2846900ba04b4006882f10621e5c3c889f10952091c10f85ab052a282c67e44c5910a155a234c44f014e11a422f82a716e2155a234c557014e04b4227845f095646c46fb846902c2054c21184c51b8516ae0a9844f08be04b42ab88cb25363aa2234c43d08be12ac2ab91b11bee409c3cb882f0f81113e096844e87572ce40e5412d88b6029c2ab813d025a0df60af8c5e814f0df42ab80a70846155c442837d089d04b62ab88b702590df63df80a70aae116c25581650ac6092c73f40a782be155c23480a718ae17a46fe40a788d2181c0af8557095612fc22d803f00b6029c1d590bd06fa05fc698446988d216ac2ed815302be155c0ad8df718ae3874262c45f0aae12ac135904f25361e4441884c50b4a38822edc9310aad16ae23485ab02ff155c01f845b02a6057c2558563048e05fc40b87932536317a2d5c4690aae22dc0af845b217a12ac2b1812d04b515d62ed85568ac749142b1898e88d31efc2ab8885089f057c645437d8aae47a43cb882f1701096e1258c4482bf057c22782371162096c0ad855684b7113c11b8557095615d41be8df7027e025422c825b218d0df62ab84ab274a096e2d584690c0e2eec2ab415982b21e5c417879b0fb2096c2d3919b08b20df22d5c57502be1c6c227457582be15d43f5844e8aeb37dc2ba844f08d2155c25587fb04a6028c3ca87971e6e20bc79f916d203216ac139817b1c7e38d40c18e408e0f42d44f345758aae113c5c78d3713ce1e5c41784ab2659057e227855708d208dc303800d097e10f40af870702a615d40b2954a8aeb09747c8415f8aae11a42279541001a12fc21e85750e0e1d94393815f2a951d96383855708d2113caa085668e0f15d4227855708d2003425584bf087a1c1c6fb87272a96096ca7f90c68e4f113c0318237141609cca7f91c48e0f15d42ab8469089e55045c784ab04a6028c3ca87971e6e20bc79f916d203216ac139937b02f61fb47694575917e113e2ba86e9089d15d6383847d0aea3a22383c47d08d2181c25f86e79d12016c6aa455f85ce05a491f447d889e12ac2ab846904b24e946fb813f08fa054c2af84790dcd157e255855708d209649d28df702ca0cfc2ab846904b2462c023855d1a7e490c7fc8835043e08e411887e1056a382c1e689e329c1113e2af855702c2113c6d944c386721bd2227c55708d2157c2558707067e155c0b080470986490c22c844e898711a441784ab082e130a383c55f05b6155a2afce0508fb22ac23484ab0aae157c22c804708fa09640518797105e059c264457588d2155c12994ea8abf0964863455d88b2116c2af4469913e11a2249c7650f2910d627d843488d3155c23488c304fb1c9c234855704fa124c0a98165113a0b9c75c449388d2231c74f427d88d209f403c85570956105c74f88ad0ae911a6234845910ee1572234c57f0f96098423485571136124c21187cb0aae003445d8ea529ca1e5c3834493846e124a463c27d00f2155c25584170ae91f2e2bf87268aeb17e4125827b01461e743ca87970fc2220c3c087f3105e0ac499d82b328a2192c8ee92dd23ca1d442ba893b0f951c9e2ae87271c09226e9c885568e4f09f42ab84ab0b8b092c9d844698afe17142ab81610e4e155c2348dc28e4f15fc2e2855702c2155c2558dc31b66116c7c045c584fa18fc2e2857f171e155c00688bb0e4e4af401e809f0f2a3cdc9bd8f3e8e4f370c95e88ba8b8b15fc13e8557118e37dc3df85c5007a027c3cb882f1d12226c97787271ac517164638df70f7e155c20b8dab0bf2429c2e28d3521ca3702463c55718b6155c25587bf284e36aa3dfc7bf0aad1c6e11b825d0e3522c6aad8df684fb09f44588e3c91872e3c8c08eda916315fc45888c3118e3b72465c1611b89231e23485569187155c7a682da9163155c45888bf801a22ee5c78b4708b6358a458d2bd1c3522be79c92da915b05846f348aba14e155a13ec27d113f15fc71e489d8a06051407d4893a9a63dc2211c1651c150f9e8748e9e84fb09f476d827d112637dc1f385571d12108c76f889b1b86413c7528165214d226e2ab8161214d108e2558423278509f61f38e050aae00fc13e489387ce224c2ab8e8902b6429a1f3c89b1bee227476e85570956116c75083e70496263a44ed4611a89226e70d8893916e155a43dc5fd0cce197243ac26b107d210e8058735108521ae2cc950c90c31c341cf484d85ce05a491f80fb005a13aca488cc8908317e4a2e45fb8a9217ea41fc667255920ce0a590b28ffb1e448d947ed83063b7a3f4c26524151f0625f8b8f2a422dac8dd8ed286fb056c382902d06fa40da3c4c17914b91e0e2d28c508edf412432f43e79b0643942cc8f0a84fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f2081c1030cd609843df80d302ee01440818261043a103420081bb037e440c841894904291036130866b01a605dc10e80510086040c169822f131a34e49ac80fd06a21c240d184631d7a10344a1435189fa4bca069c0d321f6010c2de81031e9a467467092710b06386a069c0510086040c1a881e104c207ac49e821d05c6440c0198f4d233a43ec431840701a62672431c66b0086040c1a882610d7b07ac1694645a206116499b4597a2361142290c02903ed0f2e5f78b3114322c821a8c66b04c2014419e829322fe1cdc4a0433d80a2087407b821716ca34e2021c1030cd609848488635091e3084021833d02ee0144a2283cb043a410c1a8830487970a4c0c683ca88c708bc0cf83519a7221ea19ec0430cd6098431a9091091e040c1a886b9067a118c4c292a912d51446397877888c70144a22821d208626d40c3901c86a3010c33582610c6a308487a8103233a43ec8f081f9280a0d441f7819f0a42061c2c8435186a22e6a186cbe118bd042e4918c808087010c66081770cd6298a021c66b04c2040c3df810b04c251140289091091e040c8ce821d2206410c32283051a72420c3358d392206054c13081bb26ea010c16982cf08ae11640ec865b252213ac2988779061a250c2d2840d8b3238ea1d4cc1718261d3c5ff430d9d6a3af4256859f08c5042e130944500a219ac31a86f72122123c8ce81a1067a087418689b5208610c4930804302161164275875e867b19ac149917f0e62242a186d0fb04c20684a2280510cd618d4848848f02063d348ce821d220626d4019904324c2076408584fd07521c2452e942d133a167c70d88e51a41068602891b51365040e18681030b9e06840ba8bc90cd616ec2fe89650fda0cf42a6848b0a2e29742d286bc861b040c0d0919d032a16f40ba8bc921f619ac4b28a49067a37c475a818112e1040e0d0919d126205d45e4866b04c243d44dc8103061a08d40cf852110c6165c32d872f081a0b3a186c2610cd6511c31a41038ae619ac130863512620df44d4819312d6040c290810f067a296c51b8a5f14a2144418686a9107a201416c49b98cd6098431a817517920654a23823512d6292419e8eb50bd234f20d0d19d126205d45e4866b04c2068410e89cb138e09843358931043a01444d4819322061484a0981e103d61a6c58889b926b1272e0ca89c6843b0144010802d0192067c0fb82e3060a252410e49c7917a26d44c682e305a60c9c91f41a180a2467449881750cd6098484894450c6a43d424791030342410c01989b5060a06549f9941303b226e616990751d4d068606481a0936b0144821811e92630984498411f860a440c28d910b023d26ce028923f23c203fc4d7c529042e11424d5c16502c633424a8c98d05a524e64a88bbd12722fd41a78bfc932b442c07b46cb8d961e52113c99521ee3b646e384ad044d26766968ca70b063b7a4cacd271a1e30dc01d93ec931f112c2a0498d846a440c2f54369931a0da45fc835b1805260e2cc898286d30da41b18bf0931b2ed45e9835f177d260e2d28de51a4e43b476c49719aae34cc8768cb292cb09842e781eb130a0b4a19ec261149a24c45288369069e299c19e8a52927b19ac149893c92a30f346118bbc929b33bc87b8e5292872abc54a8369069e2bb419e8ab8927b45fc1de82ca92774f0434d49318cd60a4c8bf83bd059d010e33589290526010a494d3f322061142491c4611d491e8602c84bb24821e8405b49179ef6241e29284568f4f049c02c87a68ebf1d7c8dd490586fa3ab2480c18d0e721652476c8ed173123f63a38e4091f33a940b18dc291e70f248e048f195162a341a38a8e91db2e843a58ba28a0f128c283863291cf19548ea48e5a33a160a458c4b1116123862c684568b03142c2c042e182d20b8246ec059041d23665c5921091ab2dbc05e48d1843e3fe2465d0c52375231e2398450918711cc98848bfa2ae358245dc06b2a5522de8ab8816916346b48dc879508b24e5a455c18128f9227e1eb8a548ae313d42b890ec913b48a440b489b9e0a1f3477c488589ea480243dc187211121ae3be8304907f05949ff47fd9dd6373427a87fc902f0df471247fda64637323f6c177198222f23e5c4ad096235b23e0c05105ce05a4099923c8f7f0a4c1f782ce8233098408c4793829647fa3b2c5fd0cce3e8c397887b0432534414d475f905e2f3443547278d22033a38dc9ab03911c6613593f68df31a5c48646c7a1ee385a2b8d3e70ae11ace0a185588bd306046fb45db969a19822d5c5a90df215b22b1d0bb25b5141e283903a8ab309ac2af802d283d155e0c68fac8a0f1a5c283454d82da1d7a299c59b1a3d13168d68df68957256c4b2401b80364bda254c26b05ce244a234c6910d12142222fcbc3055e30348438c0e88b7068c06981e72385113e0658552888754fc24d4423aa0e197a083c697020e1c621d8c4a1056d07567c18ce081cf0754028809b018215340fe86b301c6039c085437d801a38b212dc03309ce033a0bfc6af0d8e49420afc03b22f210b2096cd1d107e347a006c4170956155c1be845f006e05fc0af812d0aae096c0b2816102a60df422f84ab236237dc0068de710ee429470885331f65096e262837c82ff131412985f3242a24a42ac879482bf0034964855706fa00dc22f84ab110a131ca14815302ca) (ReplayFast.packedGroup 6 0x9433387b505c617f4471910329a226d41de89b2936b53440e483c91367263c33248e383ba00749a488e30ac223fa4d7cabd15ee0d3456449958f7e39024b2c043004a199c4b8814f05c6070c9d981ca8d0b2a143428a8291fb299453388fd14d1249e5298a6514ce0f8452a487b8ca6230a3e9c8ef031a061c43d83050d2a14743be4709962e2de45bb8b7b0fa62cd22b2c3c90611053e45d814e88473a8c1248ebc837300fca1940ef81de249c5c4414f92e2010c0a781b912b644342b281bf24f6486c02181b912b600940fc89710aca0ef433386270846145c4804565808606e44ad910d004a199c4b88051029e07f40fc86290c4e00a488383410aca03b40e483c924361c222b2c05103fa00b499c41b992e2010c0128667037215947bf8143039121ee2a894948acb06e44b880510086009433381f903fa443431486270052074c8838d390392102c19480e12962108e0fc82471c8202bc88885a5084503565728aeb01aa2aba070c65301c2115a0dcc971029e0cec0128043037606e42b281ab10f6066c4b289cf0a2e1df24b2c66700a225948f081ff122600a447087090c4a1a5c83f48e18ca623824b2c6670bfa18a431387090b12162c75e89a7251121ee0a78971037206ec0128667008601c47b880bf0caa195c4e7896510f6244a4b2c6270e1316244ca4565837206ec028833b0cce07e40fe910d24f618a43138029220e162475e856524361efa0a7c04300a225c40a7895b0e111416569874715ad053e0a7804300a225c401286670a0a07f47bf81348a0b014401681d32791053e4b880250cce0144021814f12b60f241e083bb031a07e40fe8627005a542c2c480f71d6614d44b2414fa826010c0288971004a199c19d92e503fe07f431486271efe053c4ae81430757141407d414fa82606743338607029e0eac0cd89a7220e162c3df43ab875647524d6cbdf283a30643a58c00932b1efc75e4971804a199c0218175081e2f2452a83d71c923fc4726494394fe2b141578a949283475405f86552379241e7398f048f7f08cc9ef44ff958a2a841558a94804b22ec01240f981f20d3c93c40f995520d6c55a402581f217f4021802505f20f1427f80eb02ea0fcc0e444ff808600942fe83c512b60be407c805103fa00b43df83f3267203b40e4430d8b4e3cea012c04301f217f4012830d05c6038c075910302ea13fc364c6c90ecb2cac0b7c16f0cc11b264c481c889ff18cc31a848f00390c362fe804300a2250407c87bf09fe050c01286c901ca226414d917f061a1d9439a907f0c66122c4ac430d89d6054c483830c92830bec0e980ab03f9241e0399082861b07241828a231eee07e41238423061a070243dc071120e4f2a364c7bf008617f40a1802524f63ddc055442391363aca012c04301f217f421182ed05c603d407581750a321b243be853d05361ed48bf872b004a453c4f446c9a7e64dd42c68b2a8a3302fc84b44238f7e050c02185190846149c3be86c8884714643df80f903760cec02185fd10f6061c0c587650846118e595829b0cc1108e07284ff0bfa163439a877d20fe118c18284230c661624198848f1d66042c0eb844b88962b4243dc0f90a32039402184ff0f7e06ec19d81530bfa16ec43d81ab0156066c8eb89ad00e2075c31a89230ef225047008eb31286034c12a88f092831de4275894108b207024b2ceb51d7a167c2ff494192822a5c55d834f156125060858eb51d7a167c56749238cb6218c26e845690f701442dd81fd0662074c4f1829b09fa45fc431887a8a33010c07c87bf00a217f407e927b0192032c05582fb065a248c14d819b0a3245fa491c1bb2562248c224853c92470cec2fe85bb0cba248c8e0887b90f61624759489b9a36226c765487b90f616265558589069a0d7c554487b90f63ad2491c77b0e5642c23dfc17501f11b264e7910d243515ae67081651c2110160e08d1b277e3b2a0e0c1c1277e15ac76941c18ad6348207cc5fd01f20f147f287be826b050c0e040f9880a17f402184ff01f204d480b45079fc63aca09ac2e3220601440ec827703c604d431b848f01921afc84144ff8bfa16ec25190a50a0e18cc27f88630d92198207cc7bf080a0b8c17685fd008616ec0a180f90192032c182869516561cac20581ca81f3010c20282e30f7e17f40a180ab00a203e427589230c8a2502491c2e31246050c0e981dd053618d48bf89890395250602881fb048e386c9228ce0924717f449180c9060a44ac2f0865e9247026c028904313c626d2055c1ab015608f21f9c3f3295a0ef48bf414f9d7a23940a74709a9b607f2202c40505f20bfc02188bb0e110f161e483c50cc11c26028823d221a07f4016950b135e03da202c051080a07fc01681d30e1110163df85fd00a2050c91f802d019207f420281ca9217239475e4405a1d6101451180ab9e5602aa472c16519c921ee3bd8ebd0b3e3052431c6b71f75053e0a78b41167a2d0c1f08b3a8f7f2f24531470980a22652021c0431c59160e68f8ddd21da3b42299c1bb05a5118e31a907f122510a68768cc2842b0854206d0f7085234648a98cec842b34146af8e5122763b22081c5bd1fd23382069c5331a31010e2fe866b04c2010c2e780d302ee014408180e301ea07840f589c505c624f4881869b16224d644f487090dc61ed459583050a36)) (q (ReplayFast.packedGroup 6 0x7c4012805106be02a41bb83e103ee00a40f940a986f207c42fe804301f20d7c08583b9004a470c247893b06f207c42fe804301f201441af810b2386123c82180a90772439c0a980250ba207dc07e802309d605d493181bb2106383c9928349084616940818e1686932a6c5458353151902a61bc81f10bfa010c07c805106be042c1dc90e702a600942e785d10b7602a4315837702ea0f840dd86c88217038c00c40a983e2470c247943b00a20de407c85fd0772009482180a90376226449d80250ba2042c02185fd01f201441bc83b921ce054c07e829b09d645fc1a88735133102a601285d10216010c2fe80f900a20de41dc90e702a602a47eb80fd09d60d444cc8735145503e61bc80f902ed04ce2c1814f044d041e0a7858281f307c41bc85fd004a014407c82e301d6038c099835524c6041c46b88db06922322083c5fd06f216ec01285cf0c5605d434d90430d8a1d8c0399103020e0f14707435581c603ac17185fd004a470c247869b22060f140e48174826717f42e8810b11ea1a6c881844b12bd03e60f885fd24c603e401281330c560de42e785d10b7617f408588f50d8a1d8c34b844f0b7600942e785fd0c5605d402881530ba21d8c9ad8998826707c42fe813324c624e2099c1f12386123ca1d804306f200942e885fd0216038493181530bfa00942e8817520622664275835500a2410c07e8133137107ce02885fd0b9e16ec31586c50ec61a5c227835101f907c61bc81530bfa00942e785d1008616ec0ef81f103e618bc316817502ee498c1f981bf03760ee444c86c90faa441c2a68765077200cc82180730536288c2ed47d591ae234c1a988fe8d93042c36484970a9a266427580fd0ecb008422786ed0ec91b260859289004e03f4275895913310fce2fe802524c618b40f885890bfa16ec01285cf0ba218bc1bc817702ea18b40f981f102a6042c47a91070a9a26642759339089e1bb43bb8ebd158e1f545794019803251a21f0c2e30bfa0ee42048dbb2a3a440c1f0898913a61b221f0c5fd0772470ca1d848f05c617f4881840b0d360d56065925725e50d2e1f0834b06c20d5455a434b951a0d2c54743e194a629341a48a5486f315ac531435f92b60c94055410f819603fc10b84df11be1b12070ce7f06f24f845638a97055e2a02046c0bd28322502012c0e1008e272c0128043138a043c48683f301190bbe3df8ebd084626bc5478a9b07c22a32046c06b011a0bbc346896b164e1fb402388f103b200cc66080cf022e293418084570846102c32987be821f00944e280e1008e272c021810f05720fcc1af47478f7e26ca1afc04710f627444d542b980d611cc047852f243d075e3a38a68821f0094070804707e6272c07089c5004a1fb4314887b220e189c03580470086043c0eb82b906be274680f840e86bf1efc1af42b989ce25748ab82b8811b011c11c832101192436035804703c642021f9d01f02f1043e47880e1804a05dc4e28043021e256c01287ed07e6189488389cb0c4e1a5c48691e101c218c47bf89ab935633045aa49ab9d7a26ac52a8a5106b629324e2c02502ee27123a7c74f158d271e1ad8ab08e9f2bc43a78af4938b00944e343f3804a05dc1f949b39d7a23f6211889f951e53b454d48059d7a025c7ab89b287e7010c4e5810f0c623dfc012860706be1efc7938cc1113e249a1afcebd13560fcc52a8a6703c60d7c5284631939e1df42958b6487e73af44d5836394aa299c1b18a4c86f33af416ecaf315e21d54563410f808600943f689cb021e18c41bc88fd07e60b746fd81bd100a3f8216ec02502ee0b7247ecb270a5e14dc88684508f0b2ae4562834d15d90b7602180251396043c3188cc1038e29545338a5d05ba1d5c75e4379821e00943c283790c4e469a1bcc02502ee1e1402180251396043c3188379038520161de880486f3010c01289cb021e0eec205831d065207e488683790c52441c0708804912b3af404b80ae900b330447e4785804a05dc3c247d3951e1d5454d4785808600944e5810f039618c237cc9ab1d7918c6207850f02f2295445e83d71c9a0fcc533835f14a22c9c53287551cf10fce31386250df207e216ec8bd0bfa0d341b18a53149a41cc3149288821f272c0128043138a0b740878dfb037a0c9c1f98fe0821f00940bb8025138a071c16e8025138a17f4087814d13bd0b76012817713a200944e587d312de1dac0fc8631198228dc5288a65117a1e1434b889520fe201416e8a588fa727440218025139627142fe86330c6a128c12381c3078a102c19487d31982086a4efc3c513b70c14494852d0ef92746012817713a1274e595897f0cc1274601281cb138923c60358047210103e607c88f0939b2fec5f983531811272e0128177004a199c4e3ccc114c524a65b28928938b143c0bc8a6293731ddc3bd87311f9526ce759855b1d69042e0858eb293330704759499589c6137c29e4971822e00ca4b2c3c528c9238e5ab8b19055a2cda3e9cedf194e3c142308deb1dbe4ea4696414f9dbe1184653402592e2050c0128667029e1ed417182ed00861f4c3138625121a1b8c34b8029133222ec7bf88c907ba108a3e9c0250cce053c3da82e305da25c402185bb0bfa259407a88e30c76501c29e87d308164f6c4f447d3aa3a07243e9937507922652471c051029e259407180f512e2) (q (ReplayFast.packedGroup 6 0xcf63dc81710739041e2fe80d50772129c18b802504d600b431a85bd0946122c595810707f20c14881826b003218d43b8921b0a3613a497986f506ea0c667d78a62820f05bc0838faf01f10c5e012826b094e00b431a85bd094603541ff81d782062ba20b7c16f15d10356012826b003218d42e7848b0b760e5c0eb80d5150e1ddc3bd91f91f4d035625181d7004a00bc01684a704d60e5c3dc8459073e18d42de815301f22ba44c180d317b2092c06a41d7804a09ac1cb81d71e521dda0ebc025094e00b425181d6845f301c09941d784d618d42de8ad1020e2ba4563875715e503562148e84805f009413586350bfa00b4253848f01aa08d40eb8931131a067c88180cd022a05c497980bd073a0e7c377802e83af03541178235004a09ac31a81db03da17f424783fb034219844a486bb021a07220d0c3fb072e0f0c377811882df2bd43a48af282330fec9fa40d5804a09ac31a85cf0b7a00b425184a701aa116408c82d307fa2d3c0b88faf043603e208cd4d70049040e4c18dd681ab2d94012826b127a4334054d1030b2d00b6012826b01a20b9c0548169005a199c33586210c4a0204a0f86310356256c0e98305064a0e5c3dc87bf120e0352016c025091609ac2dd81030e2a1c34315941f005a1a5428a810b89fa13a2081c5fd004a02a40b4815305ce014425184a70916123c13583450c6a16f4081845903ae04641ba83b906be042c97f90430046442c94884eb24360d4437a872b0341046601280a902d2075c135810308b218d42e7815309160b9c2fe8397062e06ac4ad80ab032e0bec0a381190bfa0b9c02880fd13d20084377816e862f0094173826b072e129c054816900a2128c08184590c6a173c2de81530916123c1a2810b25fe410c011831709d6486c54381a18342047a18bc2e7252227a419c910a83af040c22c802504d618d40548153091e0b9c0288931043a410c4c6910b25fe4a4408cc4eb023106860d080f121ee3d9c20641a19ce6103476841198b7a128c2538ce103821b1a081c02504d618d42fe82e716ca040c08c83b906be4bfc011845103424a44193811306090686012826b0bfa18d4081811906be4bfc011845105ce0d14293925e823f2bac4a58aae82330094054826b0c6a040c5b282e70bfa0e5c08c81ab12b602ac4e78f8d023e008406580e508a211247bd411f891e17f42f5877b0f7219742268bdc82330094173826b072e02a40b4863502062d942fe810b25fe008c22881190a5e044c46a877b0f722024330411985ce01442538b1b0a4e0d4419883392235040e5b2848f04d624c410e898d25fe008c22882d307ea24a41828113210502a601282e704d6040c1ce839f076e02a433586210102507c0d58325223902a6012826b05ce040c1ce848f00a216ec2fe86350152173c595904301963e9a081c02505ce09ac31581a0815317f401282e704d60e7c054835f01c502a6012826b05ce0e7c1ce83b7067a08741fa8119032a047a012cf830049022632b8c47174d010e7398e6b1bba4554768402580860094044804703ae0ae40818b0b0c3e188c333840f0c3a26fc05441038112010c2fe8317077201ac5858102862f022402382b91616075c04480250a1e05e430e89bf00d6011c239809103ce29545268a5114ca0d6c4a5425b80d6011c0198317220d089e03584730a82114426e906a842f44c40358047012611440ed811d04ed075e45d80888207011c2048e71281d02a633380a881eb173c2dd85fd0a9a125c08192f2815321ec3a34089804a173c02180a90cce188c310861f011205dc66080f50d563dfc4c287ed220e0d041e58e7f1d7a1fe45338a650cae075a07ac089004a02a430f86230cce03d459389bf0396085a09ac09b00e2096c35740f58112330401280a90c3e188431186670086181c3f69107068224e473f8ebd14aa29341ed82af124e4f845254089808602a43338089081e3dfc01286ab0c3e188431185fd026a042c0df822705c603d420594ad077a1994177898f0d350bbe4648e05118a0aa4466422780a207dc07e802906a2441c379816d0dda22541a4842306320d3c1ab8ab2826b3dfc07182e3130252b409a8e7f0ad61fe209ac3591751038e00c81f08113010c01280a9026a187c311866702ea022417180eb01c603d43da822711b6232447f88fb0eaa108a113c0a90cce1ed401285fd0d3626d48814089804a02a431080430c3e188c3338089004e032c88392f30dda089a044c0250152188430f86230bfa022449c889f06824a247d288da8113009405480510c3e188c3338ebd011200a44a381f727c223ea044c043026a05d40ce80250152014430f86210c46199c2e785bb0c0e441c1a9802303ee256c9f0834105de02245d34353804a02a43109107026a05d40ce804302a6187c31186670b9e16ec303834106a61b5490d8e5a86a70bbc0448804826b0094054861f0c42188c33380430c0e04d401380cb220e4bcc37986ed044e1ed410b819d05dd089e00c93e10e8d04d601280a90c3e188c333804303e21ed410b813506960d8c79387bf11c904d630f86671d7a269c30f86671d7a1efc171869b22060f2409a421797920d8c5338a55100229920f8c05101fe085c91f8b651f1a07dc011906081530de40548176820714742c840f9844e160a054c04306f203e42fe83b921ce) (ReplayFast.packedGroup 6 0x354173839f072e054c0b486f30f7206542a984e3051e253477f8d2711b23b62044c02504d600b492a85d1019a16f40178ea30bfa4a2435780290132035446d88c925fe12ac4ba4043805e0094135802d24aa17f402186370c761c54386811f0112441c2a984e30efa26547c68fdd08ae194c046cfb1046617fc3ac8af88113005c01483dd03f6256c8e04043805e0094135802d24aa17f42de85d101121c342b4861f08b64bcc88384e729f6410c021807112ca1a6c046910b03e502367c181d68087187c13585fd00863f0417c93f108c5010e3a791c10cb6010a044c08d004a09ac01692550382441c044805105ce0e5c37987b90aa6113c0ec87bf09be14dc07e4089805a0094135925523860704883808d0b9e17442de802f03c2022411f835303da076c0d58134847f1ed436a839705f21bcc1a141e184d60a4c96a829303b20aec7ea810d047e260c0f042bb8daa14dc38d41d995aa2b3c3ab8ac2811b0094135802d24aa0764386861f25e6116c88384e309be1164046931d0a7507662e7802504d600b492a81c1220e076417383970de61ee4979844f0f7e137c72d86d483b300b4012826b24aa070488381d905273e0c0b88faf03d3299c52e875714a9076622c85cf04d6076497984e309be14ec046814d0da9076637686f30f7e1ed41cb41c1802e00a486889a6829f033406a402f9f0617f4335802d21224994012863d04d6495401781c102a6076433082930686053c1ca82e706b5053e335814f2121076613591c10f7225ec49e41c1805a42442de80250c7a4bcc135925521f6070406680f9019619ac135893105a604b40cf84970a3e042a0e0c02f0cd600b48488025029f18f49798963220e139c096c66b04d624c44a8408d88b214e2017c66b005a4244012826b24aa4f84169402d804a09ac2fe802f0e1a18ac3128713005a0e147c781f91656198419282bb047900b6012826b005e1c4c312802d23820f1c498804392b60d42016c02504d600bc38a862b0e26047c312802d094602343a780cd00862ba208fc7b512ba07e2046c025005e1c542fe870d0b76023434a862b091609ac08f833d03f240447ee83910a2a114474884e8823f009401787150bfa189438685bb094e023434a8b2b0e2618ac251826b0c0e1c644b08f8d0396054c28a8bdd0a7a1164275874f038204b49df8ed0819b053c782408d8bfa00bc312866116560094389862b0e1a1c5401684a3094e122c2dd952305263f0432283050d2a147c06684e909d610141ad83a9006b00d466e8161198500d62d2835a805f00b4247802504d616ec0178621006a0ba416f808d06ae195c32983bd023e430488181d903d225c21b1cad914cd0d5e2fe802f0cd6009401a808d06e20e0c33387b505be0ba4310802d094e122c13585bb067a1bd434a8357057e3ebc5258a4d14ce299452f8a4f0d4220ea1abc3450c7e0fac28c83571d460d6c5268a6714d2297c52986a1075d0d5e34280af021a14543be829b055327241548b13153502360178035004a0b7c17486210cd600b413585bb011a195c329811f03d2256c11e893f218108fe3e98a98845f2a5411f8ab8823f3f747ca84570a36145418287370d2902360178621004a09ac2fe866b006a0b7c19e8fdd0cce1ed401684a3094e181c1a98ea3023e250c0218e73011a0d5c096815b1cd5047e012826b005e19ac33380350f6a17f416f833d005a128c253811f045e0e6a1adcce502c2367a1acc3c128c90d4e5e189ad14e6043422f82af283a1d4c608422f838e072ca7883c113b5047e0a987bf026638cc0a78353105e1e5c08f942d204e1664693411f94fe2b1454a8aed0d062baa01ac02f0c4219ac333802d094e009413583450bfa47840fc821f12b618c41178325047a191419e81d3041a1ee40ff839d006a054c7b8811f06b238cca168353261e20bc8908cbe86b31694716422f8bfa00bc3358621004a09ac0fc8667072e1ee419e839f005a129c117817086af11640a78451025a39ac77f8d7706ab142c8b0433d92b606ac11e8f2b041a1992117c02504d600bc333866b0c4207e431891e1005a531c7b886552796116425384a304d60e7c0a983970f7207e44ad83430dae181c117833d158a2abc0458aec867b38cca168353105e1e5c19e90270076343a1a9c453098e12b46f290bd1a4d0cf63cb809f19c908be5e189ad021a16940f0c24b01a504362cd85a51d2d00be016848b091e009413585fd0c6a00bc16f81e103ea04341b883830772440c019833d045e3e3c348843312590cf62fe8b2b0dea1224182410d804a09ac31a802f03ea078416f85bd005a128c253848f067a0434117c72b0e624bcc8818033019a1394435410d804a09ac25384a3005a18d42de802f05be07ac0f081f5045e0cf43da810d078e0d46702834995020d2454b410d891e440c39f80330d22045c21980cf021a14f21a7c17107350cf63bb87b5062f301c0838583275e319448e8e3a845f009413586350d7a00ba06ac0f9275e33948768d9e805f009413586350b7a17f401684a3094e00bc06a835f12b602ac1cf8397065a054c083877b0f71085654b8ac705562a8a083c773045d0356253802d004a09ac31a85bd0bfa128c2458019062e03541dc8107067a0fe4395864525e6145486084e90cb613ac8ea8faf038208521a4c2a91545)))) (q (q (ReplayFast.packedGroup 6 0x1144078863501c6195427f8ea281eb005c02382b881e31c5438693fc81c718d432989ac81bf2c2c00b4087808e00a603584731f69009e00b9157010e005c2e78029004a09ac92a85fd004e2d3c044823703d608e40ed89a508220edc1de83b90c3e0e742e7806b008e17f423984510a2a4bcc37a8b1109c2037c07282f681a7241c186859b0b52398a054c06b08e62d949d34027804a09ac0149255010e005c0358047011207ac0ed93e10152034c12d8027204a4d2446088db11f6069c3ac8e731cd5034e3868339072d02a61188239015102264788016810f009400b808701120fac0698231015311cc05440d387d6011c239806b16ca3cd40494089804a09ac0149255002e173c04386d500d6011c856826b0b7611cc0a582f7044e1144173816910c20dfa043c0470472479c01ac23905be0fdc0a48330805b04e404392fb1e6900a600b8025005201ac315848b0bfa11cc5b280a908a214549798737098500a600b82f905f6123c2398216802f005c012826b0b7617f401680290c6e18ec38a870d0d2a14742a785912512163c00f88e080530094135802d24aa00a400b80350112038c0698411077602ac7d640d3804a005c014802d006a022406980e382fe09ac2fe83f7064a26a405585932512195c17740898b9e09ac2dd85fd06be18e42a683850ad2148201ac017005a009413592550052022401a861f02fe17f4055928901e2070446488db05fe3eb4751897f12e9034e055855701e100d62dd8034811316ec2fe82fb05f205fc01a861f011202ae2a7924a81134a240e088c911b60a6c4ba8ea2806b173c2fe88f50a9900b60148017004a122c0168875011200d4021841107763eb2021c3250e3100d6044802d004a00a42538017091609ac01a8625008603c44ad8fad01020f041a7404385fa0be416f91e12936195432991d50326243a01ac4a700520224012826b005a005c24585bb0bfa18d438a870d0d2a14742c883c5008602ac04080348087005c2458025005200b413586350e2a16ec38686950a3a163c3be887501a61c6416f8f8d23c214f44918043042a3a8a044c025005a005c24580890aae038c078d1030a2e1644470858e81c709ac38c82df1eee47844708a2a81a71ed431881f88113009401688750052129c00b84a3091609ac2dd86350e2a1c3408f86950a3a1df42c88901030e0c1438c82df07ee3e348f081cb0a7a11440a984eb08b2010c69693bf1dbd010e5748af10eb22b1a016c4a7002e122c310802d0086163c39a92f304ea00d2021c517002d00b60128029002e122c01687390e6a4bcc28e877d0b22061c18283f7004a005c014802d0e721cd4979851d0efa122c2c88187060a0b7c315826b27e900b6310848b0bfa2cac4878661230e25fa014c01700520264253910702da49448484029804a005c01685fd0cd616ec014863d2122499497985cf01ea14742a7854d078a163c013801f09d2042c49181a306b625541fd8187033e4932016c66b07fa1c4c8184029804a005c0148931091619ac13585bb005a18d4a9187150e1a1a5428e877d0b220c1408a810b006b3ebc0b88a62805b005c3358025005200b41fa919d126243ec2e78b4f0c56122c247826b006a08744c68517059a484c86040358b7a3ebc0b8821b005f26742c1402d9262122c247866b04d60b4c09681ed03b6067c08a811d0b2100a6245866b04d616ec01486352a461c5438686950a3a1df42c889011ee900a62fe866b04d616ec2e7862b091600a4595890f0b1e0f1486693f280530fec39c873503420d0c34a81eb073614742998590802f00940d5802f002e0094135802d24aa17f4014863b0e1a0e147c780f103f100a6012802f002e09ac01692550b7617f42e78b4f006a1c342b4861f070a3e3c1dc835f03ee2cac32e869508c600a41d386af09be14f4193813b082100d6012802f005a005c1359255006a01c402189a511a9010e1fb951c806b0094135802d24aa005c2e78b4f005e17f401a81950086040c8838b4d0112034c7d782e701c603c6192833c81a72c345368e731dfd02265a68b4f068a18fc52e80891f5e0dc4379844f03e1010e01a802f004a09ac01691c324aa005c2e78b4f0ba216f41a2863f02a60dd41c1817101a2010c8838b4d0112241c08680f1061a034ca068fe908b213ac5b28541064e3e3415f82a90d0902265778aeb152a2ae457680af0d320ebc751404391f6010c1d288d2806b00bc012826b005a495400b85cf169e17442de85fd07d60fdc044810306120cf4087814f161a00d4057410f85ce038a081c02711d222f401a82e703e1022600b802507d609ac01692550b9e2d3c2e885bd02a605a409980430612040c05740438e5223fa017c017004a00b42dd866b0c7a424493283e907f60fd42e7856907160e14322869521de043c18c4017805a00bc012826b24aa17f40218ea3011218dc31d87150e1a047c00b855309c61df44ca8f8d010207e47ee839108ae43bc32a835b0ff1005e2fe826b0c76495494480170052026466481ff06b60e4445e4089805e0094135802d24aa010c2fe85bd0ba2022409a870d0ad2187c2a994fb09ce137c2f08f831d46053c17381f101fa05a47c68907128504d60128135035701349da4135804a09ac0168043011249542e880cd0b7a04d40a782e7072e1bcc1ac8342826b) (ReplayFast.packedGroup 6 0x12b401d8461123a47ac2de84f50d66333a07ac03f28061322071d2d51a1a13244178797001a3b14038826b25e2371417390cf191e52bc50092fb13c50336066808681c31fa4148828d24a5033600c80cd002e3b740708e7f01c63e0c67d40e38e020452070c0e11a56129c42d40e1971e12b42cf80e1190651043e640e1a4fe20bc3cb8e13204d033600c8017019a3a842cf8017171e181c8669435194a15d477940cd802e3b7204bc255012d032e14f8aa2812f3ffc92e408b99a62bd2043c0171e05006e2d2883e80331d1400c8e41002e25e400d874f020e3f02017c6ad023d00b62d2802d210a1204220402d806e00fc63f942f0842323a013c21f0f41006e3b581928033006c00c801712fa05bc01740199f06006c01680170032009c04385d1094618ccaa38c07005f00bc77a4087848e038c16e802f801a3c12013c247019a038c482800d1135006600d802d0c6a174400c802702660b7400b86071dea108c13e8f071aee347c19a8ed0804f18d42e892f516d6009a00cc6350b9e005c9f086d505f60be40a6802f002e18d42e786d505f21d0417d93e10f6a00642e885bd0c0e04cc151804703ee008c049853101fa03d404b810f06d239fa017c2a50595006e7c18b0b002e022c017824704c225f41e6816f1d463c347828d85194e12b402c801a805f18d42e4808b005a005c0178f7f26b20fbc08e402f802e00b4045897d005e3df49e9834902de3a8a017c08b08020fbc88193590c6a173c2e4943b002e25f4016802f03ea26146dd80cb21b63efa017c08b08020fbc88193590c6a17242e885bd002e00b4017897d00320b343e790c11ef6146c22c865100a2064c07c402f8f6a2d3c34585cf0c6a09840438f7d1efe1794886802e81172c2c0454087810e2574239868b1e3a4c42045c0e104c2005c14f802d01160b747518f151b0a037e13f8aa28117098400b8607019a022c3a0873b05f21a2436a408b8f6a043404540cd81be21da045c7b51d7a1624066808b0a6e23bc0e4410d95d2025e04b810c81f31be407c4107865e1c6a070c1070c6a173c01680e1023225740f582dd11f9046631a81070b9e005c09f811905b904fe08380171d460a7c1a441198daa06ac17d8b66820f18d42e785c90ba200b400b935925ea041c10f823512ba07ac08e83010232301c7db82ce823318d42de8ebd019a0d9c7198e2121ee30dc0bf8cbe820f4bd431a85cf0ba2005c165936902320be436a8c07020d046600b863505964da497a85cf0232301c2e88107933a38ca017c4570a563dea016c10725aa09ac31a85d10b7a00bc099813f07d600b40d082770382068c77a8ea308fa160a0e0c0c90abd068e09f801712fa05ba0d0c13f07ee09ac083813307d600b40239050827f09ac96a8107005e04cc31a85cf0ba216f400b813f12ba07ac1cb839f228e05a4603860701e904fe13592d5020e00bc09986350b9e17442de860703420be436a813f05ba03d209fc169027e529a0d0c26b25aa041c01781330c6a17442de80170c0e1d040d08c070296228407ac0f504fa160a0d0c26b0266011c31a85cf0daa4cf4011908e826718d42e880d596d63012017c26b0c6a005c96a85cf0ba216f4a7183fb25ea2dac0d08741005e257406a402f8e820fec97a94e30266301c017413387f6493408cd4d90da9041e96a826b0c6a173c2e480170266126486d8119053e041c1fb83eb2206068c0eb41078232041a0d1cf1d16fa17aa08cc1330c0209ac31a85cf21b612642e485d1002e538c1fd92f50342047408c924d03ea0b7c3e782a52206115c27290428267005c1358635034607041f5829f07ee440c4be8639091e173c2e4943b03ae076c78e81ed0bd6115c7bd84e50a5a1a5437a83750266070a0ebc26b06a107060d1810784d618d42e48017020e0bfc2f2829f0356230c4ad410784d618d42e785c90ba216f400b8741053e06ac78e895d03d60e7c0a981691186041a0d5c3491d46043457441a384d618d42e785d129c60fec97a81a303430fec31a85bd05f21b540d582cb03d6068418b41ab85f20c041fd8fb7062d068e1358639091e18d42e785c90ba216f400b811d0346493208ec1db046a3c740cf81ed023a43020d1c741054a1f3c17d80751ef61b5422c80d5980e03520cdc51313d9064e5748af10e9a2bd20c3c5490b5504ae34f812a82ff11845b4414f81321284305866d0cae15ec7dc414980a22c6a095c12b0fcd04e63a2847e826b1f2c77184bb1ad504ce35f819a825b38340b28cda8197032c27e869b01f904562a2803f0b320594842402786fa009a085cfaf1619005e00b8816812f025c1ea810b18121ee43a48c0a821f045408788ec822b2f545df874b17a5043e5ca82508207040c73f824b19fd042e1ea89cc820709241278cf681eb345c76390ed1ba503c60bb81ca81c73bd46898eeb1d821f3475640df8a624292045cad5155a2b5c56186d90e96022a044c45910ee2daa040c50515a9010e08e8522804f344c0098ec0804b0ee42314017802e455c06f8025004e21d400b807904d6034c0448043010208dc89c841115420edc1174081808621d413581f90102038c4b782bf0c69038e021887504d617f40fc80810f6a25bc1c189530c6a19ac4c58faf0e11022600b8473004a009c43a80df01a6005c044823700d603d413585bb2622)) (q (ReplayFast.packedGroup 6 0x3d41da825b01ea012404990e105ee407c0068cf71aa2169425892f10dd236b217bce9904b7024c07a8745029611e4aad82f712c2093412d42f7aa12024a12dc7450a82140438b86e317b64b843a7417f896212b465b41158e8a1c7c75c870115e503d60bf811504b603d20bfc0f5012635340bf42a38dfa5292065cd4f019505fe3a2871f061903d607a8e9f01ea37f407a8cf9022a1b9c01f8093001a3a4c8ab8e9b0b3e094c62840f581ea0454049804702fe342c0068ec322ae11cc0148ed510da087c256859f1aca132441a81ff8fc207fa0bfc0f51a5203d49ab811501260a8c3f89157049605fa151c00d1ae212c40d0d29d1f0105fe01f8c510b3e3c2207ac0f50342342207ac115001a0684049817f01ea11cc4368d3e81eb1d146ae90e528c23afc07a93ef1d8905fe0bf8114845f003415141a183424d5c08a809305ee455c690859f045d0bde0d09357022a3f1c0068bad1969068608a9357012600fc6fa82f722ae068217bc00d05ed095e0b086fd207a24643cd848521c5045674c8f01022a353412b4115822a35d402d8e16822b3c0408a8cdd22ae076477c4115862e346c04986fd0229095e04987451d661bfc12b43179a3a3b348748ee6861b539c57943018aba35ba17bc17f1a81024e45b809285df350466d817f1c4d0bae228931912e10b4e20b811c85731254a4f860284eb0bac1d54093842e3e0c04942158a8a388a082c4b10209038613f84bd0bf2092c34e888f0f4609d2049c2170afe024c40b8d2d08e6085c7518017114a005c76f8f1526c63612049cce1102e024c7448e2d20420ae474d4093842e205c7168473002e024c1ff87130eee1c8485082d3114a0a7c0a980e11a9e2a8a070d1e90f3a220c0708f0b095e2102070d1e90f3a220c25688411c7d024e10b88171c5a005c0708817042e024c10a8ed2812711cc035814b002e408417782f71d6a09546608d79260e087c023809285ef00fc2578cc10b324ffa177cf0b2ab237a2174c00d1c490b7e01f8eeb0b3204b49ff42d384d60e6a167c1690f250b3648f80a28597142c161c06b118d018625d859d0a8a4b4403088470bde549a030c1810a8a4b440ae8847109e3cdc41495270f92440402f80b90b0a17c40da80610e4a0ecc1e842bfa37620bc4e08bcd0b3215142b6875f02a613ac4eb843b048e400a15dc5f3000a485215cc5450b32489c6d942a9801a3a4a152c5450b3207c2151c33f1ab90a6e13b80a885271684455427d8b4209f2147c00d1add0a3602d8d448503225c4378009290909f61b992dc84eb00047aa425ba45208d212bc71f15e5010e2a080430a7d0946902884b215109260b1888480871374021423f801a385208ec11d114508e625d8232846b00347784233806e237210bc2171c790016002876684630034689422fa30632e2113c6f729ed08769439475114d085e71a8e2d095a16642a292ef141a43fa10ac59915d107fe125933083ef15142f991cd001654120fac70b29ed07ce25c954d083d07c60b292f9050107b65d782ad178107ae2f78c2a83c3151448d41db826a0cfa0ecc4bb067d075e0358529022e17aca5e41c182de460a0d5c3f907da53d20d1c5cd1af106866bc817f89620cfa0b7c5a71cd904fe13f87da82671e743cb84810906276441792332449047e10f838c823b1eac570411987a6095c33188790fc63ada08ac2590be6529413c948713f9043e251902308aa4e52086c27b04961a7465e40f9807603e2083c03f063503e623093d681c7056c9088f5f0ae1034e0698ae8819b551496640a5aa8e1cec376849a810f01c439184ad0b3e20b407e864d105209cc2eb88a70b0e115a016c0171c7d00660438e2b002e006404380cd005a3e0c66f402d9d6a0274218802d04aa028c3cb882f163a3c2a016c09d08623ad40168e39095e00fc20a824f0bf2029449587950fe650bc5c78e02805b02742188eb51d0e2e3c380802c819b021c96a8d21010e005c0668e19007e092c96d879d0f2e1f84441882f1e1612bc2fc827b0e1e4b72066c08701c6380a045c69d10f9021e71680870e8a005c2cf808b019a4da407c40fd80e2167c25c8723106a20b432688831052175c80a8457090a160207cc27b17d1038623988a4819b3c5c043408b819a03840458f8301f233d42309035105e2f3473f8925058503e67c18261010e167c3918745002e342401d8461206a20bc407842d0b7a18d44bc8c1681c3022c0438019002e03e496a87230e8a0384613806515ea50643a040f981164b5404380e319ea00ec2309035105e203c21685bd236e1acc66240e381c20062045c08b002e021c39184b90b3e038c066c0cd010e00643a280171e2e1d049b4818914ea31ea066c0870e461d1400b8261019903d63a09369031229d2071c745006e13249ff882f106a1e5c42b80a1048e033473f836d06c21d6a066caf512fa4da4167408b819a021c135803f0b3e12e43918745002e022a066c26b010e167c25c872300321d1400b80cd01c62e3c74440e381c231d2066c03701174ffc0a9808a810f021c0668019002e038c256859f01f2167c25680f51f0634aa07ccea907aa3e0c6868255099220bc41a87970fc227c481e82b5191e23446e240e3802e0064066859f095a038c96a80f501f230d496a886d0296116481a882f101e42a44268cce81f3) (q (ReplayFast.packedGroup 6 0x65c25f808302fa11ac943850b273210f444c817b00223d9c67792dd13260bda0cbc17d0c7e3ebc0cb8ce3204e1e54414863f032e11ac943850b27320a440bd82f71cea0d1c6f0429188d64a1c28d93cb114e0a441728cc6832f11ac943851b27964e6404d819711310b9631f8f6f2a4505f623592870a164f2c2eb939900e218fca1a943123aa226417d827302f60b940be87db10fa21fc3cb885505ee306c0a990271a4105f644c817b0162338c456902706a61e54414831b02f90b968ea809b0f9e19641a640538a060b8423593cb0c7e014c21c92870a364e641a442e1a86a053417040fd8672235200ec4bf01fa020c44c817b1bee11ac9e5939900e2026c31f9435286247541a58401067610c41728eb502ee00721a5d2ef106a20b444188290582142c17b40fd8c7e03f41a5889902f60d3c1a84353905e20b43cb8829204e0bdc69143519a52379c1a38e74869f11ac943851b27964e6404d8197832e0bfc2f290bf069b54fc865434b88d64a1c28d93cb273218fc029850308720d262d98349032e0bfc2f2434988d64f2c31f80530a0610e42d987cf114d0d1e2d3812728f90ce6181811b08ae179485f844281fb01c404d863f256250d4a1891d508020cec139846b27960b9466081772186007475e8eb501fa2c72172c46b00a6140c7b78438803b295452982fd06960d1c1a68a5114ce0b9400e82610e4e1c72177c46b05de2e72122d3bd04890a0e2358434848b0ce412282e880eb11ac5ce851720be005403a8f6d0bca10dc347848b12b2163c0c6873d29e604ec508424588d610f41a480118bde12bc01b8253242a27f42dc879d0f2a1e5c38186fb13b2220c3c0882f09924bbc1f28011083610641208245104e209414188b30fde1b842ee864686730ce41744349997217e4257822f050e1ea479b8883105a192497785d720be348219cc46b10ee38f20c1c33903050d0e37e855a867b005c11a4339859e38fa18dc4ad0b32151446542f7895a16649e842cfa33a0ba2154c00d233a12fc15441839c36351471f831b03060b3c01b800d09620bdc19c8eeb0b3215142f9921511d6434a19cc4b108d60ce4337840729ee1bdc23580550be6094c90a888f0f3a09cc4ec86130b7a275421b84fb091a198432f85df10c50ce612987831c810bde01b800d09620c3417b85f304a6223c337840712ee1cbc28882730cc21ab415c42f785ee3bd218dd3bd19c10c663318d00862f0974a53430d88d62d9428b905f1202177c09d884327190b3e25f82ce8603005c69441839c7e4ef46a28ce1030637da17bc2530f05060e01b8059096246bc0ad879521fa110479b88a904e605ec72081832a750bbe82f80751ed90b7e23592a51102129404c905f02da517a167c0171c790aa600b8ef0851f35cc00b8d7084cf12fc00b8e7484b7385484a8e1884ab01c428d851711a902b613384a7228602b40258172845f0164143925a83b712bc9968e5482cb1514a93414b802e3b6a069d19d23aa332ca4e84131ede07ea033c1ff01a500d6a21827f10f21f8c7f5401980320594585814b1616016c8708035002e016c033800d0dba0bba0a5ce93001a00d602d80670dba346c02d90e1006a052c5858e8e806b052c00c805b006a19f48568ee901c235aa01ac067003207fc02d8035002e052c5858d6b03b63b9a0a5c05b00ce1b7468d814b1d3106868b787952695052e00c814b02cb19f42bf805a829705940d040358092052c23c8711031a54d401a41a19aea005c97e8e2e806b48dc369803482cb438402d406982ca0954051879d0f3627643ec806881e31eac6c6406982ca530c822860480cf016c024901f00d2019c02d83b5046101a602d83b519ba019e02d801903fe02740a588330dd201a40338a2301e1016e02d8e99001a2c2c749412d825a3572082c4ad0209066613d8d8281bf005c779409384b2066202dc89d0126222c716823f19c2024c445809300b6005c716801903fe037c872800d0ff9037e872880b001a0b3c16f40938126037c66c410389624bbc2a28c1d1059037e7168093001a037c0d08d671aba12bc0818d3525e2166445f41a181be024c0708edc825b038476240df9c5a024c00680df1aba040c69a91ef0f2e455c41792ef1ac1040e00690211ab9037e04980171c5a3b6c58584b1045d024e0498e2d161608c2049ce2d0126068400b80df025a0a3a06fc103008e00a410f824b01bd0686716800d03422c2c6b741a19c5a011c80f84b1007e17340d0412d9b0634dc8ab84af25e216646bc4103801a4d8c77940938126006416781fe8127024c7169021001a005c1188103007e04b4a74828e825b011418080e11fe5024e022901f1c5a0034756800d1aa600347ec812d046200fc04981a1218e4ffc2b08427231907fe34080170cfd03d62de8fe881bf49740ff879c8127059492e879b0fb206e4302929e8033006407a90ad01bd006606f80f50126455c00c411596b639fa06fc0df0552380406fc0df21c2045206fc0f501be005c12d40df81be04548708d7481bf02c407a8017053e037a08ac0f5002e024c00c90e5022a096e006829f154609e413d8d72822b03d4049801921ca005c14f8d4301bf037c71840f581ea42ac049825b01ea045404982f704b603d4870800d1a2a35c425885a525e21ba46e741158dba045217bce2f04b7) (ReplayFast.packedGroup 6 0x4514025411781f2033c0258459110216f408c81170016016403a85f30ece35e208bc0cf08b222042de80f90232006c008804b1e96276441a811700ea4bbc6bc41178096006c08b80108233006c008804b1a96016408bc4b1112d03e606780d301f2277441789c10206198c0254103803600441f8804a81f3006c00880d3019e012c22c88810b7a03e4a268d7902323ad207cc2df0195034e252932a819f006c70d8071094a013c065809901a64f14a8e8f7905fa11ac1418881019e03e2069c071094a013c04c80d308d644d4440928702e6045c4eb80f983be00ca069c4a500e2032c04c8f8708d6034c4409287022e17aa069c4a51f0e09a4038804f0132012c30384bf273211ac141888125be4a1c9e582910ba6146c08b86971f861a6c37983971be6229c8f1821681970ba4065819701a6006c008804b1ac6016413f8103238a3b4c22c80f8832f12fc025860700360044153867d009e1294235822f086d032e25f804b0c0e006c00882a70cfa080c06984bf0036012c303819703b620bc41a89c10fae220c02584af0036004400680ca832f4ac410b40d380363b72065cf4b294a1a843b49451039e020a044c07b146d020e42f92e2809700340418c93001a020c7788f83097e005c00680831de6022443b84590036004400680830096344a044c0830036004400684bf1a06005c76284af054e02249d085c68107034c7c180cb0106543c00d8011097e005c61d8c2901c2323a065c0cb01a7020c65140cb819612fc00b81b10106006c64540cb8106328c25f8017003600440cb84bf002e006c0088c29191e022e04580d28107020c10282150196006c0088d810962097c16f93211e6e20b49778f0884bf006c0088083042a08142358881054e12fc33e822f85de085a102c01b0022032c10a8d8109624c8410287a2833306645514215aa1e020a0ccc2790331080e0278071013611ac8fa82ea8197020c23582152796032c10184bf11ce085a10ac2030036004406584bf054e0912102cd290f2e433a0d8c04f0361065e15381968407006c00882a7010612fc00b8196836311ac888807101360baa065d3990107020c00d8eda81073e0c00d8011054e020c0658d0b044a359413c86cb13e1032e00d8011010612fc00b81b1054e032c6a7829f1a1212bc46788cd0496435454485430c3618a424d41b1854e353c6b38d0d00b2496c01b88ae8107006c0418eda81a712bc06985c48107006c25f80171dba006c00881b1095e11649e580831a1106c600d8011095e1714684413f91ee4872041c5d7006e2d8200dcc5f0036020c258846124b104263cb8eaa8107020c25f801b054e0a3207ccf8520be015c2eb8f55226e04fa04bc3d3012d034e22c93b9279502d67aa86cf0f51020e0418c5e815b51ac0d84083810612fc0164083803600ec2308607082a12bc93e80f923d620bc41a88830d4e17e404184db0fe9020e13d92d90fea192c32486df0b5e427a025c4af0b890076029882c80373814041810905520424006801b0106004423084bf015a034c00e8df710721edc8cd882d016a450c025831b2a8a372a05ac00d040a3bda00ec0ad003a02b42308339040602d410a4203815a02640258262816b02d43db919b04063782102c00d040a3bb2069c01b0106004408480ad007611847c19511067247ac27a8d9a803b129c00e40ad801a1184a9080d3045e02b4713422f9bee1edc0068ffd1b2508566f687b31cf5034e026825f01a5042604182cf0036020c04c8011021208bc10a8ffd009a00342308df70f6e098c6c942158022006c0418109045e0264026825f042a0034714826380e2226412a88d508ae104c35f421580761184257927d01f220bc41885bd179a1e4486480bd001a37dc46a85a702360b0410a876d1c1908be084801b010600441708263009a08bc18c431b801a37dc3db8dd085c3013483d825f02e60b8418cc00d01a63bca117c03b08c212bc93e80f9106216f43c89523045d0b8601d8461095e49f407c88310b7a1e44a22822fa19245da084c01b1a9a0044041952108c210548c78eb51c72124493e40838106351205acda9021239ba041c0110036020c0088461077e021e8548d98810700ec23095111bee02d49c5401b8022006c6708461059e004a00dc22f010600446708e3d1c7e006c23084af236237da00dc03b095e118420a801b2a42021c4178797101e22e48f44087801a46ec775401b895e118485e803b00e24ac4a1a94310632006c8f584eb05c2366200dc4af0076118418d8b1d010e006c75a431b921647a43cb882f23763c3218cc2fb05fa1b4c18d422f8022118458740838022020c9808230810700441178083260234aa041d3010076118425f84af010649f49eb882f0b7a270467894352a460c62117c011260234ac008930108c249f44168f37045d0ceea0d80b6867312bc6dc42c1a50e1164a8f82c0863719d485142e58bd24e22117cd2b045e32e215dc05524d6172c292843683ff07fc32986d326bd0a462e592d6848b19f410b419788d622920c1c46b086d057600b8e9e80230044702406182ba0d0c03040539e6e014a008c01118bd05f6977882f0f2e0aea03ac30d00e9014e0c0805302c903f679b8287269a44b2029d37f2491004670d93bd0021007644c8071013603f2008ce1b03060914174801d00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x22c200ec01100a6483402d823122ae007202dcdf700a6001425f801100b6098411b804729fa1164847924700ae404c41686cd059102160ea8052803b348400e92ec80a7014c71e4075800a358a034c66f080647dc3bc40679cfe1c047514053802212fc03393571a8a01a4029806700ea02142d0828480d3004425f807500d1021603a84bf002200649ab8e9b038235e203ac0110f760ba2033c0051c3501860028d0880a700448ab82e8801f0f1c487400b847e0016002805300ea019c0054005897e001400b8061001e38da033c4ad284d002e005800f097e032a029c01100a6481c0504053801a014a030c01122ae12fc0028017001a003c7784053801e019c25f8011000a005c31f8cbb00a60a3a007c011010a481c06980d7001e035c0088085097e002c00c806702fa018206bc011010a014c0338cae81a7002c0338d54810b004405084bf001600646fb800f01090286008823116c600346b7806780220284029902f043e019c03a80d304f2092c0ad8f6a80a701ac236805308a1019e00284bf00ce0c02069c00b097e019c065c15d0009028603384bf067a0012025c90f0095019e06580050142004451385df00d611b422884bf00160064882902f022609dc8ab85150a5e019c38583ed058d032e050801100d611b42288053014201d425f8011001600642d388bb163e1e22050c0850f1601d2042c00d00163a4a03ac4bf0022002c034c0191bed014e04c8881254a47d40eb400b897e001400b8011171e014c6c0801100d201ac236800508a2142c0058053097e005c03a815b22c2021203ac00500ea014c1334085a2ae3c2203ac011215601a600284bf002e08d4029c0110016014c3f58b8f022e352a029c0530016004425f82a7000a005c03c84b1046e0974174846d00d62d9422890ab297a034c2de852f0be6094c034807502b6169c3e8903717a22e44381822c80eb027473c91d10b4a25b481b4069802219bc3ba885080c3455c6a44053801600445c784bf000a005c1748bbb215601a46ad8d4b00c2169c0294069897e002c008800505d2005c236806b08a242ac5dd850b09620184726815b22c254b2030c011054a05644464053890207c2005c4bf000a005c02992731a5200440299273171e01840359157058620cc0bf850b19e232e4690818110b2151417b800b2915018602992730461014e029801120ca12fc00280171a5200440298b8f1a020044118915719e232e40308d2080a70044024901f05d1003e12c8068800b0ba4002810f0021001603a80cb00ea003c002808500a639dc0088b8f215a056c035846d1b0e3c3c1aa845080a700448568053001e001473a4053802242b40428011171e01d400780051b02056c2d3801100d611b488281211e12014c0c091da810b0044081800f19e201d40088103001e2e3c0028d2919720044236939509d6444c6908faf227d003e8558010800b01d430380cb000a39dc08b8011020634aa002c0a100ea001408b800f0b321fec6a4400f84a603e2002c01100ea11b403580a10206441406985bd024208dc2f781051ece4b74417882d138218340028cef01fa32c2002c6fb0e0617bc7b392dd106e1f244178085105a00447cf8d2100a60014656912d02ae106c0078419036e035c3c387e51169045e1298068820711b44408455254903e6008901b0b7a41dc069c06b08da546a034d33f0f2e20bc2d384c90902120c03440cb897e0912050d207002101d68ab801080d30044024933f02b648ba008c01118bd012e2c985950a9e012a00dc27905023d2a008c01b0022386a025c5510575004617480cb00d201d4025801b00223aac3cb882f006e0284977830d0345032e25f801b0022012c303806901a501d603480a10196006c008804b1972016403a91cd1a4101a6034801b0022012c07c8259006e3aaca14879d0f2e120c4ec882f0c1e114c2de8055030503e603480cb00964e642358d21279612b42cc91bb0bae20bc41a882d110620a410e82730fb634ac32a85f3027d01a607c805508b2040c94385150a364e645b292df0096006c0088eab0f2e20bc01b93cb01420a9c30384bf098201a49778f0d042e3ad4511865503fe51ea081c04b003600441538607097e19f49cc821681f311649e585d70196012c30384bf27323484256859925de20d441688831052087413987db1a56195410b40cf8be6418a050c0a1019e032c00d8011009604644ee882f0f2e3aac5d68cb8819f032c8ea8273113205ec050804b019e33c40be93991cd9033e02a801b0022012c4ee80cf106a087c3f09164819f032c00d80110096169c4ee882f106e1e5c5e689c10fae1f248d790391e863404666824d0be63d2c12082e71ddd028602a80cb003600440258607097e033c065801b0022012c050803719e21e2c65c40a18196006c008804b014203e42e68cf081f3006c008878b00950286065801b0022012c65c8d4b04b202849d285a702b604ca069c2a70cfa0a7c0cc40cf88b20a9c038889923aa4a1c9e594190432046c9f9932704e60a9c0678a8107c63e344e78325156229045788ac7129604ac1ae89c71ed633c2067c07b14820c9c1978321158e2bc455882af12960d7454b9269224a298a065c00d1c4a006c70d80cf01f2045c00d80110196034c08c810300962eb438282bf061a35e208cc01b0022) (ReplayFast.packedGroup 6 0xa364f3879518f609f6058867104fa004a13fc041015209fc14642919f263282146c041015200a41468c4918ee32440a0829118d50a3663d8063096e00fc0a0828d1896083c621428d8282018c25b803f082a0a34636854502c20682146d1cb193501060548029192602a4626804103b20a9414980a918f60aa407885f3049a329c17990a8808302a40148c93008202a4626404183b20a9414980a90082018c25b942f20b9010602084a118f213d44de828d055312846ac42a5815230c2149c1d901520a4a140d2c704fb11640fd41d980c202a605481d91db5089e22c90d683b300a405481d9044e0af40654227844e032c23d827d1d063e4c14d8ec684fb06742b3806304fa3a2412c80a30f2a3cdc0808f93050109f603192fd1b56472c7434227819654e468441d98152076406540a9805202a4069822703b209f46e64283897606042ce8545170a461213ec27d21d236d213bc25321b9089e06980a90052089c13b81a504bd089e01480a901a609dc1418ef108f6089c14dc66d09ad089e4f3879b0fb205541138f931de9089e1138ea2852313d489d4283815200a4069827707ce05544f387951e6e018c3cd87d908f60a0c08084f522a243a475141fb83f6133a141c0632396027410a8e9a83f7122c24681fa840b081474d42778162004c22c93aa844f13d48a840a981a600a4a9c8d29034a33c40ec89730cda344c0548cf884071b4c2a041fb80c612dc79b881922da3cfc0bd82730edd07663388972821f069467340a984f2093491d83db1a59006e03184b7049a4274141801b0f46087c2de87d703f607348ad4069865e0542014c029021e02a40348c8b194611bc63d902b0f2a3cdc0ec8f8500ae0404626825909ea095c65341d984fe31ea034c10f005201a476d8dfd22ae0762034c0a9021e00a40348e07034a455c01f827925b61e5479b8f09230a09da034d1571c0a01a419f84bb1bbd01a6815879b0fb236f428d81a522ae4c4c2ef8471008e02c40b084f504ee01a47c98f0d067e0a6c336923523ee12042468025044e15ba0abd05f20f246fa087c0a9021e317a09fc0b919e1043e95a8ce0815300a4030801908e6455c0548105021e046405c8106815300c409f813302ae01a69cb9052806301d402980b900b500a60148671268d00a6148806122ae01ac11b804708e6479c80482c3005202a45b29311220a146c090806900b602840458053006205540c082530b46080a148c29127b20a4e9698c3085231eec030428f8de20d0424d428d9d461bf49414285896e105c3f985ed21ad0a0e1269334816702cc2674281a5fa3a8a0ecc1d91da509fe0ec8c9a84fb4bf46d940f18cda1cbc07842779cea392412f824b28120cfc2f984710f3a1e5425d89d90f023cdc736906322b639e4004810084cf094c67542638ce23fba130cc6d09760cfc633425f9cea397c97e8e4884bb09aca5342458cee3fba11fc6e5093508ee1568a7e846b056c1014231830238e2117c66d07bd08b60ba8bc914a902e613c81810976151405c905b0f4508765978ce4842f1f7c15842159dd6081697e8d20820348d4059c48d0cda1cbc7d480b3153d03c60809551092a207c07885928407245405141ff800236d2001c21f1265000625e8287126e094c0018001067507c6143893704a6000c7a0933e82ff05540bf41b18362059a0efc27f0bde08ec308933b0566473c401936683b71254a7d419b8a9e066a0ebc2fb287106660cc91c283ab2db400b41cf83321aba0e0c609002d06de79e8016830719a400b411d882e04742a18182836305640a081128347032c0a0808a8333127c00b41978302337a0c1c5ef04fe018c451931b0f4a1c8440e92770b1d0016002850682ff001453c417d800a3aca0b9c0051a3905be0028e6882cf0014616415d800a33b20acc0051931055e0028efa827f00147334133800a3762095c00508c9046e0028466823300147424117800a3462089c005190d043e0028ecc820f00147644105800a3942081c0051b7d03f60028dd481f300146ed40e3800a369206fc0051b5d035e0028ece81a7001471640cb800a385a050c0051b29022e0028e2e810b00147184075800a3a62030c005192d016e0028ef880a700147324031800a3c12016c0051dc500760028dc880230014772400d800a3442005cd1b000b001425f802d00a50016002803100b6022c17440058062001401f805b001a12fc00882a7003212bc00e8d4b1ade22ec8ab8d3706ca35e2002c05b006200740028d630116002a02dc0110f5a00746a24031897e00440188ce12a2a12fc008805b054e006401884af003a352c996800d105a35bc8ab95451af1016e029801100b64834702405b8022201c00e8cb880630044018806128da002a018c075003b004401888bb002212fc018806b010a11cc882812122ae016c00e8053002e3c2c1498de88063014c00684bf01be007602d800d0022007413e94b91c490076702801d00a609840088237016212fc050801308b2032c80b8f9f00464bfc5ad803081970284058801d0026116402982610022483402d819d1f5e041c8f487950f363cdc3ec80d300d6455c8828121019619d45a8818102de15c46ef40d3801a067402981671b9a3bd433a80e2819737ac1498f0c81430074008823700b600340028ec122ae405c7698dc3007a)) (q (ReplayFast.packedGroup 6 0x29e00b802d0052003404e801f014e006403040a7a04206c2016c029005a029c0ab80ca814f00b4769800d005200b405380b308de520c72a40b3820a041c0a5939f28e21e8a053c00d02ba00b4014801f01a2044c6348c8908de06040ad859d2276532c9cb87c3108e06d40d9939d06261a8c097402d82ba00a400680d308de055c053802d036e3c2405984bb022e092c13c8890816731f46388c9d15ce5022016c00d0052034c0ab802d007e13143ca8f3705ca38d2016c02901a6055c0ae8c5d001a034c3388df7082a00b2053c0d300520034059815f014e040473640a780b211bc14d92110f2a3cdc05380d482bf034c014846f02ba0034059829b04c200a4237800d24221e549cb829118f102ce069800d02ba00a46fb846f0166520c71a40b38ce210544dd91e90f2a02cc64d415d805222ec00f4151835607d206ace49272e3a6a014c0d51d82003406a802903063b6c0a892fd0ce23a220a8c0cb01ab0354712413588ba328a06ac02901a600340c186710cda43a474f936d1d45029e7c991011e19010672a91af191500a60e08028805b02cc966402980823b04014800d008200b40538c8d006e158a053c00d25fa00a601480411d1100b64b9802c808300a400680a701aa01041f38ef08083389404e813520561e5479b8819008245b4a3f828524ea15f410a413598f61174a388934822f3a7463e82331c95029e01480a70173069400c40a7801a00a401680a71c4902ce4148f37164617b414140a7814e02cc0208795165247a2059c0a700c612dc01f8e37165217a487e40a784a6029c92e80410f29029e01f825f00c612dc04e820f040900b6014800d0022022c97e8074805300340588029005a3b0401480a70166135424684d708b2007c0a187bd01620034016815d19162b7c4f840b383460032053c00d005206940d1402d8282004c22c84d7253d00a6006802d005202e406a80a70f2a010476040a7814e395c8d78c8c814f02740538c6904ce27c2014c02d001a02c400980b916d6045c0148e5f02b6116401f92150f361f643ca8f3704a6324c02c80b302da3bd421386fd0b5240da08bc0b1002609f422e8795242231ba05cc97301a500b6006802d017204d425b811702a1057604e8cfc822f003409a8e551da60034129818102b60b32014c029192902e60588013007e105405c81170be648543ca8b231dd502e6031845d194631bc13b8c9a805b007c006903f019602e40588415007e004c94f815d1bee00b40ad85450341057601f806300b6083c02941519cae3b541198c8c826b393c75f82391909045e59491e90f2a3cdc63082e508ba3bb205cc0b1096e04d2006c00d01a643cc00f402582d20fec3e08317038a06340cf400d9c360704006810f0172026406984a10162007c7c380251c7a103c38f81171bee1d847fb8e10822f019c08b8e48804b19b43978025045d045e38f840f1d460f5c7fa4025978e27e424a802481e354e462f40b9821e003405c800b19e234a40ab8d1308ba03c408b413f8b7a087c0af40b99a52043c00580b90cda33c408bc21d19a902e605c800a821f338496980d2817325cc618400d81723e0c05c8017093e060c00680b1032a26f43e38cf1002e127c0c185fd032e230424d81db0bae348425d939f0f4a20745838d12817302e46fb410180b2473472440b9801a38d471e939f0f4612ec2784031882a411a006c00d006217f400b849f0132126ca9f89bd0bfa005c24f849b0306076c0db846f020100c60068151186100360068031021e31bc0878c61021e045c05c8c9a822f4b4c629410f89424b4c23d92a7261248d49a080b1003e06542508f8725a637dc1eb953b14d500c60068031021e30cc6178c250172309a087c117021e33cc09f8cee822f338c69080b919a900c60068c31207e007a006c00d022e00c4045411780c2007c45d8df70116016c00f8ffd02fa00442f9945a801b059c08b8545097605740b9841522ce060425d87a310a645b453782cb001907ee2d8939c82a3005c23d81b6820353342f382ff0611007e0e0801e80830a040fd8495044d007e70d801f1c7900a622e8ef0803f36640a8801f02820104069802900b213d48f790ed217a07643ca85bd08b23cdc08082090a2e3e145b28901002a008c039830502762f7429f832303f9082674980a91de9007e069802902a2010402c8079016213d48f790bd02c21e543cd845908ba3cdc3ec8101003e05b672f91511de9055e237851702ad05460698041005205449cd8ce082a30544854881513b205b42508263137a38140ec82a31de905b60ec8d1282a3116422e8f651a25007e28b905f003e122c8df401f88de3e14039801f20be177c28b87c702da194c3278595132226a434a81510a761ac429f41d988ba42a440688192412142c25b8059082a17cc91540418082377c02080d3005200ec02c84bb03b2083c10481411b4d07660ec8059041347346d941d98ce213542508ccc8083010471a40a984b2095a020d06901a600a402092d309ea128425d803b015226f4268845921520944409880f0fb22ecc75e816b201902a602c91cd0f4e3922020c0d30052010402c91cd19f1010633885450976105426b8459041242a2014c0a9191602a465180a9005201040ec90e91925076605480291926076413f80410152313414686c118f5) (q (ReplayFast.packedGroup 6 0x41c200fc01f00b60454031401f80b6317c0318027003e380a013cc5f006e018c01680271b2e04dc8d084c4804f0994002867718be00dc05393ad025e4f7422c8273004d029e0538c5e80e7016c62f803700c600b470c8dfd1b2201cc09b80a7847237da039c4bd18b2382a02dc0e100c5001601680a100b6317c031809d00e6140c11c93551bee4e4c00240738196007e25e85f9003e4262031c0d5007a035404280730226035401b805902be12ec10780631c3e37dc7218141067e3822031c06301aa3bcc089805902be12ec01b820f00e6035470f845d1bee448c0a181531c26156409f825c80e7035401e94bf010901a60428049a97e367201ecde9005b00f401680b702d2315a01ec069005a058401e846f01aa012405b89e70f2a01cc4818001272e327a039c0d50092279c3ca841500d200b40b0803d08de02dc28b8f8500ae318c25e922b0bde3182034c161007a018e2378158805b058401e846f02b2046c06a804913ce1e5479b8063005a4264787402d82c200f423780d5016e00b406885171f0a01cc15080a70d261a2c284928b00d214ea031c0d500c638fc0b080d50092279c3ce8883007a11bc0aa814a80c7035403180d51e16046e06a805923960122063c9c3235902de06a80c7009202dc01e816127b200b41d0822922ae409411882791289031e01e816108e2011c03580d105d502de0b08adb007a05849ec91570c7e05a4024847100023b6c4f393630f2a4e5c74e40a7a2821142031c1670093018c01680491ced018e0b0802d00c62d6472a4063805a39dc0b0849f007a00b49b18e490cee1f1a02ac0d51cc100f606a802d007a015473b405f801a396202ac15d007a01540168c6b005a0354639849323dd015606a803d005a39dc0b0803d15b600b4024c0011ce900f60248573026a12f405b812d054e04ac0aa803d235a1e543cc879f1e6e20643c887af00be055c0318f3f05120a2c02a812700fa029c06380dd0616255a063c5490a8e049c27b85551f9e0c443fb88450d0e14342ec8446814f0a2c14484bd00c6105c41585f70bea190422380a709de13dc7e240a7807a037406c80a70616031c352820080ab15cc0b9803d235a1e5479b8f3f051245b402a8129075a208408d405582da05840c084eb00aa30fa0c0c57302e600f48d68795103212f403184171e6e3cfc02f87990f5e1e7c0aa80dd01b2031c0c080a710561b6c35285f50c8222248cb844683033cdc79f828b0512206425e8063082e017c24285490302111c285922a8303176408d882105ea0b5c3c34173807a46b43ca8f371e7e0a2c1448819097a018c20b805f0f3e4a4c90c86410bb220ac2a385490a1a20f4422888902e61fda0b6c47502c1055e05b816108ea058409a80b7093a04b40ab80590002259c26786771929055e01e91ad0f2a3cdc9e78134809304d425e80b702c2055401e8157235a1e543cc8f370f5e05949e6847500ae001c02c8049192105964148f37097a0592024c477009241f40474157807a46b43ca8f37229a04d205bc12b02ae058405b812b15b605b205bc0b7025600b4249804082db000476d4167850e059a05bc12b025a058401e91ad0f2a3cdc0068ec5097a0a1c84c80b70f1a3212096c12b016203540b4816d025905ce09484f705ae03720b6c03d235a1e5479b8f3f01aa04ac0588d4f02d353040b0412b816205a400984590256279c3ca8f37222a109400684f521da16f40b9914d194905a64f387951e6e04ac0b68425001a0602095c16d1d2610940068ef302d202c4009845909ea43b42de817313ce1e6440887951e6e1e7c01e9099082a3254570812b0b7e17042a38549104505ce7a28237221a025416a887082d305b44f387991022058401e8173032a13ac215816920b23a4a0cac17302da1094006816109ea42f422c80b12566416475185a9053e0a1c5f3417382da279c3ca8f37084a00340b081731d2a06064db8f3e82e719dc24f94f9099d05b613c816c825704ac215416da6c6279c3ca8f371e7e10940068ef282c303540428161005a014a0b0c16d13ce1e5479b8161050e4614030915700b505b64f387951e6e45340084169850e1c1a0b3c4bd225e22a20b0c02d02c2014a0b2c59d0a8a06040b286432309058689780d5213202120afc0d51e1500b609a802d02bb46848f74159893e13420abc0d51db9052e25e85ef154e41b2096c12d1d0504d606a8e3e805b00b40d28c5e825f19dc3f440a782c2499a016c061005a029c065411381aa3292053c0b1084a003409781130282052c009815908b253bc09a9079192a029c64e89590a2e3e1482f818d0b1e242488140a789ea03442b98545014d052e05881130026044c22c93ad025e0182089c12f18f64d8c089412f817202c411b8b0520a9045e0d280d28227044c212800d034a0212089c425001a3292083c0a30f3a09ec4ec87e10f0244cc1588f530b7a37ba080d44328ae523a06ac00d0167530406940a7989e32acaa18c9c805b1fac00c402994c60e4c579401f8f5600c2006ce1b005200340ab80d2801b00a4053846f036e38f471a800d222e00a4053846f27563812006c01f005a029c014846f036e2684630801f001a00a401680a70166268464d40b3934211bc9d58c53205607dc3ca40a7802e022c02d80a7016601648e680748167003400b81a30059) (ReplayFast.packedGroup 6 0x34c9fd800b002e062c008800f0035012e20a879910221e5401b84b529aa415a005c18b0136019c00591a52ac645d49fd8021002a4aec51181c70096461c9a2830f1a7200447bb953d0cf2535c0bb404b8a5a41e2008d3fb0316558c00b829c8017019c005818b0a524aea005c0670a16062c00b90e5010642940cd85172a420184025872d24d6172c25289d508b2022c00880852842206c005810900e9020ea9080831f062192041d52110ca43948d2807100ae019c28595210196018403a800b0076181c96d87950f3220643c88811002201ce01d845d284211146c5842b085a081c2794067aa4246940c585950e66005c99493fa802f02cc03380170105019e039854309164694011801500424624872818b1f7a135426893fb03820dac29684590a4a09cca8e81c901320fdc9978f2f048e34bc2de8e1b00ce025c71e803b1d5d025e2bb8ca30c2a21bc4398f63102210bc216406780ce39fc1248d8e80e7469400a8021031601cc04b8fa11fde54740a6809983860724a6283f71ff501ce0c585910a4a01cc04bc1cf01074624432407383163e8426b406b84b2167499f88eb03d501a6181806d1125018e0c89436809f1cf40c8804e80bf270ca04405584b217bc01b805480b3117485e40558bc63aaa029c3c70611013e1e38fb880931a4c95c403da902508a01cc25901461e743c09159039a27647a58f6b0b7a047a000c0011a8900d654182af153100c60a681c903860fdc0bb402d8042005407b40278042396a012c0390059006612c80188037062c26a84d127f6558c1b5829d295614b48fe400d893e1352001cd0908ba344a000c00101a64b4c018800d01a6381409a800311461e9440e87910f46203c00d80010092009470d803b08ba0074904899716a610ac2de850b0242087c13681f909d645a2012c4a10079003600080d32a72317c001800d1c0a04d400d80d3256611d445187a5103a1e443d18027097a009470d40038002034c0189539006a000c6494035826a381482687a9110638940698031026a381425e80348007034c09a8e05097a11bc0018f850bae015c05a403d88ea00f200dc01b1c7900d69dc80028037381401380491c6a04d400680351c220004027804d04d2006a027c0d3026a0dec2eb80031c49012606980f1000100c60138e34805b049c06c40278162035414f800d0b3a04d41438aa0803f1544375849a801b00b462f800101a637dc013803100924b4c00080d327364cbc00680d51d2636cc7508e9b082e12dc2f79387108e007c4d18e7e803f1514250870502c6007c2b78e8909d6480a024ce9f01a64b4c00040319f060002013c001031e37dc0138059001a03548e68f0a804f000406984bd06f641342f787a30f521eac4e087e11106510c7c582470fba009c30881df04421c0c2a2803105a6020a01ec099009e42da016c0012a72034a013d13d2099009640784170076117400e8b072412265c2fd842b0b5e04947a8401f8a8a10542f784872409007622e842c801b034c00280d5034a00049978f6527361164006801d003e3e0c6e6811d1bcd007e9978de8803b00347b2845918be42a44068f37209a3bcc0ec80da801b00349698e08801b003471e82451c0900369978d990bde12f42508f6508b23fbc04c84152152203440c87f30a86389493a8e050a1654f42c8858f031a1b0a000c00119c100160598e1a800711bc82f4001826a038400180011eb60034001801f000900360008003001a004e22c8158801b003405880131c0900369b18134800b0004001802d02b211d46e1813526c6000c058800102b2116401680131b65000e01680a10006018409a8005001a014a002c01d000600140a18135097a0a1c448824f004a05f200ec07501c204d200cc0a31e6248b2006d1a1235d000671e80010269000e0698135000640fc4b3849f034a00b46d381f11bcd000e006806b08e6261c001400d8032000e0018425001a00b46f493631b65006600c80b9000600749b18425001a43a475890e904f2025c02a401d8032000c212800d1c1239fc5ad80028033051405c80190006027413582e7003a13ac254814901f616f483381532519007600e845905b64efa00ed10520ce478491f815301e9006600e82531c0e00649b18002803b006419a800280330064001803f084a003477985631d41006645d8003084a0034016801926c61094006803c803307fc6db4003805a000c0138019034a0124a5f91c908ee13ec00e8db100c60e8410881fe80b739541ed8ede80933a2400ec0e1004d00660658003005a006437480fc80330064013802d22ae1ba407180df02fe007445187a30f2e028c12c857f0265009e06a802d004e01a406b402795b6035400180271dae3a34770915725fa3b12013c0d5005a0122001c02d01aa009c00c805b00be0414071824b02de424c23c814500ae000c04a405f80b6009c06a802d00be03e4081915f0f461e5c89d933f09d60964852813280bf009c37480ca80b7009c01680df0dd20462013c02d034a016c0d28073004e0694a5f80e100bd01ce2b9824b000a01cc06a802d22764cfc275879508ee05946e2407381aa52fc70f915f27d21e8a02dc05b00c73684a5f8e4680b7007c0168dab08ee13ac89d401fa97e37f2002c063000238f40028b59003e01ca013c02d1b4d007e002801f0162)))) (q (q (ReplayFast.packedGroup 6 0xd1400d832907020e245218a3b0e862912054c0d329823952049d4c114d23b7c76987231db9021e1068078809301bc03291e11fba0c7c03c401b826a038a00bcdeb1a5a465477a4013826a0422007d1e3020a01241014009822a003c71e819d1f060022007c607010e338408a81031d5609643ce89d9001e16f40098e3f0036050c1518e41002e13ac9c980db025a0b8c489401b822a040c755879d13b2096400d809309ea4ea405484592a32059c26b4093819e37aa00dc11502063aac3ca825900160a6c00b846f09ea37347e48dde802704540818eab0f2a002c20a94a91c69003e08a8607010e33840818259133e006c3bf8093231a158454a8ae503ce29fc03d8a3f029a050c0968de88013338408180670012004c24f860700764b0c0e08ef31e16092c96d84b3248a437c43487950d4e088440c88672581002600985f921b2181c01d841504964b6c34e800f021a09ec92290df0f3a1e543c7822304421a9c2de8781048609041d1800903a201fc2e1812110ba05bc78682f507aa048c75a85591bbd05be25c84cb0a9643520b6c0d91a5105a610f81212941036630380d882a3027c03c40d999c2022e0698087810e12840088046810f1284268845927363e2471e89a30016530470885f30cc621bc4398811010e096a03ac0d90116093403a40d9956e091c7c5404780ca05440a2804701b202f2048c06502a205140238165041a02420b3c11b0caa018207cc2fb05f203e20a8c06501a905060a080a081b3024459c808e80f301e406c408f811e317a048c09118bd025604a8c5e828b11ec62f4117828a317a08ac11718bd01160228c5e808f011c62f406580ca317a073c15b01cd00e60a98038820f092c083404d809a034a05ac11502a102960ce80b480b7016c027401f803e02920b1c75d110d023e032808e812301940484159a736034a0a7c3bd02130c9407141018942004207ac5b50ba9032601080c902b9007e00f800081cf46bc3cd87d90f2a07ec84a40dfa4da4da406b404f81be530403a404d82123ea420e872f01ea039ca66404183060662019c2e70731009e0388027082600ca013c071122d00460278fef029e3e2c73e89bd023201e47c1804d26560104013816302a637dc00881590f0a2b3456587491c81013e7c1932b020637dc71e8e3f02023842013c113183e1c7c6c4871d137a1ae4051809f01b2009c0b2401182b23af45668acb0e920042020c2b71cf9000602780008023010400841658082224c000406194c2000200bc0170001007e030801e82c70184147416180c208fa056c0ad0001057e02094aa814b0184052404380c2010a0a7c14f0001057646a800081cf039c000415980820f5a0abc22b000105560208224829701044cd414180823f3209fc041134904f603086c2826f01046ff413589f20002099c0610d7504c6ab18000825f0104751412daa3a0002088c111000104aea0c8000825345d400040c181820002092d2870001047e84b8000823b229c000411ba3aa000208cc0412681045696f80008227018434b410fa3be000205fc0bf000104267f68000820b010433d406f80de0002036c06d0001040e0208e0481fb018424d40e980c203a207cc041053903de14c800081eb0a5c00040bb81760002078c041081d038e020841081c3010420540df80823a2203ac04100e9036e020827081b3010411e406580ca0002019c0610065035e7dc8000817b02f400040d59ee20002066c1910001032e0c2800081870624000407180e2000205cca3d158601ec53d40b58082103c3b0822c8143000402080a08147000402081fd221a074c44940a195263f74449406980020104034409f800201bc098409d80820bec17f841080a70184000856500a63ee2042c04104963a8a020c041021e02140a080048137530470d408581a63d6c71e404181a65304020406394ba026c51b40419bee3d6c03180b70082043c7ad8063016e19e4a7780b508b2021476d8f09019a3c42042c0a1021d0106087809d12da01043cd87d9010a3b4c76d8e5d1dbd021608780851e12028c7754085821e02140518e3c810b3bc472e8ef480830004087809d12da2e3c8f4804080c7530406980010172043c7ad92af22ea018c0eb84d7060a11640428ec1027a3bc2042c4d708b23d6c70d810f014639d4000810f01462ca40428573171e317c01b809f277e1e543cc84eb10321e444cb81211e22030ca1086d3296902e60008085021e034c7ad92af0cf2389470d80a301723c442b980c380022e3c62f810f08ba028c01b8b29013e4efc87b87950f321e6c35388190f221f6498a9421132e3c4c2d784d92966061c7a740b9821e028c7ad8e74810b034c3388001200e01b414a80b703ae02d49738063018612340cf8084816f000412a822a816b00040eb8295200e3ee403685b681630bc400040a79132000201ec0370079028e0008b8f164a317a044ca570112292a050c001171e04f40208ed31d82078476e409b835e295204ccd211cda3b4c77591151bbd025e2508d7f00160ec2042c00103ae0a548038671010a0b4400a8023122234ba042c001052a19c432f4083a55e0002033c00b1bed018604d80008037096442440178cda02fc26b91df08b2425c0dc815321850046562934114b9003e125827b001d002e0058000801f1a7410b400baa42) (ReplayFast.packedGroup 6 0x44000824700ea0104034849f1f1653043a2801f02ca00847ed81030f6a008c09a831d02be01dc070801b0abe0e0c00493af0ff1008e3a2802301a5007e069800100ea00342e7874505f61b540698131093e0254008809d28de301c055861701f900463a2801f05f63f04008809d01a6000403a849f00470254046401f81a6000403a849f02261d141238013060e013a009c1d500920592008c001048e034c3a28011002605ac9f1401381a61d1400080092982004c0a681550016091c24f84d50c3e186407e8161005e2652009c74501a60004009800b029e3f0404640138022002c0a7813507160e141fb8013037a007c13a80fb09fa002c03a849f21b6058200fd4c10012002c9d78092802704c408f40118016253c38f849f09aa18640b0400181a60004006c0090135000601a80d30002127c0068627009d0036006874501a6000424f8095028500363a28001006a09ac0784001802600d43a28001023203c497080c3011e034c3a2800d012a13344b6821a801b25b458640018022034c0098023006a1d1400680010e3e0e4c04685310a6e03ea006c01301a61d14011808b0056050c04a84cd0a62004429b80fb02a600d4014800c8023004c01a87450f6a007c00893610057034c3a282dd0f7e133404a40118e8a00d4008801f870203c2008c0d30022127c3a287b5006a00ac1c782dd0f7e060c00f402b81a6127c3a28175179202940298b548023034c24f80230022010a009c0d31eca034c01180350e8a004c061802d008a032403681110a6a050c26b82c5005603fc00a815c80db034c26b802300261d14061802d008a032401a8143058a00ac91f4045804600d406987452332050c83c82c50056163c293852f01f500b63a280d30026030c0118043005a04e483c800d020a0114036852f019a1642036c1052982442c05f873d062a0b9c02880a2808b040c09480b8805b5304064805301be127c05f80f722161cfc0a4852709ae26c418a865701820352009c0d3004600d43a28013000200b4064805301be127c05f80f722161cfc06d869105ce02dc91f811905ba195c29f843f01ad00b60098023006a034c3a28139001a011408c8135013a0e04885802d0a7e163405e404580461d1406980130272003426b803500023ca401980450b1a14fc0768538808b04c40a580d6801b036c01a4001829e00040064013806a1d14009808d071203c2009c0d30046010c01a874501021efc09a80f1013a004c88580cf0d09010e0a28044804702bc04b80350086008c06994c10e8a01b4077805301be03dc39f80470d2211a404482dd099a059c94b4089811e046409f801b00260c9c044846f28f103be0368097006a010c04780230e8a1efc08c810a819f01ec0678a4680db025c01a8043011e008c3a280c3021201b40b8811680db042407a87450046030c0578097006a010c04780df017e03dc182817100da03bc06a80bd03de07740994109806a010c04780231f5d03d601180350086023c7d783230e8a008c06180af012e00d4021808f02e203be3a283990f72045a061c329003502be04b80350086023c011874502463ebc0f48a5d00360ca41b14097806a010c047802301a61d141c483931f5e295452e87510eb229a4532813902c502267d78088809f13540694043806a034c3a2800d01a61d14021804f0942025c029404f8e8a008c078850f02f207a2021c745004603c4018850f02f2045a018cf830115008e01a80d30e8a008c018800d0086050a018c02301a60024005803529821d1404793af0062053c1c9804f14d21d4452e404f81a6072c0e380c3027601bc06a8273029a0024027811516ba042409e40318046034c01a808f00161d1405787bf05ba014c06f80ef099a059c0a680310af214fa057c0d3298200240118035011e4ebc00587450286014c06f80ef093e043c19686d106461cfc34785d5221a035432b80288047034c004800b006a53043a28023015e0fdc04793af01de024e096809281df002c0b940af804600d43a280d3026a03840068329008602bc00494c111f203ba021c00b00a6127c25080da8047034c00580092982008c2cd8ed28047034c00581bb017a008c0df8745026a00d41c380e10652029c00a804305fa003487594c101ea14f42348f8f015d03d63a280d3026a04dca60852309c61a343488f8f0326133407e910d0c3603d20b9c12d01bd05be04580da801b16b4006871e814b1d1408180a500cd04a61ed806680030e3c1c9812902721b8c0008717017e1ce435b86b5060a03ec1958b4a81ef0f2407b80d6829f4d7447980d68287050c5668acb0e922b120a1c14315f61d5c57741438e961d44576411794d229543a58a66811f09bc0454045822e0114047413d81a6002400594c11a0e04b43918d0c820b0cb40a88046806b04140698745006a025609e8052806b00d40698745152e13340a18a8f029e006c19380948287034c54a849f0eb21d5c54c81631535025651c8a77152201ec04a413d803e1ce426a813d0cae162c06b4139893e070400f403581a653043a2800b0012013c0a18a9d0f72037c029810f025a127c8e08a9b02720fdc1cb8a8f063e0c8c3aa803482871c840824123801605c2014cac700521d5c5744109806e3da2082ca95153a1d343a8874915322a3c3b58a9a81c73ad40418eac819f)) (q (ReplayFast.packedGroup 6 0x5410f80350f220064006401780063892003c00b00ce056c00b810300023aac3cc88110f221e743ff82590036001c00682d505ce3aec00fc7050061006e001801b0205005e00181030016005c00dc03f1de5005e02c80071bd1002e06c8000800f040c0008eab0f3a27642f7804b2459000e0818003000e0084004800e800f0004303808b0036002c67880170151000e001803d003600043e287971d562f34303808b000e009c0128001003e4b4468040078002000c3e287971d5600a2001c0030002181c03a4003800e000c014c01b007a007c2a280430bae00040ac81f31a55007e690802f0071000e00380011d56056c3ce803d13b21f84014802b000601ec139811d02f600cc2ce802d1e1649142b0922c800f000400f8eab02b61e7401e87e1005609cc08e817b006616740038044803f00f400086070116007c69085f31449007e00d8027004a3402003c01b0081000671e8037003e000400380388003063c0248009020638f400f802728121e6440887910f2a2064010803b087a017422e899720ae0004039812109d600342859168809338f400f800e800f001c0694025804a034a00fd0d901a5002e00580d2802f007c06940018002005a004c00901a5011e02380d2808b0004786404380c2034a020c29b01a5000e00180ac807f000c086403d8106034a01cc4d101a500de24f80d2806b19b40694033800606d2018c00306dd00be25080d2805b02cc769400f8166003a015c003056500a600182b4803711bc069401985da0ae402640038006034a009d25d0f3220443c8803708ba265c434905702d2437a008c0011de9003601b8015003a265c0b49056800f00042378ef48007000472080130ce638f40018273001a001c02180130cda040c1e983cd00223aac3ce89d900323aec03585ef005a48b200cc04304b23aac3ce80510f0227642f98243294a00e419986f7006500460068007002619cc0ce802902d9000e00680070086004c336867302060f4ca60819d0036035408d805700520064008802b1a1234ac0018415007615142f784b922e201fa015c00d006e3aac3cc879100fa0ab42ce8aa0805304040214019a982010c081802b0106006476d8ef11a5200ec06389968033020c6708043298200dc8d6815b0f321e4400c8edd132e3bca00cc0430bde0064014802da982038c0258ea480573ad46908f0b1e12056c014c05105ce041a008cedb1de20044694401b803600340d7800700862a840a8823a8037048400383cd0da6006c171833080371b4c18f8103000e00340d780d107a62bac4978aae8027001c0098147001a29040d78ae88027001c0218103079a3fbc006819d0062006c01680290ef2004c03c806f0606082c058802b055600d401781af03522f3c4b48b74805f00340ce802f160606b457e40358a5e14dc2c7848b099d00be074817507262bfa015c00d17d206b40d7802a8053001c00d802d0062040c3ae800701a200bc00683d31fde00d40d78029007a0aac0f28b01125e03ac5f1403d81a22f5c57f892f01d62eda01ac00d07a6304c5f4892f05562fdc0f18bce805f003401781e3006a06b45f482ab179d00d659b82ab165900be00683d3001a00bc4978bf7035a2cfa017c00d170606b4609402d810e010a00dc031000e0f34006802f0ef2006c1e38ae9035a06bc5318035017600b45204035801a069c538402d81d2084c885401b801a040c7f783cd003500a61c98034803700b40d688e3006a0e4c00d82af005100d60ce817480630f343bd802f801a2ba40d784d70a6e2902016cbe9055a2e7a015cb3701d22c02014c2ab172d00960ab85150cda02d2003c00d000e00940188029298206747d7802b199a049c3d8845900060a6c09280a7010634ac285817b21163482015c031001a06740038025020600a4a6094090f321e44015802d013200bc88a8e24805f00340ce8faf079a37344cb81210246018a016cbb900223732015c00700e20184237811b04320a6c0b240298206530486c8d091b863b6c093825900523b04053808302f63b4c2ce82348053040ca608d0921b23b6c6e1819d066e465422c829b1dba01ac02a8ed302462972012c007028a0a6c0484007800e00940458027800234b2012c0011f0634b2011c0011bd5001e0008023001a04bc1e783d307b202140238deb000204bc90887990f5e1e440ad803f09ea267c093802501ba001c06286a900fa0b641108f4880475304006819d00b500366fb800d01a5003e0008ede8017029c06580710256046c86c94c1001611bc0308157268e0a6c10c8cc70a2a04ec36990c3001e112407980e5004d007e000801f004639dc14d8e788047092c92e879500ce105473a94a91cd900860008e78803f000424f84d30ce639e200dc1ed1725005602f94b680270bfc17c8078802346bc3cc8811007a00dc27680e7003900060088001048e034c3a28f8b003e005403a849f00820254024801301aa04ac04f814103f201443da8021011900560118029002a03540088001048e034c3a28075093e010404a80f900361efa014c01f0022000412380750082028404f80128047007c000824701a61d1408287b503f1008606980bd0022530400481bb275e2c3200fc00100ea173c00f874501a6000403a849f012a00441238041013e25740b2806502a20c943df401f81a6) (q (ReplayFast.packedGroup 2 0x40c000800b04b200140088013001d00160028007001600ec004810300023aac12c879d0f2a1e643ff87911022005c02c8015003a415c11084ed0032377c736800d02b60b54173801f1d69006622e8819000212cc84a89212581001e0338007008211643d88d990016000c081800700023aac3cc8811002e) (ReplayFast.packedGroup 1 0x11c001800b000e00040028011000a01640114007800a003a000c1030002002c12c80050c0e001ca73871f02de2a6a003c2e70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35042 : (runProg 6 (evenMask 217) (s35042,get4 s35042 0) p35042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h56 h72 h77 h82 h85 h103 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6277 u13 13) u52 52) u77 77) u116 116)
  have u89 := (R (R (R (R Z6278 u13 13) u52 52) u77 77) u116 116)
  have u59 := (R (R (R (R Z6279 u13 13) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R Z6280 u13 13) u52 52) u77 77) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35042 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z935 82),Z4646,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1649,(R Z5735 u112 112),Z1649,Z1649⟩,⟨(R u101 Z2734 101),(R (R Z7335 u13 13) u77 77),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z164 u8 8),Z3823,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1160 21),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1879 37),(R (R Z6835 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2911 u116 116),Z7640,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z511,(R (R Z4044 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1388 91),(R Z4975 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2157 108),(R (R Z6988 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u46 Z3174 46),(R (R Z7812 u52 52) u116 116),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z733,Z4430,Z733,Z733⟩,⟨Z1537,Z5182,Z1537,Z1537⟩,⟨Z2403,(R (R Z7167 u52 52) u116 116),Z2403,Z2403⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,Z4692,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5870 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2791,(R (R Z7361 u13 13) u77 77),Z2791,Z2791⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3866,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R (R (R Z4819 u8 8) u72 72) u112 112),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1935 101),Z6877,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2951 57),(R (R Z7683 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,⟨(R u91 Z1423 91),Z5090,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2214,(R (R Z7027 u52 52) u116 116),Z2214,Z2214⟩,Z3211⟩,⟨⟨Z781,Z4478,Z781,Z781⟩,⟨Z1553,(R Z5401 u112 112),Z1553,Z1553⟩,⟨Z2444,Z7190,Z2444,Z2444⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1787,(R (R Z6748 u13 13) u77 77),Z1787,Z1787⟩,⟨Z2819,(R (R (R (R Z7394 u13 13) u52 52) u77 77) u116 116),Z2819,Z2819⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3982 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1238,(R (R Z4848 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2016,(R (R Z6901 u13 13) u77 77),Z2016,Z2016⟩,⟨Z2998,(R (R Z7737 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z603,Z4182,Z603,Z603⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z5124,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7059 u13 13) u77 77),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z824 u72 72),Z4542,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1591 91),(R Z5460 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,Z7252,Z2558,Z2558⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3778,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z1134 82),(R (R Z4763 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1831,(R (R Z6776 u13 13) u77 77),Z1831,Z1831⟩,⟨(R Z2856 u103 103),Z7459,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z488,(R (R Z4012 u8 8) u72 72),Z488,Z488⟩,⟨Z1345,(R (R Z4881 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u121 Z2100 121),(R (R (R (R Z6928 u13 13) u52 52) u77 77) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z3118 57),Z7766,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4326,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1514,Z5155,Z1514,Z1514⟩,⟨(R u46 Z2341 46),Z7132,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3294⟩,⟨⟨(R u82 Z918 82),Z4590,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1629,Z5508,Z1629,Z1629⟩,⟨Z2639,Z7284,Z2639,Z2639⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),(R Z4656 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,(R Z5748 u56 56),Z1653,Z1653⟩,⟨Z2758,(R (R Z7341 u13 13) u77 77),Z2758,Z2758⟩⟩,⟨⟨Z176,Z3835,Z176,Z176⟩,⟨Z1167,(R (R Z4799 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1890 101),Z6843,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2931 121),(R (R Z7648 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4066,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),Z5067,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2168 u110 110),(R (R Z6997 u52 52) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3186,(R (R Z7843 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z758,(R Z4444 u112 112),Z758,Z758⟩,⟨Z1541,Z5190,Z1541,Z1541⟩,⟨Z2420,Z7171,Z2420,Z2420⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z4716 u56 56),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R Z1733 u38 38),Z6721,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2795,(R (R Z7368 u13 13) u77 77),Z2795,Z2795⟩⟩,⟨⟨(R Z295 u72 72),Z3875,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1202,(R (R Z4826 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z1957 u110 110),Z6881,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u57 Z2955 57),Z7695,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,⟨(R u91 Z1427 91),(R Z5095 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2253 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3237 u59 59)⟩,⟨⟨Z789,Z4502,Z789,Z789⟩,⟨(R u27 Z1560 27),Z5421,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u46 Z2451 46),Z7199,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1097 21),(R (R Z4751 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1799,Z6755,Z1799,Z1799⟩,⟨(R Z2829 u56 56),(R (R Z7430 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3990 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1248 u72 72),(R (R Z4856 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6907,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7743,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z608,Z4214,Z608,Z608⟩,⟨Z1502,Z5129,Z1502,Z1502⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7077,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3267⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4550,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u91 Z1598 91),(R Z5469 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2574 82),Z7257,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1138 82),(R (R Z4767 u8 8) u72 72),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1845,Z6783,Z1845,Z1845⟩,⟨Z2888,Z7466,Z2888,Z2888⟩⟩,⟨⟨Z496,(R (R (R Z4022 u8 8) u72 72) u112 112),Z496,Z496⟩,⟨(R u82 Z1351 82),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u112 112),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2112,Z6935,Z2112,Z2112⟩,⟨(R u121 Z3138 121),Z7774,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z709,Z4358,Z709,Z709⟩,⟨Z1518,Z5163,Z1518,Z1518⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7136,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3301⟩,⟨⟨(R u82 Z923 82),(R Z4606 u56 56),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1634,(R (R Z5568 u56 56) u112 112),Z1634,Z1634⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7288 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),(R Z4662 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1657,Z5752,Z1657,Z1657⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R (R Z7349 u13 13) u52 52) u77 77) u116 116),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3854,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1182,(R (R Z4803 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1898 101),Z6851,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),Z7655,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4082,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),Z5073,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2195 u44 44) u59 59),Z7001,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z3197,(R (R Z7849 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z770,(R Z4456 u56 56),Z770,Z770⟩,⟨Z1545,(R Z5320 u112 112),Z1545,Z1545⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z7178 u13 13) u77 77),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1018 82),Z4728,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1751,(R (R Z6727 u52 52) u116 116),Z1751,Z1751⟩,⟨Z2799,(R (R Z7375 u13 13) u77 77),Z2799,Z2799⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4834 u8 8) u56 56) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1962 37),Z6886,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2975 121),Z7703,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4152,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1446,Z5100,Z1446,Z1446⟩,⟨(R u108 Z2263 108),Z7041,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3246⟩,⟨⟨(R Z798 u8 8),Z4514,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),Z5431,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),Z7233,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3750,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1104 21),(R (R Z4755 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1813 u103 103),(R (R Z6764 u13 13) u77 77),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2834,Z7445,Z2834,Z2834⟩⟩,⟨⟨Z459,(R (R Z3996 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1252 u72 72),(R (R (R Z4864 u8 8) u56 56) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),Z6916,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,⟨(R u108 Z3094 108),Z7747,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z612,Z4246,Z612,Z612⟩,⟨Z1506,Z5136,Z1506,Z1506⟩,⟨(R u101 Z2316 101),Z7109,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3274⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4562 u112 112),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1618,(R Z5491 u112 112),Z1618,Z1618⟩,⟨(R u82 Z2586 82),Z7263,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u85 85),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1851,Z6790,Z1851,Z1851⟩,⟨Z2895,Z7481,Z2895,Z2895⟩⟩,⟨⟨Z501,(R (R Z4028 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1363 27),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2126,(R (R Z6942 u52 52) u116 116),Z2126,Z2126⟩,⟨(R u121 Z3149 121),(R (R Z7791 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4386,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1527,Z5171,Z1527,Z1527⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7142,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u82 Z927 82),Z4618,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1641,(R Z5601 u112 112),Z1641,Z1641⟩,⟨(R u37 Z2708 37),(R (R Z7296 u13 13) u77 77),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R Z4670 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5850 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2781,(R (R Z7357 u13 13) u77 77),Z2781,Z2781⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3861,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,(R (R Z4810 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1903 101),Z6860,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2947 57),(R (R Z7663 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4096 u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),(R Z5084 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2203 108),Z7011,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z774 u77 77),Z4466,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1549,(R Z5366 u112 112),Z1549,Z1549⟩,⟨(R u46 Z2437 46),(R (R (R (R Z7184 u13 13) u52 52) u77 77) u116 116),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1029 82),(R (R Z4736 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1762,Z6736,Z1762,Z1762⟩,⟨Z2803,(R (R Z7390 u13 13) u77 77),Z2803,Z2803⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3974 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1231,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1231,Z1231⟩,⟨(R u37 Z1972 37),(R (R Z6897 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2979 121),(R (R Z7727 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z596,(R Z4164 u112 112),Z596,Z596⟩,⟨Z1477,Z5113,Z1477,Z1477⟩,⟨(R (R u108 Z2270 108) u112 112),Z7050,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3257⟩,⟨⟨Z804,(R Z4528 u112 112),Z804,Z804⟩,⟨(R u91 Z1584 91),Z5441,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z7239,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3757,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R (R Z4759 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1818,(R (R Z6770 u13 13) u77 77),Z1818,Z1818⟩,⟨Z2845,Z7451,Z2845,Z2845⟩⟩,⟨⟨Z481,(R (R Z4004 u8 8) u72 72),Z481,Z481⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R (R Z4869 u8 8) u72 72) u112 112),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u57 Z2067 57),(R (R Z6922 u13 13) u77 77),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3106 57),Z7762,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z685,(R Z4286 u112 112),Z685,Z685⟩,⟨Z1510,Z5145,Z1510,Z1510⟩,⟨(R u46 Z2333 46),Z7123,(R u46 Z2333 46),(R u46 Z2333 46)⟩,Z3283⟩,⟨⟨(R u82 Z911 82),Z4582,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1623,(R Z5504 u56 56),Z1623,Z1623⟩,⟨Z2606,Z7269,Z2606,Z2606⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R u21 Z1151 21),(R (R Z4787 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1859 108),Z6824,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2905,(R (R Z7485 u52 52) u116 116),Z2905,Z2905⟩⟩,⟨⟨Z507,(R (R (R Z4036 u8 8) u56 56) u72 72),Z507,Z507⟩,⟨(R u91 Z1379 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2141 u44 44),(R (R Z6978 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u46 Z3161 46),(R (R Z7808 u52 52) u116 116),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R Z723 u110 110),Z4414,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1533,(R Z5176 u112 112),Z1533,Z1533⟩,⟨Z2389,(R (R Z7163 u52 52) u116 116),Z2389,Z2389⟩,(R Z3315 u112 112)⟩,⟨⟨(R u82 Z931 82),Z4630,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1645,(R Z5636 u112 112),Z1645,Z1645⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7304 u13 13) u77 77),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z936,Z4648,Z936,Z936⟩,⟨Z1650,(R Z5736 u112 112),Z1650,Z1650⟩,⟨(R u101 Z2738 101),(R (R Z7338 u13 13) u77 77),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z166 u8 8),Z3824,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1161 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1880 37),Z6837,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2923 57),Z7643,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z512,(R (R Z4046 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1390 91),(R (R Z5038 u56 56) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2158 108),Z6992,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u46 Z3175 46),(R (R Z7813 u52 52) u116 116),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R Z747 u13 13),Z4434,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1538,(R Z5187 u56 56),Z1538,Z1538⟩,⟨Z2404,(R (R Z7168 u52 52) u116 116),Z2404,Z2404⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,Z4702,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5871 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2792,(R (R Z7365 u13 13) u77 77),Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3868,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1199,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1937 101),(R (R Z6878 u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2952 57),(R (R Z7684 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z567,Z4118,Z567,Z567⟩,⟨(R u91 Z1424 91),Z5091,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2222 u123 123),Z7028,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3219⟩,⟨⟨Z783,Z4482,Z783,Z783⟩,⟨(R u27 Z1554 27),(R Z5402 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2445,Z7191,Z2445,Z2445⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4748 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1788,Z6749,Z1788,Z1788⟩,⟨Z2821,(R (R Z7395 u13 13) u77 77),Z2821,Z2821⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3984 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1240,(R (R Z4849 u8 8) u72 72),Z1240,Z1240⟩,⟨(R (R Z2032 u38 38) u56 56),Z6902,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z3052,Z7738,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z604 108),Z4188,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),Z5125,(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨Z2276,(R (R Z7060 u13 13) u77 77),Z2276,Z2276⟩,(R Z3263 u123 123)⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4544,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u91 Z1592 91),Z5461,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R Z7253 u52 52) u116 116),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3780,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1135,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1135,Z1135⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6777 u13 13) u77 77),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2857 u103 103),Z7463,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z491,(R (R Z4014 u8 8) u72 72),Z491,Z491⟩,⟨(R u82 Z1347 82),(R (R Z4882 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u121 Z2102 121),(R (R Z6929 u13 13) u77 77),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3132 121),Z7771,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4334,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1515,(R Z5158 u112 112),Z1515,Z1515⟩,⟨(R u46 Z2342 46),(R (R Z7133 u52 52) u116 116),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3295⟩,⟨⟨(R u82 Z920 82),(R Z4594 u112 112),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1630,(R Z5517 u56 56),Z1630,Z1630⟩,⟨(R (R Z2641 u116 116) u123 123),Z7285,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),(R (R Z4658 u56 56) u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1654,(R Z5749 u56 56),Z1654,Z1654⟩,⟨Z2771,(R (R Z7343 u13 13) u77 77),Z2771,Z2771⟩⟩,⟨⟨Z187,Z3837,Z187,Z187⟩,⟨Z1168,(R (R Z4800 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 Z1891 101),(R (R Z6844 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2932 121),Z7649,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4070,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z5070,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2170,Z6998,Z2170,Z2170⟩,⟨Z3188,(R (R Z7844 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z759,Z4446,Z759,Z759⟩,⟨Z1542,Z5191,Z1542,Z1542⟩,⟨Z2424,Z7172,Z2424,Z2424⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1014 u52 52),(R Z4718 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1734 u38 38),Z6722,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2796,(R (R Z7372 u13 13) u77 77),Z2796,Z2796⟩⟩,⟨⟨(R Z296 u72 72),Z3879,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1203,(R (R Z4827 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u37 Z1959 37),Z6882,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2956 57),Z7696,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z582,Z4134,Z582,Z582⟩,⟨(R u91 Z1428 91),Z5096,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2257 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3239⟩,⟨⟨Z790,Z4506,Z790,Z790⟩,⟨(R u27 Z1564 27),Z5422,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2455,Z7228,Z2455,Z2455⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1098 21),(R (R Z4752 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1801,Z6759,Z1801,Z1801⟩,⟨(R Z2830 u56 56),Z7431,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3992 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1249,(R (R Z4857 u8 8) u72 72),Z1249,Z1249⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6912,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7744 u52 52) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u108 Z609 108),Z4218,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1503,(R Z5131 u112 112),Z1503,Z1503⟩,⟨(R u37 Z2287 37),(R (R Z7078 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3268⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4552,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1603,Z5470,Z1603,Z1603⟩,⟨(R u82 Z2577 82),Z7260,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1139 82),(R (R Z4773 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 Z1846 108),Z6784,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2889,Z7467,Z2889,Z2889⟩⟩,⟨⟨Z497,(R (R (R Z4023 u8 8) u72 72) u112 112),Z497,Z497⟩,⟨Z1352,(R (R (R Z4886 u8 8) u72 72) u112 112),Z1352,Z1352⟩,⟨Z2117,Z6936,Z2117,Z2117⟩,⟨(R u121 Z3142 121),(R (R Z7787 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z711,Z4366,Z711,Z711⟩,⟨Z1519,(R Z5165 u112 112),Z1519,Z1519⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7137,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3303⟩,⟨⟨(R u82 Z924 82),(R Z4608 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1635,(R Z5581 u56 56),Z1635,Z1635⟩,⟨(R Z2646 u123 123),(R (R Z7289 u52 52) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3637,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z973 91),(R Z4664 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1658,(R (R Z5847 u56 56) u112 112),Z1658,Z1658⟩,⟨(R Z2778 u38 38),(R (R Z7351 u13 13) u77 77),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z191,Z3858,Z191,Z191⟩,⟨Z1183,(R (R Z4804 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1899 101),(R (R Z6852 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2942 121),(R (R Z7656 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4086,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),Z5076,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2197 108),(R (R Z7005 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3199,(R (R Z7850 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R Z771 u77 77),Z4458,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1546,(R Z5323 u56 56),Z1546,Z1546⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z7179 u13 13) u77 77),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1021,Z4730,Z1021,Z1021⟩,⟨Z1755,Z6728,Z1755,Z1755⟩,⟨Z2800,(R (R Z7376 u13 13) u77 77),Z2800,Z2800⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3883,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4836 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1969 37),Z6890,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2976 121),(R (R Z7708 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z592,Z4154,Z592,Z592⟩,⟨Z1447,Z5103,Z1447,Z1447⟩,⟨(R u108 Z2264 108),Z7042,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3247⟩,⟨⟨(R Z799 u8 8),Z4518,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),Z5432,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1105 21),(R (R Z4756 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1814 u103 103),(R (R Z6767 u13 13) u77 77),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2837,Z7448,Z2837,Z2837⟩⟩,⟨⟨Z471,(R (R Z3998 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1253 u72 72),(R (R Z4865 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2060 u72 72) u103 103),(R (R Z6917 u13 13) u77 77),(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u108 Z3097 108),(R (R Z7759 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨Z1507,Z5137,Z1507,Z1507⟩,⟨(R (R Z2325 u77 77) u110 110),Z7113,(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3276⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4564 u112 112),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1620,(R Z5492 u112 112),Z1620,Z1620⟩,⟨(R u82 Z2587 82),Z7264,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z4782 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z1853 108),Z6791,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2899,Z7482,Z2899,Z2899⟩⟩,⟨⟨Z503,(R (R Z4032 u8 8) u72 72),Z503,Z503⟩,⟨(R u27 Z1372 27),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 Z2134 46),Z6943,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3150 121),(R (R Z7792 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4390,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1528,(R Z5172 u112 112),Z1528,Z1528⟩,⟨Z2382,Z7143,Z2382,Z2382⟩,Z3312⟩,⟨⟨(R u82 Z928 82),Z4620,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1642,(R Z5604 u56 56),Z1642,Z1642⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7298 u13 13) u77 77),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R Z4672 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5851 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2783,(R (R (R (R Z7358 u13 13) u52 52) u77 77) u116 116),Z2783,Z2783⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3862,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),(R (R Z4811 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z6874 u52 52) u116 116),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2948 57),(R (R Z7678 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4102,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z5086,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2205 108),(R (R Z7012 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z776 u77 77),Z4468,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1550,Z5370,Z1550,Z1550⟩,⟨(R u46 Z2438 46),(R (R Z7185 u13 13) u77 77),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z4738 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1763,Z6738,Z1763,Z1763⟩,⟨Z2804,(R (R Z7391 u13 13) u77 77),Z2804,Z2804⟩⟩,⟨⟨Z343,(R (R Z3976 u8 8) u72 72),Z343,Z343⟩,⟨Z1232,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1232,Z1232⟩,⟨(R u37 Z1973 37),Z6898,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2980 121),(R (R Z7728 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4172,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z5115,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z7056 u13 13) u77 77),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R Z3258 u123 123)⟩,⟨⟨Z806,Z4530,Z806,Z806⟩,⟨(R u91 Z1585 91),Z5443,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R (R Z7244 u52 52) u116 116),Z2537,Z2537⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1115,(R (R Z4760 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1819,(R (R Z6771 u13 13) u77 77),Z1819,Z1819⟩,⟨Z2850,Z7452,Z2850,Z2850⟩⟩,⟨⟨Z484,(R (R Z4006 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1330 u25 25),(R (R Z4874 u8 8) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u57 Z2070 57),(R (R Z6923 u13 13) u77 77),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z3110 57),(R (R Z7763 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u46 Z686 46),(R Z4298 u56 56),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1511,Z5146,Z1511,Z1511⟩,⟨(R u46 Z2335 46),(R (R Z7124 u52 52) u116 116),(R u46 Z2335 46),(R u46 Z2335 46)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u82 Z913 82),Z4584,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1626,(R Z5505 u56 56),Z1626,Z1626⟩,⟨(R (R Z2616 u52 52) u59 59),Z7270,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3525⟩⟩,⟨⟨⟨Z161,Z3818,Z161,Z161⟩,⟨(R u21 Z1152 21),(R (R Z4788 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z1862 108),(R (R Z6825 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2907 u116 116),Z7486,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z508,(R (R Z4038 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1380 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z6980,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u46 Z3166 46),Z7809,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨Z1534,(R Z5177 u112 112),Z1534,Z1534⟩,⟨Z2392,Z7164,Z2392,Z2392⟩,(R Z3316 u112 112)⟩,⟨⟨(R u82 Z932 82),(R Z4634 u56 56),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1646,(R Z5659 u56 56),Z1646,Z1646⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7306 u13 13) u77 77),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z941 27),(R Z4650 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,(R Z5737 u112 112),Z1651,Z1651⟩,⟨(R u101 Z2740 101),(R (R (R (R Z7339 u13 13) u52 52) u77 77) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3830,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1162 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1885 37),Z6839,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2924 57),Z7644,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4048 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5065,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2159 108),Z6993,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u46 Z3178 46),(R (R Z7814 u52 52) u116 116),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z755,Z4438,Z755,Z755⟩,⟨Z1539,(R Z5188 u56 56),Z1539,Z1539⟩,⟨Z2406,(R (R Z7169 u52 52) u116 116),Z2406,Z2406⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1010 u18 18),(R Z4710 u56 56),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1712,Z6716,Z1712,Z1712⟩,⟨Z2793,(R (R (R (R Z7366 u13 13) u52 52) u77 77) u116 116),Z2793,Z2793⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3873,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1200 u85 85),(R (R Z4823 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1938 101),(R (R Z6879 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2953 57),(R (R Z7693 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z570,Z4126,Z570,Z570⟩,⟨(R u91 Z1425 91),Z5092,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2251 108),Z7029,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z784,(R Z4486 u112 112),Z784,Z784⟩,⟨(R u27 Z1558 27),Z5415,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u46 Z2449 46),Z7194,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4749 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1789,Z6752,Z1789,Z1789⟩,⟨Z2824,(R (R Z7396 u13 13) u77 77),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3986 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1242,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1242,Z1242⟩,⟨(R (R Z2033 u8 8) u38 38),Z6905,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),Z7739,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u108 Z606 108),Z4198,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1500,Z5127,Z1500,Z1500⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R (R (R Z7064 u13 13) u52 52) u77 77) u116 116),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3264⟩,⟨⟨(R Z826 u112 112),Z4546,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1596 91),Z5462,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2565 u18 18) u52 52),Z7255,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3783,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,(R (R Z4765 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6778 u13 13) u77 77),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2858 u103 103),(R (R Z7464 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z492,(R (R Z4016 u8 8) u72 72),Z492,Z492⟩,⟨(R u82 Z1348 82),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u121 Z2106 121),(R (R Z6931 u13 13) u77 77),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3136 121),(R (R Z7772 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u46 Z691 46),(R Z4342 u112 112),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1516,Z5159,Z1516,Z1516⟩,⟨(R u46 Z2345 46),Z7134,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3297⟩,⟨⟨(R u82 Z921 82),(R Z4596 u112 112),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1631,(R Z5535 u112 112),Z1631,Z1631⟩,⟨(R (R Z2642 u116 116) u123 123),Z7286,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),(R (R Z4659 u56 56) u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,Z5750,Z1655,Z1655⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7344 u13 13) u77 77),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z188 u72 72),Z3839,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1180,(R (R Z4801 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1892 101),Z6845,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2933 121),Z7650,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4074,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1397 27),Z5071,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6999,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z3193,(R (R Z7845 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z760,Z4450,Z760,Z760⟩,⟨Z1543,Z5192,Z1543,Z1543⟩,⟨Z2427,(R (R Z7173 u13 13) u77 77),Z2427,Z2427⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1015 u18 18) u52 52),(R Z4720 u56 56),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R Z1735 u38 38),Z6723,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2797,(R (R (R (R Z7373 u13 13) u52 52) u77 77) u116 116),Z2797,Z2797⟩⟩,⟨⟨(R Z297 u72 72),Z3880,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1206,(R (R Z4828 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1960 37),Z6884,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2973 121),(R (R Z7701 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4136,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1429 91),(R Z5098 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2258 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3240⟩,⟨⟨Z793,Z4510,Z793,Z793⟩,⟨(R u27 Z1565 27),Z5425,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2488,Z7229,Z2488,Z2488⟩,Z3413⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3747,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 Z1099 21),(R (R Z4753 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1811,(R (R Z6760 u52 52) u116 116),Z1811,Z1811⟩,⟨(R Z2831 u56 56),(R (R Z7440 u52 52) u116 116),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3994 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1250 u72 72),(R (R Z4858 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2049,(R (R Z6913 u52 52) u116 116),Z2049,Z2049⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),Z7745,(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4228 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1504,Z5132,Z1504,Z1504⟩,⟨(R u37 Z2290 37),Z7080,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3270⟩,⟨⟨Z830,Z4554,Z830,Z830⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨Z2584,(R (R Z7261 u52 52) u116 116),Z2584,Z2584⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3789,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1140 82),(R (R Z4776 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1848,Z6788,Z1848,Z1848⟩,⟨Z2893,(R (R Z7479 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨Z498,(R (R (R Z4024 u8 8) u72 72) u112 112),Z498,Z498⟩,⟨(R u82 Z1353 82),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u46 Z2122 46),Z6938,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z3143 121),Z7788,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z714,Z4370,Z714,Z714⟩,⟨Z1520,Z5169,Z1520,Z1520⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7140,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3305⟩,⟨⟨(R u82 Z925 82),Z4614,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1636,Z5587,Z1636,Z1636⟩,⟨Z2700,Z7290,Z2700,Z2700⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),(R Z4666 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5848 u56 56) u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7353 u13 13) u77 77),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3859,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1184,(R (R (R Z4806 u8 8) u72 72) u112 112),Z1184,Z1184⟩,⟨(R u101 Z1901 101),Z6853,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7658,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u91 Z550 91),Z4090,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z5079,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2198 108),Z7006,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3202,(R (R Z7851 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R Z772 u77 77),Z4462,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1547,(R Z5333 u112 112),Z1547,Z1547⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z7180 u13 13) u77 77),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨(R u82 Z1026 82),Z4732,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1760,Z6729,Z1760,Z1760⟩,⟨Z2801,(R (R (R (R Z7388 u13 13) u52 52) u77 77) u116 116),Z2801,Z2801⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3885,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4838 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1970 37),Z6892,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2977 121),(R (R Z7723 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,⟨(R u21 Z1449 21),(R Z5108 u112 112),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2265 108),Z7043,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3251⟩,⟨⟨(R Z801 u8 8),Z4522,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),(R Z5436 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),Z7235,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3754,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1109,(R (R Z4757 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1815,(R (R Z6768 u13 13) u77 77),Z1815,Z1815⟩,⟨Z2839,(R (R Z7449 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z475,(R (R Z4000 u8 8) u72 72),Z475,Z475⟩,⟨Z1307,(R (R Z4866 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R Z6920 u13 13) u77 77),(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z2061 u72 72) u103 103) u112 112)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7760,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z682,Z4270,Z682,Z682⟩,⟨Z1508,(R Z5141 u112 112),Z1508,Z1508⟩,⟨(R u46 Z2330 46),(R (R Z7114 u52 52) u116 116),(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3277⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4570,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1621,(R Z5493 u112 112),Z1621,Z1621⟩,⟨(R Z2588 u116 116),Z7267,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1149 21),(R (R Z4783 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z1855 108),Z6819,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2900,(R (R Z7483 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z504,(R (R (R Z4034 u8 8) u56 56) u72 72),Z504,Z504⟩,⟨(R u27 Z1374 27),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u46 Z2135 46),Z6972,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨Z3155,(R (R Z7793 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),(R Z4394 u112 112),(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1529,(R (R Z5174 u56 56) u112 112),Z1529,Z1529⟩,⟨Z2385,(R (R Z7148 u52 52) u116 116),Z2385,Z2385⟩,(R Z3313 u112 112)⟩,⟨⟨(R u82 Z929 82),(R Z4622 u112 112),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1643,Z5606,Z1643,Z1643⟩,⟨(R u37 Z2712 37),(R (R Z7302 u13 13) u77 77),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4684,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5852 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2784,(R (R Z7359 u13 13) u77 77),Z2784,Z2784⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R Z1196 u85 85),(R (R Z4812 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1932 101),Z6875,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2949 57),Z7679,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4106 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),Z5088,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2207,Z7013,Z2207,Z2207⟩,(R Z3209 u110 110)⟩,⟨⟨Z777,Z4470,Z777,Z777⟩,⟨Z1551,Z5372,Z1551,Z1551⟩,⟨(R u46 Z2439 46),(R (R Z7186 u13 13) u77 77),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u116 116),(R (R Z4740 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1765,(R (R Z6744 u52 52) u116 116),Z1765,Z1765⟩,⟨Z2805,(R (R (R (R Z7392 u13 13) u52 52) u77 77) u116 116),Z2805,Z2805⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3978 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1234,(R (R Z4846 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u37 Z1974 37),Z6899,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2981 121),(R (R Z7729 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4178,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5116,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z7057 u13 13) u77 77),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R Z3259 u123 123)⟩,⟨⟨Z809,Z4534,Z809,Z809⟩,⟨(R u91 Z1586 91),Z5452,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z7245,Z2541,Z2541⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3775,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1132 82),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1822,(R (R Z6774 u13 13) u77 77),Z1822,Z1822⟩,⟨(R Z2853 u103 103),Z7456,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z485,(R (R Z4008 u8 8) u72 72),Z485,Z485⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R (R Z4876 u8 8) u72 72) u112 112),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R u121 Z2093 121),(R (R Z6924 u13 13) u77 77),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3112 57),(R (R Z7764 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u46 Z687 46),Z4306,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1512,Z5147,Z1512,Z1512⟩,⟨(R u46 Z2336 46),Z7128,(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3291⟩,⟨⟨(R u82 Z914 82),Z4586,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1627,Z5506,Z1627,Z1627⟩,⟨(R (R Z2618 u52 52) u59 59),Z7271,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3820,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1154,(R (R Z4791 u8 8) u72 72),Z1154,Z1154⟩,⟨(R Z1867 u116 116),Z6826,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2908 u116 116),Z7487,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z509,(R (R Z4040 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1381 91),(R Z4917 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2147 108),Z6982,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u46 Z3172 46),Z7810,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z729,Z4422,Z729,Z729⟩,⟨Z1535,Z5180,Z1535,Z1535⟩,⟨Z2395,Z7165,Z2395,Z2395⟩,Z3317⟩,⟨⟨(R u82 Z933 82),Z4642,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1647,Z5661,Z1647,Z1647⟩,⟨(R u101 Z2729 101),(R (R Z7333 u13 13) u77 77),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),(R Z4652 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,(R Z5747 u56 56),Z1652,Z1652⟩,⟨Z2753,(R (R Z7340 u13 13) u77 77),Z2753,Z2753⟩⟩,⟨⟨Z175,Z3833,Z175,Z175⟩,⟨(R u21 Z1164 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6840,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7647,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u27 Z518 27),Z4054,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1394,(R Z5066 u112 112),Z1394,Z1394⟩,⟨Z2163,Z6996,Z2163,Z2163⟩,⟨Z3180,Z7817,Z3180,Z3180⟩⟩,⟨⟨Z757,(R Z4442 u112 112),Z757,Z757⟩,⟨Z1540,(R Z5189 u56 56),Z1540,Z1540⟩,⟨Z2407,Z7170,Z2407,Z2407⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4714 u56 56),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1726,Z6719,Z1726,Z1726⟩,⟨Z2794,(R (R Z7367 u13 13) u77 77),Z2794,Z2794⟩⟩,⟨⟨(R Z294 u72 72),Z3874,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1201,(R (R Z4825 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1941 101),(R (R Z6880 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2954 57),Z7694,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z576,Z4128,Z576,Z576⟩,⟨(R u91 Z1426 91),Z5093,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2252 108),Z7030,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3234 u59 59)⟩,⟨⟨Z787,(R Z4498 u56 56),Z787,Z787⟩,⟨(R u27 Z1559 27),Z5417,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u46 Z2450 46),(R (R Z7198 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3742,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1095,(R (R Z4750 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1791,Z6754,Z1791,Z1791⟩,⟨(R Z2827 u56 56),Z7424,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3988 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1245,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1245,Z1245⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6906,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7740,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R u108 Z607 108),Z4202,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1501,Z5128,Z1501,Z1501⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z7065 u13 13) u77 77),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3265⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4548,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u91 Z1597 91),Z5463,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z7256,Z2573,Z2573⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,(R (R Z4766 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z1844 u44 44) u52 52),Z6781,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2887,Z7465,Z2887,Z2887⟩⟩,⟨⟨Z495,(R (R Z4020 u8 8) u72 72),Z495,Z495⟩,⟨(R u82 Z1350 82),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u121 Z2109 121),Z6934,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3137 121),Z7773,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z708,(R Z4354 u56 56),Z708,Z708⟩,⟨Z1517,Z5162,Z1517,Z1517⟩,⟨(R u46 Z2348 46),Z7135,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3299⟩,⟨⟨(R u82 Z922 82),Z4602,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1632,(R Z5552 u112 112),Z1632,Z1632⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7287 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),(R (R Z4660 u56 56) u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1656,Z5751,Z1656,Z1656⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7348 u13 13) u77 77),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z189 u72 72),Z3841,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1181,(R (R Z4802 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1893 101),Z6846,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2939 121),Z7652,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4078,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),Z5072,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7000,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z3195,Z7846,Z3195,Z3195⟩⟩,⟨⟨Z768,(R Z4454 u56 56),Z768,Z768⟩,⟨Z1544,Z5317,Z1544,Z1544⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z7176 u13 13) u77 77),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1016 82),Z4726,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1737 u38 38),Z6726,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2798,(R (R Z7374 u13 13) u77 77),Z2798,Z2798⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨Z1212,(R (R (R Z4831 u8 8) u72 72) u112 112),Z1212,Z1212⟩,⟨(R u37 Z1961 37),(R (R Z6885 u13 13) u77 77),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2974 121),Z7702,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4146,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1430 91),Z5099,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2259 108),Z7035,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3245⟩,⟨⟨Z796,Z4512,Z796,Z796⟩,⟨(R u27 Z1566 27),(R Z5427 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z7230,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1103 21),(R (R Z4754 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1812 u103 103),Z6761,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2833,Z7444,Z2833,Z2833⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z3995 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1251 u72 72),(R (R (R Z4861 u8 8) u72 72) u112 112),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2058 u103 103) u112 112),Z6915,(R (R Z2058 u103 103) u112 112),(R (R Z2058 u103 103) u112 112)⟩,⟨(R u108 Z3090 108),Z7746,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4242,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1505,Z5135,Z1505,Z1505⟩,⟨(R u101 Z2313 101),Z7108,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3271⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4558,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1614,(R (R Z5490 u56 56) u112 112),Z1614,Z1614⟩,⟨(R u82 Z2585 82),Z7262,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R (R (R Z4777 u8 8) u72 72) u112 112),Z1141,Z1141⟩,⟨(R u108 Z1849 108),(R (R Z6789 u52 52) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2894,Z7480,Z2894,Z2894⟩⟩,⟨⟨Z499,(R (R Z4026 u8 8) u72 72),Z499,Z499⟩,⟨(R Z1356 u89 89),(R (R (R Z4888 u8 8) u72 72) u112 112),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u46 Z2124 46),Z6941,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z3144 121),Z7789,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z718 u77 77),Z4382,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1526,Z5170,Z1526,Z1526⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7141 u52 52) u116 116),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3308⟩,⟨⟨(R u82 Z926 82),Z4616,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1640,Z5596,Z1640,Z1640⟩,⟨(R u37 Z2703 37),Z7291,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R Z4668 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5849 u56 56) u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2780,(R (R Z7354 u13 13) u77 77),Z2780,Z2780⟩⟩,⟨⟨(R Z193 u72 72),Z3860,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1193,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1902 101),(R (R Z6859 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2946,Z7662,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z554 91),(R Z4094 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),(R Z5081 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2201 108),Z7008,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z773 u77 77),Z4464,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1548,(R Z5336 u56 56),Z1548,Z1548⟩,⟨(R Z2434 u103 103),(R (R Z7183 u13 13) u77 77),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1027 82),(R (R Z4733 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1761,Z6730,Z1761,Z1761⟩,⟨Z2802,(R (R Z7389 u13 13) u77 77),Z2802,Z2802⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3891,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1229,(R (R Z4840 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u37 Z1971 37),Z6896,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2978 121),Z7725,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4162 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1470 u13 13) u25 25),(R Z5111 u56 56),(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R u108 Z2269 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3252⟩,⟨⟨(R Z803 u8 8),(R Z4526 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),(R Z5439 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z7236,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3433⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z1110,(R (R Z4758 u8 8) u72 72),Z1110,Z1110⟩,⟨(R Z1817 u103 103),(R (R Z6769 u13 13) u77 77),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2841,Z7450,Z2841,Z2841⟩⟩,⟨⟨Z480,(R (R Z4002 u8 8) u72 72),Z480,Z480⟩,⟨Z1323,(R (R Z4867 u8 8) u72 72),Z1323,Z1323⟩,⟨(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R Z6921 u13 13) u77 77),(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R (R Z2062 u72 72) u103 103) u112 112)⟩,⟨Z3105,Z7761,Z3105,Z3105⟩⟩,⟨⟨(R u46 Z684 46),Z4278,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1509,(R Z5144 u56 56),Z1509,Z1509⟩,⟨(R u46 Z2332 46),Z7118,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3280⟩,⟨⟨(R u82 Z910 82),(R Z4574 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1622,(R Z5503 u56 56),Z1622,Z1622⟩,⟨Z2594,(R (R Z7268 u52 52) u116 116),Z2594,Z2594⟩,Z3519⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨(R u21 Z1150 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1857,Z6820,Z1857,Z1857⟩,⟨Z2901,(R (R Z7484 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨Z506,(R (R (R Z4035 u8 8) u56 56) u72 72),Z506,Z506⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4901 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u46 Z2136 46),Z6973,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨Z3158,Z7794,Z3158,Z3158⟩⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R Z4396 u112 112),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1530,(R Z5175 u112 112),Z1530,Z1530⟩,⟨Z2388,Z7151,Z2388,Z2388⟩,(R Z3314 u112 112)⟩,⟨⟨(R u82 Z930 82),(R Z4624 u112 112),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1644,(R (R Z5634 u56 56) u112 112),Z1644,Z1644⟩,⟨(R u37 Z2714 37),(R (R (R (R Z7303 u13 13) u52 52) u77 77) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z4688,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5869 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2790,(R (R Z7360 u13 13) u77 77),Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3864,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),(R (R Z4814 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1934 101),Z6876,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2950 57),(R (R Z7682 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z560,Z4114,Z560,Z560⟩,⟨(R u91 Z1422 91),Z5089,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2211,Z7015,Z2211,Z2211⟩,(R Z3210 u110 110)⟩,⟨⟨Z778,Z4474,Z778,Z778⟩,⟨Z1552,(R (R Z5399 u56 56) u112 112),Z1552,Z1552⟩,⟨Z2443,(R (R Z7187 u13 13) u77 77),Z2443,Z2443⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1044 21),(R (R (R Z4744 u8 8) u72 72) u112 112),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1773,Z6745,Z1773,Z1773⟩,⟨Z2806,(R (R (R (R Z7393 u13 13) u52 52) u77 77) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3980 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1236,(R (R Z4847 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2011,Z6900,Z2011,Z2011⟩,⟨(R u121 Z2982 121),Z7736,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z602,Z4180,Z602,Z602⟩,⟨(R (R Z1496 u77 77) u89 89),(R Z5123 u56 56),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z7058 u13 13) u77 77),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R Z3260 u123 123)⟩,⟨⟨Z815,(R Z4538 u56 56),Z815,Z815⟩,⟨(R u91 Z1590 91),(R Z5457 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,Z7249,Z2547,Z2547⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3776,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1133 82),(R (R Z4762 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1825,(R (R (R (R Z6775 u13 13) u52 52) u77 77) u116 116),Z1825,Z1825⟩,⟨(R Z2855 u103 103),(R (R Z7457 u52 52) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z486,(R (R Z4010 u8 8) u72 72),Z486,Z486⟩,⟨(R u82 Z1344 82),(R (R Z4880 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u121 Z2096 121),(R (R Z6927 u13 13) u77 77),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3117 57),(R (R Z7765 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z688,Z4310,Z688,Z688⟩,⟨Z1513,(R Z5153 u56 56),Z1513,Z1513⟩,⟨(R u46 Z2339 46),Z7129,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3292⟩,⟨⟨(R u82 Z916 82),Z4588,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1628,Z5507,Z1628,Z1628⟩,⟨Z2632,(R (R Z7283 u52 52) u116 116),Z2632,Z2632⟩,Z3546⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3822,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,(R (R (R Z4792 u8 8) u72 72) u112 112),Z1158,Z1158⟩,⟨(R u37 Z1878 37),Z6829,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2910 u116 116),(R (R Z7639 u52 52) u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z510,(R (R Z4042 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1387 91),(R Z4962 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2152,Z6983,Z2152,Z2152⟩,⟨Z3173,Z7811,Z3173,Z3173⟩⟩,⟨⟨Z732,Z4426,Z732,Z732⟩,⟨Z1536,Z5181,Z1536,Z1536⟩,⟨Z2401,Z7166,Z2401,Z2401⟩,Z3322⟩,⟨⟨(R u82 Z934 82),Z4644,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1648,(R (R Z5734 u56 56) u112 112),Z1648,Z1648⟩,⟨(R u101 Z2732 101),(R (R Z7334 u13 13) u77 77),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35042 ok35042)
