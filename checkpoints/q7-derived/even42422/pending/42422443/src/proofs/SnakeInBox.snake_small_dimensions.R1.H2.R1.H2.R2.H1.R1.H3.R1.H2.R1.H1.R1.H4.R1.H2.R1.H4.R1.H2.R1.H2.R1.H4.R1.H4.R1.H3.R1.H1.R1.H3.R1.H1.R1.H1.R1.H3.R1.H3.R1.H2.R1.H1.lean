import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539303) (lf 14764703824) (lf 57349)) (node (lf 1071953480082833550) (lf 963857187447488540) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893165199) (lf 135800693030948) (lf 13893165199) (lf 13893165199)) (node (lf 132507192107241) (lf 8191048001141289992206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29139004497941) (lf 123158389325852) (lf 1071978764487606340) (lf 29139004497941)) (node (lf 8120639541) (lf 1144037459110920220) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 16577708126) (lf 16846135515) (lf 16846135515)) (node (lf 9445854497302812360888) (lf 8707908115977032499214) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 878307492533633076) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9298023799943902789678) (lf 4362592287) (lf 4362592287)) (node (lf 6510321697) (lf 738671712144752660) (lf 6510321697) (lf 6510321697)) (node (lf 9445881518900173848766) (lf 10335420442) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517413499043) (lf 1144030866671910996) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044231) (lf 1080980472223924296) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175145191) (lf 891809492638416944) (lf 16175145191) (lf 16175145191)) (node (lf 3440943) (lf 9445732852826087604256) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 130857722298476) (lf 4630683653)) (node (lf 16174686381) (lf 810743593928343580) (lf 16174686381) (lf 16174686381)) (node (lf 6241820693) (lf 129754385711212) (lf 6241820693) (lf 6241820693)) (node (lf 2023669) (lf 738668408778031118) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 954870333990141982) (lf 8781713137456840015942) (lf 1237015)) (node (lf 105016045559963) (lf 1080973872335487006) (lf 105016045559963) (lf 105016045559963)) (node (lf 105181121531399715726917660) (lf 1112497972228702268) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846119099) (lf 8707601874500905631764) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421577519247) (lf 1008913531397734458) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 9297996781644673400884) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 792718206208180250) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002337) (lf 1071941381092147226) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11879637157) (lf 1117015865977405536) (lf 11879637157) (lf 11879637157)) (node (lf 15638012103) (lf 8265105231896812109908) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 9395896388) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 8560081973902582349860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13423018118) (lf 878288798956634136) (lf 8191345257408394657840) (lf 13423018118)) (node (lf 101716973625493) (lf 1008908577555300380) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 135799618699284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 792711604306575374) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428900450345598996) (lf 954870334929666092) (lf 8707863122861712195676) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 1080969475228434476) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 1112510067527876678) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067049149) (lf 81369229721620) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830175) (lf 1035935129564659776) (lf 6509830175) (lf 6509830175)) (node (lf 106115557171361) (lf 1080969476167958586) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081079461) (lf 891800696545394720) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303419248833) (lf 108862389141536) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 59927477755949) (lf 1117019164512288870) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 9372081013107238862932) (lf 1794255) (lf 1794255)) (node (lf 139104396091621) (lf 127552744915024) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227975) (lf 8707854084876131860516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 927837191354310794) (lf 107212987154460) (lf 8191246184813662093372) (lf 927837191354310794)) (node (lf 1564857) (lf 131954817695772) (lf 1564857) (lf 1564857)) (node (lf 8120967253) (lf 12013830180) (lf 8120967253) (lf 8120967253)) (node (lf 16443547829) (lf 1044913185855406094) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983952621706) (lf 954870335063883822) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 139101174472891) (lf 9298167914032467279916) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 720654015100354574) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872510601273245884) (lf 8781713109969049321492) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1008911880453079192) (lf 131954818703432) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630403) (lf 1080980471687053376) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 1044925282899525668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 1062937480237973536) (lf 3326229) (lf 3326229))) (node (node (lf 1062952877763625100) (lf 954846689523630104) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611405) (lf 1080990369707769956) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1153051256375214188) (lf 1957999) (lf 1957999)) (node (lf 3178845) (lf 120958896275516) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286739) (lf 3195245) (lf 15972810832) (lf 286739)) (node (lf 1450033) (lf 783720896249823260) (lf 1450033) (lf 1450033)) (node (lf 1071978770998018190) (lf 135801498337328) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192074417) (lf 6936696425724523053070) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83417800140907063963435012) (lf 16107266076) (lf 1044943972181082182) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 136355548954652) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 15973376110) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 693635711844433940) (lf 2056315) (lf 2056315))) (node (node (lf 86440483642843358226989070) (lf 1008905281906409524) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341883) (lf 8265096203806836424750) (lf 8523341883) (lf 8523341883)) (node (lf 8657838161) (lf 81373256253460) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841377) (lf 792718201376342042) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125906229502117) (lf 1026938375871692886) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 8486466154184659615816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 1044931879969292336) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424565) (lf 11006410788) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3375485) (lf 999895880608284720) (lf 1237127)) (node (lf 434227) (lf 1135002771930857500) (lf 434227) (lf 434227)) (node (lf 134705007206549) (lf 806225706689396750) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007219) (lf 8560027918612425900046) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 1026927928028200990) (lf 1062970465587003472) (lf 10268893331)) (node (lf 855787295844221082) (lf 9298167906335885885470) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218715) (lf 16576544836) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492541) (lf 120956211920916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122608365592719) (lf 131954483085370) (lf 122608365592719) (lf 122608365592719)) (node (lf 96716463925156082222497824) (lf 9298023803242437673012) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15504007331) (lf 84671791235098) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969537) (lf 6493992592248802672672) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12416589989) (lf 1144037463741677664) (lf 12416589989) (lf 12416589989)) (node (lf 876621) (lf 1080987070099095636) (lf 876621) (lf 876621)) (node (lf 16846282987) (lf 129751768203332) (lf 16846282987) (lf 16846282987)) (node (lf 3375425) (lf 990882084149559332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171595) (lf 878304192119652376) (lf 8560289146082511536176) (lf 1171595)) (node (lf 134702322458773) (lf 1135009369000722460) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1062947928283119636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 8191147080333092323342) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 1026927928967725100) (lf 9445777921807710224476) (lf 10805780629)) (node (lf 35738221977645) (lf 7822320301741961707564) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 1112518863621029958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653533) (lf 8117459186528457113620) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830173) (lf 1116999922857476160) (lf 6509830173) (lf 6509830173)) (node (lf 141300197728417) (lf 1080980471284400186) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099005867797004452) (lf 1044923083876270112) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 9482770506746634698944) (lf 127554087092256) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 130304007577765) (lf 136355549569144) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 1080989269256601686) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 999920072951316572) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195211) (lf 103365904662576) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5436219407) (lf 98965375057948) (lf 8560280145480326545468) (lf 5436219407)) (node (lf 1564851) (lf 1008922871206674460) (lf 1564851) (lf 1564851)) (node (lf 8120967241) (lf 891811143516471332) (lf 8120967241) (lf 8120967241)) (node (lf 1040503) (lf 8191246159524894654478) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477275) (lf 1026916381881040942) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472885) (lf 9150611975841031946284) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338141) (lf 846754804666957838) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634616894) (lf 720660607338283034) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11208532131) (lf 963886881576763476) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904130) (lf 9298167925027583557696) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 11812306992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195163) (lf 8707755003485306273824) (lf 3195163) (lf 3195163))) (node (node (lf 61026184060943) (lf 7896107267041817853976) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465223) (lf 1135039062928752742) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 81373390077966) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3293533) (lf 130854501072956) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204363) (lf 3260783) (lf 129757136912476) (lf 1204363)) (node (lf 4362477613) (lf 900814488306286620) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 135802974732358) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347121) (lf 8117288046444081840142) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516071190675) (lf 138547794247708) (lf 8560280150977884684358) (lf 99516071190675)) (node (lf 1581241) (lf 1144050653250650140) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 891811144321777712) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 8117288049742616723476) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 131954483036212) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575611) (lf 9150593962542034059310) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 999880490532716564) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023611969) (lf 8707655920994969059354) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1368227) (lf 1135024766928781398) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1080987069293789256) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 103363488809020) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359031) (lf 127554355527716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 891809488611885104) (lf 11208351879)) (node (lf 1466531) (lf 954862082686615580) (lf 1466531) (lf 1466531)) (node (lf 134154714497172) (lf 891811142040076302) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056419) (lf 9530015758) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 1135014319085289502) (lf 1062971565098647632) (lf 10671546515)) (node (lf 1126004372998078618) (lf 7084360466799689891884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927827197329612) (lf 127555362160708) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 114852675792889672658288700) (lf 7305703368091958116372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104910) (lf 1144021520219095098) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228421268019740704) (lf 8412670159695316156468) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 59930430971941) (lf 1062934183850901530) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751857) (lf 8117306070738196004896) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1908901) (lf 131956697751652) (lf 1908901) (lf 1908901)) (node (lf 876635) (lf 1080989269122383956) (lf 876635) (lf 876635)) (node (lf 13429788191944845590604) (lf 990900779068653638) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 8117459195324550135844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112161729912970) (lf 963877532842246168) (lf 8781695110963702595632) (lf 112161729912970)) (node (lf 9002839869819446395028) (lf 131954280759324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167513) (lf 12013797408) (lf 5839167513) (lf 5839167513)) (node (lf 16980582645) (lf 846754799835119630) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278484) (lf 1135001673426501676) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311917) (lf 1080973873275011116) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025162911) (lf 129754385449040) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527037) (lf 1044916484390387732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 1117024661466447930) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616135) (lf 11007000612) (lf 61029942616135) (lf 61029942616135)) (node (lf 3514795) (lf 792721500716531744) (lf 3514795) (lf 3514795))) (node (node (lf 103915460010125) (lf 139654084452478) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226382986) (lf 1080989269927690336) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 130307497500845) (lf 1153042460282191964) (lf 130307497500845) (lf 130307497500845)) (node (lf 3178833) (lf 122057602613296) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134659219) (lf 105562444922908) (lf 1071965570347876420) (lf 10134659219)) (node (lf 1564823) (lf 1117009263874179100) (lf 1564823) (lf 1564823)) (node (lf 12691792315561036808216) (lf 1466436) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2089207) (lf 990869989521752078) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569883) (lf 1116988374428614702) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697964) (lf 1144046258291195948) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338129) (lf 990869992743075854) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887615) (lf 738675006653104154) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 1026937269984591883) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 1080990367291850816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273498697) (lf 1146960) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391773) (lf 999887084515360800) (lf 3391773) (lf 3391773))) (node (node (lf 131403519221927) (lf 8265096191712208519192) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 98415821291534) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 8117234003248553295886) (lf 132507192058031) (lf 132507192058031)) (node (lf 3277151) (lf 14764703812) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 129757271130206) (lf 1597587)) (node (lf 12953460911) (lf 131952938418204) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 122057804316766) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 8781370833098833657870) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 116558434312338) (lf 878300893987373086) (lf 8707863110767084290118) (lf 116558434312338)) (node (lf 2039993) (lf 9371720695450234617886) (lf 2039993) (lf 2039993)) (node (lf 68725987057693) (lf 1112516663121346608) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816747) (lf 738671707312914452) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326807) (lf 878307492936286266) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325103) (lf 1144046258425413678) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095008) (lf 1153002877863591956) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926620958785) (lf 990876586591518746) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11745419427) (lf 1035951072684589152) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 1080990367828721736) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063176) (lf 1062952875548573756) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506487) (lf 7305703376888051138596) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1253511) (lf 3539327) (lf 990888681219424304) (lf 1253511)) (node (lf 93091568025198314593337380) (lf 1135006070465789980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054855) (lf 806234503185203220) (lf 6376054855) (lf 6376054855)) (node (lf 1859763) (lf 122055320911886) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 837764098019508268) (lf 1071984262045827152) (lf 14429642887)) (node (lf 35738222026781) (lf 7084387488397454164012) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232471756) (lf 140749501890628) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224768221) (lf 8707655917696434176020) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 18144022470681) (lf 1008911878976176192) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744829) (lf 9298167918430513791028) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307766132963) (lf 10738565152) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224686273) (lf 8781388857392947822624) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1044936280432230564) (lf 1135032463510175844) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1794253) (lf 1117024663211278420) (lf 1794253) (lf 1794253)) (node (lf 110016824868412175078228012) (lf 1071965572361470022) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3260741) (lf 999889283538616356) (lf 3260741) (lf 3260741)))) (node (node (node (lf 113811198697607) (lf 131954482806808) (lf 1044938474622844988) (lf 113811198697607)) (node (lf 516119) (lf 954873077803057180) (lf 516119) (lf 516119)) (node (lf 8120885321) (lf 1112497970349654048) (lf 8120885321) (lf 8120885321)) (node (lf 16980549861) (lf 891790796243107854) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957988797898440714) (lf 878304193596047406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 8265105209906579554348) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 1153057309192093790) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131196) (lf 8560280123490093989908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105563922088088) (lf 1026930675532202056) (lf 105563922088088) (lf 105563922088088)) (node (lf 9445602264933327044768) (lf 8265042170506912530496) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608643271) (lf 891802895568650276) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490065) (lf 846764695439769632) (lf 3490065) (lf 3490065))) (node (node (lf 846773498580074636) (lf 1144050657881211000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7315529805) (lf 1144046261780856928) (lf 7315529805) (lf 7315529805)) (node (lf 8855504637150434525356) (lf 1153043559793819742) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3293521) (lf 140749300564016) (lf 3293521) (lf 3293521)))) (node (node (node (lf 14161207443) (lf 116557561364508) (lf 129749620490308) (lf 14161207443)) (node (lf 2023575) (lf 1144031961552699420) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 2023504) (lf 6241869851) (lf 6241869851)) (node (lf 8658034793) (lf 8707854072781503954958) (lf 8658034793) (lf 8658034793))) (node (node (lf 51131384569877) (lf 1144021519413788718) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898681516) (lf 8264952088618760306734) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 53332689952801) (lf 1071934786035892238) (lf 53332689952801) (lf 53332689952801)) (node (lf 140203773386943) (lf 96767358402586) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10773348927599370608644) (lf 131955624009812) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98530627489893313900199942) (lf 9298276011418640646208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843598311496) (lf 15838838892) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3195173) (lf 8191345248612301635616) (lf 3195173) (lf 3195173))) (node (node (lf 131403384938639) (lf 1080981568514342936) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 98416626597914) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 6936669404126758780942) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3359079) (lf 15972810820) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 14898937936) (lf 90117)) (node (lf 1071961176731410574) (lf 1008893184392282140) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040845519) (lf 1466508) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363565) (lf 6051252710184853962766) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46731190542357) (lf 125353654517788) (lf 1153049056546455620) (lf 46731190542357)) (node (lf 4362543129) (lf 131956696973340) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 15570722920) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 8781695092272004923406) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18144022454287) (lf 900827139937992756) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523358271) (lf 9371810776238875213870) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 9933258772) (lf 70925010313297) (lf 70925010313297)) (node (lf 9408965512754617893054) (lf 122056126218266) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12148121765) (lf 1008923970718318603) (lf 12148121765) (lf 12148121765)) (node (lf 7896134315035445444742) (lf 9150539933640156676168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 96766419140656) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 8707908125872637149216) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 891809487940780080) (lf 4630814725)) (node (lf 132504104607917) (lf 837765192095219740) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704818709) (lf 135805524869228) (lf 5704818709) (lf 5704818709)) (node (lf 2056437) (lf 7305649321597894688782) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 963877533244899358) (lf 9445795924111591833670) (lf 2080579607)) (node (lf 138001528627387) (lf 8265096195010743402526) (lf 138001528627387) (lf 138001528627387)) (node (lf 105181121517887267174711324) (lf 108863664209988) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9372081034554964132026) (lf 96766955749396) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031887) (lf 1026922978950807610) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 8265006135112823734324) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 846761401736724506) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002305) (lf 8707854079378573721626) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368229) (lf 1135030260728823904) (lf 1368229) (lf 1368229)) (node (lf 15570903238) (lf 1080981572540874836) (lf 15570903238) (lf 15570903238)) (node (lf 15906726115) (lf 120955675050052) (lf 15906726115) (lf 15906726115)) (node (lf 3506491) (lf 8707655926492527198244) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122891) (lf 878296495538143256) (lf 8560280138883256778800) (lf 122891)) (node (lf 103915996881045) (lf 1026922976333217820) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 135799618797588) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 7305703364793423233038) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520954929301) (lf 1008900883859898412) (lf 9445732885811436437596) (lf 88520954929301)) (node (lf 33539064438813) (lf 9150449846254446313516) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 1044943977214443590) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 990873288056537108) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214830105) (lf 131954281373760) (lf 2214830105) (lf 2214830105)) (node (lf 141300197728441) (lf 9298023806540972556346) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008067021611234) (lf 87970326118432) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9482770506747171700960) (lf 10738073632) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 59927477723173) (lf 1135033563021803622) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925327) (lf 1080987070233313366) (lf 1925327) (lf 1925327)) (node (lf 132507057823949) (lf 129751768203344) (lf 132507057823949) (lf 132507057823949)) (node (lf 3260743) (lf 8781641061171104284708) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7600842271574514024582) (lf 94567328481308) (lf 8707755018878469062716) (lf 7600842271574514024582)) (node (lf 1515687) (lf 1117002666804314140) (lf 1515687) (lf 1515687)) (node (lf 6510256153) (lf 806241101328810020) (lf 6510256153) (lf 6510256153)) (node (lf 16443416757) (lf 1062927584633323534) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983751221386) (lf 963877534318641198) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399665325) (lf 9371954890327439704108) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 738668413609869326) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 6051252716781923729434) (lf 2089087) (lf 2089087))) (node (node (lf 123158188531864) (lf 1117002671837872200) (lf 123158188531864) (lf 123158188531864)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394310) (lf 1062939681409040420) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408153) (lf 8117459193125526880288) (lf 3408153) (lf 3408153))) (node (node (lf 8707709976289488437388) (lf 1008889885857382424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832738445) (lf 1117024664285020260) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324327) (lf 1153052355886841966) (lf 69826438324327) (lf 69826438324327)) (node (lf 3195229) (lf 122058407919676) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 17180917840) (lf 1138823)) (node (lf 35737416622125) (lf 810742494416699420) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 135802303643708) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363505) (lf 720654010268516366) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980732527781374738436) (lf 16107724828) (lf 1062958370958999622) (lf 83418980732527781374738436)) (node (lf 1515701) (lf 138554572242972) (lf 1515701) (lf 1515701)) (node (lf 14698569883) (lf 17181335680) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 8117261028144852451348) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572614550798358) (lf 1008913530995081268) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 1080980470479093806) (lf 4228243487) (lf 4228243487)) (node (lf 6510223393) (lf 891794099475628052) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841345) (lf 7305703371390492999706) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1026919682631049378) (lf 131955757334539) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 1080981571735568456) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 1062946278478807088) (lf 16175145189) (lf 16175145189)) (node (lf 3473717) (lf 11006509092) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1044931877553078320) (lf 1368199)) (node (lf 483379) (lf 837768490630152220) (lf 483379) (lf 483379)) (node (lf 134155184283858) (lf 806234502782550030) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056439) (lf 8707601871202370748430) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 1035935127282958366) (lf 1071977664975962192) (lf 10671562903)) (node (lf 1126004373065261234) (lf 1135039058096914462) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 120958292295748) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 129752305074196) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7010483411371519295630) (lf 1116999922454822970) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788228421268288241712) (lf 7822320306140008218676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8634112179769926238370) (lf 990876589812842522) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358904033) (lf 738678304382681120) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1450149) (lf 1035953267949748324) (lf 1450149) (lf 1450149)) (node (lf 745551) (lf 9150593983432754987092) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 130851279847492) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 1062939679261229092) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1269899) (lf 878307490654584856) (lf 8707863098672456384560) (lf 1269899)) (node (lf 6936804533563976614036) (lf 1144016568389681180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272597) (lf 1112518860265586708) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 8560081961807954444302) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715631349909) (lf 1035935128222482476) (lf 8781713149551467921500) (lf 101715631349909)) (node (lf 35738221977629) (lf 8265042159511796252716) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424395685918) (lf 135804450734160) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224653501) (lf 8707754996888236507156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362346521) (lf 1135012668542779456) (lf 4362346521) (lf 4362346521)) (node (lf 106115288670369) (lf 1080987068354265146) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260004) (lf 1062937482385784864) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770504547611443392) (lf 129753110380576) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 103915728511117) (lf 138554572365948) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 1117024663345496150) (lf 1925339) (lf 1925339)) (node (lf 132507057627309) (lf 1044956069225103452) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244363) (lf 11811717168) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5436219425) (lf 107214463729692) (lf 108857020432452) (lf 5436219425)) (node (lf 1466535) (lf 1026937269984591900) (lf 1466535) (lf 1466535)) (node (lf 6510157849) (lf 1153019921904435236) (lf 6510157849) (lf 6510157849)) (node (lf 974951) (lf 8707754993589701623822) (lf 974951) (lf 974951))) (node (node (lf 51129505521691) (lf 1026927929101942830) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472877) (lf 9150620983040286703660) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051153) (lf 78074721370126) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457101795695841518534718) (lf 720660608143589402) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15235063971) (lf 1008922871206674443) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 9371954901322555981888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 12617613372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244315) (lf 8781541979780278698016) (lf 3244315) (lf 3244315))) (node (node (lf 11142112670088899641358) (lf 8265042148516679974936) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6376005711) (lf 1135043461646352504) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 6936642382528994508814) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3342685) (lf 140750105870396) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 130856648556636) (lf 1335435)) (node (lf 1369129474381430828) (lf 954857684640038940) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698586323) (lf 12013633616) (lf 14698586323) (lf 14698586323)) (node (lf 141303419314353) (lf 8191075022739054264334) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117110136283283) (lf 139651063988252) (lf 8707854103567829532742) (lf 117110136283283)) (node (lf 12953526425) (lf 1144052852273938460) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057755) (lf 1112497971423395888) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 8707583860102396117012) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282395) (lf 1116999922052169780) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 9298167915131978907694) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 1044916486806503444) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889590881) (lf 846761396904886298) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1433767) (lf 1144031966183538774) (lf 1433767) (lf 1433767)) (node (lf 5436416071) (lf 9150593976835685220424) (lf 5436416071) (lf 5436416071)) (node (lf 16712081641) (lf 891816089708183612) (lf 16712081641) (lf 16712081641)) (node (lf 3408183) (lf 129753378816036) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 8117459201921619902512) (lf 13355835527)) (node (lf 1466515) (lf 963869282075574300) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364884) (lf 990890333842407438) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056403) (lf 108861181181966) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 1144021518340046878) (lf 1071978764487606352) (lf 14429642899)) (node (lf 1548349) (lf 8264952087519248678956) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 135805256138820) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852565098911132447113276) (lf 792714903646765076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8191210140627843072142) (lf 900827140743299136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228420168508112928) (lf 1080980470881746996) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 57731139018789) (lf 1071941383105658906) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224751841) (lf 8191093047033168429088) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1515697) (lf 1117018061242564708) (lf 1515697) (lf 1515697)) (node (lf 99740291233317385855844362) (lf 9298185950421209350228) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 13429788191944845590572) (lf 999907978323411014) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178821) (lf 8560181053094384680996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171471) (lf 1008889888743620632) (lf 8781713125362212110384) (lf 1171471)) (node (lf 9002857884217955877012) (lf 1116998268757737500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510272585) (lf 16577200160) (lf 6510272585) (lf 6510272585)) (node (lf 16712114405) (lf 7305757407988951777294) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 8265096202707324796972) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 135805658841168) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664395965) (lf 1062930883168305172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863954585) (lf 954873085252239432) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545776) (lf 1135039059975962682) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798886) (lf 792723703766319140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 8117360113933724549152) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884133) (lf 1135043454868357240) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 9298185957018279116896) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1044957168736731230) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211601) (lf 127555160834096) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10403094675) (lf 107215269134364) (lf 1153030364848504900) (lf 10403094675)) (node (lf 2023615) (lf 1135023662652096540) (lf 2023615) (lf 2023615)) (node (lf 12691900407449651839000) (lf 2023492) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2023655) (lf 1044913185855504398) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477269) (lf 1116999921649516590) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135012671898730676) (lf 9298276000423524368428) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8657838175) (lf 999877191997833230) (lf 8657838175) (lf 8657838175)) (node (lf 141304358756543) (lf 8117306067439661121562) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894341157) (lf 1026937272601968724) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1117024661869101120) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 14765097052) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490077) (lf 1044923081460154400) (lf 3490077) (lf 3490077))) (node (node (lf 105015240155279) (lf 8412670144302153367576) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 135799216635918) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 8559955861018387841038) (lf 140203907735759) (lf 140203907735759)) (node (lf 3318163) (lf 14898937924) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597603) (lf 3375481) (lf 130856782774366) (lf 1597603)) (node (lf 16174686383) (lf 1116987273641295900) (lf 16174686383) (lf 16174686383)) (node (lf 8043744303020015894674) (lf 135804585345118) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837104) (lf 90169483231246) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 954862087250813074) (lf 878304192522305566) (lf 8781650087062056714310) (lf 954862087250813074)) (node (lf 16711622809) (lf 1080962877219045406) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 1071955129416925232) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 738671708118220820) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282383) (lf 900827140340645946) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 7084387492795500675124) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 720660612170121242) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14167680482238421467232) (lf 999883785980477466) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 15503515811) (lf 131956428857440) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874309) (lf 1117024662405972040) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1071960074803331132) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 792723699739787300) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13490135175) (lf 3309953) (lf 999895880608383024) (lf 13490135175)) (node (lf 93091568025198314593337364) (lf 864793387331960860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 1112479277846396948) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 127552879132686) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 878304193461829676) (lf 1153049056546455632) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 1080966176693501996) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 108863664291910) (lf 1826911) (lf 1826911)) (node (lf 141304224768189) (lf 8781442893991406600212) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 2214846493) (lf 1008913531800387648) (lf 2214846493) (lf 2214846493)) (node (lf 106115691323553) (lf 9298185932829023305780) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497681061) (lf 792721504743063584) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224555201) (lf 96767761055776) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1417261) (lf 1144039659006836836) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 1135039061720793172) (lf 1925325) (lf 1925325)) (node (lf 13429788191944442740780) (lf 1153030365654286406) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3293509) (lf 1044925280483409956) (lf 3293509) (lf 3293509)))) (node (node (node (lf 783713206178758790) (lf 1116999920173121560) (lf 1153024867290349628) (lf 783713206178758790)) (node (lf 319511) (lf 1008916274136809500) (lf 319511) (lf 319511)) (node (lf 5839069209) (lf 98417028759584) (lf 5839069209) (lf 5839069209)) (node (lf 16980549845) (lf 78070694838286) (lf 16980549845) (lf 16980549845))) (node (node (lf 120407194820755) (lf 864786795295408174) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570745373) (lf 9371909854331165917228) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194702) (lf 1112518865902731368) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345000124) (lf 8707854076080038838292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123156108132504) (lf 1026930679290298440) (lf 123156108132504) (lf 123156108132504)) (node (lf 9445602263833815416992) (lf 1080973874617188416) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777095) (lf 90169349373988) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 7305757417884556427296) (lf 3178773) (lf 3178773))) (node (node (lf 1062952877965025444) (lf 1144052853146370172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241755205) (lf 9298276029010826690656) (lf 6241755205) (lf 6241755205)) (node (lf 9298240007368015970476) (lf 1062977064804384872) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3211609) (lf 12617023548) (lf 3211609) (lf 3211609)))) (node (node (node (lf 14161240211) (lf 116561319460892) (lf 999920069864292420) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 1026943867054456860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 14765416540) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943288) (lf 8781641049076476379150) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 837768496066019380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 1080962878292787246) (lf 1564735) (lf 1564735)) (node (lf 70925010329633) (lf 1152999579328708622) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106334) (lf 103364428267546) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11611185315) (lf 1117009268907638868) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 7896161336625625464904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843598295112) (lf 15973056622) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3309861) (lf 8707854082677108604960) (lf 3309861) (lf 3309861))) (node (node (lf 131404458745999) (lf 9150548914451132366872) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 135800021942298) (lf 7449731087) (lf 7449731087)) (node (lf 8855513644349823500462) (lf 7305604285601620901902) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408231) (lf 13288210502) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 15570108496) (lf 155653)) (node (lf 8781505959783715618958) (lf 1026907583170199580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 2023564) (lf 14966972559) (lf 14966972559)) (node (lf 132507192107185) (lf 87970459942926) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 125357412614172) (lf 990900775847329862) (lf 46732801155093)) (node (lf 8120705081) (lf 1135032458745249820) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 15839158380) (lf 14967070931) (lf 14967070931)) (node (lf 1121531563521933496) (lf 8781713106670514438158) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52229017165851) (lf 954870335466537012) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341807) (lf 7822320302841473335342) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 792714907673296916) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105473) (lf 129752707727386) (lf 2105473) (lf 2105473))) (node (node (lf 15369347237) (lf 1008923977362178134) (lf 15369347237) (lf 15369347237)) (node (lf 8486430125394151096454) (lf 9298113886230101524552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 990888684440748080) (lf 16712016103) (lf 16712016103)) (node (lf 3375413) (lf 96768029491236) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 96762392510512) (lf 4764852231)) (node (lf 16174817457) (lf 954858784151683100) (lf 16174817457) (lf 16174817457)) (node (lf 51132995510293) (lf 135805659086958) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 738668409583337486) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 1008913529518686238) (lf 999920069864292432) (lf 5838675991)) (node (lf 138001394393243) (lf 8412670147600688250910) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121531399715324264476) (lf 135802974158916) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2072701) (lf 9932668948) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 1035935129162006586) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 8412580087702768582708) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 84671791136794) (lf 15369789603) (lf 15369789603)) (node (lf 141304358969585) (lf 8781713113267584204826) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1450151) (lf 1135030264486920288) (lf 1450151) (lf 1450151)) (node (lf 647245) (lf 9150548947436481200212) (lf 647245) (lf 647245)) (node (lf 16846266603) (lf 122055186694212) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 8781442902787499622436) (lf 3522875) (lf 3522875)))) (node (node (node (lf 221195) (lf 878297595049787416) (lf 8707854091473201627184) (lf 221195)) (node (lf 134702859460773) (lf 131953878056988) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108003719927611542) (lf 1112511163684077588) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131093) (lf 792711605111881742) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 1008913530458210348) (lf 8707908158857985982556) (lf 10268893333)) (node (lf 68723570860077) (lf 9298023798844391161900) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664186958) (lf 1112516664597741638) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 1044916484390289428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 35736342732825) (lf 131954483134528) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 7822320309438543102010) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074085041039229092) (lf 990879888347725856) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9482770506747171700928) (lf 120957017227296) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 11068532865974057410596) (lf 1144040762276560998) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695883) (lf 9150593984532266614870) (lf 1695883) (lf 1695883)) (node (lf 132507057823917) (lf 130851279847504) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293511) (lf 8707863092075386617892) (lf 3293511) (lf 3293511)))) (node (node (node (lf 3288604687) (lf 107213926793244) (lf 8781541995173441486908) (lf 3288604687)) (node (lf 1515671) (lf 1135017065582231580) (lf 1515671) (lf 1515671)) (node (lf 8120868937) (lf 846775147242684452) (lf 8120868937) (lf 8120868937)) (node (lf 9298276040562678857908) (lf 891790796914212878) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043618172539877081226) (lf 1008901983371526190) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021037) (lf 8486529189186280128556) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371950412022486253726) (lf 9530605582) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 87971265249306) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 1135017070347386952) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 1080987068756918336) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394278) (lf 1071946880663797796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490073) (lf 8191246169420499304480) (lf 3490073) (lf 3490073))) (node (node (lf 1433647) (lf 131951596109848) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 1135039062794535012) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 5682263785514463297550) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244381) (lf 127555966140476) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 122060555403356) (lf 1204359)) (node (lf 3288719405) (lf 837764092583575580) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 12013633604) (lf 6510223433) (lf 6510223433)) (node (lf 141303419347177) (lf 7305631307199385174030) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840616371454885892) (lf 136348770959388) (lf 1071965570347958342) (lf 83418980840616371454885892)) (node (lf 12416622745) (lf 139654083887132) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 846775148047990832) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 6051252713483388846100) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550765582) (lf 1026919680415924276) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 9298113871936450363438) (lf 8523341871) (lf 8523341871)) (node (lf 70925010214945) (lf 81373256351764) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808609) (lf 792718202181648410) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1368103) (lf 131955758227542) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 9150548940839411433544) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016101) (lf 1071953477733564464) (lf 16712016101) (lf 16712016101)) (node (lf 3506485) (lf 120957285662756) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1062946276330995760) (lf 1630343)) (node (lf 1482931) (lf 864790088797028380) (lf 1482931) (lf 1482931)) (node (lf 120960574963860) (lf 12013649934) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023651) (lf 96766553096206) (lf 2023651) (lf 2023651))) (node (node (lf 10268893319) (lf 131954482855966) (lf 1153042459476590672) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 1080959579623637036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218701) (lf 135804450734148) (lf 139103322218701) (lf 139103322218701)) (node (lf 68726792364093) (lf 130851816718356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191075032088930599054) (lf 1135009370007896122) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96718788228421268288241696) (lf 8265042163909842763828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 999883789067599898) (lf 1876069) (lf 1876069)) (node (lf 141304358904001) (lf 7305649331493499338784) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15637815461) (lf 1035953271707844708) (lf 15637815461) (lf 15637815461)) (node (lf 876623) (lf 9298167936022699835476) (lf 876623) (lf 876623)) (node (lf 68726792478821) (lf 140746884644932) (lf 68726792478821) (lf 68726792478821)) (node (lf 3440961) (lf 1071946878650187812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11543879818) (lf 900827138058944536) (lf 8781650074967428808752) (lf 11543879818)) (node (lf 9002857885867424759972) (lf 954868679756480540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167561) (lf 135800021352474) (lf 5839167561) (lf 5839167561)) (node (lf 7852564533) (lf 8707655914397899292686) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 131954482970668) (lf 9445795936206219739228) (lf 12416393365)) (node (lf 68723839311925) (lf 8412616112101741101100) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195735) (lf 127555362160720) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224522429) (lf 990873288056635412) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830169) (lf 1135014321366990912) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695649) (lf 9298167921729048674362) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008067021611172) (lf 1071944681640542240) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9482761497348356702400) (lf 130852622024736) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 130304812916909) (lf 138554572824700) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 1144046261109768278) (lf 1794187) (lf 1794187)) (node (lf 139104127590605) (lf 1062970467734618204) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260747) (lf 11811815472) (lf 3260747) (lf 3260747)))) (node (node (node (lf 149536802865166) (lf 102263909990428) (lf 990900775847247940) (lf 149536802865166)) (node (lf 1466519) (lf 1035944469373550620) (lf 1466519) (lf 1466519)) (node (lf 8120967193) (lf 12013928496) (lf 8120967193) (lf 8120967193)) (node (lf 974935) (lf 8781541969884674048014) (lf 974935) (lf 974935))) (node (node (lf 33537051025429) (lf 1035935128356700206) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905971885) (lf 1117024660526923820) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329693) (lf 891790800940744718) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985967) (lf 8707583863400931000346) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15235080355) (lf 1008922874092453972) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 1080989267780206656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1146948) (lf 1908841) (lf 1908841)) (node (lf 3277083) (lf 9445624766435030515744) (lf 3277083) (lf 3277083))) (node (node (lf 91277957943850287122137102) (lf 9150485864056349065240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747535) (lf 1144050660901109880) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 666610814739972110) (lf 140203907735787) (lf 140203907735787)) (node (lf 3162463) (lf 13288128580) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597579) (lf 3309935) (lf 140752253354076) (lf 1597579)) (node (lf 11879702701) (lf 1008900880973791260) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 16577036368) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837160) (lf 8560009904213916385294) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117110136316053) (lf 878296495940796446) (lf 8781641079862801956934) (lf 117110136316053)) (node (lf 16711688377) (lf 7895981169550786134046) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 990890336124108848) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 90169885884436) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326811) (lf 1144021519816441908) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 1080990366083891246) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474209) (lf 1062930885316018196) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590849) (lf 990876586591420442) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1368199) (lf 1026943869671735392) (lf 1368199) (lf 1368199)) (node (lf 57729796874311) (lf 9298167929425630068808) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145161) (lf 990895281510514748) (lf 16175145161) (lf 16175145161)) (node (lf 3424567) (lf 130852890460196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 8191246178216592326704) (lf 13355901063)) (node (lf 1482805) (lf 131953475354652) (lf 1482805) (lf 1482805)) (node (lf 134155184283796) (lf 1044933529370951694) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056371) (lf 9530114062) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 878297596391964716) (lf 1153043558988234832) (lf 10671546503)) (node (lf 35738222026805) (lf 1080962878158569516) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520908) (lf 135805524607044) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852675792886373586534460) (lf 8117360107336654782484) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 9298113875234985246772) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162274341) (lf 1153006176398475290) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751809) (lf 8560027928508030550048) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1908913) (lf 1117018065000661092) (lf 1908913) (lf 1908913)) (node (lf 1695949) (lf 1080990368634028116) (lf 1695949) (lf 1695949)) (node (lf 13429720636300764741676) (lf 1044943974597197894) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3195205) (lf 8707755005684329529380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 3154370575) (lf 1008913529116033048) (lf 891816085010546748) (lf 3154370575)) (node (lf 516153) (lf 1135012667535654940) (lf 516153) (lf 516153)) (node (lf 8120967255) (lf 1112492472791433248) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 8117414147233648443406) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 1144021519279570988) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661785629) (lf 9150539918246993887276) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612375) (lf 1044956071842349148) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104127525053) (lf 1071938082557263892) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123708011454623) (lf 963880284506996808) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 1144046259230720058) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563297027211302) (lf 846766899294863396) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3383707) (lf 8560081971703559094304) (lf 3383707) (lf 3383707))) (node (node (lf 130303739076749) (lf 1135043458626453624) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448837) (lf 1117024664016584800) (lf 5436448837) (lf 5436448837)) (node (lf 9298240007368016167116) (lf 1062971567246245982) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244369) (lf 129754184122416) (lf 3244369) (lf 3244369)))) (node (node (node (lf 14161191059) (lf 109960491499548) (lf 122052099571780) (lf 14161191059)) (node (lf 1368215) (lf 1144030862041055260) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 13289021510) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 1062927584633421838) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521685) (lf 1135002772938129454) (lf 51129505521685) (lf 51129505521685)) (node (lf 1135012671898730668) (lf 9372062976718496792620) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6510338081) (lf 1044913188271620110) (lf 6510338081) (lf 6510338081)) (node (lf 140204578824415) (lf 8560027925209495666714) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10773132750418740527108) (lf 1026937276360065108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 1135039060378615872) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 14899314782) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359007) (lf 1062937480238071840) (lf 3359007) (lf 3359007))) (node (node (lf 131404458762415) (lf 9150539907251877609496) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 98416223944724) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 8707529813608332689422) (lf 140203907735727) (lf 140203907735727)) (node (lf 3514795) (lf 15570108484) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 873787397950750854) (lf 3408249) (lf 129757942218856) (lf 873787397950750854)) (node (lf 132504104607919) (lf 1135001672419213340) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 127555362455656) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804336) (lf 6493992582353198022670) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 116560313360530) (lf 878307491057238046) (lf 8707908146763358076998) (lf 116560313360530)) (node (lf 11585104751533025091634) (lf 8264979101420431556638) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105181121531399715726983244) (lf 103366106054716) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114816699) (lf 8117306064141126238228) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326799) (lf 954870335869190202) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 8264979113515059462196) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668512) (lf 738675010679635994) (lf 140752589668512) (lf 140752589668512)) (node (lf 14167680481138641207360) (lf 1044919782925271066) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 11745419399) (lf 131956429316192) (lf 11745419399) (lf 11745419399)) (node (lf 7047028805) (lf 1135039060915486792) (lf 7047028805) (lf 7047028805)) (node (lf 7315742819) (lf 1153024868096147516) (lf 7315742819) (lf 7315742819)) (node (lf 3359035) (lf 8117360116132747804708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646727) (lf 117660831105035) (lf 1044931877553176624) (lf 1646727)) (node (lf 93091568025196665124454420) (lf 900822184887795740) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 12013699092) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 129751902421006) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 878307491996762156) (lf 1071986461069115472) (lf 1253401)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 135802974240838) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 846758098370002964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 35736342749213) (lf 1026926277485690944) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744817) (lf 1135039059573309492) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081112293) (lf 846764700271607840) (lf 134706081112293) (lf 134706081112293)) (node (lf 141303956250817) (lf 103364830920736) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 33538393350181) (lf 1144039662764933220) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679499) (lf 1144046260975550548) (lf 1679499) (lf 1679499)) (node (lf 139104396091627) (lf 120955675050064) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 1062939679261327396) (lf 3162439) (lf 3162439)))) (node (node (node (lf 927828394254614662) (lf 1135014318682636312) (lf 891816085681651772) (lf 927828394254614662)) (node (lf 93696104730989123072213014) (lf 1026930672914726940) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120885273) (lf 1112511164489383968) (lf 8120885273) (lf 8120885273)) (node (lf 16980549813) (lf 990869989521653774) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402512576650) (lf 878307492130979886) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557187765) (lf 8412724198492798189612) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 666610819571810318) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513899808129212) (lf 8781641052375011262484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1008911880453079192) (lf 1035937878545055816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 9298059838636526469184) (lf 565315) (lf 565315)) (node (lf 128108608413863) (lf 990882087370981412) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 990879885126303776) (lf 3227925) (lf 3227925))) (node (node (lf 1062946280693858444) (lf 1144052856904466556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7315497029) (lf 9372063005305799114848) (lf 7315497029) (lf 7315497029)) (node (lf 9298226494919463764140) (lf 1071984264059142248) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3227993) (lf 108864268189756) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7748434236364146507923) (lf 117660831105052) (lf 1044956066809086020) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 131956428505116) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 16577691740) (lf 14967087323) (lf 14967087323)) (node (lf 141303956185273) (lf 8560289127390813863950) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164998020239958042) (lf 878304193998700596) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362592315) (lf 8264979110216524578862) (lf 4362592315) (lf 4362592315)) (node (lf 6510321745) (lf 693635715870965780) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099734106302) (lf 10335322138) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12148056227) (lf 1135023663659057236) (lf 12148056227) (lf 12148056227)) (node (lf 127007486189767) (lf 8265096218100487585864) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 17181016192) (lf 15638257893) (lf 15638257893)) (node (lf 3506477) (lf 9445723845626832846880) (lf 3506477) (lf 3506477))) (node (node (lf 855780697969049742) (lf 9150593950447406153752) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 135800424595488) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 693632413309550606) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3424615) (lf 122059079008326) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286727) (lf 3178861) (lf 15838576720) (lf 286727)) (node (lf 1071961176664227982) (lf 1144001175226662940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 98418102992944) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363561) (lf 6493974567954688507918) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801187861) (lf 126456924258332) (lf 999907975236288582) (lf 46732801187861)) (node (lf 8120639513) (lf 1144039658134208540) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 16577822828) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315186360) (lf 6493947549655459119124) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52228882915343) (lf 963877534721294388) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 8265042160611307880494) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 846758103201841172) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841401) (lf 130852219371546) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15369412773) (lf 1026938372113596502) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 8265105225299742343240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 999895883695505456) (lf 15638257865) (lf 15638257865)) (node (lf 3391797) (lf 103365099356196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171591) (lf 3219847) (lf 990888681219326000) (lf 1171591)) (node (lf 1080969475564880044) (lf 1116988373152940060) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510330785941) (lf 140754065391744) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007251) (lf 8117306060842591354894) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 1026907585788018718) (lf 1044956066809086032) (lf 5838725143)) (node (lf 138001528610971) (lf 1080987066475216926) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709890978005) (lf 12013142084) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492573) (lf 9932767252) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606218043535) (lf 131953878720570) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567473) (lf 1080969475765305396) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 891797398010511386) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969569) (lf 90170691190816) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1908903) (lf 1144037459983581280) (lf 1908903) (lf 1908903)) (node (lf 745549) (lf 8412724220483030745172) (lf 745549) (lf 745549)) (node (lf 16040943843) (lf 127552744915012) (lf 16040943843) (lf 16040943843)) (node (lf 3350935) (lf 90165322743844) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 878300893584719896) (lf 8781641067768174051376) (lf 1155211)) (node (lf 134702859460757) (lf 1116994970222805020) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553853078) (lf 1044933529773604884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 8117360104038119899150) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 1026915282369413164) (lf 8781695135152958406748) (lf 10805780631)) (node (lf 68723570860061) (lf 9371810775139363586092) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 1062958375723958342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719037) (lf 891794095449096212) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362346525) (lf 1116998270033264704) (lf 4362346525) (lf 4362346525)) (node (lf 141300197728433) (lf 8412670162993851039802) (lf 141300197728433) (lf 141300197728433)) (node (lf 1062977070778040484) (lf 999887087602483232) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9482770506747171569856) (lf 122056528871456) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 97318390243469) (lf 136355549110392) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794243) (lf 9298167937122211463254) (lf 1794243) (lf 1794243)) (node (lf 139104396091597) (lf 140746884644944) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162443) (lf 8781713118765142343716) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5436088335) (lf 107214061027356) (lf 9445624781828193304636) (lf 5436088335)) (node (lf 2023609) (lf 963886874261880860) (lf 2023609) (lf 2023609)) (node (lf 8120868889) (lf 98417297096740) (lf 8120868889) (lf 8120868889)) (node (lf 991351) (lf 8117459183229922230286) (lf 991351) (lf 991351))) (node (node (lf 18143888236565) (lf 1008913530592428078) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557138605) (lf 1080989266438029356) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 792711609138413582) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 6493974574551758274586) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2617548835) (lf 1144024269602144328) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 9150593972437638709312) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 1153011673956614180) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162395) (lf 8560181050895361425440) (lf 3162395) (lf 3162395))) (node (node (lf 26941189316623) (lf 1080966175351324696) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1117024664419237990) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182222) (lf 6051198666989325418510) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3277149) (lf 129754989428796) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 127558113624156) (lf 1597575)) (node (lf 4362477615) (lf 864785690750451740) (lf 4362477615) (lf 4362477615)) (node (lf 12396644407632502292552) (lf 16577036356) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057856689) (lf 720654011073822734) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83418980840616371656237060) (lf 136352529055772) (lf 8191345269503022563398) (lf 83418980840616371656237060)) (node (lf 16711622837) (lf 1135043453861691420) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 98418102403120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 87970862596116) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615255) (lf 131953476067380) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 1080987067548958766) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490653) (lf 990873291277959188) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808577) (lf 8117360110635189665818) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6912598055) (lf 1117010368419266646) (lf 6912598055) (lf 6912598055)) (node (lf 4899528773) (lf 8412724213885960978504) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 1153018271026380848) (lf 15638241481) (lf 15638241481)) (node (lf 3522869) (lf 122056797306916) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 1071953475719954480) (lf 10134610055)) (node (lf 1532083) (lf 900818886352863260) (lf 1532083) (lf 1532083)) (node (lf 1098999269653364884) (lf 98415820701710) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023635) (lf 103363622961166) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 1116999920575774750) (lf 1044957166320730192) (lf 14429659287)) (node (lf 1126003273486450842) (lf 6862999537914772619308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344076) (lf 135804584968260) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419772) (lf 792714902841458708) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104918) (lf 1135014320964337722) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788228421268288176160) (lf 8412616116499787612212) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 59930430971973) (lf 1044919785341386778) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358772929) (lf 738678305187987488) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1515685) (lf 131956697292900) (lf 1515685) (lf 1515685)) (node (lf 876611) (lf 9371954912317672259668) (lf 876611) (lf 876611)) (node (lf 68726792429613) (lf 108861047046214) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522881) (lf 891802891542118436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13691363466) (lf 954870333587488792) (lf 8707908134668730171440) (lf 13691363466)) (node (lf 9002857885867424759956) (lf 1008911876090232860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120885333) (lf 990890334647713818) (lf 8120885333) (lf 8120885333)) (node (lf 7852433461) (lf 8781442890692871716878) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 1116999921515298860) (lf 8781713150650979549278) (lf 12416458905)) (node (lf 35738221912093) (lf 8486403088396713525292) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862871) (lf 135805256138832) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527069) (lf 999880487445594132) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6510092321) (lf 1144019867797536832) (lf 6510092321) (lf 6510092321)) (node (lf 141300197630113) (lf 1080989267377553466) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 1153009474933358624) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 792721499911225376) (lf 3318163) (lf 3318163))) (node (node (lf 130304007577741) (lf 139654083993726) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925259) (lf 8486529217773582450784) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 1071977666989375580) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293515) (lf 120958090969136) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1812111379) (lf 107214866432028) (lf 1044943972181000260) (lf 1812111379)) (node (lf 1564839) (lf 131955623100444) (lf 1564839) (lf 1564839)) (node (lf 8120770585) (lf 16577331248) (lf 8120770585) (lf 8120770585)) (node (lf 2040055) (lf 9445624756539425865742) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069845) (lf 131954482987054) (lf 51129237069845) (lf 51129237069845)) (node (lf 864795044787683500) (lf 1135039059036438572) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 53332690051105) (lf 78074721468430) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887647) (lf 6493992588950267789338) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1017911383462019235) (lf 1008922877850550356) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926681115941660810297348) (lf 9298185939426093072448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 13288702022) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326235) (lf 990879885126402080) (lf 3326235) (lf 3326235))) (node (node (lf 97318524477583) (lf 7896161310237346398232) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 1144052859924365436) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735783) (lf 7305577264003856629774) (lf 140203907735783) (lf 140203907735783)) (node (lf 3211615) (lf 655428) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 127558247841886) (lf 1335443)) (node (lf 132503030849709) (lf 1026915279751708700) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 135804451127388) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 8707583856803861233678) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 98966248267922) (lf 878297595452440606) (lf 9445723866517553774662) (lf 98966248267922)) (node (lf 1515673) (lf 8264916051025648255006) (lf 1515673) (lf 1515673)) (node (lf 53332555767837) (lf 1044933531652653104) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 6493992585651732906004) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357582479) (lf 864793392365174842) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 1135039059170656302) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 1071938084570775572) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889394241) (lf 891797393983979546) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1892519) (lf 1026943873429831776) (lf 1892519) (lf 1892519)) (node (lf 7047028807) (lf 1080989268317077576) (lf 7047028807) (lf 7047028807)) (node (lf 16712016073) (lf 1044938477039059004) (lf 16712016073) (lf 16712016073)) (node (lf 3473719) (lf 792723698934480932) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 8560181059691454447664) (lf 13356032135)) (node (lf 33538661720085) (lf 1116991671687872540) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1071955127135223822) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 120955809267726) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 878300894926897196) (lf 1062977062656868432) (lf 14429708439)) (node (lf 35738222026797) (lf 9297969755648862617644) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763703500) (lf 130853897093188) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224768237) (lf 8191147083631627206676) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1318945) (lf 963877535526600768) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 1080987067951611956) (lf 106115691421857) (lf 106115691421857)) (node (lf 107598678076773038304280612) (lf 738678309214519328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224686305) (lf 8707601881097975398432) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1908921) (lf 1135032459752079460) (lf 1908921) (lf 1908921)) (node (lf 1679555) (lf 9298194957620464107604) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845393964) (lf 1062958373106712646) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3227973) (lf 990882084149657636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 81605370723245044522893318) (lf 1026904287253135384) (lf 990895278289092668) (lf 81605370723245044522893318)) (node (lf 466967) (lf 1144019866924613660) (lf 466967) (lf 466967)) (node (lf 6510272537) (lf 891811143248035872) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 8560136005003482988558) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590831888008332066826) (lf 878300895061114926) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570810925) (lf 9298113870836938735660) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245099679) (lf 1112518865097424988) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131228) (lf 8191345242015231868948) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123708011454617) (lf 1008916280780783688) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595480224) (lf 7822320312737077985344) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777123) (lf 90169349275684) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162383) (lf 8707655924293503942688) (lf 3162383) (lf 3162383))) (node (node (lf 130304812884109) (lf 1144050654123114616) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241787981) (lf 1135039062526099552) (lf 6241787981) (lf 6241787981)) (node (lf 9298240007368016167084) (lf 1071978766501003358) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260753) (lf 130853695766576) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10403111059) (lf 109964249595932) (lf 127550328799300) (lf 10403111059)) (node (lf 2023591) (lf 1008923970718318620) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 1466448) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 8560280120191559106574) (lf 2039929) (lf 2039929))) (node (node (lf 51131384602653) (lf 1135014320159031342) (lf 51131384602653) (lf 51131384602653)) (node (lf 1135011022429913260) (lf 9372080991117006307372) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 70925010329681) (lf 1062927586781134862) (lf 70925010329681) (lf 70925010329681)) (node (lf 140204578824383) (lf 8707601877799440515098) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10773348923200854310916) (lf 131955623100427) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768226848834) (lf 1144046259633373248) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1621353597059760200) (lf 15570403432) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490079) (lf 1153009474127659040) (lf 3490079) (lf 3490079))) (node (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 135799619289108) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 5903651735997144842254) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391845) (lf 15838576708) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 2483200005) (lf 3424633) (lf 140753058660456) (lf 2483200005)) (node (lf 12953460909) (lf 1144008871808172060) (lf 12953460909) (lf 12953460909)) (node (lf 6241820741) (lf 135805256433768) (lf 6241820741) (lf 6241820741)) (node (lf 1153054011597586608) (lf 6936714440123032567822) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 116560313385109) (lf 900827138461597726) (lf 8781695123058330501190) (lf 116560313385109)) (node (lf 94905178124558541550665754) (lf 8486403080700132130846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105180088500219139439820828) (lf 135802303053884) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846250171) (lf 8191093040436098662420) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365609119) (lf 963877535123947578) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 1080966177230372916) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652128) (lf 10335911962) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304359002353) (lf 1062934181703188506) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15503581351) (lf 1117015862219309152) (lf 15503581351) (lf 15503581351)) (node (lf 7047094345) (lf 1144046260170244168) (lf 7047094345) (lf 7047094345)) (node (lf 8255283307) (lf 108861046964292) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 8191147092427720228900) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646745) (lf 107212584484888) (lf 1071953475720052784) (lf 1646745)) (node (lf 103916265447573) (lf 954865381221548060) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 98416223354900) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 140747018862606) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 900827139401121836) (lf 1153052355081388112) (lf 2214797333)) (node (lf 33539064504349) (lf 8265006130714777223212) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 990900781685899334) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 8560136008302017871892) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346527) (lf 1026927930309902400) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744801) (lf 8265006138411358617658) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307766132901) (lf 87970326020128) (lf 130307766132901) (lf 130307766132901)) (node (lf 141303956119745) (lf 10737975328) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 59926672416805) (lf 131956831969382) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695939) (lf 9298276022413756923988) (lf 1695939) (lf 1695939)) (node (lf 139104127639725) (lf 122055186694224) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211591) (lf 1071946878650286116) (lf 3211591) (lf 3211591)))) (node (node (node (lf 927837190347636870) (lf 1144021517937393688) (lf 8117459208518689669180) (lf 927837190347636870)) (node (lf 1515699) (lf 1035937872303685660) (lf 1515699) (lf 1515699)) (node (lf 6510256201) (lf 1112516662047604768) (lf 6510256201) (lf 6510256201)) (node (lf 16443547861) (lf 999877188910612494) (lf 16443547861) (lf 16443547861))) (node (node (lf 981871590588432522) (lf 900827139535339566) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557187757) (lf 1080987067414741036) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194654) (lf 693632417336082446) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9335178535360133824700) (lf 8707908119275567382548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123158188531870) (lf 131954818244680) (lf 123158188531870) (lf 123158188531870)) (node (lf 581699) (lf 8412670166292385923136) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 999889286625738788) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277077) (lf 1044923081460056096) (lf 3277077) (lf 3277077))) (node (node (lf 1062952877965025420) (lf 810731499300290584) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7315628109) (lf 9372081019704308629600) (lf 7315628109) (lf 7315628109)) (node (lf 9298240007367613317292) (lf 1153049057351958632) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3277145) (lf 12617121852) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1220629) (lf 123154631229468) (lf 1062970465587003460) (lf 1220629)) (node (lf 3825639449) (lf 1117015860944044060) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 14899634270) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284712) (lf 8707863079980758712334) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10478164998020239958036) (lf 864790093830291508) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4362592303) (lf 1080969475362652206) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 720657313635237908) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 108861986488346) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369281699) (lf 1135023667417153620) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 8412670170690432434248) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 96766419042352) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 8781650066171335786528) (lf 3359023) (lf 3359023))) (node (node (lf 1071961176731410598) (lf 1080989265095852056) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 98417297686564) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 8117261024846317568014) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3457383) (lf 129755660517446) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p31214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c8f88e0d0a2613842448dfb01e2102c25051f187560e948f851f7805e11128f8c50523ed44ce4068fffa21a12827eec47d0dde143c2704def9fba07047ff404f8e0a0fac1f683ef07ce0eb41d583a523e216dc40688130fce102c0358d4123f639b47348ced1ca647e40238e67094203e40788def009e37ec1dc9132a3f70f9c8f74d419c1a47b46a051f98a220f8c23e84e1096212d437a86d98cb61b628f6c04723d947de07b84a0a3eb012c8f9c073228547c61f783e71cd647be02491ed804e01728f5c0730912037a8f4d0670dde41928f3c3e30092013a8f2c6750ce213928f1c3b9076a478633a867109b53f1e29785331f8d477e402836c8edb204c3b651dd8dde13828edc6bb0d8e18f23f4c4e30fd1476619f834d04f5475e1db83bd23ab08cc118801ca3a713f42858f78a3a3033c02051c789fa37223c1c7f30f05276e4ed91c709e213f486151c793b642b427490b493b713cc28484ff2149203e020829701a11e4608b811b04f5138e3f9880e89bf138c1e084de8dff02cc22142a98ce20c743c8424d8ce21bfa0c0c22f05c6093c12682a9030201cc00e494f845e471a4a3c94713b6252c383894e93b71c3c38a89da9397272c4e351cf8c66188c21851cd84ca098409a51cb8a2212d28e4c7b50fa5471e18d82a8a38b0c5c1a946838cde1a0a8e1c0492321448e3379122a38319e472551bf8cde16443ed46878cde1a1a8dec0551c5922e645c886d058a218a45cc2c705b622e28d8d1b1008e34ea8ddc827101143fe33790fea34b012c02491a4a3730a6c87f51b7862e1cb41ac429f8456035414f51b584560a7a8d9c26504c204aa418c833106146c6023804919ce019c6c151af8cde0a6434051ad88f6041c06b51ab84e20d623dac8270f69363e0238d8ea247165c89151a9816e469e2088444a34b0c7c0fe82750255468e02491668f5f1ebc3d8882e8f1320843c4479d90661e728d0c19303fa09840dc519f863e07f28cec04b0092011c6a38d1b020e33828cdc581233140de81e9037071a40aa8ccc1970acd465e3d58328a32b035467e5191862646428c9c1310475454e337829922a546460c9821903f9463e337858d0d0146363379152a31708346b446d78cb2170436b4207864217d40c98206a31319bc14c86510b261a028c3c6330db5461619085faa307266c4e38719128545a61488317044a0d4a88ed169223946062ca8040939f266c38689cea2ff0254258517185fe0ca28b4d16922e145e607c8d2a91eb1c5447a478f863a45e23a9c7530f1d08ee114823aa2fb19c434886faa2b3012c02391590096011c07380f51a5545ee11682e90512197412749cb93961c544a15179809645de117869d056145d669c8d7301d6347a8b9c087092e03547455171929e1c644d3516f8f5a207e410881ea2db012410e9166a2d7196436d4253845a094a8b4c70d0e1e24e28b3c5f50401205e025822f102d45961168289049d458e16a82bd10d904c63c3881c825b04b41388130a2b345648b0c0ef1a35457e31886d6a2bb197436d515b8ea61eba8acc0471a89205e18882a88fff205c3ff51578cde195c1478680a2ab148c2b34787905a1e1a3c8c69d0dfd1d563aa879104b91fe641987f8a2a7194434051518c6a09ea8a7c66104a11d9605d827a8ea31d443b2514d845e19c434e863c93af08b41264251845a09424e9c0471ad1251e4e989d70e16251a8a5c68d21dd4526182868d053b08ac14e42038d221bf2100c20104de080a8a3c7b90ebf204c3af5145882210c28a1c48301bd1b86089810f01c608bc155862b04f5092e116824a8dbb1b8431186dca28308bc34b82aea27f19d40578411088544f6337865313e144ee11782a8a26f19bc89b51398cb61b7a88bc66f222d1536339819b0a5215922a3c5470c4a15321adc41f084637c21abc35b04c20d5a89bc2990caa1a1289acb7317d61c2c5f6513380e6037a898c65f0a8544be023804e900b1eec2bb874f8e9e2012896c04703aa0f94028512b90161ede40c87b6a25309bc1a9512787c6013a3edc2950d0d1e063da88270fb507b60f6825d0f0220843ca438586c20e12892c66f22470a64343511d93ae267c38889468bdb14bc5f144d5a23a09c438044358cea17b41e8841509aa1a6c22182710dfd10b621686270869448631186330855447e11980b121d5447633884430c661bea4fac1970ad127c614c8684889727c44fa89fb089627f288dc0950861446614d8686a22f0a6c34249f193de27dc22789f093df115423089eea22b012402f467f8ca619fa889c0b709b20c8c22186330dfd4446024805d00be010405b831f052e43aa887c3dd0a5e16d2886c8130fcd442e1ae83dd0a6a008c1b651098b420f42883c0c9012d44163dd877b8fe61dea881c4850c79440624483d0a1ff194434150fd804614cc0bb50fb808243e614b81b8a1ef0a4c1ac47bd904a1ef287ac25d0f0a20cc3c850ed86461a448764757904a1d5a879c0c704f543c6412876684b314c42da425784ae096419650ef85fa08ac15b829ca1db19c426987210dfd43ae339819704f543a618e869d0559439e2038062a1cb05fc00e50e38ce217dc870c19f0ad5437e2b88b9aa1bb065c2b250db84fa08a40b982c9047143660578442a1af00d41c450d584fa0ad419550d38a42154a868c17b0039) (ReplayFast.packedGroup 6 0x6cc13d483b880200cc02e46b18ff61fdc35846e180961b82419c35d23bd17ce0139110886b17cc21a482d838235aa415c40323b9209e20191fc904b01148d648218cc6446a26ac67109a9206623689ee8dd319ac86945558cd615522a9c66b0aa50dae1ae836a86df0d741b7437186ba0dc21b4c35d06d10db61ae836c8cf7199c33d46698cd21ba2375c6690dd51b9e33486e681b3011406c437786be0dda1bdc35f06f5204e2b790de81af011406b423d845208f211cc2290471015e021805686f30d7c1bc480385fa43523fac22f1cdd1ec689383e921351e9e2018fdc8f4b1ec43d2479590421e523b7c7a70edd1d863d387608f93209c3e44779904e1de23b9c7f50ee51d663fa87588fef20b441547f3905a1fda3cfc82d0f3d1dc641687708eff20cc3bf477590661dd23f6c7f310751f7e40987de8fbb206440147cf90321f723e0c8190f811e6641287988f9b20943f643b38f9a0eca3e5c7cb07651f263e483b28f8f1f3c1d947998f8e0eca12ec79904b91e5e3cb825c8f2b1e5412e47938f260972905c04b009204b20fcc3dd03f146fe89783b901bd46e633791b8a3371cf48df51998ce646628c7c67323351bfe20b86fe840719c410151698532463a8aac67322a9450e3969168a227012c8a150e78ce2444a33fc66f0cfd1f6e33787da93e319bc4f849f58ce627d2070c04b01c1037602580dc81c7012c07140e5809603921c4c3610711016e024805aa1c3012487340638092018a86bc36121ad1bee33886fa856308bc15842af845e0aba381c6710e051bf633886fc81bf012c06f441b86c6106a026c04700991a1633786848d0319bc34047018ce21c0203ec23300f9093e116824e8acf19cc2b350db8ce643822b5c6730ad5158e33985628c9b193486d50dd8ce643722b2c6730ac915a63398568870f0d841c3438386c20e0a295c3650a5505be118816e80bb012402e4051808e014286cc67521b1110633a8440889319d422444438cea110a223c675088d00c62038030a3131cc48c4513d8b1a44f2408c4c910221fc640987f0a41319e42bd520787fe0f42899c481226541960249064a40710e41d983790f92209c3df5201876a0f0425851fb83de09ea40ac7f3102947de37285e8a3e700a4015827a83f30db402fd12b0b6900c6024803103f2017a8f5c2890526025a8f4c28b012d46a6090827aa26711fc31e5127a4020fc41f990b2a23306dc13d50e9835e09ea3cdc25d0f621e6a851c749224e1d2a3b4c8270ed13bae85180f101ee3baa851cf6f01d23c6284cc29106a1425e69e8d2301d6365284ac36307a1424e0dd910ea0b7415c353905a9bff37fc07880f91bc937fe6f880ed1bfd423e11790e8a0cf24ec4a8870d12911f9e3f388130f71419608891f2a0c71ab42db505f84c207fa156c22f06360ab27adcf5b01d203dc6954f5b9a8a03c468d43a5875a0eac1d286ad1eb539c63379118855708bc155404f809e0fd41f48e711c69111633a84448ffb20843fe4e719ce2013c1f883e923f60474801505d82be056c14983529edb104431e4e71809e0fa47388fde9eb744cc2db4e71809e0fc41f483ad07560e947b68e71214a42c47b886ad01ee07048324e71809e0fa48038f5b1eda013c1fa83e9075a0eac1d281c120be417473886ad01ee4192830c0730139417682e83e9024a418407480f71e3141860e083e9075a0eac1d290610b6e203440987e720c64002830c6ad200141760e0804707ea0fa41d683ab074a418482e8e710d5a41962db880d10261f9c831c5010941418607480f301ee3c648f58ecca0bf417c02747778fea1dda82fc3e91e8541761f391ec9edb3d6c7b1c3e3225d3d6e02783e91ae13286280849e80c302ac407404f80c2418c027905d07d641847b1905f0d4e419c65085131eb53da624f8f658fc61f4a650c06120ba0fb41f5906120c6013c7b1905f0d4e47a483383ef1ca601248328ca107ce3d6c08e920700ba137c24291f69013202441387d29ec7018482e83ef1ca6479c7b14f5b80d63d6a7b1c0611b2535060c981fe998f19d48d44cc18cea02dc222475d90321d723b3c767104a1eca65fc26303fd01867fd8d6f009e0f9c1f783ed07d635049018f6500c201ac7b14061a126011c352811d00c20174018802f197e1ab46648cc721423da48514cbf823a32fc6609095212e3da68ec81fb0a261bbc3a38161053609ea7b2d08f0d5a42627b1cf690d5a3d8a706c027222935061f583ef1ade013c35283e31a82472c8f38e689a8335bc1f183eb07da0fbc02786a507ce01ac7b48e0d1ed63d946a086a9024e3db423e850f0dde12bc26d91a78cea469a903c11d23b9424e35486ab212548160248060a40739ac3568e66a39711f48e5467da3b209ec33e874ca403426c84683f7210d426e1f683eb213547fe00c83d0a3bb144c8ee51fd8df213828fcc6ef0bf9449e32886de9cdf1a5c1554dfb86ca18f26f7c4ed0941013e0278ffa88170324020404f875a0e941f783eb1bde013c7378e6b1cd2394c2db880d10261f9c205806b19da383402381151bf647e40789126a3f3011c1d583a50942449e8938e66a3e3032404c4e6f809e0fac737811d1ff939be0358f408fc7209c3f1404f87de0fb46f783eb07ce0eb41d583a5009e47ec7368e6b1cd239bc7298fdd0dde16dc733880d1026)) (q (ReplayFast.packedGroup 6 0x2b1455b82b515794d469a88ab905822ac29a8c2bb059a2aba99ac09526694d3e0c781ec8b7702b4054801c8b6716cc1d485ba97e72fcc0348c14a69b1b342594c0797e2301a9a5c52f13f54d260c18664a68f14d42988da68edb1db43eb534587ba14bc1cd836ca687180c97553418f3a0a725f8cc1300d22fc299fcda100d233aa882d10502f14cf629c9132a677337c0378cdca67302cc00e53378abe0e2299ac66304a12e4e66e80691a192e1e6c58cf700d2370a4fec0b1003927ee6b085351bb527de0348d8893db37041ea8da693d71b1432f84b293d327dc4f489fb13d611544f649fb88ba115c5c949e993ee2e1c4f4846d171927de4fe933513ee11a44fd533588de11ac5e249fd88a6116422d89fc80af00941fa8056a6670fac278840ea6630084985532f837e07046aa528587960ee430185d4905f191c94246b58c960b6411d86b50ea71d4c417532d87de390a633c6730ce217e240cc52f0a62319a225c44b10324cb422b845117554cb65d2846317892066233881908ba2e82995c4391b0d4ca62cd83ed0f311f2608084dc897311dc1f587c886f700941bd44b389660ee425c5327816a02ac02053258082064c87c5323a21a1292990c0e325ba037a98fc6e509914c760e58050a6370d141135319823e04644f7531788720de6012837881b3036404682c109454c5635684a2a45b11e49165313880e47ba3f5c7e709451dbe3b787eaa6230dac3f3849ea61f032419d8345069649b403889eea61b0f948975227a44e037a985c3d506d54c26066823f012d4c1e9098e0c839f0f940e75305880e3832981c02721a94c0638086fb04c2188c34145df8b2e27c22ebc5d70776177a97fc5f1033e159234ac48901c1066600e91d5033209ea349c6930d2a0f42186c30d0dcd4bf62b786e8a5f707ec08d9204a5f30e84016855aa5ef0f8c25852f58e961d2432889f0a4af00cc92b52f38d161b9a38fc71f064217d410152f18c46189c267844304e20932977c5ef0e014bb6310862f08614bae2d085daa5d31a441264def88ee37ba973c47d08060f42972c4eb081d1f162a885770e9e1f12971c503081d124e24985b0a5c3106c93852df8f32201c2db52a1a542437a96ec31b0fe94b6e1e585d8a5b30f2c25852d78a1e48ba96ac437245f100c91743b387664b4e886849ca5a3045486f526f8bbe1764349926ea59f101408e805ca59b1b2428a84b507961752965c11502bd4b263e8840ea58f103c962c7c10fa94b0e23c87c8a583157413d50fd804614cc87e910506d94afe1fe838483f30d740fc52bd891204ca95dc5a10bf94ab633092aca57306bc0d190d100e209ea95bc1bf0b361f1c94e4177a20a05da8fdd1fb256b049c02e47c789c61f1a959c40500b90dc6011853506e14ac689082aaa55f15842ff52ad8312275a955d1ed063e3832094c405025247b2954c4010be700b42f9523987b6109492587e724714a16140867a83f314bc0fc475b80de008494291470eb60e9c87880d6a54f12d4258865b0d2618f2952c69d25470c7437e52a18636038a925c02124954a7e202812523d9073e0e7805080c301840204ca1883e328294ec53525314a6e05b8446a533166c2da478186d61e042385119834e44622f9c3830be60e128fdc05d23f6445294bc28d049d451e2119285228e0daa3b0c08b0ec21faa94ac42724e14a4e093812904f547ee18f91faa523105c222523989de48e2947c07301c51a7e1e880e30d3e0aaa946c43b08354a2e23d80d6a353101c02e511187e64442091c12323514a2618e869d055549fe1b0927ea50b108c9425287806e09ea942c0bf01154a0e1f086cf085212da880c04b22014a0618c82048ab70ffc2ad527f8b42481a3fdc6570ff549f621c9272971310e42a88b88a4f7025c3318098a4f3047420291eea4ef101c018879123dd49d628a84b4a1ab101c86a527387e615441bb52718b4a49be2d1863ca4db025c04c926b8cc6275a934c54f0bf5499e3e087e4a4cb1d3c2bd526388720de2930d1330c7a16941e8523187e648c23fdc28f0d051fce245863c8a6f1fec3f98536a4bf0f842ea90958d9e1af489990950c79497608890dea4b70c643fa524b87b6492a92cc40723d9495e2009114a4ab108c1b5525387224932928c11b022e27ba927c6c90ba94936299836ca49710941b55249863a1a7438152478a461592922c3b507861762921c05d005e09ea920c411088548fe2d086050bb148f63078548a4771ee43af808ca47311dc24f50f3819e43ca91bc43f0175487623b921ca46b48cc1b552318a660e4491852338f7a1eca918c36d0aa21ecc3de837a8f87131c3f887c2838f071c026521180424842917c6ef09b548b603780ef01ad48ae13d9229816202d400e52278226038c15587f50c66188c21884b6a44b0f8c028522387be1a9c2dd5221801a010290fc5310aed4876274849ea203100c880521b805a007290cc3df0d4e16da90bc28d13ad485605e808aa4270ed489752118b6a44ac8d6520f879617e2906c34f02c147f620f836aa3bf05a400e47a58f4a20e28eec489105546b62128370a24f1bbc3a4511b818e27ba06cc47900de0362888c55106f5437e03980dea1ab07dc88a40cb8186032c13d50d387fe0e0a84dc4010066018a7eec073013139be00b80968ab7156c1c249ef834a) (ReplayFast.packedGroup 6 0x4d0441446b58b560f3c1e683bd0e0a1b2c2ea89b70c06367449e874105ce0d2444184b5132a24348ac849905021ad287fc1eb042e0f3c1de88f50d96175439e8603127a36769e489d291eb085c1e783bd11ea17544b9c593224923d614c90fe918f231c47a81eb13a5256632382388f1f0a243bfc65d13ad096e39a829521fd08f60238d9c83d7468c10b83cf077a012c02385d90bba231c112893d03d6450449182b71ad507ae1de83cf042e1764112893d0bba46244d98285043623a417f860f0c2248fc3c7823d04120acc36a86bf06521ea441887750efe25cc4ca85170976256408f88a700aa043412d81ea92b3012c10182b11376248c38793c48f1f08f410b83cf077a1e3c2ec85dd118e18443078225127a256436a851f130f25cc4ca49598096450449182b71e791e3e11e8217079e0ef4025821f0442073449e85d5277245044868923056a3cf211ec78f043e08f23c7c217079e0ef42ec8225047b4f5449e42178f1e08f449e93d5042e25643c793b72346004c0c58f26842f1e3c11e893d2362083c47491a5114e04fc8ce878f047a24f48d8820f11d226bc9e485f5234a4f3c1e683c5042e13824acc78f047a24f4023817112b207744e98211118d25660da878f047a24f402389871aee052c42b803f12b20e746b6423d847a4f329e5c1b51f2108f69db93cb056601248c888e9121a011c10f82eb05be07744db892302e21a3418289af047a4d043c2423d936e192c44183cd077a08e411e828122b226cc25b8593226d4f2e023881712464f2c10f81dea797243402388c7057a35aa9dbc04905164f5c49e919111d24f649e588a7062a4edc1a853d985ce4f329ebc98727ab051c44153cb80aa4f2c09d8882a79701247024987808e34e23c7c987132a011c3c793cb03ba06c44b9d3d512b200fc42b846d08c625ca9eac46908be25ce4d9913712e54f2e3c791a3844226ba3c7c987279e06ac46391a327aa26542068959135e23d449e8137036606d49e5890d04fa0b2410d803f11d2215c0b082ff06521ea43ce88310f1e26dc8c4846d13654f560238d70a797002c9e589590082117c99a8972a79f231c47a89d2a347468c9e6c8c711ea274c9dbc225135d468e4c3804700164edc453815123454ede080821f008e01240ef81dd180e0cdc4e9815b03462fcc8794987808e002c4c393cd02ae468e020821f276e07741a49123234626ca9e6c987127a26bc10b88e9041e08844e94217808e085c0ee81df0092064c0c181b103fa187c18c873705e54ede02381df035607828a5c04b276d261e4d788c711ea261c4e950ef8d1a46d24d5c3210e01261e11288c7008e012410d88e9130e054c9e688a6930f24f417f88f5026e215c14193cf114e220c16783290f521e74418898727aa26dc3c7c9ab13761e3c8a5892293570bfc025870b0d164bcc87785e10bca248c4d5831b0562065c2c086310ac94f5639b91890a2e26cc255846712e5261e25d84d309a226ec4c393d3136e462422e89b2a7a71c2c9e8c68b0cd14f3e0808158a79b015467253cba7964ef44d953cb88da00fc42b53c980920824107820111d1468e0b882b300920b9c17582df121a26dc491864b05024644346823911d21e14182934091f70c642fe48f5841a084447491c3127923c648b88fb059a24b246dc9cb128e468c46d88f511e14f1e36684b4a78b1a3c33449cf939e271a995c60526554f0e1458661030e09429dec65727794f0618a8354a77f0a3c12753bd851e1a129ddc28f0cae275a9dcc3cf077a011c145818303b207844eb82210cc219742ea497d92fa268c24d896ca76f0c6489d53b58daa176a4bed3b5092e12644be53b590f2125444847cb8f6e1f2a9d9c36106c64d5a8e2c2950e5247128dfc111237e44bc00683b500b94ec618f8041264e0184066819304f54ebe9939118a75b195488b53ab8de6047c27053a984ea07fa9d3c29704f54e961d18040a747044492c53a18da618f29cfc48509b54e7688b8162a7370f242ff539983a201429cbc73902c54e56146824aa72701ac7b0539182de00722f5c0330fb217ac40a83b10bcd12e61eb84b888e31084238538f9eca12829c6c3c900394e2e03990df0916444c9c4d27b085602629c3c02d07094e1605e84e702c14e0e01381b3034a1e4402d5381868a058a9bfc11302b14df60e5804ca6f701dc08780dea6f30a2c125455b8066156a9bbc34905f14dd603880c501354dce2a0853b0c7917ae20087d90fa220543e684c9098a040421b8063071207942a785eaa6e30d241a2861ca6df0fb41f59080a5b70ee496d536d87da0f549b5d24b23924b8a9b4c22b060e1e6a8ffc2eb0db90a96025848d054a47fa0ebc3e503ae01429b3c47901d6035a3e4c4370f9116f61f083cb0b7a12da9b2c36b0fce12729b1c31303fd4d8605b8442a6bf047441d535d8fca1edc1b4535b8d96175a943c035250d481e1b09206a6b30a4c1aa5357815e11128ffd1ff01c54d5607180df06360aaa1bcc3f506f1398e26983230e0138a67318e211c5214bc7154e639cc614cc29a8e809cc7398c2988e60a57f111495f8442a6a7199c14380a30f294d46221844a955f0b3c16a82c31635283e5578ab114160ad45074ab1955e0ae415f8ab0a65707249754ab987ba0f546e14aaf941a2abc1658ab8957b4cac6c04ab7a6a2))) (q (q (ReplayFast.packedGroup 6 0xdcc2008e0d004e0d8402491d525520e849ba816782ce3cec1ea8fd30a1605e4109910a8aab06ec02641798a1614bc1ea817904271eec3db84e30faa103c02683ad212505e61ea8369083e3d8c7ce416783ca0f540358f490a5e3c9c8858023037e50943dd87b700be43f427187830ef61d3c3ea83ad0b3a167c2cd81670b66084c0bc857b081e155438a82cd0c8e13f4358542fa392442aa16c59b00bd50ae908910b1a0150960118832900b156c65e8401100a50941b0940f2556009c02492b90099509620091ed0202509494f8f3b1d461d6c77c5429a666509e8e49210a84b0f5475192110f6e1f549998fd0a84711e40758ca0900b20149bac06b1e954b068e49332900b10041b0940f23da4aac40281a3024d201620091ed06c2503c02492c100d6201403988f51999201620092ab23da0d84a07941507420f540138049025e02dc0588389003a05f42a79375083a3d24297880506d1501627c91d2a5830f5403592c10f6e1f549998f46a583484474750e9883a0da284dc3a1036e4b041c24cbd997a35a2831c3eb09f2103a093c12721d133360d78122997b01ac69c4cbb83f6426a62cc4012809156e2ad86730cea0e2c013838718b2324e1c78cbc98b319d4339838b004e0e1c1c68c5900d6324a648c1c120c5315e65d83911999156e2ad8c570092009c8ea8361071e32ea62bc38d25be32440358c56a5bf009c024836123a926ee2cd92de82d301cc02483b70772007486f81690245156e1c5855b07320e3c4dd53e3880a009c9f152b786ba4ada4ddc9bb1b5d456699487d09dff166c1ae9159100e3ff47b38efea843138c2dc541f820a11ec263541da36a1e7c3c953ed80e6025a2f9c48301c1156e2ad85f29ecf01149f6455d8a6a06fc2da455b88020e2c01983850aba156c6cec83b1b3a495a2f9c5f308023d9ca0bd00507223fea7b3c39b1ece01ac81b45f38be6505aa0dc39d1b81505e1c59417282a50666e083911b5d505e1c5839b071a36d4a0ac02723da4ec470645f3871617caa09c06b1b115046241928ea81f012401391d4a81b0c5411350979e86400c753909720014ad61168231031500be01792b4a8173edc84b8fb8a8130d1417c540787720f2c2ed54058ce619d40198388a807044407045bd87c2175c2de85dca803104421553ff87da4ff6284840ea7f707cc08d805aa7f3492c3b3922c99b313ac2818cd8a1230e6c1c69090a7ef073436a85d69ed70fb41f48f6a9f0313ac2818f80a7eb19cc1c449fd836606d492b81f303de20ec20083612606009c02491d5279a0e24339854d13f93d9e1cd838d1ecd4fce0e6929ca4c30f8493052d1876a4b429f8c3ed081d4fbe1f593ed88f61e6278dc47908ee3c6a8fdc405004e47ea9f5c22d045e0bda9f4c233045e038a9f3c0b10156025a861c4f90a1a430a9f2c40527c7049402e47f3891a1fca9f0c02708154f7e1dc93dd879617729edc51702bd4f6622284e4a7af0ed41e185dca7ab19844eb53d38c4618c42a453cfa79a0e22921c79124854f3633a80b704f54f2636592e8a7570f8436a91caa3ef0fdc8fb49fd804e01244fe89eea423108c99851b1816646c20bbc02302ed451e010914695630f7c90842178e2a085a557caaf15614ca61ec9328a59b0f84966531787da4b8a918c02324611d6e073875a82630a0409852538a264eaa1fac3f5262d48de0119252806b00d491b515987ba45628d6c02123594f1618193d286f70fd41bd53b986124f1299bc3ff266d4ede28a934ca63b0f8c98e437187ba0dc297dc40725f5477608a91dc80bf0f7402f836ca76b0f8c9cc478f85d21e3a9a0c73323714cd61469334a34f02bc8d346ff8cea1bfa8b4c65322d14b461e185daa53b0f849da5297a3920db2931c483096948e61898204a3bf043c0ac51c388ee131a8d8c0af087a4e228d2c6610a853f760648fdca30b46142fc51a382260cec0af45238a4615f486e516d88fa14442585159837e4a728a5c3d507da494c87fd1c9081d425e07a92389eb73d6c88d80409eb700a44f74dfb822a379624480de9b3b0c7c0ff429b85361a0a6c7c551106532861ed8ca09377009c8979307076a4ec48f649b7871a442a4d9c091003912a625483d0935f0d8c6fd41d583aa17724cac4d30499261e24492d082ef05dc1b649598822110249ec39522211e96172925a853b0c24347829d0f4a1b9a098c959026220ba491c3e500a1243603980dc91eb0d8401b91de91d30fc493148c7815e0342453cf5b212d220e3318095252d215e2f086e68f5f02dc09a46b585be205a11ec64b0475085e142864105761a3419687af0d5d07ae10b81eb0d6a24f411e89af0c06367211ec23d11ea26ca35ac23d1366085c1e783bd04b6175439e8972847b085c35a83cf077a215c2ea89b703d6274c11e893d0522220c3068741130d220e0248353062e0c5418989bb114e23a438380551c7d08f644189230e2a4f2415d86030479220e40b914b127a083c474485783d6085c4d785c9279d1ad60f58217118e43fc4d989af0d6a074c02485c9136e215c49e87151b3a363c300820f234223a242bc5c9136e190415985ab05be0b9c491829110ae45648e188e890af2434441804b002201243838713137626548b691b702aa23a40ab88a710ae025c02a80d5010237928ced1810c394566182868d0d5e) (ReplayFast.packedGroup 6 0x3246db8027081605d493c8aa1036e069c1d0879100b60564189911902f22fd64ac87829543002455083a324ae20ec0c98791047e0a4404f81630956077417c4b8b82ea002493c83d50b3e50ac573c7b70faa4ccc6ba4aa1a696151c00481e3265e2b9c30f851515ba13c46ba459f8362167a3adc883049e1974259459f801249e46db80bd0eb605d42cf863b0c5218e4a078bf5183a10c42a184230a5e25d23adc3d518b230445fb875b1835167e0048db7018e009c0d7817524f249dc30c9147088e0e8c2cf8b8b03461dec3c8805b15420c842618b9ea28f01241b0840124ae20ec08d87910332067c7ccc6ff071136de01381af1f320d842008c591076068ca07811b248536660c981b89833103c3bcc8090b6518d618983528b3f49e460d8d111b6630646e9802124ee18d46eb42358faa4cca0bad1471ac6008c00492791baa009c1ea92ab1b3206f496a87d30fa21de43da87bd222248449858ddb1a2a107420580c9013e0e8411a81750b3e36da96ad27926663752955c02324f237546108c2307aa4ccc3e987b5222248449858ddb1a2a10740648783036e069c88c8791066e05628a3c00924f237546108c2307aa425c99994271a29425e01380c9034606bc7cc87911075424e1ee836d0b7344ac2dc505f80e20072820c59b07e61e627d2c74106ad3dfe0e086ad13753dae18b870088eb11d496a4f3988723ce2796c4371e7132fe925842501ea31be99187b898a711ec26449ff8ac20e223b3c16b0a5516b602289fe8ab7166c2db455387621ed43f1853786d216b424e45218dea1a8a0b3c5210a6e154a093c04527dd00260048c79001231bc0358c5281371b7c3a2400981363f3404d855b02ce3cb4004812702d340247cf8f8a824f1d9c0049307024e484c8f692ab197e05a241ec36107451d9e2028e0d02523504004c7670012101c955803124b2009c0248f63036244bc1db91d7223202c482f939080130024093476798ee00240189259080e049c3b3939900e6048c026930903b51d9e92c8027009220f4058909327cd049e7b1909680133d0c94f8407255600c492c8f6302020f7463b81271f163c0480081bf02ee11e4075800901ae1d9c8854f39817e50ca796c09b1ae13b8e03780e7228d32f600094348c6b154429783dd1065001600290f126cd059e803809b8ab6059c65e94250c6a026c79d49ff88f24ca204dc63507aa0d747d2809b1ed627fc05e8ee31efe3cb47998f39208210e427893330b363d8c06287d30a323cc4223898309713dfe1ea910b28761edc2cd87d526663dfa771c3d506ba4a7c7b18ee32876166c7a64ee39e723b8c798804509fa11e48acd159081d41061ea8f2d1e661d6c7464f9f8b3650ea747cf670fa24cca4ffc02700820e8c0d3809b260e510c0ff409b9f4a18d4203925900624aac080809b017a02ac628827b019a27fc0928e8e81373d8c92c8101080e4aac7cf8031004e01240208597036e026c28c9041287e02c482f816f003a4ea61db912ea0bf18dc312842b0f0541067b19259020227fc2168121088e112a04dcf63253e51044ff8233045a18ec314842b01353e9631a80271f323e94983905f208247b4068921302d3009c955943703fe09ac0b4912ea3db09c49d4505f82523502747c3d51e8e3d04747875b89e21d6a7d2c1b11f3d3e863dd84e30b653e7e20383a318a250527ccc0411e6b06c41d141778a6a05da4ffcf6313fd333629a852f1e69325e87f910a93ff3d1477293f91d1d20f6203925900623334a1b475b887250ca31ac9ff00d60f54013835d009218d43ad90350362510c7d08f63192e417c3e987d1019a1ed48858f9f1f32507c7ce8fa500e611dc0628439260e066499484471079417e1ea943d192d3e860138049260a4964055812f1f4201cc0669438a083098c82f4fa187aa3d8c64b87d30f6a3e823adc06b13fe18d4202929f025200bc8f6810103621d6c82085551f0a008c29a805ea88b0b34098542d8a6a50b23adc02700621d6c066943fa86209ea3adc3d50a161d6c1f4840f287b1f4c3da910b24223a5a3adcf0b0eb63ac27d0d2111d4518d601383a30c6a50f42a393251f424c1430c8b96a87b484c0d192ab23da4c9c666812e8c6b009c2028e0d264a3d8c31a49ff80d6009c02083a3004e01042c781a7230206c4024943f2882510c88c89ff24b250f203bc077003927fe81a83d50242507c88585350f6e27fc3ea814d081d507e81a8f9f1f323bbc27c906308721f443e6941ea887484c9555441880a04a40179118a87f47546318535136150f60ff805aa877008c29a81bf00bd50e689783b7033140d61f483eb20693e8629a852f1f414e66706943703264dd613281b883a3074402650418b363f5a64bc40f20c614148204c8d8a5e26c231ac02700924dd49cc86290c6a18e48ea8c97192a32342a186df0a5e1ab44dc4ffd87d20fac7fe5437a55604bc8f65399804e4dd48eb9398a84b50947a554358f7a23a2a19c02108461e02666c027199a50c68eb912ea84b01ac7ea50a187da0fa48505375880a04a4017877aa223008c926509382fa060c00e8805876e01423c1c0c500e202623bdc1af034609ea358c6ef1b0d167e00388e88b3b02ac13d42138f7a44420bcc0c500e202ea0b3c0270ab601241b083730802201465e8e0d23aa4aa41d081671faa)) (q (ReplayFast.packedGroup 6 0xf041da92010db212d2a15c1b52855517621380750131516e32f842b0c6e152295ed2bd01c55166211841f1db506a60129230834306a40d0827aa70b11845314b8ba4961ee4886875f084a4fe40378b8b02024e14045419d8332067413d5217a42e0262a2bd1b904b6058a370c6e101bd4fde3c1809d046609ea8fac3e1282247d418d93f705561fd42d285d4a8ab07349ad54538baa51461e584b6a89f06ac987544d890a1392a25c3a10705512636a83e10bb94c7e317842a87f70fec23d8107263d16f636a85bca84f509c40493fea88f0c5c2fe543f83e250faa21c50921fd51063148682a87f07d413d543d81c650e603d863c998707dc7a640cb845a032a62bcc5707360e34661409b8c4218ac338809aa86f166c0fc5435a6ce017aa19c52f200950ae4fe9254a84f1aa42ad4baf8dca2eba849c5352125421e1cc838f210d50969ff941fa392470aa0bc4f7081d465e3c39196a82b14d4558479987f21e629f7c6a70ab542361c7908c811f1ee43af808e870f00b41c34fa19f420db29d1d287087e0e229ccc59b0b614e4635485b2a6cf14d42978f908b6b16d41d6840ea697005c04e532987621272991c6a720014c5629a8fa122154b263198430a4ab0e64a0b51e78cde19c43a55147a7024edc887d335281141060b180ab02bd124e2cd93f109264ca281cc9871de140661cc838f1cc940461da84dc9ffb03240b14f9f883e40027cdc03307053d9e12193ec9dff4444779d1c927e136de01381af24f20d8462c940f228d33467dd92f91f5d332e0d792769927166c8874c79884a11dc98a46bb87e23d9a0b4c169217105d629a852f1f7505a61c8908c81970a2413d400981960e2c02480271de6032c0ba8009071e40c2004c1750196002480c86bb02d1310e1c78f1682d3310c93c91bf18f20e3c0b44c798362505a621c38b19a24aa41c7908a8d77002480c803125f6101c065838b02ea009c02080cf225e475c9548c932485167e0198401070a05de92b819f1b3905a61ee87b1211a3bfc7d7411d883a0dc2069c23f013d032e0658175001240648df8f0081974064022817523ce4954065883b01a649647cf847902d23e6a069d019019620ec92a83dd23ce01140ba835d03a23f7c069811d207240fc818841f08f203c435690410fc2128a08ec0d302ea40640e88fdf019620ec92a83dd23ce0d7480084790d5a3ff2069d01924b2032e92a800902ea047462180cb02d2167a065c10102ea002480c91e724aa0474621811b20024fe408b80d3019605960ed804c8197101c01383dd23ce0124026912f03760edc8eb8ea708163e2c885853502ee1eec0b284e318f20074911911901961bfc03a900b07461b1c35d93370c79310e004901902ea310c0ba8009203207447ef8117023a49541ee91e706ba400423c86ad225e40440198c591b3a475c1319146988700c4203811b0202479c0138db7035e032489791d72486332c9fc8c42a4ab05d4803522d87ee3d9a8e1c02124a9425e03a842aa077144423e8826a03305d46b84f9b87ba0d747cd903f2062442c82087b29f3f3edc8558f9f207140467e68ffd9fbe011402781c1137640222cfc3dd06ba40ec7cd903f07ee167a781c59b249644ac6484175873205d2779c36123aa4aa23b7cb8b0ede48b2755c7e90b65167e022847b0b36167a065d2fb0062490c065823f0682027c63ec2f322420ac2627c4eb188b492c3f38b8a9837442c29a81c318352e2e23c842501de127a0bac00902ea2e2c62291bf189e49e41ea835d000613f4781901b0b5a0fb49644c4fa37e3d8c75583d506ba31f499987d30fa21ed48859211189e011423d93292025313e7798c4f212e3a2a755cf6324f24032622cf631889321e8e4930a988b49e41ea90112032321c642841f04061f4c3da921126163aac01190971f252e2e5c58fd51ec631140018fce988b49e47e84b8b988a2e2a765d42f266531fe404840e988b31140018f6318f631147b18c7d07d600c497d83d521e649dc6db82911d96103c3e987b522163e32622d259022e31141d6943b24f2009c7fe8c7f18b2451c0d78f8e988b4bec93c9259022e31146408c7f2231311697d8031004e49e47b19259022e403408093a307aa31fc78193f9188a0e8c62c914721e606bc1488ecb081e1f4c3da910b1f1d3b2e2738162988b49e4013803125f6102c0208c4521e52e2e0138f6324b2040408b943117160f5499184eb07d64bec20787d10f9a470c21c8ecb25f2332488c4ecb87aa4c8c1f58b8b09d6103c3e987b524221f443e691c30872009c93c8ecb18b2451c0d78f930046107c9854ecb804e3b2c1d1840aa64749e480c4b8ba4f200c497d8cd7218243cc13d8db71f8206dc5c590c4a5cb410c8198551208d4b5633a867109bd4aae0e086ad0b65306e3568fa09793060c04f4b8b87aa44443db90110faa080a0bac39902e92a8641d87cb8236045c88c417582ea35a22cfc7cb2215154e35680f10941000e20f84fd07aa0d7499987d30f6a154c98580030971080e1f592e482f31c8c1014175801249e40ba81790b3e0f546ba8d731aa24ccc278841f2876154c3e9459f801236dc064859e82f305d40049279004e2e2c20580c91b6e2a840bc8233045a025a550c67504ce09dc310862d18b2304460d8c010372152c21c85350b2a2f220bcc0091716) (ReplayFast.packedGroup 6 0x2e641108ace82eb0e540ba81ef872e49f20bac7c1046905a60578446824b342400f8d56805f35b4003c1ab000e4c1c10a804c800f4c0c6bd800702d227f40138b88800f001c55c941b13fa06d40178d5b1b8637040ba8daf0046363a017c1b50366001c55c941b13fa07bc0178c0117fe356469b8d6123f615442978d5f0aee418c3ee87d4805f13d4202802f024913d6a0d8007157213d20f7c1b50366001c55c941b1ac6308461191fb17f105a60d5930302d227b40f78f9493db06ac4fe81b506df0dbc7dd83911f5d0dbe1c6839b1f6507be0d581691d2a001c0b481ef24f227b47b191bf183e3e2c1b78f8e983f3ef47508fc51dee307c7e049ed835607bc0b48d011ab649e46af80071ac60dbe1ee942883df05a400381ef06de06ac7de8f2f1d360f744f68ee31de127b694f8f6328150dbe0b481b513da06ac74a802706de4f94793802107aa313c9a287b70faa142c9f84c4f9dc63bd21b7c3ed06dd27b60b481ab000e3e4a1b7c3d524221edc3ea840f2666142c79941ef9ae2340c0138169000e2ae40f793e5035651b20f7c3ed24221edc3ea89ec82d3001c981836f02d249e47b1937d237e50ac0f78c4f22161ee488683dd1d5a3fa4809901b1e0e03bc63c4c4fa17a3b8486590cf1e4a307e1ea8c4e83df0dbc0b491bf26fa49e41ae81ef07ba442c3d985e70b36070c7f1922d1df507be0039007036a05a41b78c1f13fa07bc9be8f63004e4fec93c8023000e06cc10d8219042a01441da91d7248619bc66d8cc919ae026c66c914a983f4c1c1b74169a606307c66189fd036a05a41c6839b213d330e60f930320123b2c88587b70faa0f7460f802726063bcc7068cc31d5a3b7c9f28ee31e0d3bce765910b0f6e1f541ee8c1f2606101476fcf4d20c6406a765cc1f000e4c0c8104c1fa856307a749ce93216e0e448454e93871a0e6c84e4c1f86de307c2aa85e69a5b10140174c1f86de001c60f83d507b63d8c8544c1f836a001c803836f000e0fb46968c1f253e3d8c90887b70faa103ca028f4a983f307c696cedf1d26349e2858efe98a7009c02e83b5042a0142030c02724ae016c1d18060983f3c147718f4a86df001c55c941b06de307c93c8d7115ce442a60fc1b506de49e40038dc31baa376c5fdd2c122212fe66a58dd528fe376a2f3c023285913d688587b70faa51ec69c436f804e506c1b793e528d50dbea0d85e717f2350c6df8d0d28ee13d41b74bf9800e2fe46888ecb1a292fe6573921093db4ccc207850b1a8d0dbe20083a11e5a3e6a003c0270092073c00393fb06de2fe40d58c0117fe06cc0d289ec97f30dbc60f8bf907aa2fea60fc1cf260606ac6b24bfb839e06ac6ad4bf997f60dbc0039279039e2fe40d58d011abe356c90884f11de52fee1b781cf035a35421b7c027000e0dbc4fe8b89a8be102a4f6d3831712490a1b7c1cf260635ec00381b513fa49e40e78bfb28320f544f6836f1a192fee0da89fd039e001c93c94190bcd2fe60e789fd2831179e6b88ae7246113265fd8bf904f50f9e6028c0304f50e9e03780ed2422108c11b923a800f27f400381cf036a0e8c01390fd00b9048e8e49110800f001c0dd81cf004e4c0c1f38401080a507ca0d81b5024606ac6b28d5b1a6e357c2f383d520c6184410d87d90fa2016c40a87cd02021322091d41f036a06940d9802700920efc8ea81cf2836101420083e7000e06ec98181710bce184410d805b02020e9c01181231b8a37046d788118a66363a091c1011a5a1f4c3e887b50f9a44446a48c1f1bba374c6ef84f902461b946298d268bcf06940d9802700920efc8ea905f03e6503402d436f9b5e0dbc6df44c99ac2356469b8d5f1ace154427c86e509910e9e1d383a907aa27b46a18dc51b5e36fc6e385510dca13ec40885e68993179c1d884c8800f001c013805d039e27f40da83a321fb4c9c092ce0d03e6301460189ee800f073c092941b000e009c02481ef03e62e261df91d5035606cc0da82150436417a003c1b5004e016c4fe81cf26060e8c9938d7b080a111c98189f503560e8c87e80071ac235645c48d5ea1fb0e8c1ea89ed1b7e2e246d74007a606001c87e8d76824b04940e7941b836a0e64a0d5419a8320e341cd8db4a83f04940e784011ae249ce1c68d6e9e730f541ed8dbc824b06ac0e7947502490dbe2998021084610e4939836e824b51c40e78027260651e469b8d651a02356c79c805d024a357c27c941f27e13ce60e78d011a6e10042028d591e72357aa3cd471039e009ca3c805d024a06d4a3e547fa2221edc3ea9062a8fb48c43db87d51a7235c4a3dd0631ae948c6011836b2222108c6894007800e35dc6bd92311add51dea3b8d42a8f3101420081cf1a7235c46818d751ade3ce627c8f38a8ef34346d78dbf09ea3ce2a38c1cf28e251d61ea8d70a8e70fb41f58dd6a8e3073ca354d2d881e34b4831850d1bb134b66a794171a8d349e0118d271a5e346c6998d2d1a5213e48a5546f9b2e03a46a4546d9a6e34747718d00a8d7347c69c8ee31a0551a62ed85d70b461522882d1110a6644126dbc1171b6d519e0888158a30f189c8c35465869e518e28a8162a0bf0efc92292d10cb21524316852520be09eaa30d3d50efe175aa2fc1b507454e860628040a4e71ecc3de92728d831b049d050c38a0a430a283c507214945463159150a403)))) (q (q (q (ReplayFast.packedGroup 6 0xa3411689d70c4232a2520ca41148e1c345254fffa57a037250bca8514860b1450b4ca984de27ba0d0c28d0622068499389d694f3126c24c896e940f03dc0e186ad1ffd12360338dc082cf17940b341a1851a0c44155822d091a0d4431581a094074954654839f196528065fe8c1701ee302a246c151267a0c4424690df227512361e083c70772123225fca01097e29dc2618a80897f130425f8a789403280c50084bd140d4cf61468311049e4c9e31182aaa63f2e4c68253179b0a01a46785303a67e35fa97bc6ad01f2109453952d9942a287424a8a1288bf117c2298a66832306540c8515987b245628f4c0c92715426e91091e921354b0692587b725531f5410152a787323f7a950c5f503fd4a662d483d09bdf1a9c6f7529187b643a293ec407004e00c40208eff015a4e9a93acd3d00ce33a2937c18315c506460c8801c8d331a6437d525183260812884c049080e4422874c0ef21d149061dd92d8a46314d4298907c87eb0fd4919910aa45f1a7c7af50938a4a05ba7c1cb39056a2da2666cccd0d3e3e0a252c3db083e4d742524fff87ba442c84987b907623ffa849c023212518c6311863095572c5c02a8aaaa45b18dc312842aa32702ac269812e8d3f1a7c79b85331ec11a7e29785311e5518c6318854a8a5316148cc43818dfe00741c080b9088d066e0cd852902dd123689d82ab00e6123434f51358232047c3bd50e1822247ba809c0c9005a0e840204b21862a0d4a58dc38f07e92a5e1668a9683f707ec8704ae385161dfa199c19320250cbe116828b04f509561998255065d2b6e56d82bd05ae0b545244adb95b628ac16d8b2095b70b141618a3895b30b5c1628b1a9533191c8c9882e952f0cac8b7882e952b2a5456c8a9709862b8a54acadb152a12f454c4adb897e130456d5021856e0b441648b20a037408489a901b16ed1dbe1ed876ea0431b8c8104b3b8e1e2cea7ddc3e11f75084e1c882129e0b0e6478246bb86be1aea90dc3d92531156e1ec855a988b0f6c622420387ae080a7c0c5051f01085e17e8216a4234b7c95451278a22449a0b5c53b02d5483e03992a080c30f5403051fb8c22515281dc11f207547461cc9210a35b0f6c8d644d1816e1342059c0b32521316e6288c5a8d3f012c34f45eb87ee17aa8afc3cb254d328608180058a02107c1ed847919424c4400287e0a29701cc95087c0a28b041c23d84f10f85449e23e92f6a22712fc7f151078a9e10dc377922f0806483a238c4e908e1426e910926d0306025a29ec02d213514e601391d124ed14ae29c853c82d705ac2af852a8f8f166c3e3929887870f0c2ea44d189a2490287ec6a70d5a3faa874c0211715433e06481588f931fec04b405787720ed402b87c906f1432e0c9924303f92f1622f844d08ca2f125d2c5f506421bf25d0d3471aad2dee5d090cb16f611a45d250cb88a611545c14bab8cb2457c2a54ba197422df422c8baaa16b3bfc0ff4c1f9e4a307c3bd50ada13e368c2108d08a13f108c20f8d0ea13b086c6a05021a26a406c810505f863e081280dc70f203540863838b74a0371c545f75013863e4f3259dc7070e1a2da2592c219052218d2574cae916de0b2459d4ae985a20b5c59249fb95d227ea7f4cae91fee14c46ab4ae98a5e14cc6b14ae595ca2b342b98ae89b33086c6cc4fc5a58a0fd27ddc6c924e93ece9e985d49f3700b429183849f2704548894f8f8a26449a7b3c6cb26853cce0cd85290acd1f0e1fc84390f860de25facbf5088d3cb614a86530e7e1a0a463c71528890a4e0ab8293118d1f062168f25183e1f04062877a8f8310b4039912124f63d9c21584130f813c96310931e955f108c210905694772a34544870d14f9283e5078aaf147628ac15b8a2c94770b2415e8a3a9e0b0f54a144cc78486062a056c0ab015a01722d1cd951a0e03bc691452b8b4614aa3d3c47d245e331c3d34effa22a0c7c02e4efb85161dec8f980769deb0f8436493429de7105c059807c9dc719543414ee198a2329a642ccc9261a3212765cf631d953b7e1168233220d3b2e314863b045a08cc215809c9d5b1b542594d8f8b420f849734d61800e002266dc22f045a072c1a282ee8f171ffc3c54cd980720072664c26b04d2097c13683e698a333240358c5099af0b3415d8b1e99933324616806718a133260038c6c9987011c1184c5387320e4c6514c4f8daa4faa610c3e124fd07de0fb84070b4218142fd423186c208c4119921a983f18a431d842a97f329541608a3a97330f8493786cf0bad14f629e926087e703dc1f945278a4e15925c4d0ad09de42d2567c65f228915de1ee857693fb13f420749f58a5a43a2109d43719260004109880693db14f499e47dd878212da3e0c2ab01c512e61eb84b90fa6080a047c08f06d51d6e146875a89eb0f6498b880907be4fba265c0f907e71ab425242358cba094a017c56d0745001e017800718e500be0179303000e3fe2017c00718e200ba0f9c3f30dca13cc21c84ca805f001c4fe802f1fd901861ec83d720fd00be030802f13fa001c013930303e644541da8051037608d40da8ff4846b15b42a88397074608d20f9c9fd004e07cc0da89ef07464e82030c4f500c2001c928883b1fd913d603081b506e60e8c27a457787b2368227ac02727f63d6a030c1b5005e27f401383a300c24ec4629423593ea) (ReplayFast.packedGroup 6 0xc3e02c82e9051a0d6406482510c4e4afc187836f178a296a187ca73061e29aa1b7c45f2709059e02c82e712460a3417485d704de089443a8193032e06549eb81a7007e44541c2816706dd21d60ab874106b10dbe51e92552605059e0ca819700b20ba417393d7007e0e140c991150bae069c51f81a3044a09bc0c685ab051a21d41ac91b70e822f4c24693030a660dbc0b38b9509362df243ac05905d20a340ab80c904a2189c95f84c18982125c5bd44c196f6126c5ed844f178d059e24c8497177e2c345db8bc10ade190c0b343c5950a29ac24a8a7a861f29c44418a6d0ade407a02cc28d078a016413783510192068c9ca429f877a0edc0c840e9860e0a7a06ec4c1061e4f4202cc0590ada4ef402c80dd0c4a03a41e2856d051a06e401c803f030e05f4264877f0aea223c446801c8eff22140f5801c899321d443b801c83430efc9cd4059878a0684264831504e6016411689b323b20a343bf8a1300b7009c02d4a13836212324d9c3c5034226cc8bd4a0982ae1cec1ab49b381920d5a441ca690e2629c20d0c1a1142e0f140c181d88343285c1e28d69034201640748a171ad628241068883034203a450b83c51ad6284c4d98a2308c2285447a8a1893674eec1468657049e218c432817d007226ca51dc18727a9288e5238a8f058a286a504ca2314520b145044a17878a4c34026818303b503762648315034203741e580e081bb132418a81a101ba0ee4070448d891a285c03280691ee5285e739806b1c291d6e7ef8fc900d63822246cf551c96019c81e40dd81d2132418a827300b232a41e281a111060a34116890d01ba03849ca824f22f600341e084830cc2018c3ad912f260606c40c185dd0c3e2e1c30c870523b21784246852f14862a1c50b829c91eb055c7d2475b8342132418a828d121a093c3308657110645ec0748ca9078a17540688157067e28ec8978feb03be285c5098dad06ce00fc47a448d970e4c0c2468df31cae4bdc73b40e989920c540d0828d0eb6055c074890d01a103a63ad8157153a0eec89780e8953b0a341e2875b02ae0d5c3a0873b01d22a7402692ad1bfe3d8c5544dff87ca175254ec75b02ae03a402683c5030616ac0ed47dd876a1f723adc4c9062a06843ad8dff121a2a74074cd6b1a3e03a469c4aa995523f9c07b80f11dd937de27891d297a72f4c24b849917652f4e5d3849b17a52aa67f38f7b01d23c8a551caa915463d740748f149553415c78980eb1eb12a8e07b80f11dd12a760d084c9062a37fc48683c50eb601644418f63225e01341da920524de2a745518e0901e23bac6fb80691dcd2a8e09d81491546126c5544a9d9e3204ec0a48a9d15520b1c9878fc89e333d4c7b780691c2138267e48fdf00d238226ffc75b15a137e698b8dbc8eb7132418a8059078a0684064875b248244bc1da83b9240a03846f5cdeb1bf24c3c6ff8f1900d23b32987ce5500d23f7a78ccdff01da01a478c4df99f923ad40768f0e9bd74b546f580691f9203e40788e869bd737fc6f580ef1bf14b567ef80f901e23a22920c75b1ae6340c07c8d6a995b3f240788d2099030ed41dc84e097cf3fac7f184f71fbd132614683c506a2032c310933c80b332a41e281a111060a341898be70c6a0d44065815702a219d431092d5049e243498781fd03fe01649208c8109924c340048c9f195a03c462652418966490439c85f8a61f0a341e2831306a205448d4c1fd235207fa970c151062a04ba640c4bf1901189614680910c4923460a888d090f321e444649ff806e0ffc4ff487990f2118443f448d891a352260bc00719e9302e6978d9701e2372a264c27704e6305c26480f118151a7e1db83c70961168e34f85a2a4eb0244068505b89ca14721e2c03f078928fe39e9156942349d47ef43c5844a0f124ebc3bb28a10f161e281a11106275c32e865703564e5450894111ec6416c5448a6108ca29ba509ca13147e0b14539505b8966055c0da92e095d727ec6d34a1193ae06ac9ca8621045a4c3c9a181ab272a275c33086570cba18840d08883045a284419e89ee94234d6410f83170bae0134575905b14763fac47a8a11142d4d0e4eb8621045a055c4f7833d0a3d4cf6064824e8a9b0e1c1c183ff0a994c9e341825b0e7e12ca970d46f1a5d4af633786710e8545e61b0925510ed416e36e8dad15162f86532905b1fcd299635586a920fd28f652c8a65092a296a508c36714dd275e14681ab13ad23d65328a3d058a28422b2c8f50ac924b62ed940725c1234618a8be0917322e4468892d0586224286fc4b70a3d3ffe20d86a30c79370e2e08542995319c418b80ca97cf0c4c339819f01952f867ff812a95d70c5419d890d114d0f160d583c495cb0b0c6b54ad1851a034254fcdc300ce33da525cd71102734e40338ce48d3f1a7c67e80f11a1d1a7e07691788c4b093c313807c878b0f14409828d27aa07ac4eb8621277608b4112821f28c227bc1128315067600fc34f43c590260a341e783c513ae18942b6822d044a0864875944721b9204e14689d70c42292c065831506762b440dd828d13ae18949ca93bb27aa15b41128ca928c200fc34f8b9717c215cc5f1469f8d3e204c5728a6102762a7a572c57517cd2b4614689d70c4a4eec9ea93950ada089410f803f15a232a457288130aea2baa654c0390ace0d840cd89b29497)) (q (ReplayFast.packedGroup 6 0xb9c174828d045a055c50b80cb030e4f0c04887dd11a2243401c892d21be0ef41e283b7003a0d6429281b50a890f1613983c521260072496c26f034a0d62486c8d100c64f0c04881870cc20f341e3854b0a4a3362468c05905d20b9c0ab8a17051a018c06581870fba05b428f47dd844a162c1ac826f03710a7691e854a85270edc2ed854a82db275c94e4169862608741ac40cb82da05a43a08157142e28fc02c82e901962fac24d8bb8819705b40b4872f0e82016419c870502ae285c16e82e905660a341168293053a126c01f81931702032c33a845917450a763a08bbb007e11945ce4293853a126c58b8bef16a643ac1498be8853b2c2c5de8b4921d62ed4149c5e5053905b63a08a3f02ae285c5448a6f007e1194530416982ae0a34068805905ce0134149805904861cbc3a0833902ae285c031866105ce0ba44eb850f253a05a4316854a82d3016417489b30fba275c121809100c61984146822d02da44cc0b48544852723440ab8292878b4ecc1e248d180b20d1c7e7462f8202016a2decfcd07323f2a217c31704990f161b283b7125a152a19ac3170e520d62073c5bd1a56343c0738d44861f34946d180ef1a11040e967820080c7040c99a81a3012a198c0318335061e032a19ac05902060254146833701a10c3e317842e8323289451e416787720ed418a831709c9040e18780590486059c173822d009a0f140818191066a358454f853514450cd66d0806b1afe0cd44f743c591a20c3c02c82e7009a090c0b383c502052346064830e878b352c69f85351a6d06466118c010a6a303a081c05905d229741e28157061e0b9c026803f0486024403182dd051a08b451f819111a224340818d3f1a36107c5358aa501aa2d1a081ca63083e349467580eb02062812531ca6b02762a9252ec30f00b2018c0b382e7009a368c0648d6111190c3e146830f01a116f62de916119fd16f607a80eb19f90c3e2de805905ce0ba41468157068a0cdc52e804d061e0f142d78a5f14c635fc29781b11b11298e1068d031ada0f9c21281931619297e6b481bf1aa1297602c83450b7a018c52e8d7303a2297a52ec0590692055c01f806305ce01346d187fb213e297456445bd80c6059c02c82e705d22b440ab85bd061e01346e645bd866e0d1417382e9009a16f2512ca250936125c5ca4a25970a12645be45bd984637346d48d151b16032c212820d032616f45124a5f9f9e06fc7c6453d862a0c4c02d41918092001c013851f06721d0429e9325037244541df819094bb2b4c2348ad4947f195c3378059051a4ef43418339034e032a2dec5bd1626125c58645bd89361264584459980122e1a1e2cbd307890c3e96c8599061e2b822ccc49b09322b4a187c49715ad0a4e6a2806b1b7904ae1e7938c80c70164146822d061e055c50b82930256091c99380630e820ce401f853da1d61662031c30f02ae28fc031412b861e055c5684063861e055c02c82dd051a018c94780d080c70164174830f02ae285c25b83b713661f74146853d0a1e0344048812b23ca16f40138a5d00c516f602c830f02ae0b9c9128a4a82570c542de812a94bb0c4c0cc4a239ab6019c671453d80b20ba41878157142e0a4c4d987dd13ae0a34068851d0e5e1d0419c873f02d219cc01f859882d30164123809105ba0ba4146822d02da14f40b48ffe85270c3c0ab828d24ea0a4a2dec00706b10a4e146805905d20c3c0ab8a17136616f433a93b30526090c51145bd80b20ba41878157142e1f7416e85bd0ce2298c1dc8a5f000e297446884e494bf0a3402c830f02ae09dc52f4a63851a0164174830f02ae285c2de8277096e11f452e8a5f81a2090c0dc4a5d82ae0d1c28e45bd861e055c2de8317051a1cbc1ac822d13dd296e92a9077072641ba2dec059061e055c14685bd048e0342521d4191b4d16f602c82e9061e055c50b89b30fba275c16e828d045a16f40b683150672416c51fc47d0a3905b61b2822d019647cc0b6801c944706440658335037126ce1de83cd096d16f68998ffe861f016417484b3266a068c02c82e909660254116830f066e4bb4879430f80b20ba450b84b282cf08b402c82e905ce059c4d985d7061e1d0450b85bd0a3d285e146809501a1130612180d0897f041c3b7430f80b2075c116828d05d20b9c0b38ca91366285c18a831306720cd45118095048616f43fd93d7240a06542eb930303720c3c01c8581007e0e140b484c1097e421c51e4a23851a01640b3822d05d20b9c4d980d0942f075c17482e70bae032c1128a1397fa30240358c1493674f5c1a28151066e43cc0eb91ef12472fcc604488d9a8a36f40338cf0910737440778d1890eb0ef41e785dc88bf0edc1e485dc861f3c644418d84832b4f5c64093dd09c1059e0b381a32669059e02c82e905ce175c11293d704de064c0ca911512460a3443a81970b7a059c18781a3034e00fc1c2845f06b2180c6d18f19091a052444192e51f3a14cc5e7488380ca33c222fc1a70346016417482e7051a0b740a880c904a2189c22f83b9053e038403e445f8bae17742d09370861f09bc13b822d223200fc02c82e702ce248c1378197032a068c187436f8ade420a187c05905d20b9c9eb83850bae28fc2de828d044a21d41878349091a4c0c1b7845f14c6297c2b78a5c88bf10341c8908486df29fc53d857514b5) (ReplayFast.packedGroup 6 0x2f7c8aa85f898d70f6c3f591ac98d313f45be4c65890a4dca631c48726e52bb62118ecc938f2bb4578870d15bd257e2a481c90a8507ae0f5895f0aea271a630d1bb0fc60f6428186a72652486262bd1b32781167614b859c810b02146064c53852208948db421d85d21ce4144821d0c69311e5ee8cff01f2351261fcf5309fa3d4261ec8f70e2a23ca5eecd3d17ba365203bc04b005201da209c413085530de3a880c08283050402a8e0e986b06142a34c3387da4562176c2ed24dd30c610782ff066130be0138040985b0a4410f835298570a4410f835098530bfc19540fba1de03ec3b987a2983b4a1c1c44c198caa25f24f4c7db13d130560088096821703540854c0d84fe08f2601c49b1d152ffe0438083108d0166335818f00b12fce051936897e30a2417383528187030c01c4be98b120e8a5efc5f9033e17f25eec0f501ee341a5e9cf330ace0d9400e4bcf8b4218042fc4bc781564b825e2d07f24623ea25e0ca5f1af12efe6b581c11ad1282e1608a0a958f17948284ac395862b1a5dec52b22112ede365824303a64dda2cec1930b3929a6297839d1f4105b636a816c93af29a44eb416da53a29a40b64bb597aa2f5c38a8b64972b14549e34b6b9f7618345b54b7b8caa4e725b5c9ed25992d1e1c791c295ef14c42d94af597ba2f7c38a8b6a95e718149754ac584ca0984099423b810e08ea561caf3158a1c1c5614af38e1e1c2c5794ac795ee2b1c38a8af48a5711fc1e683c10a552c460e98cc695330a0454c4b0d8cb610aa584c6b70d8626ba56bc6bf0da226ba2d8c7b9221a1eec27180f90d5a128c1d885b095ab197412740d980de11e4212924b0f661ee4878875f221a036236cc6930db1135e26b936095a7063c2f286e882170c1c8da810b0eee1e8a1d9c47707ee0eca568c2b105e507e61cd81f8955302fc2394aa587be1a9c7558dee953f1b7487e8bb2953b037c2d14a91837e3f22543c68d01d12a160348e169503105c1c44a7b852205a2536ca6d15221c4453f4a6d8e1e1c645404a6987964a0c94a4381808e0e02531c6791735297677f812e806f00dc2b08384947f13f451ec3d71ed2103a512c3e9087213c42634a23a5a6203250bc6ad262928162d0860527e5273e9d8805c93671afc31e47998b42146428f84030c0647e2256c0430f3112a625684a892fb0a54340473f852a1cfc77147f1863e48aa2cec31f0b391f5e32582cd04710a6e32a829a8ec7121c26d425785061d8c3d5825701810a3e32b93be84a3195c1478250817302e499c45e38d3245f42ed43a987620ea4274841f09390dde21c83b107520eb41c984f10fae1fc426285e326664b141bb47d787260ea43eb9332921b24340149118921b01040d390f290f30fbc1f68cf890330d3c7c7463b895610aa31cc549248913066388c85180631b40d58ecb1ec618a431d84330c7216ac2a58c3d18f63184212803d0a6a2ec212fc38d2581084e23b87c28197055402e403d84d609a412f826d07ce1554065800718ee084c01e8c850b36032c40c8bff035a130240cc213007a303464283990bcd084e62880cb190a0f6401e8cc319b606ac109861318a620642f38c6b284e319240ccc8507b221e4a138cb88427330c7b18c850b363b2c1098f9119aa32c4623890d1561084e64288192436201c40587bd0f6e084c49e8ca318ae442c634493d804a24f201ec03d1911243640c890c842730bc1098c30851b1c1c3848b10819731dc01e8c850b5618642ca89cf190a25f44d98c070b56032c14649b380fe32142cd81b10b5618a431d80471ec6330c2198a05136600240138cab23aa314c2108952940b318c6479415192926ce66181b118a626ca4e7cc850b5631444e78c071d9630f24e7c00927c230fa4beccb7193632142d5897c936732144d985e700d230aa4d9c069185d25f60048069186d25d60b881da921b14d4658403d807a3322260cc1d181a0e6c0fc802303562ffa065c0cb17e109362d58c84807b0934135825f007a073c89681b8807b3214260824d007923462b989b4807b31dc034803d1ac231c201ecf631986011c31c86290c7630c461a8c33072a150c7658c2f185210cc297842512ea2dfc01e91d48a4b358465344c1849a13042928f63190a31ec0d58cc307be31dc6418c8b18c231d41f483950d4e140c2988c1890f33b8466d8c9c8a4b1304126861e8983182c636428d9ac2323a126c609049a0a340139430851b31b4616806918ed09363008609180e032e6b08c0c80c7136419180b7049a18cc22440598616028c3aa403b8bf61bf201cc03901924f0c031403980b20a3426088d100b200e419c80cb147e018c33082e705d20a341169335269a26cc43c8525007600b48f9890d1ae521e643c897d1ae526ce1b283c90a92152c30682928a4b0a34031914f012200744d985250cc215224d9c0630196016401c8339147e0ba4116858b0e8619c488c492d80ce339a486c191182a0e4c60848d180b20b9c02647dd8d4e2f5a351c363076e12d42194545800e14f41ac43c58d4626ba01cc0630cc2016417382e9051a08b40c393c3007224b499a87dd0122151446881b506b2016417480cb266a12cc65482e7009a28fc0318661045a0f1443c89cf12fa3742468d4690a8d15163ee892d00720ef41db801d078a14941ac81b50a91032e031866100b2))) (q (q (ReplayFast.packedGroup 6 0xa6e66a829a828b259c4de83671301025604a814512e6222a14dd12312c10976475836711c1091e45483671141079e1b28361231e25720a2ccff0e2a223a09ec05d0401043607d85ef0bea25040c788dc81f7063467f8e8b06ca0d842b58941031e2374190909c81a3398c096409599fe1c54192801905a6034403f829b1d163ffc8429155012a025c42d927b0132091c0a2892b05fa03ec457832309a64bbc12e40fb86c6035407d84910855025667f829b1ffe42148aa83251d1601fc169871506c220a4457813d09a20c0404a91a7122626544c7822904fa08f4495866d014e1e143c3869d05521d543ba87ab174a12ec086832903ce2372268c13d00fe0b4c00c809d12f6091c24d892b05fa035407d429b8032134414d87fb0139134600c87c884bb25043cd866b19fe3ffc8429155064a3a2c03f82d30e2a0d941b1849108524534495822b05fa265404a885b0506051407d80d5115e41fc26885f5131e2374052818f186e09724cac07f05a60064489809704fa08f43c2879d150e22bc414c32302a6464a3cdc66b19fe42147ff83251d161c541b1842b2242198c9788ba51226263c46e822904fa08f417f818f0f0a1d5405388af0d670c8c4ca40d18d6620a47498cff0e2a10b4068879b1225034667f8fff210a0c9474582d30e2a0d941b18361045209f411e87851d7e3f148d3898f086219b43118ba511ba0bfc8c78297128203440c787549d7f0b4c13e823d0f1a1d4467f87151ffe42141b1814508624bc44c780a501813a4e67f8715078e0edc25b897b09364ea468748298d6620a42cb9245085a0edc7498953093644bc6874e93a2b245a42c98cd593620d9c4bc48298d66491421682d322b233fc1b091231052335476c8ebf1a261a9c0eb8e9299ab0e441cd8ec6905333fc38b895712a6259c7389219109a11444aa46b38d661fec67f871522b21e6c414842312f520a61b1866308651e6e1e383b706c63352359c2d319fe1c541929159078e0edc1b2836306c24c9c24884b5096e49147459085122608a413e864b01023f148d3898f086219b4311865f174a26d446e82ff231e0a5c4a0818f01a21d543cd8785105220043eb85350a661acc374868d0bc24a8c49540d18142029c0688153115d4c9e67f9327085a25cc98753278e2a244c043842d12f52ffe5ff89050102213a987c979010e2442970d24112894b666848d9101da3492969c09d0536025a922c3c7076e0d8c25b86550861419e9229066a58b455418e424786ca0d8c8478247229945561e3801901c6455406f5085a10a1c5438789dc99ab335425b52c1933a26be3388691007a26ba956c65b06c610aa94ec03d128937ee6fd82a8a533226404388a0a52b26040438914a34b0d948d2521b8036486a941c22103b949d64ce926f8e322722922d24513521c3c4d052458e321c444ec524193a21c444ce523d8b16151a918c9970e3226d2915c3610b220e8a90dd169031548661b183611ed1481619085f52139398e00783bf00ba44542fa8e62a3f30a6c3fd8655012e10c28f2c9c913a21c1c4e651d38e1a27228dac65b06c610c2351c3c70caa1a8a8d5ccff0032025c04e81570536395a8c6c3c9077e45861899446a2b34ea46b6515589a60aa22d7c8cd136216bc4e6514fa29e45544d4870713494556386871313b9453e4ea89d90e122682065c00f077e032a894c313235143be1c99022863b0c748bb4fff9ffe275438c89a4a1d7113c4c2509792f218ee32d863aa127116449b508593b21c2c4ea507f99fe3ffc38a870b1cc6276282dccff129a2524383871312a2398c49d5057928a083c477503d87920edc1df86010bf615f42ea502f87920edc2ed858b08bd407e14889449fff1c5438b89a09f8b216c38a884a843b0a4400d821d031636627d2c263225127161b28361233227127d0c36506c246644d64f69899e1102799c6710d2226ba2b8c57112061f5e13e87d69e2b2c948a181a08ae326e42b889649e27233c2b788c89dcf0f241df8c53052205a42ff48d19dce23444ad4ee78ae23b9a61ec96312ca1c1c4b348dd987a2372776c361205e15448114eeb8ca61522774c1cf1ad93b9e2b789629dc30f241db918d0d02194c2ea4ecd874625824a0c9c313821c544a04eab9266258c38a89649d1727344e487151289395e4ce89cd0e262722725c9d10e16273270ace1508d2114c4c74e1592c611544aa4e0f878e0efc9d984e49c13221c1ba887c9bff065c2b54d4f9bfe33ec0038fd900d6353a6ffc0671a9d37ce0ed805091a724041608918856f37cc15b82bb11a537ce45e82c5129937be1e483bf1b2b19cc13982770ce207f42ff4d7980d2381268dc84310ca020445b4cff876e44bc6be4cdb842a17ea66ac66308611db63b68202997f166ca1a4cb781da32da65cc96f196225ea65bc3db00420362658c36306c211b422a884f26ae25a2655c6590a8532a61b1801901924e22651c4bd112532764398919058e253255cc4050092121c94c4577957215dc7fb4c9b84ca46aa64ac02d289522366de8d45111a01ac0038d8497f33f149994a4997f20ad41668a48991f3e440e18d969917012c2418c20991314447fe4c8380f64d5263dc09f212e025a119c53f1aed01ee119807b26e531d61f59416988f0f6c9b24bdd87b632fa079cc4717ba03dc0798d0e98e3) (ReplayFast.packedGroup 6 0x42c0f6810d0212028c45641ed8032003c05e833b0696063411291e50ce209ec90c80ba821b0294143805901420d1467f866701f6042472b91e5115a4554847888b12520354115868d058e0c1ca0e410980b2089405040fd81fa219416388ba81fb0b6c162886e81f7055408540a180b233fc05287130cce041404a8365001e3a2c4a8893b01fa212c1438109123208ac07d905b0646134c35985e10bea17bc304860521aa455409a862311ba25042a180a1060a063c49f87970ffe4bf207dc095014a33fc389893b01fa212c084891904560a1c082895100b20824333889d01460c1c08680fb060e08ac74593530f42088410d82b722922372086ce8b0bc217d42f788dd128201549a74109820a02544a882a9099e117449b40fd99fe02943898095127604144a8813702a6455418e80e880b333fc0528713020a025402c895112764b1467f80a50e26025402c893b020a25441b080fd00c6054c49b845d109503f602c80a5026e03a604a889d12321a344398c9d01d203543d087a30f121dcc07e8491093624d4084884b08de2404216828100fe08f2084c3070456041404a895119fe3a2c086935280b333fc052871300b204244408667020a05540ab88611126222c437883f060e10ac1aa822b050e028c2f085ef10ce221c02a818f17e607b4400820d25fa2194442858b0b8a30d2084c105078e0064440815501be0304449405999fe02943898105078e006402c8109229e1bac06f80c082130c441e3801902aa037c084815705ba05540658751026e1d5418488b28eab055c00c82dd012e032c1db912f06aa244442c8081263d0c2646a885f05b60a1c051830885bb0c4414482dd06a50c2642f891501020c223a8c019078e037c18883b7225e1d54158869d11aa22cc47c80550ea11d56188810985be44ea02cc3b7225e33fc0528713020a04244908929126205540ab80cb062e226c424828706aa236402a842b0bde24943a888bb17e223f411482d9010201643c28c0c8ea30834673442b82ae003c8ce4355862e032c2fa9250821300641e380e306aa0b1c11580a50cce04dc0828cff001e10ac8a7815502ae22cc42f830701aa2a1c14380a30f461e7c3c98777031a042402a912911f110ae67f80a50e26003c1df831717e210ac72b86eb00ba12ec8b388e68dd70d840a8806310aa11744c244bb876e44bc23288a488570edc897836306c205540ab80cb232210ac232884108ba3da4451446581aa015466f442b8032025c44b884511ae03540408cfc86ab0b1c1158cff014a1c4c3338137020a003c1aa88c511aa05540ab8317112a210c18380d5150e0a1c05187a10f461e543bb818d021246a402a88b486ab00641e380e319fe04141aa846508550d561db912f2316453c1aa88f888cb0edc897918b19fe029438984bb0dd6032c23280d519be01a469446eba40a239a25dc3b7225e33fc0528713078e348406a8465096a239c6c28ba5224229e2232c1550196459c44b442b876e44bc8c58e5711de0d560659190814b041404a894913b20c5c052835517e2233c40289c90207003c8c588f30bea040c4d54355812a25241a2810513b233fc44793a906aa395c0aa9155115e423c49580d5058e348a1aad3a9111e088c467928915ca24aa085c2251cad02964898095129204144ec8cff06aa395c05282b32285029604a894912260d54052842b10b6042c606442b934202544a4810513b20f1c1db801902a222bc06f888f096a44bc24c80c11256035469540c1862e45da052c095129204144ec8317078e00643c2879d014a216c0a888af01be223c54391771255029608289d906c2030405180a5115e018c4c740c18f1a1d44489827f026e0304085c081111d041604a8cff0dc610ac8a791e508ca1c1c4a4810b122604141aac13702aa055c457885b111e028c13f808105b20c2611e8c370f1904161128105062205a61488358820b33fc383810514f623ca082ccff0e0e24ac112891305820c2434583c706ca00641b091490f3e20d41488359062a22bc072918f1dce27042f28f4d0dd60414783410b8856025467f84650e0e252437191e5229e0a24085816906aa33fc383892b076e12ec1738051001e0efc335d115149512ee447835704464ea457288ce86ab0a2418882dd06a9042e67f8707078e006409b815502ae22bc06f885b111e028c085892b06220b7489d410b8d160d8c1b082c7021612ec2618441131d13460078040878b0f241e3827306220f12237c3631041119621589d519fe1b8c8f2846512fe13442ca846f1879134667f842b0dc60d84232897f13aa003c41e8c3d0cd60102232ccff08561b8c8f2915906c211944dc83670eaa2592232c42b13aa33fc37191e506c22fa42328c3c885733fc21584d106020bf48ac8f2d053513464e68709133910ae17e85930fb50bf604a91590602251449a9169245624fc1b38932812b456467f80950dc61c2c8428e4b24560c048b4896512fe0d9c4dc4095812a33fc17e8325085626e42688eab1d161dd61b087558b2a0e8a268c9d522b20d9c4bf846f86c211bc335885c88570c9417e80950856275467f8eab06c21344232897f0cd7469c22c899089a3275467f8eab08de2172215c2fd19fe0c94745836117d10bf68b4809522b226e4180897f06ce0bf2180c363003247e217ed12312c9)) (q (ReplayFast.packedGroup 6 0xe34722445f86c60d84660442b8b2a0fce49985931292424c1f2c00f276646021e2c20111e50c2685a9114807700ec11280950c2606ac01d83b7044201441848d76812b025402c894c86130edc01d822100a208941b0883d06120f1491e861119fe456492a8eaa878b0f241db83c486130f241db8309078b17741aac3611fd2256c92a8d6c807745641b08365007615b48cc83c9076e0efc4df8355139208542ea89b10a5e14cc0d58fb50aa2358c7e38cdb00a108561e483b706ca0c24329818504290d561b08365007615b48cc89bf0ae615bc4b089b1035600fc2a488590cbe119c4bc42158bb6150a01dc1b5007506b641182bb22b60caa01dc3c9076e00ec2ea901d007626c47fa81ab26cd00ee1e483b706ca0efc1b082150e0a025402c8105129a277410f8219062e176c01d91990a8617ec31186fc80770f241df81ad0afa18c401d4215a27a27240da89cd04120d941aa821f042a257c4a288ef0cc20f121aac9cd07920edc2ed88cd0a8e46940b8835512210f1648882ff050a2a5a1aac2d702610d2e1b2863f0c9219042a589b4866b016438289631236240c1608a98863b226c160889886170b3415d88fc86130d9477543079dbe513a085c26d0215042607c8108860b0c8495042fd862e0f12162c72b1cc50ade2308cb08477193c11d42878c1620620eac3e503a909fe016854c847b0b4456c40a58732029206ec70901b902a605486248457105426b403787fe00da0bcc31702f101663528058845308b477d41ed81de2e2a0c6c3d90b69023e010808e8273008c882410d87b64c42085c265274504261ef8c7881fb0f7c78140fb87ba4ada075c3bb22bd03a60758ca0800b03ac00240d58a1e1e9a060c3df07e502961ea9424813719bc04d40a387ba1572001c399000502861ef8c9080c70d941b0852880b3018c02c8cff0142028c72b8c53229d028e06080a501460346007836123020e8a052c0a510b2030601f80a2814b029408289d1243211744c640a788ba2162052c0a11391028e0518961014a45641b081b524a90296031810513a20c5c02c8095203e0d62051c0a100c601640828cff078e0d8c1df8361052208946298c9b06b2276461e831527b2112422c89928143448c050830100c604148ac80a31e5a0512051c05900c60a5419a800f008206d473840a180c60a5402c810512e6274419a80a10caa06d44be40a192e602844b0916919aa4562050c05900c60a54082897313a20cd410484c1062e19bc1e483c706c60efc1b080a10fb64d5c34185830c4610bc37e84dd0bf602aca1f40a180c60a547718973133a25e4231885880c70bf467f809500b22524389893b0a3a025467f89490e2624ec0318901050208a40828951099e134c49b889d0142029c04a89490cce33fc745810512a20d941b1869d229a4a945d285e10bde23744a0830b031e1e5c3ff92fd089e24fc32f8934814322744a480a310e5018e082809512a233fc1b283630ff62524389893b10e602848a68063126e0294269889d01d204e4425846f089e24d2052c095020a254402c87fb129233fc389893b22aa3a2c05280d1113902961b18365020a02544a880a1229a1fec4a488730202028e09d80e880c70d8c1b28105012a2544050914d0ff6252467f8713127621cc1b084cf00c6436444e80e90272212a050c09500b21fec4a48cff0e2624ec1e383b70cc6437a042c1870a910166042809500b20c0449a83c7076e006443984b709361fec480809d225e028a042c059020a0f1c1db8019052a02841808157096e026405280c128820212060c3b7225e0c041e384b7020a1fec4c08893122a126c051c0871a1d021619b82b300320c040ab83c702aa037c14a866f001e486405d827b031a45dc05187fb0109028e1808849123a114448f4085803202641e380df010a2264423886b120a03540418c02810b08ac00c8099076e44bc0428bff1a1e126c42788a112d209fc0518c0d060e0302042c22b10f6218441f887d060e09fc0518085018319b487a40a58032055c04c83b7225e0f1c0aa80df0cde003c2d18893062e471490c8209017613044f740a180b204141e38363077e0d84050827104d20c5c18a8311078a0cdc4d489311166138432b8449122a264c16091128143016414a94410142016414a8353003202940608bf125a64ea402c86a300320b7c1e380e322d203ec8ac801b001e03f4084877f10f60d9c8cd84c882130d8424c8d2b2336343c5ff8dbd1b6205441c6929901aa246a07ec6a322d245644cb896f06ce466c4ab40fb878e0edc25a40c1820a0164050916908be03043fd82f68183201400c82dd24362f0446a8dfb01810296050805901f6201446683c9076e176c0528bc081f7028402c829506a60f1c1db82df17e212d48d586a301fa042400c83c701c62674488892901f6222a084c66f0b2e4eba07ec29522b225f4770865311164c3c4d88a791db214bc76d40fb92f245cc45640a18142087c40240a1843e028402c80a58ff6486a050c345020a01649dd80a525120282052c8d5122a0b5c6b540a181fa35aa02cc10519fe0f1c00c80a50e260164050833b068a03ec0848e5710aa088c0a88805118a220406f913b15ca2482084c345078e00640aa81572752037c41f885910be088c060884315ca212207dccff00b2028410484c101f6) (ReplayFast.packedGroup 6 0x11b44c7428390aa216c22a8850840f0f1c1b183bf06c2110422280b709c108160c9936283cf0ce40ef414d88ba115c4d0413f8ade231a06ec09506c20e8c06e413d801e0efc8a881350326445206ec14d01ba1b8c02c809506ca0d848c7803b078e0edc0078019027a099c13b866f03721d1c020813f0506061c0c280511426054c205851505f22a74103413f86c232646628ccf19660e34035813f02a6317a09ec09501ba053401d813d040a079a163c9cf222908161b08a5a83cf00f41b28361231e003c0f38933040a01042ce813e840b1b8c1e483bf0bfe237c1078ac6827f1b8c1b1800f077e0174707889f21b2255426190af209201a473e413d807a025406e803b001e0efc10281e7027e17842f288df09a2167409e413f801e010406e814d00760d941b0918f012a0814499830300b21c1497988350f0e1b8c1e483b7077e0a5c163813f0bfe0bf68978d8c827f0a5c41c915b106a1e1c02c8705007a36642ce8171113e1f5c09f890304aa060c16888be858f079c108820f117e237c6cc8171030a060c2b84205872e0d8492a8361073e41aa0a6c141001e00ec020803d077e05349d4919100ba0544509859c829b0504007803b012a0374371829100820d941b0918f07920efc88a85ff0c320b1c87c912d260649542d580590e821cf43458705007a079c4b188df0c82063c2f2814d106a20dc3fb87fd0d5e4bf4159895b040a150417e42c7807602541b28361231e0efc007911502820a4402c87410e7a0f1c1db826f03464ea498182050692123414185490cbe12bc92a8d7312ae12544a9428391a23e844ae85751381081e44788870ae621da102c03b001e01049d483c7076e00641a88151081645e425a8a9c829b179418640dd80b202541b080dd0e7a1d0439689d913520e8c234896681bb053404a836101ba27141d1803b001e0d844b38041276649544c9837520463964034906a81bb02541b083a3040e01643958725012a0d941b0918f0076003c020820501ba2704234899881bb03744a48469127503761b080dd134223cc206820f24aa409206ec3610ae640dc10788e727660374471420586c2258c4ab846112a6469c70a414d812a00f401d800f077e44540c98141060a0efc007805d222a0d844b38041140616720a0c09510790416082814b029a24ea082c84b029e215206ec573081a0dd48444095812a041402c872d0e82181c30680dd062216542c5836506c2463c01d814124a20f1416f80590c1a4ea40d881e28283041402c860d00760812082c0950b2a164c4b289d5020a1d040a040dd8696037430093a903624a0a06ec595012a164c082874101ba25944ea814188d2269206ec56d0b2a164c2c58095069604143a0872d0506183401d814101ba246c49584691241037619f8741001e0efc16381e712c6256c4ab831d00ba227c92880dd11be20dc3fe8ad2863b0544236884c858f0d2401e800f077e0b1c7e48fdf00d20c7488a805d0012045c0c98c9f23b10c761b08e51071a394a163c2c705820edc897886b0306078a0a0c0950e8218341a58595052200ec00783bf066a0d4418a83131dfe1d6c0ed8183063a0f94160890311ae050448543e59236248446c8141881a050219ac56d0b2a164c04a834b0e821c141e383b700320acc9d482e7096a038c26783e500320f1c071801b001e0cd421584c8899f26844858881153210ae03f80e687cb164c2068469111e052424c8f6e850727644b38469135104162ca8095052200f401d8059020a27743388283236d0d2e04a803b205e08148c8858b0b2a0d941b0918f0696186c3a0872d078b0edc0289303170e06c452f88bf1192232c46a88b5118a14d42f2840d1f7d0d2e04a91910b2a0d941b0918f007a00ec1e483bf0c0e37bc2ff8ee705070c5c4864205801245620d6d0b50401025604a86070076003c1df81ad222a3bfc6a041ad835a10ac0d880950c0e164c01d836306c2083c267834b04fa0a14141891311e6216c99a8193040e081426b8e0f12f609c4224844d131d0d2e0d6842b041e0254303859300760f140d6842b041e025430387050b1615b401d834b137223dc3218193040e081418c84d70cf6277417d892f1162206c1f2868f106226442618668869700ec21581ad041e133c04a86070696117c26b845911c5135e0c9905e869715b404a87050362164c306834b0cf6206c418803b085606b410784cf0c0e135c28782070e5611a4473450f840223e226bc1ad0856083c04a860700764f14100889709860f9447144cf812a181c2ca820111bd06b621581b1012a181c30687050b16164c2ca856d007606b44b2896306960a1433d882322b6133c0a38876899f0a142878c3105f6494446f41ad80760d840d69023073240c20d6c42b03620254303860d0e0a164c2b6836506c2463c01d846f035a270c4e0834b050a19ec411915b099e080447644cf93820a144e180950e0a015461488ab05a6117c70441ad807611bc1ba80950e0a162c2c9856d035a0bfc267805508be22bc26b850f850a0cc43d6881f0cf6190432189b889af04fc0a593b31081133e17f8705131e26444c48641050a19ec40d88230ff2456c56983311326053c3958984835b025430387050b2615b401d83e5131e26444718641050a064c10283190cf60bec0d6891e893745bc198446f9c82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170430b40e5815a04fc382841d007600e4174818e807300f401d8f33044a0a44382801b00320d4c07282710282062c01c809922c9065e007840a8283065c01d413f80760894382841d0036188432c865d027e05040c780e50316065e2e493a903bd039600c83c7044a1c141488353062a0c4407283bf001e18d488a8fa506ae45640dc91810b2a055c06481450d3e1c346f58880831f089401e91590076006c9d482eb15ae062c30b8bc10b2a23241b388be828308941b28361231e00f414883bf1e2a3b9c0d08337219504fe01d865d0cb218848c4822506ca0d848c7803d003605e48a1871f0bc20acc9d482eb15ae062c5e088cb116e22d443288c91e260a040c7823b0f161ba206ec90d2752301a056c03b19fe1ce439d8735133a11844e440a79392113c4c640958b3240b2031c15721ed01660048d7e802b0f2400a800f077e00641b08bdf17a617e201dc03b07920efc04a81410326037402c813f03ba05c41498313014e06140cb80ad00c61ca410a419792220b6444540ad80b21c141b2836112222724098856d23320bf2053c14105260c4c0ee8171027e029c2d580dd00b21c140c9809500760f241b283bf06c216bc0cb82b7061624444e481310ada150c8988c710c4218a44bc877b2472119c0568858856f16bc0b880590e5e0adc185c8cd05ae244215bc0590e0a0adc488813113910ade2d583650ada44c44ce89c908c225e2149c1dd02e204fc05380dd00b21c140a0809506ca0d8414985af032e1d1487188cd128a24444e489bf05a204c414cc56d0ae63b32149c1dd014e03740a08193012a00ec1e483bf030a0a4c03181ad0bf202540a080dd014e077414980590e4e0c8422685ab032600ec0d681fd00120a6418e8ca724f90a6606e82b700b106b600783bf03590a4e02c836506c21d14871833883bb0a640ee813f014e16ac06e81410326025401d83c906ca003c1df830b03c616bc14981970a8e163c31081b70082167402e834b062643cc1a8434b86ca0f242d581e30b5e0a4c31080590e8a0d2c19090f2869716ac0f18a11088a4cbc0e18d528617077405385ab00760edc6f9429983ba029c2d5809500760d94314854b0b5e4ea40f141dda752332414c8141032600ec14881b90626025400781dd0b1e0d2c02041dd8076025405385af0b56077214cc0a70b5610ac09fc095014e04fc2d5818307c904fe1e483650b5e061c3308292814f00ec06e809507920edc09f85d5032e0dd4642814100b21d141908193001e46a41a5845f014d04fe1ba813f05320c2c145842b85f20f9601d81dc861705040c9803b076e0f9401d813f03bb0edc89781dc853310ac7f3837501ba016404a829905161d14944830a888b22f416688b6885704fc0a081930076076c215430b8616234a215c3b707cb01441e24375827e05040c9803b076e0a441ba912f07890dd60a0819300760a440dc80dd00b202541e483b7001e17542ed857d0b1e01049d481d90626064c1e3800f077e006416f91a91a82038c5e786ef178d04fe0a08193012a00ec1e483b7027e061402885db06ea0a441e2c3e5170d0dd61db8095079204fc0c285db00a2037402c8141032600ec2268b87035e0dd209fc09501ba01641e2844d07920edc2ea81710282064c01d83bf088a10ac0c1813f00c60a648c2837503f904fe02c836506c21d14871813e889b19bc3388744888b0d941b090db02e2064c215818304020dd414c813e88570edc00d805103162e1c1458374878b0f2404a83b70baa05040c9803b05220f1491c83e5801232d41ba43c585220f2404a83b70baa05040c9803b077e319c8c88375990a003c1df805d00121e44816939320f10d2e0c983c9001e0efc8d48d4118ce167219cc1710b5e060c09f40a79392029c4c6430593920bf64df856f136104fe4df8945139226c409f8910842b17e40ff4141812a05041df83c90bfa052c1e483bf0bfa274447783bf001e445401d89bf0bca0bf20cbc58d042905060a0831706460efc0079115012a00ec82b88ef237a22b20a0c09507920d941df836101ba01640a0872f060a17ec0cb8567207a065c1b283610ace161c18e857d077e003c88a88ef13620d2c0cb836506c2159c2c3831d0ce231dc19c434b9cb639d429a81b11c490ce602a93af11590c764ce840d12c10c16182803b076e0c748978d68863b01a418e4305877e003c88a803b060a0c3417e433580ca350a18ec3bf001e44541db912f19c90c3671a81e91f990bf61db82fd225e371217ec3b705fa44bc67c42fd876e01a417e414b86ca0d846ff4141812a251404a9057028200ec1df800f222a0d8479d814b061a11bc033838f2049052e79d814b10b200fc4b0430d9c86019c8184305812a23ba15bc09506c21d342cb83a28283037402c83bf001e445401d836306c23f3415b84e70a261454220830527524c0c1c68ce71b0e2af498b847702810c161b083b706090ade01d8095077e037402c867107920edc1b0874d00c617ec15b8305a25e360215bc09500b21d3403189bf00760f241db82b7042a175418285511dda32348294305876e44bc6c442b798da165c486414191c601543e140dd939a02560a080dd012a259415b899108b61164226885d13aa4eb44bf42b7801e4ecc020428399720a0c233846313410a0e42a82b710b50536141814d130a) (ReplayFast.packedGroup 6 0x58c62d803b19fe020c49d80ad027e3ccc8c49240815b220401c81630076006432d86510cba49ec0a182b301e5020e67f803900c6058c082803b0032020c09e8099015a194432e814920cd02b6388803901a2316c01d80e51e66039c4498981252a02b2073c3c9076e0d941b183bf045a0a3c799863d054a039c44940838072018c0b1810500764ab442588730032026449a849701063a42056c4971d21018e01c803b00c60acc056865b0d8e194432e8cff20ce050c0a48169926a11844a441498032027493787190e3e25ec447891311e6125c043820f1d69050e01c9067007624ec440896f1342242c0a38285047626743c3871f0f56239c1079170815b018c01c803b015a24ec4408147027633fc8dc813f807200ec9609066827700e449d82b300760d941b187050d9633248ed8f330cea19cc33791e7135226144cc89a106060a1419687ad103e032c4cb85430b1211644ab40cb8c8615bc33d40ad80c600ec1b28363019602b401c803b19fe04ec833929d1e6504ee8dc803a819700ec0658cff2372039601c803b24de26bc83340d18cde19c483340cb80c600ec1b28363015b1b2c66491db1e660f1c1df91e10072284c0af8923022209cc13c8675195235840568caf194621f2056c1351ac20c3a031c063003200ec1e3932080c700fc01c801b001e0efc00c8051114e21cc44084c91426053c2068c5b1ea2083c19a8867139e3812028c01b001e006406493b30b462204264845310f900e6028806300320f1c18880e3001e03941db912f007200ec0568a090082032c25580d112f1032e956801910f602642d140ad80a202b41888315001e0efc77f83b7225e00e401d836302b6050c32d813a815b018c1e38051062e0c541df826104de09a4139827101ca0edc897803b06c60d841ab873b01962c2427083c508922efc4328a95118a05247a3406380a20c54188800f077e3bfc1348273076e44bc01c803b06ca0d8c360817880a30394028816900a202b407283b7225e00ec1b283630d96284c8ed8c0718a21492028c03b015a0b8417480e5076e44bc01c8363001e0efc1a4806300a2054402e813f02f32c340a1c019078e038c43d88a1123a11948c888e0827f014401d83c7076e0d8c36984b1027703242184051a2b200ec17582e901ca0edc897803906ca0d8c00c80970276196c21986d5027e2f042a58d1b1192014429a8c4b18921b0209fc03b00720edc89782e905d6006c09d865b0032025c1b184330daa0d940c581b10a8504ee00c809710f62ffc681406380320f1c071806302aa04ec04b887b114224745ff9194815b039401d80ad0e760a441a940ad81ca42640728039007604fc4b78143130205e4056835282f30d3414a8cff0e1a25ea0a1c13f0d3e00e443d80e50076003c39192e906a64174967811502f237aa09fc13f0286065a0bcc01923d5050e01d801906c2032404b8f350f1d04fe8da803a8277196c1b1801900c612ac04b843282070f1c00c86970d72038c45340e581ca0d1c19e834f1856082401d80e50e7613041a3834f0e460edc8978039078e0efc00c8361020622044b788c50cb605e40a1813b10aa04fc452417986ca0d8c69e8bfd058618f434b8920820700ec0728739069e0edc8978103111504fe8d384db26422f1a081c1491a71039610483b7225e00ec26081790cb63ccc081822302820394102889311aa04fc498420581ca00ec67f870d04b6039401d8103044605041db912f111e24ac467813f82922b941a28d3881cb00641e3803b0206088c0a080e301ca082426083b7225e0d941b18881118a04fc490410381ca33fc102810323a62672102c209098200ec0bc865b1e6627420bcc209098200e40bc8978831f194479940e5831e03920f3c03b03bb0d8c31d418f8412130401d83630c7605e600c83c70076088c0a080e3076e44bc01c836506c621ec48e88c1027f2b941a28c050d8245d209ed2ad0075039601c803b01bb0d8c84b40cb84e609a458481e6815b1ce44bc405186ca0d8c61c8c3b0d8100561b28361002a158a01cc3c906ca0efc1b080ad0e0a00e402880cb043217ec0da919881974634148915900760f241e383b7001e0efc00c835306b20b8417580e30196064c8c891a9259e045c09e842f001200542fc857d0bb1032e8c6829106b20efc1e48c6706ca003c1b091150bf646642c380dc80a300ec0bc814b00a20814477813f019601441db912f077e003c0f29115029600ec07288cd05d6077c2e782fd03b206c48288e8300d242e2028c14b007605e41db821f04320144477813f1af5050634b831105c20aaa09fc9d10bca26fa081c25b0075032e01d825b139100e6056870522b200ec1b28361231e08948c480391382032c0bc814113b226d41b389630b2a185c2e488cf043a23cc2f280e5841a3f5a065c03b231208941b28361231e00f4148841d077e006478a8ee705d24ea417583371226223c04e88cf010e040c0d08bf70326490c8c8403980764624112836506c2463c01e80ad0e0a10741b1800f027e3ccc01c8f151dce068419b8193232246a496780cb022e05449a84039807a00ec056813f1e660894148870522b210741e3801b001e0efc00c81410072039417482e105d609cc13b80e303160d640dc8d410b2a460488a814502a2055c38688e7110212ec49041418b16)) (q (ReplayFast.packedGroup 6 0xdc489580a2801f018c0288015007648ac0079341008100560418039002a456467f80ad010e00640a2870f014e25ea00cc0ad002a0edc01d8051010a44bc031803d06ca006c1b1800f003219c4876871f058a4554360908f0196227c46f84c908ca246a065c05100c60b1401d871f21da020c8ac808701a1021604180ad00c6456401d80cb12f6021405340cb810602b401c801522b233fc38780cb010e0512065c083015a018c01e801500a200ec34890ed0e3e0b1479992f10dae032c041915901a30d8412380d100aa4062068c08304ba4562065c953089e2552056c77500c5029e4b183671369021e031803b010b19642c580848073018c01c803b010e196c49a91590cb224fc1b387751265021e03180a70b2a021a053c08700720fcc0314087907a00e4042893f22b2014401d893306ce077449a408580c600ec1b28dc280c700e44a28051002a33fc03189c90e1e274404189792432029a041c1e700a1018e00a915906020a6c8b480158076014439b8733002a018c32e8085015a020c04382850e0a032c18180dd01a20cc2042c54f06ca15b4042830481bb1eb440f8083010e0a1401d80510e6e1c1433d864501b902b603180830076014439b80ac8197014401d87210e6e2742031c05100761c8439b89d10076014439b80cb007208241df83c90e4200542a785f900c6415a065c0cb01060c0c0438285002a014401d87370e0a0d8406883310f5a207c14c882e81a3051c44540cb80a200ec39b8910810f014401d87330e6e272200ac05100761ccc39b89c90106014401d87210e6e1c141b28361137e274400a83030ada032c4888647105e206c40e882310621e1c8ad80d1010e08bc13589290ad61a3c42b40878076014439b89110e4219cc041870507920d941b183bf23b62c2431e865913621934466808712521e942fe814a81a3020c028803b0e421cdc4e883030e0a1a2437385e10295032e01d80510e6e1c8400a856d010627441818673050a1c1401c836506c60d84116865d0c7a1a2434b86b91252034440d88231062456c37380cb0bc2436c82b40d18cf6191489089788197050c19540ad85da039a041c05100761cdc0724051807200ec056808319fe03443988949007202b40418cff0076014435c86c512760d941b1803d0c7a19d422a8936810702b401c803b01a200f406590671e66196c04189488197032c068c0ad01c9032e8c4803a815b02b43828039007604ec065803d18b6515c08240cb807601441e383b70962196c01c80ad1e66040c09f40ad80a200e401d836506c633fc36686c50d72032c0798f330c7a034409d80ad1ffa10c2056c3c7077e478433a8c5d18aa04f40a482cb015a224a0a4c915097a241a09ec90b0596220209dc147029e2202079c0511ec63322068c69f00a1032e01d80510d721b14366836506c608b431e867504ce19bc56a814d078e0edc8bf4051876e44bc028408784fa0ad44018239041225d2031c19303590146079806300a200f401d8f3300720d941b0821b2312463c8338cff0c22184c2a181ab034235b44fd89bd135a23ac2f28d7a80a3032c01c803b0cb619440b4803b0cba194432d80cb00a22414230891280a30144065814f0072058c69c40518196053c01d865d0ca2196432d80f300c6006c00c809d0442062c0288cff0e3248c4467897b111e05cc0438d0080a3006c0798063044200ec32c865d031600641e386110c261b1c01f932106aa01447a440cb81e6018c00783bf019604dc10d866a819700e449d80f300c600ec09d890b019618fc110821b118a239c17f813c819700e449d827d007a082401d836506c63ccc4d48303019618f434b8921056a0ca43d6878901a217242e088c50c9a265a09dc0f3007a018c01c803b0cba3ccc09d86110c1e33fc8ab9066827703cc01e803b0cba3ccc01c893b00c60346068810319fd034601e8f3313520c0c104836506c21c1430586130e62150c2b189a1132e04ec4cc40cb927608241b286730cde03444cc89a119fe0a1430886130662150c3d68997103e032a09ec27d04120d9416483290f5a1e243268239132e05c432c829c81e700e44a2806301e60824260813f19fe00e409e836300760d948f391db21461a5c494806301e60824260813f19fe00e41b1803b06ca479c8ed899d029e050c7ef82550f52274441884f12771050e15c888a81e7050c01d806304121304799865d06c604fc67f83650072479c8ed813d0d2244e400c809d02be03ca0a1c03b00c608242608f330cba0d8c09f8cff06ca00e48f391db027a1a4489c8019028602740a480f381e6222a0a4c00f00761a44191870321aa0d8c10484c1027e33fc1b2803923ce476c1e3801920824c8409a41438076018c10484c11e6619741b1813f19fe0d9401c91e723b604f434891390032027444580f3022a168a09fc03900764b840c78104827b00e401d91e7161104ee142849b0195041693a89448207462483340e784222332072c0391289020e1418cb92766118487540638076018c041865b0ca20a0a041c0e50072018c082816318b600ec7998083107e081c22b887c815b0f1c1df867523c2317425e887c8107020c01c8063020a058c62d803b14260d941b191db01590396041803900c604140b18c5b00760d941b1888102762804056c1030c79020e01c8063020a) (ReplayFast.packedGroup 6 0x35ac68f80ed1a0512f625d81cf1ae235ac0e78d1f00ee073c2028d031aee12f40dd8d5100de181411b8d6d07aa32dc91b8d730f660f84878923f15e6209432c8d7504a6133e487823a897b01dc6bb8d5100ee101400f82371ada0f5488244bba61a123a258c3490a2d127e1eb86ab271e4b8a220c959088211fc25b448f9ae2116e25d8ce484db19e4136432da61206e2136c439171909a60de8237027107b63878a8c82430f5c1c681ec80ef06c40da930d00ee012c13486010b42101c63380271dfe01740908027093d09a625e8ce480ef09b40eb832d097a0dcc509807704d2101c013805d0202123c22d813b00d634846bf8d851a0a0e349fc445b9426116c6d0448f880e009c77f805d222a00c40248225058e00fc0db911904ba01c40b7922d0131116e6948407004e01740808eff08b634b4609911888b722346a1848f1b7e13bc3b7426da61a0cb4300837300ee09b409d806b1ad109b60ec88a71f9a3f7c22d8a1884d3339c2588cee80ef0cb42678049080e01dc013826d04d2017411d812e899f12f41b98ce7099e12c6035813a865b18042d084b103ae0cb42689302865b16ac64286010b42143c25e84d70962075c1968df919c6008c1c683e903010cb60eb85ab190a0fa430085a107c21b5419685d512464c0c29689ed07aa0e3425a84b709ce107487f836889634c3426b83e9097a18042d084e109a2248c981838d09fe37e46718cdf19d203c401184b089ff0f5406485ab190a0f845b58ce319f6008c28480ad0fa61ed4985836d083a14b404f8ae30ba913862d58c850c021684270850f2605138627085ab09ae321425e86010b420e3427f850f880e47bc63387ca89ff37e466e8cdf196e33a2270c4d7097a0cb498183d5071a33746718cdf267633a4010823701da108c91d91c289af12f430085a11c6a13460248407004e47bc63382250f95133e609807719dd126e1f0848309361752264c0c91fba4e2c08987c0897b06d498684a9097701a46b444b188f204f2257cfcd00ca3d0a254d30d1ae10cd619a8d82894303c4694449f844a446224dc6cf0d7a50e499044978a7e074c1218017198d1256039926c850b047c413410382060a12247d30d1a1911be1838158833309d4131802b00fa0662119c52d04660db40118f9088d31a4439086da88c3012c039801c88bf17ec8c281fc81cf088c07386da88b706f47c54279848e09e463242438486025a184c027061111665888243019239ba22bca6d149d114e0e99448889f107c2978368889b074c1df42e987c2180c1744445884e47c221acce5180a332a202c373080910ce23c8552886303b466f442f8a123742215c3d507ae368a202c39514850fce0108d1087cb068c3c843d188422aa21e4cceb24f236921e3c11126250f160fa827b21e6477a1dfc60326b50ede03780ed01190e06879876486eb001c7134365860e32221b1c1cd26350d8689e874c86ab107c723412786ee049a19cc02706710d2e4ac844108fe12ba19cceff12190cc608d805a865b16ac6428076865705bc12c43298906489a18ec5b705fb0ec417e430ba3ba412a182d2591ff10c0e0e78eda860303245e442ff87720ed437c811f09c90bf61ec84fd083e14da176c6ad26520282081c4030205059e0b38516831f0c8c95d4103890e16a41024077880e0f842d086010206091c633818f13da01da174c5a1249d0b860048e80825304a42028d411c190b662df89d6858b003c13d42b78512092a152ce3b000e3f4a14ece21000e3e5a14dc027058d0a667fb8d611c790a567158d611f55034e3c1827b019a034a149c027264a4c12142c40318ce440c1024283808a4b0a140c39b249901de36a85d4801f003c03b4279801e2ae213bc00f0db109ae00784a884cf003c914425d801e1fc20cec00f033902e600780b884b7003c1c04259801e336212ac00f0b75091e00791088453003c114423b801e363a11cc00f281d08be0079260844b003c8ea4223801e1a4a10ec00f25cd066600781988437003c95c4219801e440210ac00f0869081e00790e4840b003c1e841f7801e434200ec00f0039079e377851883bb3e047be41ad80f24dca0d0c0071495065e96d9320831f003c30083e1221214ac0ec92da8303107c6438142827704ec69c41739a7601a4670413b82763d020b4c3d904b104ee09d937d1ec604ec0d58f3f02e60e347a28f3d0d5a05a479341798fd60da20b9c13b039e3d2a0b4c1c3262904ee09d8e05029f01a479d414d872645120a5c425093d04ee003813a82931a84157414788ee13ac250413b827616ac0048f3e828b0794317414387ae27f209dd30d027504fe0118810827b107c27e810c827735847b0413388324dca081c5a10c1e101c0fb8c670aae040a082c47d25ad040e00785a1080e01241f08bbd24bd03ce35683d90b6e0e9463f40e78c4e123a072c0f9084a296206ec415082e49fc2b240d98cbe3db2068c0ef01b102d681480091c9102ae0078073251e037c9078133158a02ac05a927b0302025a065c0cb204e108c75a40cb883e108475740ad8732103a053c28b1475028e6a18d3f1a7601a46b08ce0810f0d7c23b920280370b3400d408586921d32041c1c31521018e0e185e680a3008c680403b84ce09cc1a940398a1213fc7db401b8c961f5c3a986ae8033082c8cb864c802b))) (q (q (ReplayFast.packedGroup 6 0x112682c907d01f23b120a3c3d7028d0f1e3f9927e867b13641c44005800a3482163c43709890ac623c80f1093d034e9868d71261a034c6a8422f800e354a069d30d01a504f60358102825f297402e4103800e3f2a069c2c725f20cf408180070092034c09b813d025e08ec446839928260f5488887b9221a01aca118d20825f034c08182c7067a04dc97c8027000e101c018805d1dfe4dd4097413d8892034e08180d324f234e2069c2c725f20cf40818d6d01a608bc09e8d48845f316497c85ab190a009c003840700924bec8f79277222a045c09e822f1b9504f61ea839b15ce4442069cd3918b24be42d58c85080e4bec8f7927700620404248802307aa0e641588dd31a5e11ec27593f9027a107c6898c0b26ca034c1a0823f0d4a31f2158c3d522221edc9548d74845f3084240847f0562110c610847f07c2168499b8389045e425497f85d525d619840ec834105e50cf608193e3097a0cf408183c7099e01ac97c80071b11133e01183d505021edc3ea806b07360f5400390631b0d0f1e19e83c7020512f619e84498206001c0358d7e878f007c03580071b010cf608183c71a71040e25e84490206073c19e4335866a33ba09ac3db026912f60818449097a38140e7806b1c5912f60338103089212be0e7814e88a300dc87d44498206292a21ac01f05250dce1cf925520dd040e986810286770e7465b41a580d238da09ec399027905767e5814b80d238c209ad1ad0fce052a083c42518d5040e6b882c725f200b40818107026a4eac0ae818f99ea338c6758cf319f6008c29983d507364a5c63a4135820e040c16392f919ea338c675839b0a660f5488887bb0e9e04d40c7920919f504d616392f9020e33d46718ceb07aa0e6c88887b70faa040c64585ab190a0cec09a8d7d18ea33ca083c2c702064be40838a05260606944fb415d8daa4eac64582e90c0614541a489eb0e921d342a491170de24cdc3d7815c834b0e6450286d5034a0ba43018515069227ac0b191170e99041e1638103020e063c97c9303073227dc0d2c3d507de01a46a98fd90046510c140418f83b23bd2083c2c70b563214081833b25f2322c0c783ef020e06946bb433b8c0a0ffc2d0823b2076004419d80c7023200d219dcc6713dd069616392f9073216ac6428103031e322c09a81a5044f0dcc6af41a587aa008c14087b70faa4ff46be41358c0a0ba428a86c9069e04d43a682650ca61a1209ac60505d21454364834f044e1d3409a8653222e4832083c6051aae36446848237020e369425e84ce820f34941f784f1020e0cea0c7c3ff0b42181463380c9036606949368011002e01c40c7433b9a4a11ec6c88d571a12049496c823700de4a2c3b587690eba1fbc046808908a2131a194c9ff04f5040e081845a83e303c423c841f147d04860348cf2821706f46b441038b56321416383ff0b421814633833b039a0d8c09081f113de43cc08182c725f20ca421a410387fe1684633810b023210fc2af85f7006a139400883b9280e1b4408144358a2e4e0219dcd6d08560b1c1cc833b07560fac1f78ce319e633a4678841f09fa008c9b286a50d560f9e1438cfa877f0d3c28986ef25e90cee97c833b1aa10dce7828d008677008c6bb8d7307360602194c1cd077e135ca2d878327850b1e00f8d6e852736bc67680691b0101de1f583ef1cd1007e149912d0652101c00f807706e6001c11c802714260b1a149c33b06e60ca403b83a305250b1e1d182c68677001c194c01f06520cec19ec4af1c690cee00f81cf14950ca600f8373027601ac0338e2d003e073c40942278de20cf497a407b80f60ca2090c1f50676089a00fc01f225a04846b843c9a39231d2136c06919c9048600f912d0b56321409080690869048600f912d035635a2086c4250042043206bc47701f228f200fc4ef03ae35c41b98077024213bc287927903ae101400f8d0301ae3c146af401f86e601dc090803109de143c20391ef022e040493c83c703ae4bec681801f01ae0f5413682810f6e347c6ba83e70faa4fe4067834118ea35cca318d7c84db49e40eb8f051ba5035e03b812109de075c1b980310a1e340c2d58c85080e47bc08b810124f20f1c97d80531a4a0f246d38c0f00de490c879834101ae0f84a3182471b5a11fc22483a3224a09b206bcd2508f60c3c6d1876d01ad13be9868d7109de048403b837309fe143e1d193e089ff35a46818d511ad610140de82371aee35b41ea813889df001c09044d7839a1b2ca0444bba8323682090c1210976181403b83730b42135c9f9836303ea032410484c1074648847ad84e19e4a026226bc0770976135c090418f81921814183815904ba063c4f744d781920dcc1d19221036649b2268d1f300f2007225ec1b30495048609084bb078b073c6724121897608242608077039e18142d084bd27e607341a28363036604841e286210c5a18e463343c583e20f12090c07709a210ac2028d03024234746ab90e91ab904866b68d1f003e04846b944d19d4e40146948da11b7a0e4479c90e8897b12ec0e784bd1ad601dc0e784d11ae210140258d0301f235dc26b8d571aba0f5411d8bf91abd135e03b84051ada007c6b983d505021edc3ea804b090608ec7dd8d7518ea35f2194c3e10651134603b837309a2073c202860507462982268c1cf1ae112f625d81cf097a) (ReplayFast.packedGroup 6 0x175c0cb8219835e2b520cbc0db01a613fc07380af07fe16840c581af002e065c15d8a0f0b520d5a073c3ff005a15ac7ef8fc90a8601ac26c8d3c81b7034c0c180d3005a02bc03884ff07fe16840d782970666174c06d85a30576039c024886910da21c415a854281cf174c069817b07fe07dc93f841901ce01f469680b104aa056419a40db81a605ec1ff802d0ad616840258219001e08c40fb927f0ef6036c29b93db06690cce069817b035e0ffc016856b0b4217541de83b923ae07dc12e85a305763bcc06283890a8616bc02e425d835e003c3bd825d063e0382189c57325120382153c18301a5085601683ff0bde08541c4429786ae1184616425d893e1a741538bdf22a102be27f83ff01a616843018c6704ba00b40d1803f21a648440578313052e301c8ec429784ba13fc03880d3052e00fc01690d306260ccc56a85a10c060ffc35b80d3093e48440b585750b4616742a143338c0616842ea85d71f1e0ef437f81f68627484419a425d87fe16843018c6709fe034c12e86c3035e068c18984d9081a0ccc8cf872325750cce36186030b4210340b1919f0e424aea189c5a10c060ffc12e80d3035e319c27f83330e460c4c1a84333866a068c0d7802d07fe017492b8eff04724a4c3bd83330a32435c2fb92f484bb0ffc2d0860318ce13fc06992850baa175c1de802d008206bc0d181f704ba136422f85af02b6168430180d3035e068c22f85af0b6a0562049c0930b6f2d0459382c116e916d639791910bf916be18f911e84bb034c0bd802d03ee08c40d181af0c060ffc2d0825d0b5e16d4615872906270c4c2fe45b58b42180c63380d30e921bc419a877b016201722d7c74d0e861bc4615425d87fe16843018c670f32146412e86ef05ad16a623083528b3b294452282b5146915d61ff804b0462168463386c30d6e1fcc24f943c85b70b6c1678b6f16f22d745b1857506ce1122105c59d04163f241688a8f0e1e2a4a2ceca5714aa1c1c529420b8416289c38a8a288b1b224443482cd10e115f628184f71b9114de1ff831f19750aee94488fb227509065f38bd6818b29245158a39057628b2038c537019201c430180c507fe09042e3915d0446448400880988483034c0628241049214dc038860309fe162401684c90afa145a2c4c15b1642058a2bec603007a05ac1ff85a10ad615f42c3c3ff0ad600f40ac857105ba121c31e458392da267c23388528ae700b42b9457d929e047c08c848704f618f421d89fe8ae70ffc2f790e70711152e1cf854a8ae30ffc21d8485071217bc272456593b612822afc52120150b262b382c88037242400d89a2818b034c29b80c927da168427f855f09b201c43018097002e062c2e491250a8615940629317195a03c40348cde8acb150c29f8d710a424c5c3558679151d14867ec806919f5121e2438520867b0ffc2f7833c8a6f159429b456795ea2cec5ed870b16cd14de038853709fe159c2b7c83b066915ae33a93f48acf034c120802d0aba0cd2164c2c91fd514de29b856589fe00b41ff85639dfe0cd229bc5a109fe034c29b855f87fe31646ca455d807a0ffc92b80310be24f3a2abc9270aa7250c15a890e8a87150c7ef454d8732420a2a5c39920b115262a48211041a2bfa2a4caad041e2b022a1cfc900d233a229fd0050a533f4c0348cf489b34b7c66544a189423e0c5a644a189420b341608b3e89432c7415d8b2288d32bf458982c115f10cd619a817382e601ac496422da79a1ebc26c8bde83f72f7c0fe85fc80eb01d47ef40918122024e66b8b3d056a2d4a048cb730ade2dc203ac5431fc501c61ff85a118ce034c0b581fb045a09240388271230a0c7c23480750126024431e86f70bfa0c4c0ac84a0899b0e6481544a1805a092402081830bbe0dfc96d84e50a324d42234c0d303f61684016845782fa060c00e83bd0bb110360ad81590e7611a422b407183f6034c1ff85a118ce01c2062c4a11fbd01c6120822d250e09240be877b030603143c185d9077a01c4133852883f70ffc2d084ff0a7e098418f84cd0a7e16841ff831f09fe103401681fb066914de0d181af27ee307c28ec02d0a6d10361ff85a109fe14fc130831f081a1336064815908c30cfc31a83172575115e31a85fc881b034c20685d70316005c9a580970a3a00fc13f440d87fe034c27f853f005a168418f81fb02f611844538549007e434c22b86ff081a1be44f885fd0ca20c4c18c8d7714224c0c524839b145d115e444801c881b0ffc2d080110dfe1be42fe8313099a4bd46a78457081a2982266c51f099a1d142e9927e8a930ffc2d09185013e31ec84d91370cb60dfc2ea83b9064614646fb8a7714fe11744f1432387fe0c7c37c82d6863f0c8c18f85fc8a871d347f584f71769085e5248a37145a28e410b8a2a8a7f034c2d58c8507fe1684633802d0ef614de03891b1018a4f9c05d44a1894236f2295c7f301bd14a6a0080ba8a4b2b6c50e8a0b1419147632d940089df2f645ea870f16c90b5e1ff85f906fe139211ec4ef156e08f459482bd16850b2628e82d716720b245b442d785ae0b44591451d95662b841668abe832f065c2eb44ff8356034a277c32520422ada26bc073229602720eed0c303b9133e75980ed1e191316368863c897b3f6433c9042826b03e409a449fa51223ec155447b8a123f62086c0f90219)) (q (ReplayFast.packedGroup 6 0x4cc0cb803f02c5065e0be802d07fe16849c390d31de6007422b85ef223904ce06680d307fe00b42b584d90356003c0e9804d026e006c95a81a3056605ac0c58013032e00fc879938721a609fc17d813301ba171c277832100324c0c2a483991b05065e069801b001e074c0c58013002e03340d783ff005a15ac26c92b5089a05ac0b0842d032e1b4435f863d03ba171c93f8415089507762d092db063e08b420d41978bae15cc2b341338bae17bc2b340cd81a6003c00d844d224902a65808709160500665c78b2d16b22c1c13e80191595006e06980cd0152006c0d580d307fe00b42b585a1026609e414b8197240d006e05480d3019a003c0e98f67003606ac0d78359062a32ec8968334835b077412c825d0a0e3dc20cbc047066904ce6618239180d02a60698541019a003c0e98f670b5606bc34080a902660cdc64283ff005a15ac2d0833d052e1dec9038119002200d2099c0d3035616ac0998c8503460ffc016856b09b2168414b920700220ca435f85c126e610ec153838109a607ea099c0d303a605ac2a083ff005a15ac2d08187034604cc01e85c100160a5c1789373050a45343b1843f22a104ce06983ff005a15ac0e9817f034613640d58f670b42176c35f8133079a460c1428fd903fa1522054c0d3001e074c0668f670a8206bc340801b0a2e034c1ff81ab005a15ac26c8337032e074c7b389db015217d410a88c313a6083447240a981a6074c7b389db02fe061c1ff802d0ad60cdc0d584d9032e00f419e85c1009a0bdc0b585410152074c7b381ad18f6268c4cf89a710fe1c1c127419783a616842ed93c903f5006e069800f03a603347b38517032e034c00781d3019a3d9c4ed8541035e1a040b885ab0b82061c0bf82f10552159c0d689391346269c345801a835b49fc3508132832f034c00781d3019a3d9c4ed85a10bb61afc0bf899b02650336069854107fe00b42b5800f0b420ef41dc85c30b9a475c18980cd035a1e6428f86ef17be0ccc342819722c20d1c10582d72526467a199c313019a034c00783bd0772170c2e6802d23ae06b428f8343227a065a0d6c3ff005a15ac0e985a10632458419e815500820b5c103877b0dea06b2189c00f066603342588518819b034c2a083130d0a16841ff85c30666458401691d70b9a0ef42b5835109fe0d643a1817f01990d4606985a107fe170c1999161005a475c1de856b067a05fc3bd826784ce056a19ec1a321e502be5ea80af17ad0cce069800f0b9a0ca60e98319830e0be2189c1af01a50b761cf854c85b7168463385d70da226ca153c31f0df21392005c3ff0876121426e920709b6002c19e427998b209e214bc48518c507760ee8b891eed097627d84ed1edd09662868f8109ee3de2127c8831a6909362758dd8819b1bb43789373250e007403c8417065102e64ed8bb480fb2f645eb870b16c9003e069912d001d01c676790a5020e41d2007c4ff00e2033489e800f01a615040d7824f02d6170c05485a30b82171430182a701cd003e1ff807101a644f4066802d0ad613fc2d0807d22c20a3c00780c7049a1dea007c0d3005a0a3c1ff856b09b215048b2818502fe09343bd800f0b4602e440b886310d2458c07340b9885a02e4981909f13c229c422e8a6680fb01c406682db05ba031c069802d02fe00fc126829721a6096420b825d00f90b76069802d07fe15ac2d0817f049a056414b831f04ce1dea16dc0cd00e213fc01680d307fe16840d7824d052e081c12e8ef3071216bc2b7425d82fe0ffc016856b0a8205ac2d087f304b908c62a58fde82670ffc016856b04620074099927e852f012c2d1888884170ffc016856b21a605fc05c877a819b034c0388187019a034c038854109fe0a5c301820b06ad0a5e1ff85410b424584105828f835e0d42066c0d300e2061c0664241847a039a03ac56500e9033601680d300e2150427f80cd035e082c111c05d0669082e0648c7a819b034c038851d07fe00b42b58541041619fc63d80c9019a147c0c282410b9a45ac111912100220272120c0d303461684975940723ae135c13d82bb063e209c50780748417034c038854109fe05ac1ff85a118f6445c06481970b9e173405482bb03cf283c07341978e9a079c3a240a987fe00b42b5804b046202a206dc43d017502c67f58be704822f54057c70717b102a602583c680e3036c06984ff01ce00b40578071032e0a5c0d78ad5049e017443a8627066a05f400e820b015201f413880b106a60562105c17d005a06bc127866315aa4f7c43a828f07fe15ac18982290226038416e831902b200fc6be8ac305b6082a14bc0d3032e068c06d84ff01ce00b4057807107fe16840c581af0026449402e8335052e168c15385c7228208545078b250bfe157c199803f06fe14fc2068419057a19e4523441993be28dc22e8a32881b19e450d4333941e010447a8a4106660af45108a2f041a16f2199ca1f14361c3450a42a78a4a4a2489d8319062235f41058ac2852f005c370848b0912145c2c4827f807e436413f4197854e01c40cb85a301b617242e580d309fe039c01680af04ab095443488910b1a1ad4160886c84ab49fc0fb8419029201f40628271185901761ff805d1dfe15720cbc0db0b92172c01e83ff005a15ac06980af00e205ac02582a724fe1fcc21689730cc9036e03880d301b6) (ReplayFast.packedGroup 6 0x4a040bf40d381a6074c968802d0ad505fe2a48fd881a7002c06981d30bae150493883cf0a764b4401690dd1502081a069c1d30bb60ef42eb853b25a2002c01690dd1f32081a005c0d30362002a0bec3df089d05b628083d082d7001c184416187262fe2056c3d5015905261cc818081a30084068412f989e05b2096c3df086504661ea828081b319d406c40e78472332a03bc3e900ed037695e867c81b70f7c2d840cd87ba29a2061c70517c102ee1ec93fc816f3334917407987b605e202ec357052200fc2c4401f803e4dca005c5ab190a002a025c1af23e6086a01acbe516da1c545f1401f835e05fc268877a8017034c896800b003e00d460883a324f900d627f800b0869006619385b680270dcc92a906a8023145c4ed82c880174be4005400f84ea110c4ff400b8b56321400780130476034c00c86c9224a1b541ff8c8b22821af436780470022012423e802d0ad60f840b585a10c7a10ec94684ab084e002c26e80352366315c56a91831fd6283c0e48334806b0ffc009802d0ad6003c00c86bd0d9e034c0b5863d087611f411d8011251a12ac89a84dc8033003c009823b00920f84069932b008e0cd400783e12396004e2d58c8509fe0ffc016856b01a6003c1f0816b0b42006401a86cf0d921af436a90950c7a0d5c0088013035e0d4c23085c10b92062c8b280c300f100d600c84ff001e0ffc06985a1006a012c3018ef522c2074c147404b87fe00b42b580d3001e0f840b585a106ae114c9da85412266091c19a403581a6003c01a82e9030a3bd201ac0d307fe00b42b584d9001e3d8c00c84ff19160f842d08035184200444e9804b102e06bc1a98461096a23d402e8183182a039c12a8d7100d210c45c9405d9172039a025c3e108a60cdc25b84b5067a05541218acf01761dea01ac01907fe00b42b580d3001e0f840b585a1090211fc89993730bba1f6c01a84a7269100d6069800f00320ffc016856b090211fc9b984ff0b42114c0d7835304e2110c1c18315007e056a00cc4ff006a0124023833507fe00b42b5800f00961b3c069816b0d7a18f401a80130022006402e85c10b92062c145844515a901e6213809880bb0ffc016856b001e012c36780d302d61af431e8019006a322c8a086c9079a011c008804909fe0f842d081af224a02dc2ec80cd09560c0420d8ad5087a1dec8c2837f03d6017407380790a4242ea066cffd23062b542ab8fea816f003c0698c8b2282011c2e7818703cd01e6444832711fe0afc48b405d808e3622025c035008e012427f8335001e012c30182e90a2a0d82025c035008e012400c84ff01a6003c1f085a1009617740c1855f01a6449402384ff128e236c94480e711e2274c10788ff0582252a025c0d30a8200d400c800f19160ffc2d091af009606242e282bb13963fac2a988f08097034c2a091af008e13fc0078c8b030e0904023908f128e35f201ac4ff07fe00b42b580d3001e322c1f0816b0b424254903848108fe4dcc2ea8035009604bc132805c80971204016856b08fe4dcc0ea8334806b003c1f085a107fe00b42b580d302d64254903848108fe4dcc2ee82e92266006409b81af0d0e060c0078c8b01a616840a481d505d213fc2d580e70cca129c21482170942006e00d8d3501da346200dc50909e636fa00cc0d3001e16840e984530daa0c62007c0d302d60ffc2d0800f03a600b42b5801b089a4ad400c80350a3e012c14881ab06b20c5c18a916102c206542b884c48097034c226851f03a64ad41ff802d0ad605ac02586f902c201e431e843b273d01e60e982450da20bc418d81948097075c06981af0356074c95a81a307fe00b42b5827b1a5a0cd201ac01901a6003c00d844d006a0a44896854503560cd201ac0d3001e00641ff802d006a06ac0eb8562806b0334069800f0036113400c81ad0a36074c95a83ff005a15ac0b585a1035606bc3bd81d7006a0e0c01f804b0da21afc9e4863d00f2036c90580b7240e171c2778d4f1b8d02de24592db00ba04b2025c2230bad00d605b856e8033034c00781d300364ad40d1844d07fe00b42b5816b0b4206ac22c8019085a44940d7804b02fa43cc13d80dd023200d400b807903160b6c8bd858682fb0ffc37c811f02c218f421d944c82c3168435f82a3090d03760e992b503460ffc016856b21e609ec08c81588033034c007801b08b2074c95a81a3089a0ffc016856b02d6006419b90f30ef61f6c28b89db085a05840c580dd002e043c9bd852b0da24f7a0b0c17d0b06099a06ec01901a60ffc016856b0036003c0e9845903464ad419b842d089a145c3ed90f3089600b41ff856b01a6068c95a90f30a2e13643d7815a8033034c007801b089a145c00c404b848a1b44332401981a605ac00783ff005a15ac00d804b08b211344ed80188097074c95a804b01ba09140be87f3045204ce150811301c103760e992b503160be417780170da20a84295810f0ef5006606680d307fe00b400781d3009a006c2268133049e00640be887f003a3bcc1c1803f085a112a00cc0d3001e006c22681d3026606ac06683ff005a15ac26c8137256a068c0b585a10316004c2168161007e43cc13f938721a60bec06e80190b8e065c5c8401981a611340e982b30bae17c40cb801882c300b41ff81610082467c225837f21ce17fa0cbc2dd201504ce06680d30036)))) (q (q (q (ReplayFast.packedGroup 6 0x5e00b800b2011005e0488011001616ac642801700363fe40588f6300460f5401a82090e0a30946ee80af017102c6005930d0161006e00d80d902563d8c6b2412b8b5632141048705225a30940d780df1e0a345c090c0c907ca056206fc53d06a503667ca83eb09ee44b46cd8dcf1e0a345c9f081a3071605ac1e082b124ba34ca00dcfad225a36aa00bc0110016075c00d8dab07aa008c01a8ddd01621b5478280171a2d02c61f580230292373a00dc1d7001602c400d8d65184a074c09780b99e0a345a00dc00b0022024427b80b103ae16ac64280490e0a35946e78c2503a6145c56f841f1e0a08445d48d1716ca448400d84588163075c6d5409181220042057c0c9036e1f2c02d863502b102a60058fd6814f001c00840918016001c7eb4017a7c2069c2c7817f02d500469868d71261a005c00881211b0d0046136801080ab2f647b58b6480230044005801700aa35fc67383d5004600d46c4807d87aa02940b08d0520260a4a03ac41d0a5a514a008c7050b5632140088ce3002e1c142d58c85002201a46a9405599f201a46c6401f9f723e9c7db84ed003d005e0e78d710016005c38282090982004402a81b500e901ee0528cdc80eb01d401183d50e0a063c03d8dd700fa374a03dc02307aa13dc01a8ddd073231d405287d30fa2344c3da87cd04660fec8fa8d2e80eb06d46d28dab0dca0f843828da700f601d202ac0170e0a08242608011036a357c27b800b1aca1b946ab83d5180201546aa83e10e0a01ec7c8839b18ea089c3ec83070cf21fb45468b7705a61c6a03ec39b02321edc3ea93fe80f71a6437d917d1f6501d633c912517d9015638286d527e607341a294090d321fec80d40179ae21c1410484c10022002ca3980171b4a357c02e8dc8802f00643828209098200446b680171aba008c01a803b836a372a00bc0171ada002c38282090982004400c803b0dca13dca39805500bb008c0a440558e0a3554355851717ae45f45ec403b9b5635940118035036a377201ac39b0792046200bc70504121304005834506c606d44d580170075007e7dc8e251f6e3bc425f8e9a802f454c0eb80110016005c00f80551ed6145c00580af040200d202ac5170171007e00880170fb6002c0c0801f0a2e01f201ac57d00ba0c3458b828d1631007e100857d00ba0c3458b87170151005e00581cd068a175c9e986fb22d2406a008d12d0356157c0d58011002e032402a86bd0daa5174491937317320c042558ffd0522162200dc337003d005e00880550daa04ac0d5800b0402005c0a08543003645ec255815502ae17cc01a807515f62a6c2328b1e80eb0afc5a88b4908ce279a01ac9e51512119c537401b801645f4095917b0daa150c0a08035138e30b418a85f301b2006c03a40358a86029c2848d70802f01ec00880550daa04ac0d5800b22fa0864069803509564c0c36a85430016005c2df818501be2c9c0bd8409057e02440588b40830b0c9c1658d0508462cca0bdcb6d06ce2d8200bc6d5002e4b7450740a796960af459b407b8022015436a812b0356002c8be85cf014e01ec8bd854302f6286455a82bf157505ee0bd82d505862c7a0bdca45057a28d203dc5cf0daa1af40058201124615242a1930300f6341401a84cf1e0a02948264055802204ac0d5800b040245f40d789db0a2e00ec0bd918706a609c418a844317b22c3c5538bc300aa130c71c417b83a6271c8c58b0e825706c48a940df81a6250c13540d994fa2d2c15f8b36816302c41be876681a713bc06987190e222fb2069c4ef16ee1c345b94017a5b6062c507801701be4502058c6d522821fd4139849a814f1b5435e91410fea120c1398c8281232d6c5cd870f173d01d6544870d1519017685584ed216500ee4ed851709dd00d654481ed14a100460d8801080333ce42158da0802344b400c801107c2034c0d5803b00ea12dc60c800b00ba157c7b583a32606495401a407587c20f2c240847f26e6175202ec0d3003206ac005801100ba3e941f0802d030a05ec0bf85d50256149c7cc405d9f4a002c1f092d10bae501c2ed853b248e169425b80d9005a0e2200cc1ab0abe00441f0800b224a406c34c85e3030a1752008d12d01a600640d585430abe00447d2800b24720a441a983151c6a40043558aaa8023002c06980190356004402e855f05263dac20283a3006901767d2800b247215a419287b10cee0a4c98185431e72157c02e8dc11b8a0c342a88b1480bb10142be8529081e1f643a787ed0af21c742a886ab25ca01a473d403597362e7c3838b9c803344b400880d300ba44940e4800b0812150c2af901b13961c0492486990df609bc34d8569040a17440c180350032362201ac09100690176069800b0bae06ac02e92490a86029c11e405d8356449480d8fd9001608042a44011a25a034c00580111ed61f6c02e81c9040206bc4ed851706a602c4188818308d202bc290830d217d017600580d300224b442eb8f9b0a2e06ac02e4011802219bc338901b184d00460698011224a05ec0c181af0346145c03a81870636057a0c3c2c52275060638086fb04c2188c340417f876a0f0a008c0d300164b442eb853b0a8200b486e91af014e0e2426a801081a7034c89681ab1245034e0bf833701a60d048f9833d274905fe0e981ab0bae150400591af030e068c17892a52036) (ReplayFast.packedGroup 6 0x438418740759ae2016c00581df03ca35d41cc83d500ea378c6ef933302ea1f4c6dd87b502aa44446b3407587320f5428a809f1e0a4ccc03a8d130fa60e8c3da8155222234020f2d47303ca372404e81e787e605220f2d473013a0e64856842d1e0a2e0468783a30292055402841e38d92145425989f52599077e1368d7083bb3c145c941d986be12e20ebcc591541075606491e927da044c087832e813f145436492bd004e012406493e11ffa08941d18fbb259a056c19f834d080208ac2918c1c813b009c06493e107463164200925710763bfc0c98117065e027c04e922d21ba0e22042cd171b36375c6e784eb08ee043202dc05b010a3f52051c02d01924fb403984c908160a2c14f80a2814f00247e54085814e016c0428fcd1ec6074c7e7418583a640cc8138f9d0012061472341d380063f2a0dfc0cb170104be1cf84cc8237032484d804c82230e6487740ffa06e0e541cd902281cf0e740be40dd817a11c2051c3a10371021e1da83c1172902166b4805b810e03fc02d8f631b51016e0438f6301ba04bc07f8087014e01ac98180a31b5a303c28a80e700b64edc3668349010a3ff40af87490caa046c964870280b705546cf8393181e039c6d5859b06be14541ec83eb00b63a3c692405b89060444870940300b60ed492d9262835b316465240dd810e3d8c0df812f01fe021c05381ad00d633240518dad0a2a075409081d30d9a0d2497d8031208203720eac1e309e22b7a0e9c5150d9a0d240428ffd0e92094406c41bf810e3d8c0df41c580d2382a0dfc0ff260506b60df8d56825f3fbc07fc1c501fe3d8c04340ff835a00240b981ad014e021c09780090a420acc09b83eb092214549db8349010a107433b84f1073202b47828a7d16ca1f5407f87cf0ee2095c23941c9a39202b2097c1ad0012021c05385210a2a13c4097407589e201d20e2c0871ec6166200ac59b002906b604381959ec635c20c3c06b1509021e0c3808700d20a620c3c087200d036e1ed841f16360e3c91a4087830e3fc40c3808701b6055e0358f3e81b7055c06d81d1010e01a405381871c6246fc0aa81b108ee13ac0cd82030fa646ec0ca83af06be028482a419b8726004a0cacfed18e63bf41c980e7008a30cc7fc40db814e021c0c3819501b601ac034813b00da382a06dc4eb0a8e01ac05b80da832b021c0348187014e055c0ca8e3100da3fb40cbd1bf08ee0d7c1c982030fa21f3477e8a250b5a0404182419588ee13ac1f58547032a00b4718840110764844080838b04061f643e8874f0f9a131c21b83890a9e3e2490f8ff4832b3fb41c98f891fea14c41d18b96830f061c00481a5010d063ea1780ac83170e6c2464187810e000c053417f813a0e22084c1090fce492a043c0871fdd036e28c8bd0810f40040048157014e021c0c381b103a23f7c0c58e73083e14bc0bf80da831750cc0ca4187801238d40c5912f076a061a09ac47707ba0d747bf8134831700249b383f9008611dc1ee835d009a44bc0dd8f8b200a0ed41dd87c700460e740c59008810f029c23b800902ae063c0e88fdf0d5a065c0438e64832f07447ef86ad07ba00947fd419583a23f7c356847707ba0d749558807101a12b488683a8831f002471a80a702f73fec0bd8f8a831720cc8d09268831303e40834187874232549c3819b04b504d623b8fbf1daa14d42748134830b0e3c1fa4181883e0dc43f380da82ff1fa49554087a032107c27480db188e32f43f04025804a010c1f8808682f73e7c58d923306e1021e1c78b1b010e499c1d441579ada35c4053800902ad05c620a841701c5055e001931682ab36dc41d4147880a0e7c6da412f905a077c56f412b84063d940a341218a2a0d240428b7b276d036692482f2813b1bfc06c809c810b14543668084821710e44fc8bcb08ce2e8a081c7c503dd037e509829a81b711dc1ef84e90d5a127206cd13f012d029e0538fd08173109406d924a8163020c50b40a7a00601a40538e38815f107c27e91d101f231ba053c0091fe502466d2800919e501d61cc8b9080db0e84908401b9b9e03bc699401780d23862008c011261a35d2008c4a900221c140058055003601d41ea806d002e1b94008800b01223d8c9398b9f18ea0e8c3ec87d1102a029c05783f706ee1aec2f481e500b6044468f40af84121c146c9832716ee06dc06f40a787c21b542208bcd087235ba048c20909ee0fdc0198401222a0794048840f0716167a048c401006613dc1fb86e50fb21f442f588150f9a153c8fb838907620b1a03ac0110e0a002c02a801b00da082400b84f70dca0044382800b17b23d8c03a8d91064e02c45bb8d9f01be10e41328447179901d67b183e10daa02bc6cf844108722f32036c01700221c14005806d0122006c053805500461b947b180751f9205c40ec810b15e102c692b883b151a05545bb82cf05a60ae45788bef0f4a2d5203ac3e107aa1b541cc8c750fa61ed41b68075261502be382883b0b3e36740aa83a104c61a1c80d406d802201b40038f8480db01b400b85ab190a0044382912d000e30246bf81af01be02940908d0480db005c008800b03ae08bc15985ab0dca014c09b870503a6009c036870122fa4b4477f406d95e2071403687590ef90246081801080ab1c044d583308037005c27b86e50e0a002c28b805517b20c948be93011769)) (q (ReplayFast.packedGroup 6 0x10b4068411da6ce38dc91186a710164c543db817d1f21041e80c8107075a0fa4a1d8e22820f041c711805d1ccd041e0838e270a12022a083c503081e1f4c20f8c60812b1a9c3548e5480f701ec04a807b1afe041c01c800100f6358467383ef073202ec3ec874f03620e640008d890a5e4822083c07b020e3f2a089c1f3028a47da083c039000201ec6b08ce71aa60e6428483ef031d022e1ec83e9071a43fc4db407b80f636a42cc807b9ada00e40008d61020e00b404583a125f201a4205807b19f1022e01c8d6107b20004382839900d233d428486790a5e022c0d786870bda2f5408980910a224c5c353841f17d62ee49168caa82274ccc93287d8811733d433c87050a8e022a083c00124e6044c034829307d202ec3e987b5136e041a089d2730e0a0e8c034912514c633d2083c1b119c500e67e68039200d03be9f682e3251d00e67f780011ae23d8c3828d61007210b407f810703a201348978a6f077203bc9918bba81df0b941758bab16c22ec4107853516163a9c7db8193233e03bc0708ef0820f1c147ef86dd0d522eea07fc11315d900e60008d711ec601340dd803903a24c8c0648f8b0a6a4c542d9838b101648843db811d013100e66b8804d0376032489780011ec61c147ef86dd02360c9c3548a8b07162dd498a803909920c0489082af16a60afc59e824905122fc4a0081670b1100e67ef86a90e0a1b7401c8fb717ae056c81c8516811744942f640718d4e124455280708003000404580ff24f238fa07fc08b03d63f62045c1e3261a022c0f18f630002049c289810724f210b407f8e5d03b237b207fc42d03ba38da068c35b1701022e000851303c60344661802d07fa15ac0aa81e31ec60004093842d0a26041c0f580cb01160754813408b83c63d8c000812703d6032c083842d0a2649e407f904520863ad4297802123a22ec45d487b90a8e1d7c0e8814d1e1e37ac037808b08da44f45dc40ff83c63d8c0008127019610b428981d5020d034608383ef03c63d8c0008127085a0184289805b01fe06fc03480d1019607ec7848eaf03ca409a0f6c7bd03d907ee1af83ef0a2607bc3df837917022ea422a8597177107be3f187b526623ae475a8e8705fa0a0a0dfc069022103fe21683a301fe01a40df40ff80d203fa068d02320663c2c75880d121d20d247e441ed86f6441c1bc41eb80d2041a0f1c1e31ad1079627e842108f203bc51e41e3800249e4136810683bb0d6c0ea41d98842075627e8ba882f30d0419b827a820f041c7e641278a2603240b18349024d041e6b8930d020e402a0adcfdf0dba43f40788a8a820f00042898d711ec6041c1a492cb1ffa40047b1842d022629bc085cea701de3c02083c0011ae23d8c80081270a26041c661802d07fa15ac0a6810b02ab0e8448693870de60cfc2c2874a82174b540898fdf1fde03361ed810b004205540e086ad019a11e465b806f09460e2c3f280410eba4852066c0cd1e39055678f833b216d042e1ed8ed31d123b44356847902150536289912f022a1a549448c80820f049c0898f63085a05347f7851300b64b547ef81550d4a056c8458f171d8e11e4083853503623eba0adc3db0a26016c93c8ea7071e03449258f1f1bfa1ecc3dc80fd0f7a4434790837908ea128a0aac3db25aa3f7c289815521163c5c76386ad08f232dc0378021175a128c235876082ab0f6c7ef8155071e034497b8f1e82ab3b4c3568bba829b0e8c7f792551701016e8978489022a016c6f241278a2644bc0648ecb23c6056c026913503b5024e3a4874d211e4ef404941138842107c760410f8692144c7fe410b883e0e7429781788167144c08a8f93021602cc0af872309bd042e23e81151f26498c02dc0b32021000602d930d000103760c98d9c81af13ac06b40bd80420522042cea500ba3a5200dcde31a2e37746e78db909e20e7c21c842107ae11dc1018a3d01ae05843ea801b1b3633e43e7834901ba519a000c0011ad101d66c38d7f07323024636807519ce075c6c081a706ee07540ec80451a4101d603a8d21029a404c6c04075981231b48f48113021e4462000c07500b6002c2d58d71190a00041f080851b5a369428a86c909e24c0c0eb8d9f08720d2c5e140859aea16ac64280851e0a2fdc5b58d18810b0f541ae85ab190a02141cc93330fa61f443da81e30a42075c8328dbb024e34d2042cc2516d6378a000c05b001635c42d58c8500ea00046d58da51b46021421690ad12ee4c0c0eb8d9f013f0e4c1bb81d8810b369498181d727c2367c1c58bf508720ddc4c581d88003016c0058d7128e601d40008dc90292008c0d88d5e80030d7400c805b001635c42d58c8500ea0004216809f03ae49cc85680851e0a25dc6878d0b06ee12e2042c4f11bc6345c0428dcf1b7200846228349087234cc3c080bd28cd027e00581dd000351cc2d58c85019209b40eb93e1036249cc5fa859709e202b43e887bd013e000401188e91ab1027e27880ad0fa61ed40a4930b1b621074085409d8046052498b407580b6002c03a8fd91b0635fc6c48d8d1b0e04bc1ea84f127e23c143e98d050fc61ed488881e31aa636142648bb7083e32b490e407580b6002c6b880751b5a36942789303013a0f8428a86c9013e048493192d914f902766d3839f1b4a13c46d594730032368c04e90ad02ea11dc6cf8a3d0802) (ReplayFast.packedGroup 6 0x114004800b01a6011493c800900160054000801b023a183402a805700e2020428b842d1e0a107c5d78d188103376468880f31b6501c66dc8dd704be345a00dc04524f20024005801528e6006400080dd0e0a0e8c9f0801b03ce016e7828d1302ea342a00dd4730036375a022d33f1bf2011400c8015000201a45c9802100b601c497c860719da14841f4838d26d5016e0108069000233d41cd924b0f6e1f541018cf300b6002c038c8790291016e67a80dd170e186429791dd0172337c2a183492521015e281824c809f0e6420f8c68808b37e402280c9002a0004034804f021e03740d8918119c600b467683e90139013e03d8cf30292000c0118b8719c6125c5db80dc808b37e4022800b002a01a443c83990292013c01184c919c5013e67481f119bd01166fc80c9002a0004022802d081646041c58b8700d2150c67a852f02fa44ac9554045802a013c5c380690a8649cc0e08a1703e2338c2648cde807f000c7f14037a4f6104c04c40159fde35c400a8029a61a002200acd71261a00547f7401f8e6e4e5a00ad001006e000400a87050c3635c401f81d1009a44bc1da83b9077636540149007085a03fc382803d0d4e007c8ff833705be0d0453991f3021646040a880e0803f10b407f81bb007a164c2ca890d0266042c526801f14e21be43878a74805344bc01e80c9230200340158029261249ec04c817904f650040228162807f00dc0d8803e808b0bfc28b403f802a3f7c35583270e0a1b7401b80011ae2049c01280ff085a2d8c01f8fbd1da608dc15b8b34807f3f7c35580010e0a186c97c92f71d363b1c1c79314804b165408d401f803e3c6c29a8070802b00540d88036802b402c01b8d710002181c01f80ff002a00046b88037004a00b41d0858124260e12012d0071ae2000401b8607007e009489783b9076a0d2401e80450a264b2c8f1925302be3c04753890d02020e2c9fc40459ae2000401b8607007e009489783b9085a03fc0228133010216541008001007a2434582830d19a500961ed8fdf009e049c01290bd1cea422c7de8ed303d2008c5a3838f01b61ecc85887570f7a144c02b912e804b0f6c1ae86ad004a144c02d80cd2032310c021847913764232066ca171f7e03f474d402587b6009480c9087008604d201fc607007a03248c0800d005a00ac0148099083a3c948ec816302b2139c2898101007e005685490ab002a3eda01fc04d225e0ee4064803f01de401c022cf1b0f623c040228f8b01f64022040d01902f6421a01fc04d037644bc1e98fdf02360e2c0128e752116084c85840258d5a285c7128faf004a3ee201bcd710002037430c80810272400421680ff03a2039401680371fbe4b540664037807a00dc1ff802d0ad600fc89783b926f6068c3bd91d926fd00de1ff802d0ad600dc869804121e6011c897804d077207dc92986fe81cb07447ef9255074606bc09f80e51da504fe0e086ad15922e1456a873916562d5c15a820f168a1e9458241399ae202040e88fdf0002186406e8047007a44bc26483b5077601346ca8301224244e4157804b03060cfc0628f0101e24002040c0010c3235c42a3812d01fe10b409f81451f16013489781bb07a604e404090a882730f6c803808187164d9c53590051d4e04e4040803f13e505160168450827f151c92a83a31f162dfc2999367216d04b6000861901ba44bc06483b507720eec02681db01de0d2408790cf1ffa4734395812d0746366495781b8825b010401581b8824f06f40e08fbc823b009c0649180820f0ff49c340dd8c3e002c30e40d381ba495a01cc391027d00467b18d68800300e49868d6900724c3400080d30072004493c826c81e70e349b640d39ae24c3401c409587b203cc1d283b1271e103a03dc3ef07d633ca01cc0951faa02547e580390002025403d8f6300c21c146b080d303a23f2436e86a908f62f5c28b81b1035e04bc3438beb097a4704382847b07de103c3e987e30f6a07447e4812d24963be44c38ea281a7358401c8001012a01ec7b180d31c3a391c01185030d4e0d541cc81490756311a069c095007201ec7b1806100020fbc02681bb0b7a0346382847b081e1f4c3f191bb0f6a442c7ce86a70639025604a8ff7012a00e4000807b1ec61c146b080d103a23f9c36e832700d239e41cc8509083e1aac5dd8bd7173a034c5ba873f07422fac33c82e081a3358404a8039000201ec7b1806100d20a5473c83990046107c0a4836b07d20fb43dd8e6b1d0a1d3c97c82e11c52482204ac039000201ec7b1870501a2074436e8095018601a40839279036206bc73086870cf22faa083c70513b6145c083409580f63d8c000870501a2074436e80391ac201a404a81b1035e1a1c5f5811d0cf239da08ec0010e0a07440348f63012a034c2818bd70a2e04740e08e2e823b00b41fe856b1ec60744034809503621c140d7868717d60e645ce8cc3008e13d4577841f0cf22eec741842d225e012c1dc83bb0645034e80c8f351739034601c800100f63d8c38280d100d20474016814b26be01b420089db0a2e151c77f8bd1009a2f1406987dc823b03447b187051c62009c93c89db0a2e013489783b51dfe47bc94d8bc301a62f5c353906d087241ea069c70528ae47fc97480d2820f1c1406186dd17ad03467b180611ac201a42aa8107005a0e6408e83a10816))) (q (q (ReplayFast.packedGroup 6 0x2d7a00fc01f001a006c7b18011002a00947e48111005206c4015c3d51d2e3e8c7ce86ad015d00a60149047208a020c2f3402980463f2405890a1029100960128000803f003400a81111f92006c7b180110002181c7ec86dd003e00a4065842d0b2a2e12014c01b00020094008401f8d521aac822401b80220034000801b0052002c3068fd9002a007c9d58ce71b1a01f46c340298036004400680010aee005400f8d8b073200a414992f90362186c6c68d53009606ec2f3402999ce05846c3851103620e646a9808b0a123f6430383490d9a4edc6c681630bce4cd40dd82f8803f0054008800d19ce36141f781490046013a00dc011001a000400f800b0c1a3f64014801507aa00ac1f08ce71b1a4ffc05287d30fa234143da87bd0362354c00d80231b024c2c1bc841d22da2af2015c015005200340008011003e18347ec800b1f9221e46c68d8526da341403a81f1130e348200fc00d0022000400f80291b1600ac027c1b11aa500ae7e48083262a179c3548d8d0c0e1482014c399003f00346c14011801a3f2c0068011003e4c3400f800b002a000406e800d1b0a21e4014802b001621e45db805d1aa500a600a800d003e002c43c8d850056003400a8d85003e002c43c8d8907363f2402e8d53099207c4690401f802a000406e800d0c32007c1a480291ec614549db86cd1ffa058c68293ad1e0a1ac43a34029803e005400080dd001a00a41cc81d1009a151c0dd812d019610b402783d526ce0da453587bb0f6e138c3ea85b3031a12647e7402999ce362c6c283ef005200ae05e8d048053043c0018d86803f0034008800d1f92000430c801501ba0e640148e4d208a0fbc00f8eb9084a32dc06b830b1e21007e00a800d005239341f79045003e0e647e484c903e23c42014c00d1f9e000400680dd002a18647e480290732007c7e9852f017200ac01683ff03a615ac01e912f07723f4489a882a805700340158ea2803f0054006801f009f39348228fa3007f0fbc02e401f801a007c7e74031846e0e8c9bc8b2e803f003400a80290732007c2978fc9016202e470e8e9707de44bc01580a303e23bba014c00d1ad1007e7e48f91209e02c482140159f9a00360068f631ada00347b18001006249e4004800b0052005408e860d003d005600680310012002c00a800101ba068c0b583c11f7500560068f631ada00540068f6303be00b4000803d007d012e28a83a1010e4edc1a486cd192a4e1c20882f505f215fc2ac8663229a1d1a01fc00903ae100441d800b07c203740bb85150d920e2411584b4802b00347b18d6d002a00347b18001006249e4004811d001618346b8801f803e35ec0528d02806300347b1826d00530654006401d8a6a4e4200ac00d1ec600a400a933f000203743668349276e145401e92791ffa058c97680cf275a4cd493b80d90e8d00560068029000203747b180311ae2005400e40318d9a0d249db80870a2a009c00490e11dfe058c7dd933509022b42014c00d1ec635b400680011ec650640ef92790012002c01483d5006235440258d03019200fa025c3d504d235da01ccd071a2213c425040319b2e364c6cd80391aa900a66df8da11ab637146d784bb1b8214cc081401f9bb23c1468c401d87aa01a41498ce319ea00e467c401b8742006c2c0810680370e8406481b724da160437f8386802b00040068f630016037428a93b706921b347fe816317264eb403487470dde3c14048400d803e3fc400f801b001a000401e8015225a06bc63992770362186200ac01b261a007c00d800d237e49e40138047002a000401e8ff7003a186430d936f023a4604025930702ca01341a4912f03760ed477f91ef02d60ce40a981990716164431987030e8e1a94014855b09c61f640a1402980da49e48388197210100768df9279004e011c000803d25f6101c0189259260a045c2f88029009614e488c83a307121bfc221801d0c6e05ba025ccaf035a310462683eb0726079201fc02723020e8c617402980024c142f88031080e49e401393e1023a01340dc83a303b608fc0bf401f803600a4006c01b261a00340278e30801b006c006802d008e000400f83a1036246040d38581018e4e1c1c383fd257e1bfc31b832a803f013c71b8057001a00b4000861907fe15ac00d8015009e0374030829903a2007c02a83ab075a107c27e8e2f0d5a288c050401f83a2011c01e912f019213241dc801f009a012c1808183067e494c8908159055a016c01f80f10189016e0018e0080af006c00a804f025a0a642aa8e371c520e6402b943b1562379a02bc3ad017a0212022c02328760eb40a4400d802a052c00d930d002a069402281b1001901560a480211bd10036022801b002a0004027800d1c660fa402e80bd1bcd00360649181001a026404b839900aa0eb41f48e23287639aa02ac41d009a03241ea805505ce3ff4273840f0fa61ed498580231c35015620e83d524d60a240b184e7081e1f4c3f191bb0f6a4c2c0118e2b05da387a027c0690029011600a814b002a069400080dd00360054015842d07460114289804e808b01dc05e80691bd100ae06483a30082046c910802b03a20cb200dcd6d008a002400580d3008a002400580150036000402a811d0c1a343c6e780a51ba101560228009001649e400a801b003201546e4805b1b9d015628780448037) (ReplayFast.packedGroup 6 0xff4016856b00e210b484f808b06ba001c1ec89fb0a8e028c4b887bb0f661ee43db84e3221a1f5424980a7016202cc20783ab07de00a424e40a790f201746b2408580c635b400e81b50109028e88593311a01021693983a3013206ac4fd854701090266064807124421382042d09f0109018e03181ab003a35b41cc8d73000e01dc1f78ce4811700746b94077829200840118d551a02261c04c407184121304062405980d63f2a00ecf630039005e0358016803b0074038805900120cd202ccd3f02e601ac02c40758736019c2858ce3024602b2038cf63003a018e00388128077019c728401d8002144410484c1007600b41fe856b003a40ec0d5806322364e02031c01d00764be400085111ec649e42a380b100c627ec05181e115ba14246be40639aae33ac5d08d911b4e36b40e183ef0d520e7c05a401d800206d400081ab000200ec01683fd0ad60d942888f63003a3e446ee8da71a260e642f380a500c606ec6ef80cf2701007601d80010412130400e40639f22377464785e6807700040d58137092200ba00ec001005a0ff42b58511003a0d149c080c702be047c4f74031a76e1b348e7933515a100762888001005a0ff42b583650ada151c01892791ec621e41ec80710c2a00ec1cd91110f761edc27187d500c6070c00e8c931bc501c693c8f6310f2000401683fd0ad60d941ec834f00be01c41cd91110f761ee43db84e30ebe1f542078d6b0046070c0698c93046e035a038c3d91b5604946c88d091a4a166c11b8077073e202c271875d0fb200449f8405f8a224b2a018cf6300020f646b28d011aae166c01091d1084614bc05281f90f76359c0dd84e3069e4e6435291470d4a355457482d104a6198c5af402f8276000401780311f1a017c03a81b500024df483e807120d2424498a86a90d4a0a1c8644075a4f200046d18dcb19e236c43048393011626dc05984e703da1eca02fc031000214c46b9937d1fe2008c1cd93450f761edc27187d500e24c5402f86a5075a0a1c031801d202901c69be8074806300047b18031036a35da031c0bb1fd500ee6848d911b5a08dc3548509166e08d45eb40318a223d8c000856d0a8e00ec298807100c600ec2b680011ec635ac0189419262a1a9435482871af900c6000856d1ec635ac01d853108fa100c28891e106ca367c6848395006101c6298856d0a8e14447b18001038635ac031c07107460e7c6be8509171d00ee2b6800108fa100c28891e106ca3d8c93c83d91a02355c6718d59004250649a283ef0f661edc3de87d506f2103c21b8105014d00be09d802f01b200ec000937d01a2035483e90c720d24244031403b8076000206cc00108fa144406c80c906ca4e0431591e128ca480206cc51101a2036406a8f6300022bac2a38da7148637746898b970bce108c30a81bb191e2dfc366910f2701036606a83a281af004469940d5836a0002068d3cb000100be09d927900020f642b6802f019603349be83a3023503360688d5c81970324000851106ca32241d1867528ca27a2017c56d0a8e04ec93c800107b20334065853101a24df406a802f26f20e7c2168b2f16fe08dc55740d59d863b746f881a91d9103466d18dcf19e206a46d840cb9f523f0c1ba8fb101963a72066c56d0a8e04ec93c80011ec61444066934701a200bc1cf8b9704422b32069cd091a2e008ca1b40d19ec615b42a380010376070c6b5938107460e7c5cb8615019f4edc366910e819b355c6b28ce31ab23404065c021268a48cc49e40c5868a4c6486740b58ef202ea059c4fd085d02c630583be815f0d3c04940ab80d602260338e2c80df073c6b584e70a1213c46be8d750d9218441a780b30125004603780ed00220222053c5091acd028e6b581c31aa1028627e850b1a89027628584fd1c21016e27e805a813334740f88d5c812f073436a940927024cd4756409585b24892048c047225e01341dc80aa811b0fbc1f580b4810f4d9c2d9408187c6472c893851108fa011c20191e104ee020406a4085885a2dfa041c1491ae502061f18047043a169c1ff91270a22472c07582770876041203ec511022a1a548e5814102bd01de0e1816880eb070c7f040718d9a0a1a030c4f11ba9016e27890c080af13c48e3405581ee03c477240498922141461f4033a3da10040198c59009207fc131819f07121bfc0ce404f927a0e54963404b8d5a01060e18af6807b1ab407c802b83860252014c6a50d4e0f9a012ce6d001639aa00fce170016386200dc6ad07b614d41b8801b0f760ec4a10401b87b61fac1b84015871e47f2008c4630119003635684fd012900060068fcb00364c34008801b0016034c00a801f001a000400d860d1fb2004408e9279206a0f5400581110a12103c3e987d90fa21ed440a87cd23863adc7588ebb06ee044a00fc01507aa006c005801124f200346c48d871b1a05d46c0401b801a029c008c011001a3f2a008c01b261a006c0088001225e0ed400f83a10b024e1a00fc01b003e01340dd81d1002a0f547b1835d001a0444012802901a206147ec83491fa2144c965810f019607bc3e981431f9d00a6822805d1f4500961f4932c803f005400d8f6300220034000803d1f92007c01681b125f20e84020840b0056186c9bc81a70b02162c06380cb085a0e1c33a92bf23b2189c3198fd50dbe14d45988bb3059a)) (q (ReplayFast.packedGroup 6 0x2b43e987b523a201441b5401d8006002c00081cf00220f540a383ef00a6007403b80cd1b9500760008003039e007c00e8d6e803f000400181cf001635ea00ec0010746032c9bc851100220f5400181cf028e0fbc00e804f165a3e446cb82371a250076000806f000500460018ee90001000e001801d1ac200441048001030d0046008801d1ac2000c0338e3c8023007c0d5801f002200746b08003004a385c6a58f3707de4c7401181491ef5009600e8d6100064df467b83ef003a000c6b180230292373401e8003068a139c284806102be058c9658ffd1bc2047c018401f800600047ab40118022000c7f3801d1ac20e6427e802907560fb41f483eb07de0434012801f1cfe01046fa4029803a0e6424880031fce07c40a4802100463cdc7508ef701923f740398037241e00aa008c01d1ac2000c0088cf71ec639e2008c3ef00063f9c00e80291ef637347e08023002202b43e987b5023206d48624011803a0e641ea800309ce016c28490cd069e4b2c7918ffd00465164181836b046e00443dc4029803a0fbc0018029004600ec01ec0ad0fa61ed408c8f63036a376a01dc003005200ec7b18c231a960d94030403b80063f9c7a58509003a008c0018f6300c2378468a834f23a208dc02f87b91a6200463af801080533d8c6b1401d80063fda006c40101bd002637889ee8007000c0d8800c8007002400e8001001a00ec014803d00d604ec0368e0b1c22000c709403d805200ec004801d011a00f47e58d6100460524723403d853a358470e403b803a00a4033805300d200047a7803f1ea500a67b18028805f01a4794402ba562038a014cd6d1ac2123c00ec1b5001b00240068d6100520074000802b091a019c7b1839b00d60164723402b80120034014801d1ac23d8c015401d805e00741048f4900ce0a9200ec1ab073600bc01d83eb003a3d8c9be8df7031e3e1a00ec03b07d6151c1cd802f1ac200f47b18049012237dc0c7806300aa0072024c3eb07360124275801d031e022a024c3eb07363a7474884f9031d00f61cd807f02123d8c01e403b805e358471c80671e8d00be017803b03564df47f28f9103023d8c80740458386109407c801a8077071c297839b005e0fac9be8547008a0324026821f0076058c7c384e7031d00ee064803a808b00bc7b18f0500060e6c1f58e9d09e2063a017d017038e151c297839b26fa3f8c7b1802f0192013401dc1b3043e0564110849516da253c54182b9169d00be0178e9f18363b5a017c0b9201900a60068d61091e06ac00689fb1ac2002403d83d9073200a402b90ff22160da420f8d5c805300a40068d61091e00344fd8d61001201ec1cc83d9005e00ec03a8d7680770f642788c971a6d00be1cc83d909e2103c3e987d90f6a1d3c885836d1f22008468080c928ca15ec33c8d66805300246ba400d801a08240008156801b00246b68fcb1ec606ac006401d8d5a04aa006cff5000e00341f583ef1cbd0036006839f26fa0f6420787d31fe200ec7ed400d89fa13c483d4009803a01ac00e8029001a00bc0048088803b00a400e800d005e00240008049010a01a40d88399008901260008f53036200fa017c00102ba3f2c035806d02750036014800d001200740158049005e0e6403580090002123400480598a5e14141ec806706aa0da43dd87b709c61f542aa818c80930074014800d0012021c015402f801a00a4004845a805700ac0008d78805700047a983990092381c7aa817d07de0722006c02f005200747e5806b1f9600ac0008d3f00b2027494f81d11eb22a8c0e0800c813b00040e2402f805200bc0048001003a062c004809d0012028c03580890147000401f8069008b0114701403f80023ca401f8e06813b0214043c06b00ce391a042c0011e3100be014802e80b30e7c7af402f80b2000479f402b80023d740359026805306ac0da802b005200740178085010e01349b381bb03963e1c95384fd22161eec3db84e30faa0632043c04d0d5a06ec04383992629021e7c8839b010e202c3db817c811703dc7464085810a01340e58fe0810b0e649b380632216070c3dd87b709c61f5404280671e890216003809d0319018e1ba80671e6100f615981b3007900be2a3802b26ce00a400e937d005e018c21684fd083e2e9c2898a9e80c74df4025c11b00820e8a017c02926fa04dc015801d005e3f840d9937d0082151c01e404187fa00b42b582090982018a01ed367085a092c7548f8d084608dc598402b835606d4015403b8d5a46ec0208f88805700a400e8085007a001c025839f00564df401d402b8d5a13f400382090056382c79580b707de070c3bc814280571ab403380f700560a7201dc03b1eb1012e73080671ebd00f610484c1011600b41fe856b00c606cc9be842d049600f41cf82311f223b142248237084228c201ec4fd26fa001c1ec803d1bda0fbc2078809009500f627e937d07b2108401e80a30fa61f8c2658fda807b001c10483ef1ca200f414e40a387b2103a045d37d000e0e8c08d84fd0336022c21683a30a8e0f6420787d30fa246ec3de804b08422dfc5be80a30a261b745c280a706f638a2053d07314ca4152025cec51d7a012c74c40a396fe2df428986dd224a2e145c180c306dd022e1f483ef1cb1021600e8ff080c7032498c846e805306840da81ab1ada0e6400e8063010a) (q (ReplayFast.packedGroup 6 0x1c9868d60800300ac00c800b009e003402f800d000a0004260800300124df40408059001e261c017801d000e107c008801a801f00049be84c1010200bc02c801d000e011401c400980c20032001c00301aa0032001c009002e003400081ab001a0004002937d00b200bc3568003001a001c9b3800f03120e7401d8054801f1ab4007801181e200da007d3670021002600680d5001a001400b912f07724dec9f483bb076a003c1d1801300024df40e3811b0a8e10b4004851713b61b745c7819126ce2f12004c34f0c16026c7ad81f50011003e0068005002e0ffc000912f198600b41dc83bb0ad606cc9bd943f0012145c8d1827b0ac227fc00785ff055205c2004c60b001217f2008c41f00f100360068015003e073c01080650021007e00f802180160056032801480230044023401f8022015a00ac017006200bc0038005002a00660088028802b014c00a801f004200d400c80e880434df403980910912071c90780e30556188c890921720c1007e9be805901ee107c28080c100361f943db80e7003e0e3c0d5805a803f14049be805901ee1ab425281b5038e4d9a00ac015009d00661ce81b500a1005620f8501002a0e3c1ce81ab00b6007c1b840158a02107c00a801901ce007e3dc910d0182009200cc05501ea4df40108058802b14042b692f9002a007c01340158a024df402c8a07002a00e2008c01100ca00c40d58018804314043568bdd094a14bc02a40118022003200ac0f5017e008428083db083e0e3c00a8bdd011e1ee435386ad0fbe04c40b6401f97ba4df43568058803306d40038011000a073c9be8f6300b2006400f850101ee013c20f93670d5a006c252839d1f21007e00f8049004600ca00cc03d007e008c00c4025a6fa0162008c0010022073c0024011800a00040e38001000a4df402c805d000e0044021804f07b6107c1ae859b0d5a010401284e90765010629a8371038616e2008c061000e0014000937d00220104a2f811a80230044002800126fa01640e7805d036a01547c8804500a10046002800126fa15b4025856d0002073c02681bb0021006e0e1801a802b0f6c00a40618356000202fc209000100ee1c5840b005a004e92a8013072e00ea011c1c300460e7465f4011802200e4010800680bb005c017400380063c6a02dc00319a101660018fde80af000c6e2405580063b42028c003216d013e00190068093000c7ba4047800640fa01fc003215100f600190a68077000c83b403980063a9a01bc0031e0100d60018f1e8067000c7b9403180063f32017c003200100ae0018e348053000c804402780063b1a012c0031f71007e0018f2e803b000c7c5401980063eda00bc0030329004600190051fde401c1ce9436801b000c7a1400780063fba002cd71000700640358011000e007c002930d0005001600c806b0022001c0008017000616ac642800507420032002c01d0022001c0128d85083e00146c380010a3202846c08abd013e25ac4ac8982800b00640128011003a01ac0038d850732001c01392b327c6040400240259ec60064008806b000e35a200ec019027a004200cc011000e0092008c019002202aa00cc01d0023000c00883c4802f006400b802900d6001c000800300164c346a64029800e007e0548002802f00640088003001633e40e78001002e393a00cc01900d6006400f8209004b000409d8401005a000c2d58c850016495c77f8d39025200ca00fc0190412007600080111c0900660018019225a00746b4401980064c3400f83d5003a04bc00c8d891a4e354a00fcfcb003b000c0e78011000e339200cc01900023cea00cc019003a06ac00181cf000e0fb40088ce300ba33c200ec01d0022001c702401d8356000c0e78011000e0e6460b83d519c644443db87d527e24ffc99984e719f633cc04b834f0c221b24674805f012500660038e3100230044001912d00a606ac22d401180ce0074008814f003a004400181cf1a7e0f5469b8d4707de13c41cc80ad0fa61ed488881b51a91004600081b507de000c00081cf003e004402b80190732103c3e987b51aa2008c015401f81aa00441ea80030002073c00f8023005200bc01280351aed00be0018001039e002c3648611069e14543a4874d02423ff492493bb1e0a00e2014c0030002073c6ba402587320f545fd8dde803f000c00081cf1aa100761f7801f01aa007479f80250006073c017802307de05247a2401d803a007c06a83fd005a0e8464a843f0ad6000c2d58c8507c211f40148047040a02544074029803e035469c40259a6e01746a2401f803a007c00184af1a71007e01683fd0ad60fbc0018001039e007c00c8011073200941a28071213e00a4011836b0f6e1f5420784e7016618448fd86cb06c100a66ae80bd1a0100961f7801f00220e640148024805744441b5841f1b9500a601180030002073c1f78082804b000c00081cf00ee357200fc0030002073c01683fd0ad6002c1f093ab06ca01f46b68399003e35946cd8d171a66008c1d3401f800600040e793ab07c201f46b68511004a340c0018001039e0e641f0807d2756007a012c0030002073c6aa8d01014a359c3648611015d007609d8001036a007200fc42300424cc43dc875f1ad6347c11b83b6803b000c00081cf07de0e8c0a3801107aa00749d58099085a427c5c086110166) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31214 : (runProg 6 (evenMask 217) (s31214,get4 s31214 0) p31214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h44 h56 h66 h68 h78 h84 h85 h98 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3792,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u1 Z3 1)⟩,⟨(R Z1197 u85 85),(R Z5065 u78 78),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1997 101),(R Z6048 u6 6),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2886,Z7063,Z2886,Z2886⟩⟩,⟨⟨Z471,(R Z4164 u78 78),(R Z7761 u98 98),Z471⟩,⟨(R u27 Z1398 27),(R Z5177 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),(R (R Z6432 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3100,Z7167,Z3100,Z3100⟩⟩,⟨⟨Z724,Z4428,Z724,Z724⟩,⟨(R u27 Z1559 27),Z5540,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2448 44),(R Z6903 u6 6),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3262,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3262,Z3262⟩⟩,⟨⟨Z914,Z4620,Z914,Z914⟩,⟨Z1811,(R Z5757 u56 56),Z1811,Z1811⟩,⟨(R u84 Z2680 84),(R Z6973 u6 6),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3539,Z7482,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R (R Z7630 u21 21) u85 85),(R u1 Z44 1)⟩,⟨(R u84 Z1240 84),(R Z5102 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u44 Z2130 44),(R Z6090 u6 6),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2930 121),(R Z7085 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,Z4220,Z7794,Z512⟩,⟨Z1476,(R Z5273 u56 56),Z1476,Z1476⟩,⟨Z2353,Z6500,Z2353,Z2353⟩,⟨(R u121 Z3150 121),Z7212,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z761,Z4488,Z761,Z761⟩,⟨(R u91 Z1597 91),Z5596,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),(R Z6920 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3293,(R Z7375 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u84 Z1016 84),Z4664,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u68 Z1854 68),Z5789,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u101 Z2729 101),(R (R (R Z6993 u6 6) u98 98) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3593,Z7508,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4056,Z7673,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1347,(R Z5131 u78 78),Z1347,Z1347⟩,⟨(R Z2217 u108 108),(R Z6196 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),(R Z7108 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z586 u4 4),Z4336,Z7834,(R Z586 u4 4)⟩,⟨Z1507,(R Z5460 u56 56),Z1507,Z1507⟩,⟨Z2392,Z6580,Z2392,Z2392⟩,⟨Z3194,(R (R Z7249 u98 98) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u8 Z786 8),Z4536,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1644,(R Z5659 u56 56),Z1644,Z1644⟩,⟨Z2585,(R Z6937 u6 6),Z2585,Z2585⟩,⟨Z3310,(R (R Z7414 u21 21) u85 85),Z3310,Z3310⟩⟩,⟨⟨Z1110,Z4700,Z1110,Z1110⟩,⟨(R u101 Z1895 101),Z5816,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2790,(R (R Z7012 u6 6) u104 104),Z2790,Z2790⟩,⟨Z3645,Z7554,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z4124 u78 78),Z7700,(R Z350 u72 72)⟩,⟨(R u91 Z1379 91),(R (R Z5153 u56 56) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2235 44),(R (R Z6350 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2981 121),(R Z7133 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z668 u78 78),Z4388,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1530,Z5492,Z1530,Z1530⟩,⟨Z2432,(R Z6886 u6 6),Z2432,Z2432⟩,⟨Z3210,Z7290,Z3210,Z3210⟩⟩,⟨⟨(R Z828 u72 72),(R Z4576 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5721 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2639,(R Z6955 u6 6),Z2639,Z2639⟩,⟨Z3420,(R Z7450 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z1146 u85 85),(R Z4912 u78 78),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1939 101),(R Z5853 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,(R Z7035 u6 6),Z2806,Z2806⟩,⟨Z3742,(R (R Z7582 u21 21) u85 85),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u1 Z15 1)⟩,⟨Z1201,(R Z5088 u78 78),Z1201,Z1201⟩,⟨(R Z2009 u104 104),(R Z6056 u6 6),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2892,Z7071,Z2892,Z2892⟩⟩,⟨⟨Z480,(R (R Z4174 u56 56) u78 78),(R Z7772 u104 104),Z480⟩,⟨(R u91 Z1421 91),(R (R Z5187 u56 56) u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R (R Z6442 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,(R Z7180 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z745,Z4442,Z745,Z745⟩,⟨(R u27 Z1566 27),Z5552,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2452 44),(R (R Z6907 u6 6) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3267,(R Z7333 u98 98),Z3267,Z3267⟩⟩,⟨⟨Z927,Z4628,Z927,Z927⟩,⟨Z1817,Z5763,Z1817,Z1817⟩,⟨Z2685,(R Z6978 u6 6),Z2685,Z2685⟩,⟨Z3566,(R (R (R Z7491 u21 21) u85 85) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R Z7647 u98 98),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5113 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2162,Z6102,Z2162,Z2162⟩,⟨(R u121 Z2934 121),Z7091,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4232,(R Z7805 u104 104),(R u91 Z541 91)⟩,⟨(R Z1494 u85 85),Z5296,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2358,(R (R Z6540 u98 98) u104 104),Z2358,Z2358⟩,⟨Z3173,(R (R Z7221 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z770,(R Z4500 u56 56),Z770,Z770⟩,⟨Z1627,Z5606,Z1627,Z1627⟩,⟨(R u121 Z2529 121),(R (R Z6924 u6 6) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3297,Z7399,Z3297,Z3297⟩⟩,⟨⟨(R u84 Z1026 84),Z4672,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u37 Z1876 37),(R Z5798 u56 56),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2740 101),(R (R Z6998 u6 6) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3614,(R Z7525 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4076,Z7678,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1353,(R Z5136 u78 78),Z1353,Z1353⟩,⟨Z2222,Z6222,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z7113,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z602 68),Z4348,Z7839,(R u68 Z602 68)⟩,⟨Z1511,Z5464,Z1511,Z1511⟩,⟨Z2406,Z6592,Z2406,Z2406⟩,⟨Z3198,Z7259,Z3198,Z3198⟩⟩,⟨⟨(R u8 Z792 8),Z4544,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1648,(R Z5676 u56 56),Z1648,Z1648⟩,⟨(R Z2591 u98 98),(R Z6942 u6 6),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3314,(R (R Z7419 u21 21) u85 85),Z3314,Z3314⟩⟩,⟨⟨Z1134,(R Z4712 u56 56),Z1134,Z1134⟩,⟨(R u101 Z1899 101),(R Z5824 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R Z7022 u6 6),Z2794,Z2794⟩,⟨Z3663,(R (R Z7567 u21 21) u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z4138 u78 78),Z7719,(R u8 Z363 8)⟩,⟨(R u91 Z1383 91),(R Z5158 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2240 44),Z6366,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7140,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z674,Z4398,Z674,Z674⟩,⟨Z1539,Z5496,Z1539,Z1539⟩,⟨(R u44 Z2436 44),(R Z6890 u6 6),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3234,(R Z7297 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z859 65),Z4592,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1733,Z5736,Z1733,Z1733⟩,⟨Z2645,(R (R (R Z6959 u6 6) u21 21) u85 85),Z2645,Z2645⟩,⟨Z3443,Z7458,Z3443,Z3443⟩⟩,⟨⟨Z1158,Z5013,Z1158,Z1158⟩,⟨(R u37 Z1959 37),(R Z5864 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),(R (R Z7040 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3747,(R (R Z7586 u21 21) u85 85),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3822,(R (R Z7620 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u8 Z1215 8),(R Z5092 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2093 121),(R Z6068 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2900,Z7076,Z2900,Z2900⟩⟩,⟨⟨Z488,(R Z4182 u78 78),Z7783,Z488⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5191 u78 78),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2329,Z6458,Z2329,Z2329⟩,⟨(R u121 Z3132 121),Z7196,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z752,(R Z4456 u56 56),Z752,Z752⟩,⟨(R u91 Z1580 91),Z5569,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,(R Z6912 u6 6),Z2465,Z2465⟩,⟨Z3274,Z7340,Z3274,Z3274⟩⟩,⟨⟨(R u91 (R u84 Z964 84) 91),Z4644,(R u91 (R u84 Z964 84) 91),(R u91 (R u84 Z964 84) 91)⟩,⟨Z1821,(R Z5770 u56 56),Z1821,Z1821⟩,⟨Z2690,(R (R Z6982 u6 6) u98 98),Z2690,Z2690⟩,⟨Z3572,(R (R Z7497 u21 21) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7652 u104 104),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5118 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6134,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4248,(R Z7809 u104 104),(R u91 Z550 91)⟩,⟨(R Z1499 u85 85),Z5432,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2377 u78 78),(R Z6554 u98 98),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3181,Z7229,Z3181,Z3181⟩⟩,⟨⟨Z774,Z4512,Z774,Z774⟩,⟨Z1631,Z5619,Z1631,Z1631⟩,⟨Z2554,(R Z6929 u6 6),Z2554,Z2554⟩,⟨Z3301,Z7405,Z3301,Z3301⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z4680 u56 56),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u37 Z1885 37),(R Z5803 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2774 u56 56),(R Z7003 u6 6),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3620,Z7533,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4092,Z7683,(R (R Z296 u66 66) u72 72)⟩,⟨Z1357,(R (R Z5144 u56 56) u78 78),Z1357,Z1357⟩,⟨(R u44 Z2227 44),(R (R Z6298 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2973 121),(R Z7118 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4362,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1515,(R Z5469 u56 56),Z1515,Z1515⟩,⟨Z2415,(R Z6618 u104 104),Z2415,Z2415⟩,⟨Z3202,(R Z7268 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z809,Z4552,Z809,Z809⟩,⟨Z1653,(R Z5702 u56 56),Z1653,Z1653⟩,⟨Z2600,(R (R (R Z6946 u6 6) u21 21) u85 85),Z2600,Z2600⟩,⟨Z3337,(R Z7426 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z1138,(R Z4720 u56 56),Z1138,Z1138⟩,⟨(R u101 Z1904 101),(R Z5839 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2798,(R Z7026 u6 6),Z2798,Z2798⟩,⟨Z3689,(R (R Z7573 u21 21) u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4146 u78 78),(R Z7739 u98 98),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),(R Z5162 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2245 44),(R (R (R Z6410 u21 21) u85 85) u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z681,Z4410,Z681,Z681⟩,⟨Z1548,(R Z5505 u56 56),Z1548,Z1548⟩,⟨(R u44 Z2440 44),(R Z6895 u6 6),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3246,(R Z7312 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z883,Z4597,Z883,Z883⟩,⟨Z1737,(R Z5743 u56 56),Z1737,Z1737⟩,⟨Z2650,(R (R (R (R Z6963 u6 6) u21 21) u85 85) u104 104),Z2650,Z2650⟩,⟨Z3452,(R Z7463 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z1181,Z5022,Z1181,Z1181⟩,⟨(R u37 Z1969 37),(R Z6030 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,Z7047,Z2839,Z2839⟩,⟨Z3754,(R (R (R Z7591 u21 21) u85 85) u98 98),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7624 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R u84 Z1232 84),(R (R Z5098 u56 56) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u121 Z2109 121),(R Z6082 u6 6),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2908 u104 104),Z7080,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z4204,Z7788,(R (R Z507 u66 66) u78 78)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5221,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2345,Z6480,Z2345,Z2345⟩,⟨(R u121 Z3142 121),(R Z7205 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z757,Z4472,Z757,Z757⟩,⟨(R u91 Z1590 91),(R Z5583 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6916 u6 6),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3283,(R Z7371 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u91 Z973 91),Z4656,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z1829 44),(R Z5779 u56 56),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2694,(R Z6989 u6 6),Z2694,Z2694⟩,⟨Z3578,Z7503,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3886,(R Z7661 u104 104),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1329,(R Z5125 u78 78),Z1329,Z1329⟩,⟨(R u44 Z2175 44),Z6178,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2943 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4322,(R Z7813 u104 104),(R u91 Z558 91)⟩,⟨Z1503,Z5443,Z1503,Z1503⟩,⟨(R Z2381 u78 78),(R Z6566 u98 98),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3187,Z7235,Z3187,Z3187⟩⟩,⟨⟨Z778,Z4526,Z778,Z778⟩,⟨Z1636,Z5636,Z1636,Z1636⟩,⟨Z2568,(R (R (R Z6933 u6 6) u21 21) u85 85),Z2568,Z2568⟩,⟨Z3305,Z7409,Z3305,Z3305⟩⟩,⟨⟨(R u84 Z1037 84),Z4688,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u101 Z1891 101),(R Z5811 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2778,(R Z7007 u6 6),Z2778,Z2778⟩,⟨Z3637,(R Z7541 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z345,(R Z4108 u56 56),(R Z7693 u98 98),Z345⟩,⟨(R u27 Z1372 27),(R Z5148 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u44 Z2231 44),Z6316,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2977 121),(R Z7128 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z643,Z4376,Z643,Z643⟩,⟨Z1519,Z5481,Z1519,Z1519⟩,⟨Z2427,Z6688,Z2427,Z2427⟩,⟨Z3206,Z7279,Z3206,Z3206⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4566,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1657,Z5710,Z1657,Z1657⟩,⟨Z2623,(R Z6950 u6 6),Z2623,Z2623⟩,⟨Z3397,(R Z7434 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R Z1142 u85 85),Z4728,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1908 37),(R Z5849 u56 56),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2802,(R Z7030 u6 6),Z2802,Z2802⟩,⟨Z3694,(R (R Z7577 u21 21) u85 85),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4154 u78 78),(R (R Z7745 u98 98) u104 104),(R u65 Z447 65)⟩,⟨(R u91 Z1392 91),(R Z5171 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u44 Z3069 44),Z7160,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z690,Z4420,Z690,Z690⟩,⟨(R Z1552 u78 78),Z5514,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2444,(R Z6899 u6 6),Z2444,Z2444⟩,⟨Z3257,(R (R Z7320 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R Z909 u20 20),(R Z4608 u56 56),(R Z909 u20 20),(R Z909 u20 20)⟩,⟨Z1787,Z5750,Z1787,Z1787⟩,⟨(R (R Z2672 u20 20) u56 56),(R (R (R Z6968 u6 6) u21 21) u85 85),(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,⟨Z3489,Z7474,Z3489,Z3489⟩⟩,⟨⟨Z1193,(R Z5032 u56 56),Z1193,Z1193⟩,⟨(R u37 Z1973 37),(R Z6038 u6 6),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,Z7057,Z2853,Z2853⟩,⟨Z3784,(R (R (R Z7595 u21 21) u85 85) u98 98),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u1 Z4 1)⟩,⟨(R Z1198 u85 85),(R Z5066 u78 78),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1998 101),(R (R (R Z6050 u6 6) u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2887,Z7068,Z2887,Z2887⟩⟩,⟨⟨Z472,(R Z4166 u78 78),(R Z7765 u98 98),Z472⟩,⟨(R u27 Z1400 27),(R (R Z5179 u56 56) u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),(R (R Z6434 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3101 u108 108),Z7168,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z726,Z4432,Z726,Z726⟩,⟨(R u27 Z1560 27),Z5541,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,(R (R (R Z6904 u6 6) u21 21) u85 85),Z2449,Z2449⟩,⟨Z3263,(R (R Z7327 u21 21) u85 85),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z920 84),Z4621,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1813,Z5758,Z1813,Z1813⟩,⟨Z2681,(R (R Z6974 u6 6) u104 104),Z2681,Z2681⟩,⟨Z3550,Z7483,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7643 u98 98),(R u1 Z45 1)⟩,⟨Z1242,(R Z5103 u78 78),Z1242,Z1242⟩,⟨(R u44 Z2132 44),(R Z6092 u6 6),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u121 Z2931 121),Z7086,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4224,Z7795,(R u27 Z518 27)⟩,⟨Z1477,Z5278,Z1477,Z1477⟩,⟨Z2354,(R Z6534 u98 98),Z2354,Z2354⟩,⟨Z3155,(R (R Z7215 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z764,Z4490,Z764,Z764⟩,⟨(R u91 Z1598 91),Z5601,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R Z6921 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3294,Z7385,Z3294,Z3294⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z4666,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5792 u56 56),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2732 101),(R (R Z6995 u6 6) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3595,Z7509,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4064,Z7674,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1350,(R Z5132 u78 78),Z1350,Z1350⟩,⟨(R Z2219 u108 108),(R Z6204 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2948 57),Z7109,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z592,Z4342,Z7836,Z592⟩,⟨Z1508,Z5461,Z1508,Z1508⟩,⟨Z2401,Z6586,Z2401,Z2401⟩,⟨Z3195,(R Z7251 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u8 Z788 8),(R Z4538 u56 56),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1645,Z5661,Z1645,Z1645⟩,⟨(R Z2588 u98 98),(R (R Z6938 u6 6) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3311,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3311,Z3311⟩⟩,⟨⟨Z1113,Z4704,Z1113,Z1113⟩,⟨(R u101 Z1896 101),(R Z5819 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2791,(R (R Z7013 u6 6) u104 104),Z2791,Z2791⟩,⟨Z3647,Z7555,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z352,(R Z4130 u78 78),Z7702,Z352⟩,⟨(R u91 Z1380 91),(R Z5154 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2236 44),Z6354,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2982 121),(R Z7134 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z669 u78 78),Z4392,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1531,Z5493,Z1531,Z1531⟩,⟨Z2433,(R Z6887 u6 6),Z2433,Z2433⟩,⟨Z3211,Z7293,Z3211,Z3211⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4580,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5723,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2641,(R Z6956 u6 6),Z2641,Z2641⟩,⟨Z3433,Z7455,Z3433,Z3433⟩⟩,⟨⟨Z1147,(R Z4914 u78 78),Z1147,Z1147⟩,⟨(R u101 Z1940 101),(R Z5857 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2817,(R Z7036 u6 6),Z2817,Z2817⟩,⟨Z3743,(R (R Z7583 u21 21) u85 85),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u65 Z24 65)⟩,⟨Z1203,(R Z5089 u78 78),Z1203,Z1203⟩,⟨(R u8 Z2020 8),(R Z6060 u6 6),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2894,(R Z7072 u98 98),Z2894,Z2894⟩⟩,⟨⟨Z481,(R (R Z4176 u56 56) u78 78),(R Z7773 u104 104),Z481⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z5188 u56 56) u78 78),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u101 Z2320 101),(R (R Z6446 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),Z7182,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z747,Z4444,Z747,Z747⟩,⟨(R u27 Z1570 27),(R Z5555 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2453 44),(R Z6908 u6 6),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3268,Z7334,Z3268,Z3268⟩⟩,⟨⟨(R Z934 u66 66),(R Z4633 u56 56),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1818,(R Z5764 u56 56),Z1818,Z1818⟩,⟨(R u84 Z2686 84),(R Z6979 u6 6),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3568,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R Z7648 u98 98),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5115 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6114,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2935 121),Z7092,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4236,(R Z7806 u104 104),(R u91 Z544 91)⟩,⟨(R Z1495 u85 85),(R Z5308 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,(R Z6546 u98 98),Z2367,Z2367⟩,⟨Z3174,(R (R Z7224 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z771,Z4504,Z771,Z771⟩,⟨Z1628,Z5608,Z1628,Z1628⟩,⟨Z2537,(R Z6926 u6 6),Z2537,Z2537⟩,⟨Z3298,(R Z7401 u98 98),Z3298,Z3298⟩⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z4674,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u37 Z1879 37),Z5799,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,(R (R Z6999 u6 6) u98 98),Z2753,Z2753⟩,⟨Z3615,(R Z7528 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4080,Z7679,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1354,(R Z5137 u78 78),Z1354,Z1354⟩,⟨(R u44 Z2224 44),Z6224,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),Z7114,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z603,Z4352,Z7840,Z603⟩,⟨Z1512,Z5466,Z1512,Z1512⟩,⟨Z2407,(R Z6608 u104 104),Z2407,Z2407⟩,⟨Z3199,Z7262,Z3199,Z3199⟩⟩,⟨⟨(R u8 Z794 8),Z4546,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1649,(R Z5689 u56 56),Z1649,Z1649⟩,⟨(R Z2592 u98 98),(R Z6943 u6 6),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3315,(R (R Z7420 u21 21) u85 85),Z3315,Z3315⟩⟩,⟨⟨Z1135,(R Z4714 u56 56),Z1135,Z1135⟩,⟨(R u101 Z1901 101),(R Z5832 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2795,(R Z7023 u6 6),Z2795,Z2795⟩,⟨Z3665,(R (R (R Z7568 u21 21) u85 85) u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),(R Z4140 u78 78),(R (R Z7733 u98 98) u104 104),(R u8 Z373 8)⟩,⟨(R u91 Z1384 91),(R Z5159 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2241 44),Z6398,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7142,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z675,Z4400,Z675,Z675⟩,⟨Z1541,Z5500,Z1541,Z1541⟩,⟨Z2437,(R (R Z6891 u6 6) u98 98),Z2437,Z2437⟩,⟨Z3237,(R Z7299 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z866 65),Z4593,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1734,Z5737,Z1734,Z1734⟩,⟨Z2646,(R (R (R Z6960 u6 6) u21 21) u85 85),Z2646,Z2646⟩,⟨Z3445,Z7459,Z3445,Z3445⟩⟩,⟨⟨(R Z1169 u21 21),Z5014,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1960 37),(R Z5869 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2831 u56 56),Z7042,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3749,(R (R Z7587 u21 21) u85 85),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R (R Z7621 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5093 u78 78),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u121 Z2096 121),(R (R Z6070 u6 6) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2903,Z7077,Z2903,Z2903⟩⟩,⟨⟨Z495,(R Z4188 u78 78),Z7784,Z495⟩,⟨(R u91 Z1426 91),(R Z5192 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2332,Z6460,Z2332,Z2332⟩,⟨(R u121 Z3136 121),Z7199,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z753,Z4460,Z753,Z753⟩,⟨(R u91 Z1584 91),Z5570,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2471,(R Z6913 u6 6),Z2471,Z2471⟩,⟨Z3276,(R Z7343 u98 98),Z3276,Z3276⟩⟩,⟨⟨(R u91 (R u84 Z967 84) 91),Z4648,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨(R u44 Z1823 44),Z5771,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u84 Z2691 84),(R Z6983 u6 6),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3574,(R (R Z7498 u21 21) u85 85),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7654,(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5119 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2168 u98 98),Z6146,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2940 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4252,(R Z7810 u104 104),(R u91 Z554 91)⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨(R Z2378 u78 78),(R Z6556 u98 98),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3183,(R Z7230 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z775,Z4516,Z775,Z775⟩,⟨Z1632,(R Z5621 u56 56),Z1632,Z1632⟩,⟨Z2557,(R Z6930 u6 6),Z2557,Z2557⟩,⟨Z3302,Z7406,Z3302,Z3302⟩⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z4682,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u37 Z1888 37),Z5805,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R Z2775 u56 56),(R Z7004 u6 6),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3632,Z7535,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z300,Z4094,Z7685,Z300⟩,⟨Z1358,(R Z5145 u78 78),Z1358,Z1358⟩,⟨(R u44 Z2228 44),(R (R Z6300 u21 21) u85 85),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2974 121),Z7119,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨Z1516,Z5474,Z1516,Z1516⟩,⟨Z2418,(R Z6624 u104 104),Z2418,Z2418⟩,⟨Z3203,(R Z7269 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z810,Z4556,Z810,Z810⟩,⟨Z1654,(R Z5703 u56 56),Z1654,Z1654⟩,⟨Z2616,(R Z6947 u6 6),Z2616,Z2616⟩,⟨Z3339,Z7428,Z3339,Z3339⟩⟩,⟨⟨Z1139,Z4722,Z1139,Z1139⟩,⟨Z1905,Z5841,Z1905,Z1905⟩,⟨Z2799,(R Z7027 u6 6),Z2799,Z2799⟩,⟨Z3690,(R (R Z7574 u21 21) u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z4148 u78 78),(R Z7740 u98 98),(R u65 Z437 65)⟩,⟨(R u91 Z1389 91),(R Z5163 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2249 44),(R (R (R Z6412 u21 21) u85 85) u98 98),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7148 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z683,Z4412,Z683,Z683⟩,⟨(R Z1549 u78 78),Z5506,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u44 Z2441 44),(R Z6896 u6 6),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3247,Z7314,Z3247,Z3247⟩⟩,⟨⟨Z901,Z4598,Z901,Z901⟩,⟨Z1765,(R Z5747 u56 56),Z1765,Z1765⟩,⟨Z2655,(R (R (R Z6965 u6 6) u21 21) u85 85),Z2655,Z2655⟩,⟨Z3456,(R Z7464 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z1182,Z5023,Z1182,Z1182⟩,⟨(R u37 Z1970 37),(R Z6032 u6 6),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2840,Z7049,Z2840,Z2840⟩,⟨Z3756,(R (R (R Z7592 u21 21) u85 85) u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3858,(R (R Z7625 u21 21) u85 85),(R u65 Z33 65)⟩,⟨(R u84 Z1234 84),(R Z5099 u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2112,(R Z6084 u6 6),Z2112,Z2112⟩,⟨(R Z2909 u104 104),(R (R Z7082 u21 21) u85 85),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z509 u66 66),Z4208,Z7789,(R Z509 u66 66)⟩,⟨(R u91 Z1430 91),(R Z5243 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,Z6486,Z2348,Z2348⟩,⟨(R u121 Z3143 121),(R Z7207 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z758,Z4476,Z758,Z758⟩,⟨(R u91 Z1591 91),Z5587,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2485 u104 104),(R Z6917 u6 6),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R Z3285 u56 56),(R Z7372 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u91 Z977 91),(R Z4658 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1830,(R Z5783 u56 56),Z1830,Z1830⟩,⟨(R u37 Z2703 37),(R Z6990 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3579,(R Z7504 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3891,(R Z7662 u104 104),(R u68 Z176 68)⟩,⟨Z1330,(R Z5127 u78 78),Z1330,Z1330⟩,⟨Z2207,Z6180,Z2207,Z2207⟩,⟨(R u121 Z2944 121),(R (R Z7103 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,Z4324,(R Z7814 u104 104),Z560⟩,⟨Z1504,(R Z5450 u56 56),Z1504,Z1504⟩,⟨Z2382,(R Z6570 u104 104),Z2382,Z2382⟩,⟨Z3188,Z7236,Z3188,Z3188⟩⟩,⟨⟨(R u8 Z779 8),Z4528,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1640,Z5641,Z1640,Z1640⟩,⟨Z2574,(R Z6934 u6 6),Z2574,Z2574⟩,⟨Z3306,(R (R Z7411 u21 21) u85 85),Z3306,Z3306⟩⟩,⟨⟨Z1095,Z4690,Z1095,Z1095⟩,⟨(R u101 Z1892 101),(R Z5812 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2779 u56 56),(R Z7008 u6 6),(R Z2779 u56 56),(R Z2779 u56 56)⟩,⟨Z3639,(R Z7542 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4112,(R Z7696 u98 98),(R Z347 u72 72)⟩,⟨(R u27 Z1374 27),(R Z5150 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u44 Z2232 44),(R Z6318 u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z2978 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z657,Z4378,Z657,Z657⟩,⟨Z1520,Z5487,Z1520,Z1520⟩,⟨Z2429,Z6692,Z2429,Z2429⟩,⟨Z3207,Z7280,Z3207,Z3207⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4568,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1658,(R Z5713 u56 56),Z1658,Z1658⟩,⟨Z2626,(R (R Z6951 u6 6) u104 104),Z2626,Z2626⟩,⟨Z3412,Z7435,Z3412,Z3412⟩⟩,⟨⟨(R Z1143 u85 85),Z4730,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1910 37),Z5850,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2803,(R Z7031 u6 6),Z2803,Z2803⟩,⟨Z3726,(R (R (R Z7578 u21 21) u85 85) u98 98),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4156 u78 78),(R Z7754 u98 98),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),(R Z5172 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),(R (R Z6426 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3074,Z7161,Z3074,Z3074⟩⟩,⟨⟨Z694,Z4422,Z694,Z694⟩,⟨Z1553,(R Z5517 u56 56),Z1553,Z1553⟩,⟨Z2445,(R Z6900 u6 6),Z2445,Z2445⟩,⟨Z3258,(R (R Z7321 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z910 84),Z4612,(R u84 Z910 84),(R u84 Z910 84)⟩,⟨Z1788,Z5753,Z1788,Z1788⟩,⟨(R (R Z2673 u20 20) u56 56),(R (R (R Z6969 u6 6) u21 21) u85 85),(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,⟨Z3495,Z7476,Z3495,Z3495⟩⟩,⟨⟨Z1194,Z5033,Z1194,Z1194⟩,⟨(R u37 Z1974 37),(R Z6040 u6 6),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2855,Z7059,Z2855,Z2855⟩,⟨Z3786,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R (R (R Z7608 u21 21) u85 85) u104 104),(R u1 Z5 1)⟩,⟨Z1199,(R Z5067 u78 78),Z1199,Z1199⟩,⟨(R u101 Z1999 101),(R (R (R Z6052 u6 6) u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2889,(R (R Z7069 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z475,(R Z4168 u78 78),(R Z7770 u104 104),Z475⟩,⟨(R u27 Z1401 27),(R Z5181 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),(R (R Z6438 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3102 u108 108),Z7170,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z728,Z4436,Z728,Z728⟩,⟨(R u27 Z1564 27),Z5542,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,(R Z6905 u6 6),Z2450,Z2450⟩,⟨Z3264,(R (R Z7329 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u84 Z922 84),Z4624,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1814,Z5759,Z1814,Z1814⟩,⟨(R u84 Z2682 84),(R Z6976 u6 6),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3563,(R (R Z7489 u21 21) u85 85),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R (R Z7644 u98 98) u104 104),(R u1 Z101 1)⟩,⟨(R u84 Z1245 84),(R Z5106 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2135,(R Z6096 u6 6),Z2135,Z2135⟩,⟨(R u121 Z2932 121),(R Z7087 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4228,(R Z7803 u104 104),(R u27 Z522 27)⟩,⟨Z1483,Z5279,Z1483,Z1483⟩,⟨Z2355,(R Z6536 u98 98),Z2355,Z2355⟩,⟨Z3158,(R (R (R Z7217 u21 21) u85 85) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z765,Z4496,Z765,Z765⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨(R u121 Z2523 121),(R (R Z6922 u6 6) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3295,Z7395,Z3295,Z3295⟩⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z4668,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u37 Z1873 37),Z5793,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u101 Z2734 101),(R (R Z6996 u6 6) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3596,Z7510,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4068,Z7675,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1351,(R (R Z5134 u56 56) u78 78),Z1351,Z1351⟩,⟨(R Z2220 u108 108),Z6216,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2949 57),(R Z7110 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z593 68),Z4344,Z7837,(R u68 Z593 68)⟩,⟨Z1509,Z5462,Z1509,Z1509⟩,⟨Z2403,Z6588,Z2403,Z2403⟩,⟨Z3196,(R Z7253 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z789,(R Z4540 u56 56),Z789,Z789⟩,⟨Z1646,Z5663,Z1646,Z1646⟩,⟨Z2589,(R Z6940 u6 6),Z2589,Z2589⟩,⟨Z3312,(R (R Z7417 u21 21) u85 85),Z3312,Z3312⟩⟩,⟨⟨(R Z1121 u6 6),Z4708,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u101 Z1897 101),Z5820,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2792,(R (R Z7014 u6 6) u104 104),Z2792,Z2792⟩,⟨Z3649,Z7558,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z4132 u78 78),Z7703,(R u8 Z361 8)⟩,⟨(R u91 Z1381 91),(R Z5155 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2237 44),Z6358,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨Z2998,(R Z7137 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z670,Z4394,Z670,Z670⟩,⟨Z1535,Z5494,Z1535,Z1535⟩,⟨Z2434,(R (R (R Z6888 u6 6) u21 21) u85 85),Z2434,Z2434⟩,⟨Z3219,(R (R Z7294 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z830,Z4584,Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5734 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2642,(R Z6957 u6 6),Z2642,Z2642⟩,⟨Z3437,Z7456,Z3437,Z3437⟩⟩,⟨⟨Z1148,(R (R Z4917 u56 56) u78 78),Z1148,Z1148⟩,⟨(R u101 Z1941 101),(R Z5858 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,Z7037,Z2824,Z2824⟩,⟨Z3745,(R (R Z7584 u21 21) u85 85),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R (R Z7618 u21 21) u85 85),(R u65 Z25 65)⟩,⟨(R u8 Z1204 8),(R Z5090 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2029 8),(R (R Z6062 u6 6) u98 98),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2896,Z7073,Z2896,Z2896⟩⟩,⟨⟨Z484,(R Z4178 u78 78),(R Z7774 u104 104),Z484⟩,⟨(R u91 Z1423 91),(R (R Z5189 u56 56) u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6450,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),Z7188,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z749,Z4446,Z749,Z749⟩,⟨(R u27 Z1571 27),Z5557,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2455,(R (R Z6909 u6 6) u104 104),Z2455,Z2455⟩,⟨Z3270,(R Z7335 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z936,(R Z4636 u56 56),Z936,Z936⟩,⟨Z1819,Z5765,Z1819,Z1819⟩,⟨(R u84 Z2688 84),(R Z6980 u6 6),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3569,(R (R Z7495 u21 21) u85 85),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R Z7649 u98 98),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5116 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6118 u21 21) u85 85),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4240 u56 56),(R Z7807 u104 104),(R u91 Z546 91)⟩,⟨Z1496,(R Z5427 u56 56),Z1496,Z1496⟩,⟨Z2369,(R Z6548 u98 98),Z2369,Z2369⟩,⟨Z3178,(R (R Z7225 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z772,Z4506,Z772,Z772⟩,⟨Z1629,Z5610,Z1629,Z1629⟩,⟨Z2541,(R Z6927 u6 6),Z2541,Z2541⟩,⟨Z3299,Z7402,Z3299,Z3299⟩⟩,⟨⟨(R u84 Z1028 84),Z4676,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u37 Z1880 37),Z5800,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2758,(R (R Z7000 u6 6) u98 98),Z2758,Z2758⟩,⟨Z3616,(R Z7529 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4084,Z7680,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z1355,(R Z5139 u78 78),Z1355,Z1355⟩,⟨(R u44 Z2225 44),(R Z6256 u98 98),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u57 Z2955 57),Z7115,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z605 68),(R Z4356 u56 56),Z7841,(R u68 Z605 68)⟩,⟨Z1513,Z5467,Z1513,Z1513⟩,⟨Z2409,(R Z6614 u104 104),Z2409,Z2409⟩,⟨Z3200,(R Z7266 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u8 Z795 8),Z4548,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1651,Z5691,Z1651,Z1651⟩,⟨(R Z2593 u98 98),(R Z6944 u6 6),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3316,(R (R Z7421 u21 21) u85 85),Z3316,Z3316⟩⟩,⟨⟨Z1136,(R Z4716 u56 56),Z1136,Z1136⟩,⟨(R u101 Z1902 101),(R Z5834 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2796,(R Z7024 u6 6),Z2796,Z2796⟩,⟨Z3666,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),(R Z4142 u78 78),(R Z7735 u98 98),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨(R u91 Z1385 91),(R Z5160 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2242 44),(R (R Z6402 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7143,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z677,Z4404,Z677,Z677⟩,⟨Z1544,(R Z5503 u56 56),Z1544,Z1544⟩,⟨Z2438,(R Z6892 u6 6),Z2438,Z2438⟩,⟨Z3239,Z7304,Z3239,Z3239⟩⟩,⟨⟨(R u65 Z872 65),Z4594,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1735,(R Z5739 u56 56),Z1735,Z1735⟩,⟨Z2647,(R (R (R (R Z6961 u6 6) u21 21) u85 85) u98 98),Z2647,Z2647⟩,⟨Z3446,Z7460,Z3446,Z3446⟩⟩,⟨⟨Z1173,Z5018,Z1173,Z1173⟩,⟨(R u37 Z1961 37),(R Z5870 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,(R Z7043 u98 98),Z2834,Z2834⟩,⟨Z3750,(R (R (R Z7588 u21 21) u85 85) u98 98),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3824,(R (R Z7622 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R u84 Z1228 84),(R Z5095 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u121 Z2102 121),(R (R Z6072 u6 6) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2906 u104 104),Z7078,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z501,Z4196,Z7785,Z501⟩,⟨(R u91 Z1427 91),Z5214,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,Z6470,Z2341,Z2341⟩,⟨(R u121 Z3137 121),(R (R Z7202 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z754,Z4468,Z754,Z754⟩,⟨(R u91 Z1585 91),(R Z5577 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2477,(R Z6914 u6 6),Z2477,Z2477⟩,⟨Z3277,(R Z7356 u98 98),Z3277,Z3277⟩⟩,⟨⟨(R u91 (R u84 Z970 84) 91),Z4650,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨Z1824,Z5772,Z1824,Z1824⟩,⟨(R u84 Z2692 84),(R Z6986 u6 6),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3575,(R (R Z7499 u21 21) u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,Z7655,(R u65 Z129 65)⟩,⟨Z1307,(R (R Z5123 u56 56) u78 78),Z1307,Z1307⟩,⟨(R (R Z2169 u98 98) u108 108),Z6154,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2941 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4316,(R Z7811 u104 104),(R u91 Z555 91)⟩,⟨Z1501,(R Z5439 u56 56),Z1501,Z1501⟩,⟨(R Z2379 u78 78),(R Z6560 u98 98),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3184,Z7232,Z3184,Z3184⟩⟩,⟨⟨Z776,Z4520,Z776,Z776⟩,⟨Z1634,Z5623,Z1634,Z1634⟩,⟨Z2560,(R Z6931 u6 6),Z2560,Z2560⟩,⟨Z3303,Z7407,Z3303,Z3303⟩⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z4684,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u101 Z1889 101),(R Z5807 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2776 u56 56),(R Z7005 u6 6),(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3633,Z7536,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4096,(R Z7688 u98 98),(R u8 Z308 8)⟩,⟨(R u27 Z1363 27),(R Z5146 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2229 44),Z6308,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),Z7122,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,Z4368,Z621,Z621⟩,⟨Z1517,Z5478,Z1517,Z1517⟩,⟨Z2420,Z6658,Z2420,Z2420⟩,⟨Z3204,(R Z7270 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z813,Z4560,Z813,Z813⟩,⟨Z1655,(R Z5704 u56 56),Z1655,Z1655⟩,⟨Z2620,(R Z6948 u6 6),Z2620,Z2620⟩,⟨Z3341,Z7430,Z3341,Z3341⟩⟩,⟨⟨Z1140,Z4724,Z1140,Z1140⟩,⟨(R u37 Z1906 37),(R Z5847 u56 56),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2800,(R Z7028 u6 6),Z2800,Z2800⟩,⟨Z3691,(R (R Z7575 u21 21) u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4150 u78 78),(R (R Z7743 u98 98) u104 104),(R u65 Z441 65)⟩,⟨(R u91 Z1390 91),(R Z5164 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R (R Z6414 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7149 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z684,Z4414,Z684,Z684⟩,⟨(R Z1550 u78 78),Z5507,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u44 Z2442 44),(R Z6897 u6 6),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3251,Z7316,Z3251,Z3251⟩⟩,⟨⟨(R Z904 u20 20),Z4600,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1773,(R Z5748 u56 56),Z1773,Z1773⟩,⟨Z2661,(R (R (R Z6966 u6 6) u21 21) u85 85),Z2661,Z2661⟩,⟨Z3460,(R Z7465 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z1183,Z5026,Z1183,Z1183⟩,⟨(R u37 Z1971 37),(R Z6034 u6 6),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,Z7050,Z2841,Z2841⟩,⟨Z3763,(R (R (R Z7593 u21 21) u85 85) u98 98),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3859,(R (R Z7627 u21 21) u85 85),(R (R u65 Z34 65) u66 66)⟩,⟨Z1236,(R Z5100 u78 78),Z1236,Z1236⟩,⟨Z2117,(R Z6086 u6 6),Z2117,Z2117⟩,⟨(R Z2910 u104 104),Z7083,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4212,Z7791,(R (R Z510 u66 66) u78 78)⟩,⟨(R Z1469 u21 21),Z5251,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2350,(R Z6494 u98 98),Z2350,Z2350⟩,⟨(R u121 Z3144 121),Z7209,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z759,Z4480,Z759,Z759⟩,⟨(R u91 Z1592 91),Z5591,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6918 u6 6),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R Z3290 u56 56),(R Z7373 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u91 Z979 91),(R Z4660 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z1832 44),(R Z5784 u56 56),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u37 Z2706 37),(R Z6991 u6 6),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3942,(R Z7663 u104 104),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1332,(R Z5128 u78 78),Z1332,Z1332⟩,⟨Z2211,(R (R Z6182 u21 21) u85 85),Z2211,Z2211⟩,⟨(R u121 Z2945 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,Z4328,(R Z7815 u104 104),Z565⟩,⟨Z1505,Z5452,Z1505,Z1505⟩,⟨Z2388,(R Z6572 u104 104),Z2388,Z2388⟩,⟨Z3192,(R Z7238 u98 98),Z3192,Z3192⟩⟩,⟨⟨Z780,Z4530,Z780,Z780⟩,⟨Z1641,(R Z5648 u56 56),Z1641,Z1641⟩,⟨Z2578,(R Z6935 u6 6),Z2578,Z2578⟩,⟨Z3308,(R (R Z7412 u21 21) u85 85),Z3308,Z3308⟩⟩,⟨⟨Z1106,Z4692,Z1106,Z1106⟩,⟨(R u101 Z1893 101),(R Z5813 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2781,(R (R Z7010 u6 6) u104 104),Z2781,Z2781⟩,⟨Z3642,(R Z7543 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4116,(R Z7697 u104 104),(R Z348 u72 72)⟩,⟨(R u27 Z1377 27),(R Z5151 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2233 44),Z6332,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2979 121),(R Z7131 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z665 u78 78),Z4380,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1527,Z5488,Z1527,Z1527⟩,⟨Z2430,(R Z6884 u6 6),Z2430,Z2430⟩,⟨Z3208,Z7281,Z3208,Z3208⟩⟩,⟨⟨(R Z826 u78 78),Z4572,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5715,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2630,(R Z6953 u6 6),Z2630,Z2630⟩,⟨Z3415,(R Z7447 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R Z1144 u85 85),Z4732,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1911 37),Z5851,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2804,(R Z7032 u6 6),Z2804,Z2804⟩,⟨Z3727,(R (R Z7579 u21 21) u85 85),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z455,(R Z4160 u78 78),(R Z7755 u98 98),Z455⟩,⟨(R u27 Z1395 27),(R (R Z5174 u56 56) u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),(R (R Z6428 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3096,Z7163,Z3096,Z3096⟩⟩,⟨⟨(R Z695 u6 6),Z4424,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u27 Z1554 27),Z5525,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2446 44),(R Z6901 u6 6),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3259,(R (R (R Z7322 u21 21) u85 85) u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u84 Z911 84),Z4614,(R u84 Z911 84),(R u84 Z911 84)⟩,⟨Z1797,Z5754,Z1797,Z1797⟩,⟨(R u84 Z2677 84),(R (R (R Z6970 u6 6) u21 21) u85 85),(R u84 Z2677 84),(R u84 Z2677 84)⟩,⟨Z3533,Z7478,Z3533,Z3533⟩⟩,⟨⟨(R Z1195 u85 85),Z5039,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1995 101),(R Z6044 u6 6),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2856,(R Z7060 u104 104),Z2856,Z2856⟩,⟨Z3787,(R (R Z7600 u21 21) u85 85),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u1 Z10 1)⟩,⟨(R Z1200 u85 85),(R Z5072 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2000 101),(R Z6054 u6 6),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2890,Z7070,Z2890,Z2890⟩⟩,⟨⟨Z478,(R Z4172 u78 78),(R Z7771 u104 104),Z478⟩,⟨(R u27 Z1404 27),(R Z5182 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),(R (R Z6440 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3103 u108 108),Z7176,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z739,Z4440,Z739,Z739⟩,⟨(R u27 Z1565 27),Z5544,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,(R Z6906 u6 6),Z2451,Z2451⟩,⟨Z3265,(R (R Z7330 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨(R u84 Z924 84),Z4626,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1815,Z5761,Z1815,Z1815⟩,⟨(R u84 Z2683 84),(R Z6977 u6 6),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3564,(R (R Z7490 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R Z7646 u98 98),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1251 u72 72),(R Z5112 u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2150,(R Z6100 u6 6),Z2150,Z2150⟩,⟨(R u121 Z2933 121),Z7089,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4230,(R Z7804 u104 104),(R u27 Z531 27)⟩,⟨Z1489,(R Z5294 u56 56),Z1489,Z1489⟩,⟨Z2356,(R (R Z6538 u98 98) u104 104),Z2356,Z2356⟩,⟨Z3172,(R (R (R Z7219 u21 21) u85 85) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z768,(R Z4498 u56 56),Z768,Z768⟩,⟨Z1621,(R Z5604 u56 56),Z1621,Z1621⟩,⟨(R u121 Z2525 121),(R Z6923 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3296,(R (R Z7398 u21 21) u85 85),Z3296,Z3296⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4670,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u37 Z1875 37),Z5796,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2738 101),(R (R Z6997 u6 6) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3613,(R (R Z7523 u98 98) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4072,Z7676,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1352,(R Z5135 u78 78),Z1352,Z1352⟩,⟨(R Z2221 u108 108),Z6218,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),Z7112,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4346,Z7838,(R u68 Z596 68)⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨Z2404,Z6590,Z2404,Z2404⟩,⟨Z3197,(R Z7257 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u8 Z791 8),Z4542,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1647,Z5674,Z1647,Z1647⟩,⟨(R Z2590 u98 98),(R Z6941 u6 6),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3313,(R (R Z7418 u21 21) u85 85),Z3313,Z3313⟩⟩,⟨⟨Z1133,(R Z4710 u56 56),Z1133,Z1133⟩,⟨(R u101 Z1898 101),Z5821,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2793,(R (R Z7015 u6 6) u104 104),Z2793,Z2793⟩,⟨Z3661,Z7564,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z4136 u78 78),Z7704,(R u8 Z362 8)⟩,⟨(R u91 Z1382 91),(R Z5157 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2239 44),(R Z6362 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7139,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z672,Z4396,Z672,Z672⟩,⟨Z1537,(R Z5495 u56 56),Z1537,Z1537⟩,⟨Z2435,(R Z6889 u6 6),Z2435,Z2435⟩,⟨Z3233,Z7295,Z3233,Z3233⟩⟩,⟨⟨(R u1 Z833 1),Z4588,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1726,Z5735,Z1726,Z1726⟩,⟨Z2644,(R Z6958 u6 6),Z2644,Z2644⟩,⟨Z3441,Z7457,Z3441,Z3441⟩⟩,⟨⟨Z1154,(R Z4998 u56 56),Z1154,Z1154⟩,⟨Z1958,(R Z5863 u56 56),Z1958,Z1958⟩,⟨(R Z2827 u56 56),Z7039,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3746,(R (R Z7585 u21 21) u85 85),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R (R Z7619 u21 21) u85 85),(R u65 Z27 65)⟩,⟨(R u8 Z1209 8),(R Z5091 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2032 u56 56),(R (R Z6064 u6 6) u98 98),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2898,(R Z7074 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z485,(R Z4180 u78 78),Z7782,Z485⟩,⟨(R u91 Z1424 91),(R Z5190 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,(R Z6454 u98 98),Z2325,Z2325⟩,⟨(R u57 Z3118 57),(R (R Z7189 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z751,(R Z4454 u56 56),Z751,Z751⟩,⟨(R u27 Z1572 27),(R Z5568 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2464,(R Z6911 u6 6),Z2464,Z2464⟩,⟨Z3271,Z7337,Z3271,Z3271⟩⟩,⟨⟨(R u27 Z954 27),Z4640,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z1820 44),Z5768,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2689 84),(R Z6981 u6 6),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3570,(R (R Z7496 u21 21) u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R Z7650 u98 98),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5117 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2166 u108 108),(R Z6130 u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4244,(R Z7808 u104 104),(R u91 Z548 91)⟩,⟨(R Z1498 u85 85),Z5431,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2376,(R Z6552 u98 98),Z2376,Z2376⟩,⟨Z3180,(R Z7228 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z773,Z4508,Z773,Z773⟩,⟨Z1630,Z5611,Z1630,Z1630⟩,⟨Z2553,(R Z6928 u6 6),Z2553,Z2553⟩,⟨Z3300,(R Z7403 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R Z4678 u56 56),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u37 Z1883 37),Z5801,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2771,(R (R Z7001 u6 6) u104 104),Z2771,Z2771⟩,⟨Z3619,(R Z7531 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4088,Z7682,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z1356,(R Z5141 u78 78),Z1356,Z1356⟩,⟨(R u44 Z2226 44),Z6270,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2956 57),Z7116,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4360,Z7846,(R u68 Z608 68)⟩,⟨Z1514,Z5468,Z1514,Z1514⟩,⟨Z2414,(R Z6616 u104 104),Z2414,Z2414⟩,⟨Z3201,(R Z7267 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u8 Z797 8),Z4550,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1652,(R Z5694 u56 56),Z1652,Z1652⟩,⟨Z2594,(R Z6945 u6 6),Z2594,Z2594⟩,⟨Z3326,(R Z7424 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z1137,(R Z4718 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1903 101),Z5838,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,(R Z7025 u6 6),Z2797,Z2797⟩,⟨Z3668,(R (R Z7572 u21 21) u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4144 u78 78),(R Z7737 u98 98),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),(R (R Z5161 u56 56) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2243 44),(R (R Z6404 u21 21) u85 85),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7144,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z678,(R Z4408 u56 56),Z678,Z678⟩,⟨(R Z1547 u78 78),(R Z5504 u56 56),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2439,(R (R Z6893 u6 6) u104 104),Z2439,Z2439⟩,⟨Z3245,Z7308,Z3245,Z3245⟩⟩,⟨⟨(R Z878 u85 85),Z4596,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1736,Z5741,Z1736,Z1736⟩,⟨Z2649,(R (R (R Z6962 u6 6) u21 21) u85 85),Z2649,Z2649⟩,⟨Z3449,(R Z7462 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z1180,Z5021,Z1180,Z1180⟩,⟨(R u37 Z1962 37),(R Z5871 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2837,Z7044,Z2837,Z2837⟩,⟨Z3752,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7623 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z1231,(R Z5096 u78 78),Z1231,Z1231⟩,⟨(R u121 Z2106 121),(R Z6080 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2907,Z7079,Z2907,Z2907⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z4200,Z7786,(R (R Z506 u66 66) u78 78)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5215,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2342,Z6478,Z2342,Z2342⟩,⟨(R u121 Z3138 121),Z7203,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z755,Z4470,Z755,Z755⟩,⟨(R u91 Z1586 91),(R Z5582 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6915 u6 6),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3280,(R Z7362 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u91 (R u84 Z971 84) 91),Z4652,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u44 Z1826 44),(R Z5775 u56 56),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2693 84),(R Z6988 u6 6),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3577,(R Z7502 u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,Z7656,(R u65 Z130 65)⟩,⟨Z1324,(R Z5124 u78 78),Z1324,Z1324⟩,⟨Z2170,Z6162,Z2170,Z2170⟩,⟨(R u121 Z2942 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4320,(R Z7812 u104 104),(R u91 Z557 91)⟩,⟨Z1502,Z5441,Z1502,Z1502⟩,⟨(R Z2380 u78 78),(R Z6562 u98 98),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3186,Z7233,Z3186,Z3186⟩⟩,⟨⟨Z777,Z4524,Z777,Z777⟩,⟨Z1635,(R Z5634 u56 56),Z1635,Z1635⟩,⟨Z2563,(R Z6932 u6 6),Z2563,Z2563⟩,⟨Z3304,Z7408,Z3304,Z3304⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z4686,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u101 Z1890 101),Z5809,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2777 u56 56),(R Z7006 u6 6),(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3635,(R Z7540 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z326,Z4098,(R Z7691 u98 98),Z326⟩,⟨(R u27 Z1365 27),(R Z5147 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2230 44),Z6314,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),Z7124,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z640,Z4372,Z640,Z640⟩,⟨Z1518,Z5479,Z1518,Z1518⟩,⟨Z2421,Z6664,Z2421,Z2421⟩,⟨Z3205,Z7278,Z3205,Z3205⟩⟩,⟨⟨Z822,Z4564,Z822,Z822⟩,⟨Z1656,Z5708,Z1656,Z1656⟩,⟨Z2621,(R (R Z6949 u6 6) u98 98),Z2621,Z2621⟩,⟨Z3382,Z7431,Z3382,Z3382⟩⟩,⟨⟨Z1141,Z4726,Z1141,Z1141⟩,⟨(R u37 Z1907 37),(R Z5848 u56 56),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2801,(R Z7029 u6 6),Z2801,Z2801⟩,⟨Z3692,(R (R Z7576 u21 21) u85 85),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4152 u78 78),(R (R Z7744 u98 98) u104 104),(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),(R Z5165 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,Z7159,Z3052,Z3052⟩⟩,⟨⟨Z687,Z4416,Z687,Z687⟩,⟨(R Z1551 u78 78),Z5508,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2443,(R Z6898 u6 6),Z2443,Z2443⟩,⟨Z3252,Z7317,Z3252,Z3252⟩⟩,⟨⟨(R Z906 u20 20),(R Z4605 u56 56),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1786,(R Z5749 u56 56),Z1786,Z1786⟩,⟨(R (R Z2670 u20 20) u56 56),(R (R (R Z6967 u6 6) u21 21) u85 85),(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,⟨Z3465,(R Z7467 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z1184,Z5029,Z1184,Z1184⟩,⟨(R u37 Z1972 37),(R Z6036 u6 6),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z7053,Z2850,Z2850⟩,⟨Z3776,(R (R (R Z7594 u21 21) u85 85) u98 98),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3860,(R (R Z7629 u21 21) u85 85),(R u1 Z43 1)⟩,⟨(R u84 Z1238 84),(R Z5101 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u44 Z2128 44),(R Z6088 u6 6),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2911 u104 104),Z7084,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z4216,Z7792,(R (R Z511 u66 66) u78 78)⟩,⟨Z1470,Z5272,Z1470,Z1470⟩,⟨Z2351,(R Z6496 u98 98),Z2351,Z2351⟩,⟨(R u121 Z3149 121),Z7210,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z760,Z4484,Z760,Z760⟩,⟨(R u91 Z1596 91),(R Z5594 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z6919 u6 6) u21 21) u85 85),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3292,(R Z7374 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u91 Z980 91),Z4662,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z1835 44),(R Z5785 u56 56),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u37 Z2708 37),(R (R Z6992 u6 6) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3591,Z7507,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z4052 u78 78),(R Z7665 u104 104),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1345,(R Z5129 u78 78),Z1345,Z1345⟩,⟨Z2214,(R Z6194 u98 98),Z2214,Z2214⟩,⟨Z2946,(R (R Z7106 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u44 Z578 44),Z4332,(R Z7817 u104 104),(R u44 Z578 44)⟩,⟨Z1506,Z5457,Z1506,Z1506⟩,⟨Z2389,Z6578,Z2389,Z2389⟩,⟨Z3193,Z7244,Z3193,Z3193⟩⟩,⟨⟨(R u8 Z785 8),Z4532,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1642,Z5656,Z1642,Z1642⟩,⟨Z2580,(R (R Z6936 u6 6) u98 98),Z2580,Z2580⟩,⟨Z3309,(R (R (R Z7413 u21 21) u85 85) u98 98),Z3309,Z3309⟩⟩,⟨⟨Z1108,(R Z4696 u56 56),Z1108,Z1108⟩,⟨(R u101 Z1894 101),Z5814,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2788,(R (R Z7011 u6 6) u104 104),Z2788,Z2788⟩,⟨Z3644,(R Z7544 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4120,Z7699,(R Z349 u72 72)⟩,⟨(R u91 Z1378 91),(R Z5152 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2234 44),Z6336,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u121 Z2980 121),(R Z7132 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4384,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1528,(R Z5490 u56 56),Z1528,Z1528⟩,⟨Z2431,(R Z6885 u6 6),Z2431,Z2431⟩,⟨Z3209,Z7287,Z3209,Z3209⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4574 u56 56),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5719,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,(R Z6954 u6 6),Z2632,Z2632⟩,⟨Z3417,(R Z7449 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R Z1145 u85 85),(R Z4908 u78 78),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1913 37),Z5852,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2805,(R Z7033 u6 6),Z2805,Z2805⟩,⟨Z3729,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z459,(R Z4162 u78 78),(R Z7756 u98 98),Z459⟩,⟨(R u27 Z1397 27),(R Z5175 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),(R (R Z6430 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3099 u108 108),Z7164,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z697 u6 6),Z4426,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u27 Z1558 27),(R Z5538 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2447 44),(R Z6902 u6 6),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3260,(R (R Z7323 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z913 84),Z4616,(R u84 Z913 84),(R u84 Z913 84)⟩,⟨Z1799,Z5755,Z1799,Z1799⟩,⟨Z2678,(R (R Z6972 u6 6) u98 98),Z2678,Z2678⟩,⟨Z3536,Z7481,Z3536,Z3536⟩⟩,⟨⟨(R Z1196 u85 85),(R Z5043 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1996 101),(R Z6046 u6 6),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,Z7062,Z2858,Z2858⟩,⟨Z3789,(R (R Z7602 u21 21) u85 85),Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31214 ok31214)
