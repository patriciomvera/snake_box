import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s17571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837761899331797032) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 130855037943876) (lf 1417261) (lf 1417261)) (lf 6241820741) (lf 1139548161054572732)) (node (node (lf 87970662170764) (lf 963880282023968798) (lf 87970662170764) (lf 87970662170764)) (lf 16443220149) (lf 69825364418591) (lf 3195163)) (node (node (lf 121506840682651) (lf 107762474844186) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021021) (lf 131407143526567) (lf 3252619)) (node (node (lf 1351843) (lf 130851414065166) (lf 1351843) (lf 1351843)) (lf 1459212463387459588) (lf 2056437) (lf 1116999922052169780))) (node (node (node (lf 2483134469) (lf 1144016569598197818) (lf 2483134469) (lf 2483134469)) (lf 11142328850567662002214) (lf 122060220711062) (lf 2105473)) (node (node (lf 810733705035399300) (lf 9150593959243499175976) (lf 810733705035399300) (lf 810733705035399300)) (lf 8120705081) (lf 6510338141) (lf 3424567)) (node (node (lf 1302559) (lf 127556637229126) (lf 1302559) (lf 1302559)) (lf 4362592303) (lf 66527500738601) (lf 3473791)) (node (node (lf 125906229469349) (lf 8560280126788628873242) (lf 125906229469349) (lf 125906229469349)) (lf 8486466157489704943750) (lf 7852433461) (lf 1135014321366990912))) (node (node (node (lf 13355901063) (lf 1135043455203901560) (lf 13355901063) (lf 13355901063)) (lf 131404458745999) (lf 14967087323) (lf 8658034753)) (node (node (lf 1253401) (lf 1117002671636545600) (lf 1253401) (lf 1253401)) (lf 12819341499) (lf 123709958095008) (lf 3293509)) (node (node (lf 105014032031887) (lf 5903651734897633214476) (lf 105014032031887) (lf 105014032031887)) (lf 35738221944865) (lf 16040943843) (lf 963877532842246168)) (node (node (lf 11342766215) (lf 130852622024736) (lf 11342766215) (lf 11342766215)) (lf 1794255) (lf 1153058410180968632) (lf 1117015865977405536))) (node (node (node (lf 918828892453732493) (lf 8486258964412544385052) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751766697) (lf 139103053766869) (lf 1157564759124213952)) (node (node (lf 981886983818403986) (lf 87970325725196) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 128108474179749) (lf 3277149)) (node (node (lf 123705863954585) (lf 7231970430594467725324) (lf 123705863954585) (lf 123705863954585)) (lf 141300197695665) (lf 1144045712696983726) (lf 109964250382376)) (node (node (lf 128105521225897) (lf 8781641067768174051376) (lf 128105521225897) (lf 128105521225897)) (lf 5302181903) (lf 2072701) (lf 954848892573876252)))) (node (node (node (node (lf 548883) (lf 1116985076229275688) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 130855172161606) (lf 33538124849165) (lf 33538124849165)) (lf 134705007206597) (lf 14093889002893577404478)) (node (node (lf 1204243) (lf 7084333443002902364200) (lf 1204243) (lf 1204243)) (lf 1564857) (lf 140202833862871) (lf 3211553)) (node (node (lf 103914386186381) (lf 1261594) (lf 103914386186381) (lf 103914386186381)) (lf 106115557073053) (lf 1044962122311188646) (lf 3449251)) (node (node (lf 1351717) (lf 8560009910810986151962) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 2056403) (lf 109964250529850))) (node (node (node (lf 11074117765) (lf 136352864796792) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 5839167513) (lf 70927023808609)) (node (node (lf 954862087519223940) (lf 8265105209906579554348) (lf 954862087519223940) (lf 954862087519223940)) (lf 12416622761) (lf 6510338081) (lf 3277117)) (node (node (lf 52228882915343) (lf 127558113624156) (lf 52228882915343) (lf 52228882915343)) (lf 4228243487) (lf 136904835915945) (lf 107215269789760)) (node (node (lf 6641602578041397330052) (lf 130852219371546) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127556839325892) (lf 16712114357) (lf 123158725681248))) (node (node (node (lf 122891) (lf 1008916277895102488) (lf 122891) (lf 122891)) (lf 3288719405) (lf 14967070931) (lf 141304359002337)) (node (node (lf 32437673631771) (lf 1117015866312949856) (lf 32437673631771) (lf 32437673631771)) (lf 138001394393243) (lf 6913040483) (lf 3227975)) (node (node (lf 7010483411371519295630) (lf 8117261023746805940236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 96718788228421268288241712) (lf 2056427) (lf 109964250284060)) (node (node (lf 11745419399) (lf 103365099356196) (lf 11745419399) (lf 11745419399)) (lf 1925339) (lf 8523849851) (lf 1117018065000661092))) (node (node (node (lf 9961593105863866925062) (lf 1026930676673052700) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 864788446912544936) (lf 139103322218653) (lf 3547567)) (node (node (lf 51129505521691) (lf 122055186694156) (lf 51129505521691) (lf 51129505521691)) (lf 68723570810925) (lf 1044961022799544484) (lf 3277151)) (node (node (lf 106113677893777) (lf 8117459182130410602508) (lf 106113677893777) (lf 106113677893777)) (lf 9445602264933595545776) (lf 9372022478413690945710) (lf 1116999921246863400)) (node (node (lf 1044936279962468516) (lf 8560172059089269456956) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14966972615) (lf 114852675792889672658288700) (lf 1116978479159509020)))) (node (node (node (node (lf 1597573) (lf 1116987275252531244) (lf 1597573) (lf 1597573)) (node (lf 12684992677) (lf 127558113624156) (lf 12684992677) (lf 12684992677)) (lf 1098999269653364932) (lf 141304358887647)) (node (node (lf 10403111059) (lf 1026930677478359080) (lf 10403111059) (lf 10403111059)) (lf 1564823) (lf 9371954918371161194702) (lf 3408169)) (node (node (lf 14832378013) (lf 120957285662756) (lf 14832378013) (lf 14832378013)) (lf 139100905971869) (lf 7047274597) (lf 3219847)) (node (node (lf 55528894341157) (lf 8191147086930162090010) (lf 55528894341157) (lf 55528894341157)) (lf 12027736550504854511682) (lf 8121131109) (lf 1144021520219095098))) (node (node (node (lf 13221798021) (lf 1008923973939626070) (lf 13221798021) (lf 13221798021)) (lf 131404458762415) (lf 8120967253) (lf 70927023611969)) (node (node (lf 10268893319) (lf 954873083842953262) (lf 10268893319) (lf 10268893319)) (lf 12953526425) (lf 6510321697) (lf 3408193)) (node (node (lf 105014166282395) (lf 1818718) (lf 105014166282395) (lf 105014166282395)) (lf 12953575583) (lf 128108474212521) (lf 123158389719136)) (node (node (lf 8412526040113556504708) (lf 8117414157129253093408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 876623) (lf 16443547861) (lf 138551888470140))) (node (node (node (lf 1206988890263601156) (lf 9150539907251877609496) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 3288703017) (lf 16846119067) (lf 141304358772929)) (node (node (lf 85232590957988797898440714) (lf 1117019164847833190) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35738222026805) (lf 1876069) (lf 3195211)) (node (node (lf 1318945) (lf 6936696424625011425292) (lf 1318945) (lf 1318945)) (lf 106115691323553) (lf 7449960495) (lf 1116999920441557020)) (node (node (lf 1384489) (lf 130852890460196) (lf 1384489) (lf 1384489)) (lf 14832738445) (lf 16980599019) (lf 1135033563021803622))) (node (node (node (lf 927828394321764486) (lf 9150548916650155622428) (lf 927828394321764486) (lf 927828394321764486)) (lf 864788446778294416) (lf 9298167940976811344028) (lf 3260685)) (node (node (lf 33537319477261) (lf 108861181181966) (lf 33537319477261) (lf 33537319477261)) (lf 95509714816837451367415836) (lf 57731273252903) (lf 3391845)) (node (node (lf 123708011454617) (lf 122055186694156) (lf 123708011454617) (lf 123708011454617)) (lf 9445602263833815416992) (lf 909361) (lf 109964250415148)) (node (node (lf 12550791341) (lf 127555966140476) (lf 12550791341) (lf 12550791341)) (lf 14966972559) (lf 141304224719069) (lf 783713206245113886)))) (node (node (node (node (lf 1335443) (lf 954865385248292922) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 140753058660456) (lf 97318390243469) (lf 97318390243469)) (lf 122609976533143) (lf 140203773386943)) (node (node (lf 12147957893) (lf 8265096200508301541416) (lf 12147957893) (lf 12147957893)) (lf 3825639465) (lf 9371954918370892693662) (lf 3391797)) (node (node (lf 14832345229) (lf 120958896275516) (lf 14832345229) (lf 14832345229)) (lf 9298023808194401632412) (lf 7047274537) (lf 3539325)) (node (node (lf 99517413499043) (lf 103364428267546) (lf 99517413499043) (lf 99517413499043)) (lf 127007083520135) (lf 8389566549) (lf 1008913531800387648))) (node (node (node (lf 4764852231) (lf 1144037460319125600) (lf 4764852231) (lf 4764852231)) (lf 12819226767) (lf 1794139) (lf 8658067553)) (node (node (lf 10671546503) (lf 8486457139288823463994) (lf 10671546503) (lf 10671546503)) (lf 16711622809) (lf 141302345490653) (lf 3178821)) (node (node (lf 105014166282383) (lf 2097280) (lf 105014166282383) (lf 105014166282383)) (lf 12819226783) (lf 1049465172316979368) (lf 878287699444989976)) (node (node (lf 6912548903) (lf 8560280130087163756576) (lf 6912548903) (lf 6912548903)) (lf 1679555) (lf 13872528070710125199416) (lf 1135023667417153620))) (node (node (node (lf 95118293082253) (lf 7895918118056491204636) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526737) (lf 68725987057693) (lf 141303956119745)) (node (node (lf 102815008776339) (lf 9150593984532266614870) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 128108474425509) (lf 3260753)) (node (node (lf 10625756967207516225564) (lf 90169349013516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115557105825) (lf 61030076833839) (lf 109964250300446)) (node (node (lf 128104447402149) (lf 107763951239216) (lf 128104447402149) (lf 128104447402149)) (lf 909391) (lf 17114816731) (lf 1144052856904466556))) (node (node (node (lf 88520417992845) (lf 7822176178857304195102) (lf 88520417992845) (lf 88520417992845)) (lf 1387172460663054372) (lf 1826911) (lf 3211535)) (node (node (lf 10478164998020239958042) (lf 130851414065166) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 106115557187741) (lf 131407277777095) (lf 3285391)) (node (node (lf 8265006124671624773776) (lf 90169483231246) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1630403) (lf 1056817) (lf 1135014320159031342)) (node (node (lf 128654538801314) (lf 8560280149878373056580) (lf 128654538801314) (lf 128654538801314)) (lf 14698602707) (lf 1153060609606975708) (lf 1116979578671136798))))) (node (node (node (node (node (lf 155653) (lf 864783497096069160) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 140750642741316) (lf 33538393350181) (lf 33538393350181)) (lf 121510330785989) (lf 1153060609204125884)) (node (node (lf 96766755192972) (lf 1008916278297755678) (lf 96766755192972) (lf 96766755192972)) (lf 16443154597) (lf 105785658228184424664186958) (lf 3277083)) (node (node (lf 10537361549) (lf 120956614574106) (lf 10537361549) (lf 10537361549)) (lf 106115557138605) (lf 131407143297191) (lf 3375481)) (node (node (lf 15235063971) (lf 6936696432321592819738) (lf 15235063971) (lf 15235063971)) (lf 1459221259480481796) (lf 2007267) (lf 1135014320561684532))) (node (node (node (lf 4630618117) (lf 116561655496788) (lf 4630618117) (lf 4630618117)) (lf 11879702695) (lf 999917328870719638) (lf 70927023841401)) (node (node (lf 954848893111255172) (lf 8486529186987256873000) (lf 954848893111255172) (lf 954848893111255172)) (lf 8120639529) (lf 794719) (lf 3359035)) (node (node (lf 18144022454287) (lf 1622086) (lf 18144022454287) (lf 18144022454287)) (lf 4362592287) (lf 8121032745) (lf 107212853870620)) (node (node (lf 125906229502117) (lf 120956614574106) (lf 125906229502117) (lf 125906229502117)) (lf 128106595147973) (lf 16980582645) (lf 1144021520621748288))) (node (node (node (lf 13356032135) (lf 1144050654458658936) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 14832853203) (lf 70926620958785)) (node (node (lf 10805780631) (lf 1008923977697722454) (lf 10805780631) (lf 10805780631)) (lf 105016045559963) (lf 1153045214564941984) (lf 3342661)) (node (node (lf 122606218076303) (lf 6493947545257412608012) (lf 122606218076303) (lf 122606218076303)) (lf 70922862567473) (lf 16846282987) (lf 1008913529116033048)) (node (node (lf 15503532199) (lf 140748226822176) (lf 15503532199) (lf 15503532199)) (lf 1925327) (lf 140754200461496) (lf 1135030264486920288))) (node (node (node (lf 918828892453707908) (lf 9150341751067296202780) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 139103053766813) (lf 1157564758855778496)) (node (node (lf 1286173) (lf 103363488743436) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 134705543946405) (lf 3342685)) (node (node (lf 106113677910161) (lf 7305757406889440149516) (lf 106113677910161) (lf 106113677910161)) (lf 141300197695649) (lf 1076488969238724782) (lf 1008913530189774888)) (node (node (lf 828759099802173604) (lf 122057602613296) (lf 828759099802173604) (lf 828759099802173604)) (lf 7449862223) (lf 70926889361469) (lf 1008892088102420508)))) (node (node (node (node (lf 1106053) (lf 1134999474738790440) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 140750776959046) (lf 11879686309) (lf 11879686309)) (lf 14832804037) (lf 14093889002893577273406)) (node (node (lf 1237139) (lf 7822257249148155150376) (lf 1237139) (lf 1237139)) (lf 1515687) (lf 123710025162911) (lf 3277089)) (node (node (lf 121508719730843) (lf 120957017227296) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472877) (lf 1071984270166769830) (lf 3473785)) (node (node (lf 29140078370853) (lf 87971265249306) (lf 29140078370853) (lf 29140078370853)) (lf 8412670170696942895236) (lf 137455329886418) (lf 954870335869190202))) (node (node (node (lf 13221601413) (lf 1008922874427998292) (lf 13221601413) (lf 13221601413)) (lf 97318524477583) (lf 8120967255) (lf 70927023808577)) (node (node (lf 954862087519273092) (lf 9371909854331165917228) (lf 954862087519273092) (lf 954862087519273092)) (lf 12416622745) (lf 794717) (lf 3309885)) (node (node (lf 86441664369572614550798358) (lf 1802332) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341871) (lf 128108608430249) (lf 13423370384)) (node (node (lf 8412526040113757855906) (lf 90170691190816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15570903238) (lf 16980549861) (lf 125357748936804))) (node (node (node (lf 221195) (lf 1117002668952191000) (lf 221195) (lf 221195)) (lf 35737416622121) (lf 16846151899) (lf 141304359002305)) (node (node (lf 85231410240267290920763402) (lf 1144037464077221984) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16845856923) (lf 15504023779) (lf 3260743)) (node (node (lf 8191210140627843104918) (lf 8191048000041778364428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96718788228421268019740704) (lf 1957999) (lf 954870333855924252)) (node (node (lf 15503581351) (lf 107763145932836) (lf 15503581351) (lf 15503581351)) (lf 1053962173398220994) (lf 8389615675) (lf 1135032463510175844))) (node (node (node (lf 9961593105864873598986) (lf 1035937875927810076) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 797232803100295312) (lf 139103053717661) (lf 3178765)) (node (node (lf 33537051025421) (lf 1146892) (lf 33537051025421) (lf 33537051025421)) (lf 68723570810909) (lf 1099004218327990436) (lf 3318163)) (node (node (lf 123708011454621) (lf 8191345237617185357836) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595545760) (lf 909417) (lf 1135014319756378152)) (node (node (lf 1044936280432255142) (lf 8560280145480326545468) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 16040714439) (lf 141304224768221) (lf 1134992877669023772)))) (node (node (node (node (lf 1204359) (lf 837765197866680366) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 127558247841886) (lf 11611185293) (lf 11611185293)) (lf 1761367) (lf 141304358887615)) (node (node (lf 12147957907) (lf 1035937876733116456) (lf 12147957907) (lf 12147957907)) (lf 1368215) (lf 8265145767599913156766) (lf 3424553)) (node (node (lf 121506840682637) (lf 122056797306916) (lf 121506840682637) (lf 121506840682637)) (lf 139100905906333) (lf 66527500755045) (lf 3375485)) (node (node (lf 88253503491431971867082756) (lf 7231970438291049119770) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12027664488512300269574) (lf 8121131093) (lf 109964250579008))) (node (node (node (lf 1105927) (lf 1144031962760986710) (lf 1105927) (lf 1105927)) (lf 131403519221903) (lf 6510256153) (lf 8658067577)) (node (node (lf 14429659287) (lf 963880283097710638) (lf 14429659287) (lf 14429659287)) (lf 16711688377) (lf 1056865) (lf 3440961)) (node (node (lf 122606352326811) (lf 130856782774366) (lf 122606352326811) (lf 122606352326811)) (lf 17114341567) (lf 136904835670185) (lf 136352529252472)) (node (node (lf 8412526040113757855876) (lf 8560136014899087638560) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 876635) (lf 16443547829) (lf 139651400097918))) (node (node (node (lf 1206988891270258698) (lf 8265105198911463276568) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 4362477613) (lf 1810525) (lf 141304224751841)) (node (node (lf 85232590957989897410068490) (lf 8265105231896812109908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 35738222026797) (lf 57731139018789) (lf 3178833)) (node (node (lf 53330676293663) (lf 7231844329804901122060) (lf 53330676293663) (lf 53330676293663)) (lf 141300197744817) (lf 8523735143) (lf 1135014318951071772)) (node (node (lf 89464347826477860678582308) (lf 140748495257636) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1695823) (lf 16980599003) (lf 1144040762276560998))) (node (node (node (lf 927837190414786694) (lf 9371909845535072895004) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 9298167940976811278492) (lf 3293453)) (node (node (lf 51129505521677) (lf 122055320911886) (lf 51129505521677) (lf 51129505521677)) (lf 95509714830349899516968988) (lf 13208364209916567371814) (lf 3457381)) (node (node (lf 123708011454609) (lf 127552744914956) (lf 123708011454609) (lf 123708011454609)) (lf 565315) (lf 1056873) (lf 1135014320024813612)) (node (node (lf 12550774947) (lf 130854501072956) (lf 12550774947) (lf 12550774947)) (lf 16040714383) (lf 141304224719037) (lf 954849992085504030)))) (node (node (node (node (lf 1597587) (lf 1008908580776837178) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 140753461313646) (lf 103915728511117) (lf 103915728511117)) (lf 122060220809414) (lf 1153061709118554302)) (node (node (lf 14295441541) (lf 9150539916047970631720) (lf 14295441541) (lf 14295441541)) (lf 3825639449) (lf 9371950412022486253726) (lf 3424565)) (node (node (lf 14832607389) (lf 1540156) (lf 14832607389) (lf 14832607389)) (lf 9298010295745849426076) (lf 66527500754985) (lf 3359103)) (node (node (lf 125906229436579) (lf 8560172040397571784730) (lf 125906229436579) (lf 125906229436579)) (lf 8486466157489772093634) (lf 8389566517) (lf 1026927930309902400))) (node (node (node (lf 10134610055) (lf 1035953268285292644) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 6376104027) (lf 8658067521)) (node (node (lf 14429708439) (lf 9150539925943575281722) (lf 14429708439) (lf 14429708439)) (lf 1531963) (lf 123710025212065) (lf 3195205)) (node (node (lf 122606352326799) (lf 6936615359831718608908) (lf 122606352326799) (lf 122606352326799)) (lf 17114325167) (lf 1117020816129196200) (lf 878307490654584856)) (node (node (lf 6912598055) (lf 120957017227296) (lf 6912598055) (lf 6912598055)) (lf 1794253) (lf 141303956283625) (lf 1008923977362178134))) (node (node (node (lf 774704907479523460) (lf 8264852999531353325596) (lf 774704907479523460) (lf 774704907479523460)) (lf 106114751783081) (lf 68725718556701) (lf 1157564759124410592)) (node (node (lf 837756402579759250) (lf 9150621013826612281444) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 125909316706469) (lf 3342673)) (node (node (lf 10625756967207516209176) (lf 8117360102938608271372) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 141300197728433) (lf 69826438291503) (lf 1116999920575774750)) (node (node (lf 128104984289447) (lf 108863462883376) (lf 128104984289447) (lf 128104984289447)) (lf 647183) (lf 17114816699) (lf 756690508969213980))) (node (node (node (lf 97316511015053) (lf 7895981169550786134046) (lf 97316511015053) (lf 97316511015053)) (lf 12685090997) (lf 69825498701911) (lf 3260687)) (node (node (lf 10805813403) (lf 87971265249306) (lf 10805813403) (lf 10805813403)) (lf 139101174472891) (lf 131407277777063) (lf 3375473)) (node (node (lf 8265006124671490523280) (lf 96766553096206) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1728707) (lf 1657395038999347248) (lf 878307492533633076)) (node (node (lf 128655344124076) (lf 120959433146436) (lf 128655344124076) (lf 128655344124076)) (lf 14430134419) (lf 1153060609606975676) (lf 1134993977180651550))))) (node (node (node (node (node (lf 155655) (lf 1026913083681701928) (lf 155655) (lf 155655)) (node (lf 26941055082509) (lf 122059079008326) (lf 26941055082509) (lf 26941055082509)) (lf 14832804051) (lf 2089087)) (node (node (lf 96767761850510) (lf 1117002669354844190) (lf 96767761850510) (lf 96767761850510)) (lf 1098981675520925860) (lf 105784551419033653416149022) (lf 3522845)) (node (node (lf 12684861595) (lf 122056126218266) (lf 12684861595) (lf 12684861595)) (lf 106115557138589) (lf 1071984270166999238) (lf 3408249)) (node (node (lf 1368227) (lf 7231844337501482516506) (lf 1368227) (lf 1368227)) (lf 125908377215173) (lf 2007251) (lf 1144021519816441908))) (node (node (node (lf 4630814725) (lf 117661167124566) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 6510272597) (lf 8658083965)) (node (node (lf 954862087519273106) (lf 9150611973642008690728) (lf 954862087519273106) (lf 954862087519273106)) (lf 8120639513) (lf 6510338081) (lf 3178813)) (node (node (lf 52229017165851) (lf 130855172161606) (lf 52229017165851) (lf 52229017165851)) (lf 8523358271) (lf 136904835916005) (lf 107213659177000)) (node (node (lf 125905692565637) (lf 122056126218266) (lf 125905692565637) (lf 125905692565637)) (lf 13490503876) (lf 16712114405) (lf 116561655914580))) (node (node (node (lf 891803995751956615) (lf 1144052853481914492) (lf 891803995751956615) (lf 891803995751956615)) (lf 1450033) (lf 16846135515) (lf 8657838145)) (node (node (lf 12416458905) (lf 1026938376207237206) (lf 12416458905) (lf 12416458905)) (lf 12685107355) (lf 140752589668512) (lf 3162439)) (node (node (lf 122606218043535) (lf 6936669403027247153164) (lf 122606218043535) (lf 122606218043535)) (lf 70922862567457) (lf 1958123) (lf 878300893853155356)) (node (node (lf 11745419427) (lf 96768029491236) (lf 11745419427) (lf 11745419427)) (lf 1794243) (lf 136905574121656) (lf 1144037463741677664))) (node (node (node (lf 1171471) (lf 900814493943431196) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 139103322218709) (lf 1157563659344150720)) (node (node (lf 18143888236557) (lf 108861046964236) (lf 18143888236557) (lf 18143888236557)) (lf 68723839311917) (lf 1099005867797004484) (lf 3162463)) (node (node (lf 123708011454623) (lf 8117414146134136815628) (lf 123708011454623) (lf 123708011454623)) (lf 141300197630113) (lf 1144045712696787118) (lf 1026927928699289640)) (node (node (lf 8560118009301034123428) (lf 127555160834096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6375989263) (lf 14020102025499227619420) (lf 1026906486611935260)))) (node (node (node (node (lf 1204357) (lf 954857688666898476) (lf 1204357) (lf 1204357)) (node (lf 12685025453) (lf 122060555403356) (lf 12685025453) (lf 12685025453)) (lf 16443482325) (lf 141304358985967)) (node (node (lf 1269907) (lf 900825489865179176) (lf 1269907) (lf 1269907)) (lf 1515671) (lf 140202833862815) (lf 3326241)) (node (node (lf 10805813389) (lf 1310752) (lf 10805813389) (lf 10805813389)) (lf 103915996946589) (lf 1071983720075411622) (lf 3539321)) (node (node (lf 55528357437477) (lf 90170288537626) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172895966150788) (lf 2007157) (lf 1008913531397734458))) (node (node (node (lf 1351813) (lf 1135023663994601556) (lf 1351813) (lf 1351813)) (lf 131403519221927) (lf 6510272537) (lf 8658083937)) (node (node (lf 5838725143) (lf 9371954890327439704108) (lf 5838725143) (lf 5838725143)) (lf 16711622837) (lf 6510321697) (lf 3350935)) (node (node (lf 88521357615255) (lf 130856648556636) (lf 88521357615255) (lf 88521357615255)) (lf 12953575611) (lf 136904835899593) (lf 116561319952468)) (node (node (lf 8412490009117514285188) (lf 7231916398394055458848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15570903236) (lf 16980549845) (lf 126457260564582))) (node (node (node (lf 1155085) (lf 7896161310237346398232) (lf 1155085) (lf 1155085)) (lf 3288719401) (lf 14967070875) (lf 141304358969569)) (node (node (lf 85232590831888008332066826) (lf 1035953272043389028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1126004373065261210) (lf 15504007331) (lf 3342663)) (node (node (lf 8191210140627843072142) (lf 8559982881516640485388) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691421857) (lf 7449960551) (lf 963877533110681628)) (node (node (lf 15503515783) (lf 120957285662756) (lf 15503515783) (lf 15503515783)) (lf 14832738501) (lf 8523833403) (lf 1144039662764933220))) (node (node (node (lf 87420906365063) (lf 1135017067730141212) (lf 87420906365063) (lf 87420906365063)) (lf 864788446912544912) (lf 9298167940976811344076) (lf 3195149)) (node (node (lf 51129237069837) (lf 84671925010446) (lf 51129237069837) (lf 51129237069837)) (lf 68723570745373) (lf 1099005867796758692) (lf 3342687)) (node (node (lf 106113677861009) (lf 8560280119092047478796) (lf 106113677861009) (lf 106113677861009)) (lf 9445602264933595480224) (lf 1056879) (lf 1144021519011135528)) (node (node (lf 1044936280432255140) (lf 120958896275516) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 13893165199) (lf 141304224768189) (lf 1144000076923781148)))) (node (node (node (node (lf 1335431) (lf 864786795630952494) (lf 1335431) (lf 1335431)) (node (lf 12684992653) (lf 130856782774366) (lf 12684992653) (lf 12684992653)) (lf 6376054855) (lf 141304358756543)) (node (node (lf 14295441555) (lf 1117002670025932840) (lf 14295441555) (lf 14295441555)) (lf 104465954029718) (lf 9371954918371161194654) (lf 3457321)) (node (node (lf 121508719763613) (lf 1343524) (lf 121508719763613) (lf 121508719763613)) (lf 7084401006900703232156) (lf 57731273498665) (lf 3391869)) (node (node (lf 88255274414891845003001860) (lf 8117414153830718210074) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12027736546106338197510) (lf 8121131061) (lf 954870336271843392))) (node (node (node (lf 1543626759) (lf 1117015862554853472) (lf 1543626759) (lf 1543626759)) (lf 11745419407) (lf 8120868889) (lf 70926889590881)) (node (node (lf 10671546515) (lf 1117002670428586030) (lf 10671546515) (lf 10671546515)) (lf 12416524441) (lf 794657) (lf 3522881)) (node (node (lf 88521357582479) (lf 1900648) (lf 88521357582479) (lf 88521357582479)) (lf 12819325087) (lf 1117020816129425608) (lf 138551552508028)) (node (node (lf 1368103) (lf 103364830920736) (lf 1368103) (lf 1368103)) (lf 12175328519692063621130) (lf 16443416757) (lf 963886881576763476))) (node (node (node (lf 9887652997285959254020) (lf 9150548914451132366872) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 4362477609) (lf 68725987057749) (lf 141304224751809)) (node (node (lf 102815008792731) (lf 9150548947436481200212) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026781) (lf 13134604255219359170596) (lf 3211601)) (node (node (lf 10625612834976808796184) (lf 8117288045344570212364) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 141300197744801) (lf 7449927727) (lf 1144021518205829148)) (node (node (lf 10920940896786848227366) (lf 7231970450385677025328) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 647239) (lf 16980598971) (lf 1135043458626453624))) (node (node (node (lf 927837191354318991) (lf 9371954881531346681884) (lf 927837191354318991) (lf 927837191354318991)) (lf 11363716799950966136868) (lf 9298154428528259072156) (lf 3326221)) (node (node (lf 51131384602653) (lf 127552879132686) (lf 51131384602653) (lf 51131384602653)) (lf 106115557187765) (lf 131407277777123) (lf 3359079)) (node (node (lf 8264866511433774596240) (lf 130851279847436) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 581699) (lf 8657903665) (lf 109964250431534)) (node (node (lf 15772115117) (lf 140750105870396) (lf 15772115117) (lf 15772115117)) (lf 22549364814) (lf 141304224522429) (lf 963857191340261406)))) (node (node (node (node (lf 1597603) (lf 1116994971833925690) (lf 1597603) (lf 1597603)) (lf 846773498580074636) (lf 122060220809366) (lf 1153061709118423230)) (node (node (lf 14295670937) (lf 8265105207707556298792) (lf 14295670937) (lf 14295670937)) (lf 8120639541) (lf 1843297) (lf 3473717)) (node (node (lf 121508719730829) (lf 122058944790596) (lf 121508719730829) (lf 121508719730829)) (lf 9298023808193998979228) (lf 8121032805) (lf 3383707)) (node (node (lf 99517413531813) (lf 8117459189826991996954) (lf 99517413531813) (lf 99517413531813)) (lf 7896134315035445444742) (lf 7852564565) (lf 1035935129564659776))) (node (node (node (lf 11208351879) (lf 1117018061578109028) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 6241869851) (lf 70926889394241)) (node (node (lf 14429642887) (lf 1008916280579457088) (lf 14429642887) (lf 14429642887)) (lf 1414197357364871227) (lf 141302345490593) (lf 3227973)) (node (node (lf 122608365609119) (lf 8117206980551277395980) (lf 122608365609119) (lf 122608365609119)) (lf 17114325151) (lf 1117020815994978472) (lf 109964250251288)) (node (node (lf 11342766243) (lf 122056528871456) (lf 11342766243) (lf 11342766243)) (lf 1925325) (lf 141303956283577) (lf 1144031966183538774))) (node (node (node (lf 918820095555379332) (lf 9371657643955939688476) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318524493969) (lf 12839366271999406669852) (lf 1157564759124410560)) (node (node (lf 981871590655615122) (lf 78074720927756) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 134705812644037) (lf 3178845)) (node (node (lf 88521357598865) (lf 8191147079233580695564) (lf 88521357598865) (lf 88521357598865)) (lf 141300197728417) (lf 140203773452463) (lf 1144021518340046878)) (node (node (lf 101716705222821) (lf 8191345257408394657840) (lf 101716705222821) (lf 101716705222821)) (lf 6375989319) (lf 16846119099) (lf 783712106733486108))) (node (node (node (lf 97317584773263) (lf 8264916051025648255006) (lf 97317584773263) (lf 97317584773263)) (lf 12416622757) (lf 53332690001951) (lf 3326223)) (node (node (lf 88521223397517) (lf 90170288537626) (lf 88521223397517) (lf 88521223397517)) (lf 103916399665309) (lf 128108608413863) (lf 3457393)) (node (node (lf 1335331) (lf 8560136005003482988558) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 1007733) (lf 109964250480692)) (node (node (lf 128655344107682) (lf 122058944790596) (lf 128655344107682) (lf 128655344107682)) (lf 8043744303020015894674) (lf 9445872513900345000124) (lf 1144001176435408926))))) (node (node (node (node (node (lf 286727) (lf 1035920282936459304) (lf 286727) (lf 286727)) (node (lf 33538393350157) (lf 127556637229126) (lf 33538393350157) (lf 33538393350157)) (lf 14295916741) (lf 70927023726687)) (node (node (lf 96767761850508) (lf 9150539910550412492830) (lf 96767761850508) (lf 96767761850508)) (lf 1396149973103722518) (lf 105785658228184424664121374) (lf 3490079)) (node (node (lf 14832345243) (lf 127553684439066) (lf 14832345243) (lf 14832345243)) (lf 139101174472885) (lf 1071984270166999206) (lf 3424633)) (node (node (lf 1859747) (lf 8117288053041151606810) (lf 1859747) (lf 1859747)) (lf 7822338331541218279556) (lf 2056419) (lf 878307492936286266))) (node (node (node (lf 1155205) (lf 125357748519012) (lf 1155205) (lf 1155205)) (lf 11879702671) (lf 8120885333) (lf 8658083961)) (node (node (lf 954862087250788484) (lf 9150620980841263448104) (lf 954862087250788484) (lf 954862087250788484)) (lf 12953526453) (lf 8657838175) (lf 3195197)) (node (node (lf 52229017165839) (lf 122060555403356) (lf 52229017165839) (lf 52229017165839)) (lf 4228341791) (lf 136904835915977) (lf 107214061830190)) (node (node (lf 125906229436549) (lf 127553684439066) (lf 125906229436549) (lf 125906229436549)) (lf 127556839325892) (lf 16712114389) (lf 117661167542358))) (node (node (node (lf 106507) (lf 963880281621315608) (lf 106507) (lf 106507)) (lf 26941189365801) (lf 14832853147) (lf 141304359002361)) (node (node (lf 101165808427158) (lf 1117010368754810966) (lf 101165808427158) (lf 101165808427158)) (lf 16845873339) (lf 140752589652128) (lf 3211591)) (node (node (lf 122608365592719) (lf 7231817308207136849932) (lf 122608365592719) (lf 122608365592719)) (lf 70922862469153) (lf 1925347) (lf 878307490923020316)) (node (node (lf 15503515811) (lf 7231970443788607258660) (lf 15503515811) (lf 15503515811)) (lf 1925315) (lf 140754200363192) (lf 1035953271707844708))) (node (node (node (lf 9961593097067773902854) (lf 900822190524940316) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 106114751733905) (lf 123709890928797) (lf 3252619)) (node (node (lf 33537319477275) (lf 120955675049996) (lf 33537319477275) (lf 33537319477275)) (lf 68723839311901) (lf 1099005867797004452) (lf 3211615)) (node (node (lf 106113677893785) (lf 8560136003903971360780) (lf 106113677893785) (lf 106113677893785)) (lf 7121298999747529801888) (lf 1144045712428351662) (lf 1035935127954047016)) (node (node (lf 1044931881915957412) (lf 8781695110963702595632) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 7449731087) (lf 14020102025499227619388) (lf 1035913685866692636)))) (node (node (node (node (lf 1335429) (lf 1008900884195442732) (lf 1335429) (lf 1335429)) (node (lf 11879686285) (lf 9445732885811436437596) (lf 11879686285) (lf 11879686285)) (lf 16443416773) (lf 141304358985951)) (node (node (lf 1728659) (lf 963880282695057448) (lf 1728659) (lf 1728659)) (lf 1564839) (lf 140202699579551) (lf 3309861)) (node (node (lf 12684894365) (lf 130852622024736) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 1908841) (lf 3187075)) (node (node (lf 55528894308389) (lf 8117360110635189665818) (lf 55528894308389) (lf 55528894308389)) (lf 1630279) (lf 8389599349) (lf 1116999922454822970))) (node (node (node (lf 1613957) (lf 1144030863249358932) (lf 1613957) (lf 1613957)) (lf 105015240155279) (lf 8120885273) (lf 8658083905)) (node (node (lf 10671562903) (lf 900825490267832366) (lf 10671562903) (lf 10671562903)) (lf 12953526441) (lf 8657838173) (lf 3375425)) (node (node (lf 88521357615247) (lf 127558247841886) (lf 88521357615247) (lf 88521357615247)) (lf 12953575599) (lf 136904835899561) (lf 117660831580246)) (node (node (lf 8412526037914533249156) (lf 7231970441589584003104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 745551) (lf 16980549813) (lf 136352865214584))) (node (node (node (lf 1206980094170578948) (lf 8265096191712208519192) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 4362477615) (lf 14698569883) (lf 141304358969537)) (node (node (lf 85232590957989897477251082) (lf 1117018065336205412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1548349) (lf 8634112179769926238370) (lf 3162443)) (node (node (lf 8191210140077751713934) (lf 84671790792716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 141300197744829) (lf 8523735147) (lf 1008913529384468508)) (node (node (lf 8486285992611741450374) (lf 127554355527716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758931085) (lf 17114833147) (lf 1117019164512288870))) (node (node (node (lf 783713206245908614) (lf 8265105201110486532124) (lf 783713206245908614) (lf 783713206245908614)) (lf 864788446912512144) (lf 8265136760400524181660) (lf 3244301)) (node (node (lf 51131384569883) (lf 107761669537806) (lf 51131384569883) (lf 51131384569883)) (lf 95507501207548606221221916) (lf 1892455) (lf 3514795)) (node (node (lf 123705863905425) (lf 120955675049996) (lf 123705863905425) (lf 123705863905425)) (lf 9445602264933327044768) (lf 8657952817) (lf 878307491996762156)) (node (node (lf 11745468579) (lf 122058407919676) (lf 11745468579) (lf 11745468579)) (lf 16040845519) (lf 139105067049149) (lf 756691608480841758)))) (node (node (node (node (lf 1597575) (lf 1135002773273673774) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 130857453863016) (lf 103915728511141) (lf 103915728511141)) (lf 122609976631495) (lf 140204578824415)) (node (node (lf 12147990681) (lf 7896161319033439420456) (lf 12147990681) (lf 12147990681)) (lf 4362543157) (lf 9371954918371161129118) (lf 3506479)) (node (node (lf 12684861581) (lf 1441840) (lf 12684861581) (lf 12684861581)) (lf 9298023808194401697948) (lf 8121032807) (lf 3416479)) (node (node (lf 99517145063587) (lf 8560136011600552755226) (lf 99517145063587) (lf 99517145063587)) (lf 127008023060679) (lf 8389566565) (lf 963877535526600768))) (node (node (node (lf 2617368583) (lf 1135030261064368224) (lf 2617368583) (lf 2617368583)) (lf 16040452263) (lf 8120967193) (lf 70926889590849)) (node (node (lf 14429642899) (lf 1008916279774150708) (lf 14429642899) (lf 14429642899)) (lf 16711622825) (lf 8657838113) (lf 3547567)) (node (node (lf 122606352326807) (lf 1949806) (lf 122606352326807) (lf 122606352326807)) (lf 17114325179) (lf 1117020816129425576) (lf 139651064135806)) (node (node (lf 3154452519) (lf 8117450185926272122912) (lf 3154452519) (lf 3154452519)) (lf 1695949) (lf 2039929) (lf 1008922877850550356))) (node (node (node (lf 95117487743109) (lf 9150593950447406153752) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783085) (lf 53332555767837) (lf 141304224555201)) (node (node (lf 120409073885339) (lf 9150593983432754987092) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 128108474425541) (lf 3244369)) (node (node (lf 10625756950164884652056) (lf 8560009903114404757516) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557171377) (lf 8523735087) (lf 878307491057238046)) (node (node (lf 97318121824421) (lf 103365904662576) (lf 97318121824421) (lf 97318121824421)) (lf 778319) (lf 17114816747) (lf 1144050657881211000))) (node (node (node (lf 927837191354310790) (lf 9150620974244193681436) (lf 927837191354310790) (lf 927837191354310790)) (lf 1387172460931514421) (lf 9298167940976408625308) (lf 3162383)) (node (node (lf 51131384569869) (lf 1163278) (lf 51131384569869) (lf 51131384569869)) (lf 106115557187757) (lf 128108608643271) (lf 3408231)) (node (node (lf 8265006124671624773784) (lf 84671925010446) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1614019) (lf 860209) (lf 1116999921649516590)) (node (node (lf 102266259734690) (lf 108864805060676) (lf 102266259734690) (lf 102266259734690)) (lf 14430150867) (lf 139104664395965) (lf 1008893187614048286)))) (node (node (node (node (lf 873787397950718084) (lf 1135009370343440442) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 118211594469526) (lf 1148555359906676926)) (node (node (lf 14295670917) (lf 9150548923247225389096) (lf 14295670917) (lf 14295670917)) (lf 4362543145) (lf 6510338141) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 1605700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362592315) (lf 7047258153) (lf 3408255)) (node (node (lf 95119098552453) (lf 8191345245313766752282) (lf 95119098552453) (lf 95119098552453)) (lf 8486430125394151096454) (lf 7852564533) (lf 1116999922857476160))) (node (node (node (lf 13355835527) (lf 1117019161089736806) (lf 13355835527) (lf 13355835527)) (lf 131403384938639) (lf 6376087579) (lf 8658034785)) (node (node (lf 7895918115861830975622) (lf 1026930679088971840) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11585104751533025091610) (lf 141302345474209) (lf 3260741)) (node (node (lf 87421577519247) (lf 78074720927756) (lf 87421577519247) (lf 87421577519247)) (lf 1581121) (lf 1925227) (lf 954870333587488792)) (node (node (lf 11745435815) (lf 127554087092256) (lf 11745435815) (lf 11745435815)) (lf 1695939) (lf 141303956185273) (lf 1026943873429831776))) (node (node (node (lf 918828891648401540) (lf 900812294920142876) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783057) (lf 12839492374438441861148) (lf 9482770506747171569856)) (node (node (lf 981886983952629915) (lf 84671790792716) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977645) (lf 134705812644005) (lf 3195229)) (node (node (lf 106113677910169) (lf 96766418878476) (lf 106113677910169) (lf 106113677910169)) (lf 106115288670369) (lf 1144045712696983758) (lf 878307491728326696)) (node (node (lf 128104984289445) (lf 120958090969136) (lf 128104984289445) (lf 128104984289445)) (lf 7449731143) (lf 9372081034554964132026) (lf 109961632940060))) (node (node (node (lf 97317584773261) (lf 9371720695450234617886) (lf 97317584773261) (lf 97317584773261)) (lf 12685058213) (lf 69825498701855) (lf 3162395)) (node (node (lf 103914654638235) (lf 103364428267546) (lf 103914654638235) (lf 103914654638235)) (lf 139100906021045) (lf 131407143526599) (lf 3482023)) (node (node (lf 11208532131) (lf 120955809267726) (lf 11208532131) (lf 11208532131)) (lf 1613893) (lf 1007715) (lf 1008913530995081268)) (node (node (lf 128655344124066) (lf 127556503011396) (lf 128655344124066) (lf 128655344124066)) (lf 1744981) (lf 1153060609606779068) (lf 783718703803252776))))))
set_option maxRecDepth 524288 in
private def p17571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f21dac71107691bae37f86f28dcb1c5c38a46d18e2e1bc2355c6eb0d551b2638086c88d431c3c35046cf8e1e1b921dac6d107691a8636783b4850f1a841434a3987c2012451c432b86562a1a530c3fb1511289615b8a6089330ddc24c43a186f20e821cdc3790735287e1bc8a1e87fb0dec1fe438786ee0e1a2cfc59f14490e761bc839c899f0df4267438d86ee0e321c5c37707150e261bb8388963b0ddc58e423f87e608fa276c52f09d90c8e1bb8322965701f4113812f00ea0f0c34f4b2987fe11ba51dc07d0df300fc1f68a3a8dd31be43744b27803207cc0704b2584161a7a591c295018a09f40504b21841606b258fc1df03592c7601883cd0812138c1c64b1b87d60f2a502c44514092c661db83c108dd180e03e812f0c0605e4009809106a20d7c037822b05292c5e26b84dd0b152c561058227030207dc34f83c30a92261c03a4a9186ee2a42549c3f1088212ec5494aa587e62a92589c02d03592a461d58a9096230d44118826e80c301fc1e88113041e0182587c37715212c3608086028367151411481f8835706cc00781aa847f00f411f8072961716ac3004b098562028256ec13f05292816221858a928b25144a846678046199a4a8c3d507ae28124a2c94512a12b663308ad90cc525161e983d5128a184457646818e221a024d8c2131569267e2a38adc930716ec332495187aa25424b2c4050b1525462bc8a0a928b0f6450446e18dc225444a280e912c91b8637080e501e62652370c9b101da260a336c7110cd91afe37086f90d7d252e4cf896b01de252a4cfc0eb01ee267a2ecc5d90c3908e611c8294960f184c1208564930f0cd41664941928203c407380f51291255611e8a2e9283255407b80ef128125564aa80eb130d2c162c385430a1215a2581c54503f12c0613980a695ff084c57ec18103f92bee2a281fa95cf009c081808d01511bbe11e854515cd1a1e3778686957f08f455f4af9895a1172556c143155929be2008a6e95ef102c57ac37715e90d86057836095eb00bc1c64af3830206ba578c37d0a8e0f2a577c187003d2bb611e8ac095071104541468d8d5a1a32575c5430a82162a574c34102b12b9e0ff801500ed2b9613e829495c704645634ae18896150c1e54adf889a037a56ec18703fd17ce25e85f28c33186424b4adb8c22159256cc5a30c012b5e25d8a4b879a292a563c029158d2b561be858a95a715145674ad188822af2567c2130d3d2b360c081f6959703f4565805c8d4f1c443534acb87760372564c00d01c11aa637c86a88ceb1ab433a4ac78426018a562c60d0ac91a2e37c868a958715140ff8aa103f51b7e38886de958315142b24abf8a8a07fc00e83ca957b15141e54abb810e01d255bc4410c222ada55cc441156f12e424b4ab5847a151434f4ab38b5a17ea558c08d0c052abe2a281fe955b023422680dc95570f4403c811300b92aa608a817a954f01f4552c23300e52a8e16280de8113022405146838df21a0a550c18104392a7e0c081fe8be7184424b45ed8bda17cc2c54a9d877a0edc27c855e95370d541b1829495332a3c5174a9789f20e8c1cf4a95847a01ca549c13b0925283e25984a30956283a548c02f079a102c1c34a8f826a04e414a4a8d83722872545c3cf00c51266018838a892b12641e08494951302dc20e4a878b9218942ab8608950b0a34144814e950712ec2394a818d761b5253fc02314fb01441fa8a7b8cea1ab436d4a79855a028253bc33306d11ac635882768e3b0ae451e471b8e3a1c6a53ac43f02520332539ca6500a11aee38886ba94e319fc3354a6f86e6299e0118a67009d29b629981ec94d702ec534c3f7083d299e1c08a658cea1ab436146b58d6a1adc38c469b8e121a6a351c71d0d4523ee07688fa94c7070c2844a5994b209da530c52f0b81297e19d85628d2b1bfc34a47078d661c243834a5d8b9e17ea52dc6950dfe1c2a52cc6990e09295e2d785fc8cd319a435a4a5586660dba529c5a9055a1702358c6b10d331c5c34c4a518d661a4e38486928deb1c7437a46fd8dfe1bf2527c5cf0b152936116829490a3176c2c5469f830207e2301c44701b917fe30185810bfd13b62d2885089d30c841a582870d3e1aba1b8c4e90b0613b21b6c37105120db2525c111081611ba450c133113f023406e489d8056017244dc5b109c9226615a81ea912f043442bc02700b90d86158815f018d0d4e1b0835305291af638086bc90ab0f44013811900b9171e15985c6864700ac191439f86f20e7a145c02b079e017a0f6c2b70b8d079e0f3828b03d9214615b85c4909f213c4288855084a215a429c853113e2284212889a90a7214c44e84271131214e2158431112d213e4268853084e213a426c42b08622132524c1cb0996141a523c2290ac5199e028866f0cce1af41c14a45854e0daa521c67114831be4370468f8dd61a3a161c2c30262036a51fc44d079501460238050947b168c2e14069809201a251dc22700e51b1638786c48d3f1c7434f4a39807201a251bc66b0cef1c3c33b467f8e1e19fa51ac3ef0acd28ce0e1829494630cdc2ed82cc945f0fcc03b4323879e0e220a9c32302a60d2a516c2b102da031a515c55d1453072c28648a78a22147c4534a278a22132426a4a25852e064416f8274944702cc20e4a2183c2076c14a4a1f80820e8250ec4c909e5) (ReplayFast.packedGroup 6 0x7f205ec041073d022e0bb88d7109e111c222835d17ce0d541b1817507920f042b18237017a22540fe808b099e2812045c17706c60d541c281a503460a5404580a0870b05dc1ae836506aa0d8c0ba821d00ae0a540458b70817b111c222835d17ce0d94221844107920f141c28423017a02dc502818703fa133c00f81a517750e162388447088a0d745f38365088611041e483c50782301c530841d017a28141cf818703fa133c00f8385034a0dc2603c44308820f241e28a61083a02f45028187165a07f400f8bbb80ae087246bc17706c6213c223844506ba2f9c46b8a0491b3105425188c291af233c46288d589ea1712469c6771471233e4cf8a04918b157432d484f82ee0f241e084610be21954325855f180e1bce42786f3118a10b421488d6918b235421988d88de710d4379842f11a522561e28019002a003c05f81c4912300b45dd80a2911f223c28f8523119d223e44a851d112107ae28783a903d6231c4628521111d301e2218441140a13fc20d4be1888a111c1dd83c5078208f45f08c0716b62b0c557800f1555301e0bb8be70ddd30160908492980703b421e80cc9487290c22e43b588760f5c1da4c018cde19b435e86d507020fd41ff849d08e12ffe01c839488ef128c1fa447188e20eec23b4bfd89560fd25fcc66d0cee2fe40274bfb80462f32303c607090d1afe1c086bf08b92fe6000806697ef0ef41dd82c501c200640fe4a81895610041fa8a8107012fd6011804e94a30a7c5284bf3811a0b140704bf18b02170a0e2c01f038a0a52528c1d514a20d2a2e9c5d10ba60f2a09cc241027201d25f7c377079a0f2a5f6c3d1022611ba333c3730ccd2fae2a28b2497d3173c32485f897cf0cb416648d1807e0fb403948cd8b921822449c2e304ed144e46688951126144c44848cd91a2148428d88cc91a3234428a88ce97cb173c30e4be388820fbc1e54b1f806206042708b1e97c3089c2a283f3154e2cac1e58015025e2c5251ac61114692c565ad8aae8e1f1c3c58a4bdf841606041e48447088a1a7c0fe822505992f7610c8062978303cc5e08bc2974f1a5434e4691974e227a301c1d30d221352080c1010c051a46368869097b70f242374bd980760d4a5ebc4b916b92f56013811900c52f4e2078b4097a311345e7c103113d2f36079804e96bb0fbc5ae48a181f622825e5c3f1027601c25e4c1210d592d5e5ab86d2978f19f436d4bc58246019a5e1c4b107e91b2636486d6978329ec0274bbf887a0ed25dec44d02992eb62d98bac9777022c14a4bb98baa0b325dac07b041e2ed25dbc14500e12ed6113805f00e60ef400a81f8974b112c5d24bb383022dc25d8c03907c2019a5d7c67d17092eb60d182849743040c5d04bab853a16e25d4c47308de16b42e8858a866f176c19b861a974f0cd40704b3380f62cca5d2c54907950e4e2128392974700ac5d0c3cf173f083c0314af988022be25cec4390d412e6e090889e94cb16ac273423994ca015211ac23504712e660a2814705290fee1fd841e972f041c04680e0972b023c20b83fc9727066c00f4b91824a2e3e21f80cc971b00c41dd8451089e136c1c64add82822b725c5c4c7106d2e2621e81230cf603325c3c04305292e161f2812700cd2e0e01c83e1024603945c0c067146e013a590c18116412dfe20283fc96fb00bc20580a3015202bc5bdc2ab018d2de6532804e947f151451f4a7587d629d25bbc20500a12dd60c384ce814b16a40524b73814216d40514a9587e62a52553c3f3154d2996532838296e3028405185b505092da61ca821f09de158a165c45105960382055c3e516d1029615685c2801b02ac00680a4967f2cfc1c04b6f889e162a5b6c07d165608cc11f8139026a2a3c510835f04dd2dae37b86d109a92da609480668c3f0cdc2ed861e96cf01c401d829496cb0fdc20e40d1887a03425b1c675009d2d86269838296bf121437486ca953b184454e4b4b8052086402d45f38be618445a54b5d8c2212425adc5dd130d2d6605a80b9003d2d5e33b80668cf71a0c33d806696ab01fc1078b53001e016a5a9c20f03650e6e27c839a947f0fbc51f4b5180522d425a6c07f16992d46109805a969f083c02d489d879e22725a6c20f05152d2e1e4855e965b060c5964b498d6e0e8c005838a968f03ec44f4b458b12107a5a1c17f003d033e21e80ce9683101c2c54b3f87fe028a55bc0fb156d138e00781f889b7136c271858a967b11342f94b3b8c221982591c02d16452ce633f843d019a00243504af7879a2bda59bc02307012cd61d18b0e966708cc03a4b318186031414a4b2f87d60e72596c4d909ea133a595c07d04660fcc03a4b07878607e2576c3ed007e2a52562c3ed007e01da55bc08d01452a5e01c8a89882a0e4a37fc1290dfe2a1e002806694eb13e41cf4a6f807e1ada533c039072521361f6803f00e11c5e1f986ee8e2b011c5334711808e29ba387c20b16551c261f98b068e03150c56245f387de17ca30cc3ef0c311bfe0258a748de710dc426438186e60e021c1c3730705034e02580d28197012c06540d180960342067c04b019d0e461ba8390872b0dd41ca40cd80960332035c04900d5019e024806687270dd41c9404f808e013a029c04700a5015602380548de30fcc57646b787d62a5a356c3ef156d1a1635b8684850f1c24143467d8d5a)) (q (ReplayFast.packedGroup 6 0x257e518849492b304145f948d98bea0c7246bc21f15a523561bc8ad091a308cc03d88d0919f17fc2f18b8a91930f1c00f44e3841e138a463c21b09c5161e282850b0b0e267c578828f089a0b32462c18f1395230e1ac8aa88123024409680dc918303d457448bf84fe06a245ac10515590c76087835d063922ce07680cc91630fcc01f84ff073d224616281fa91030f84440488d807219dc3628b6900d1138e03d822709c6017c005800f160e01ca271c227076e0ef42718bb48d9b2a5c01c8baf0d99221621e80e90199220e25983f491031b1433b803914ce019c2098c0490a7060416281fc909f038c59446e388be2d8c371471181da1c42425c079105304ec426482594e2013a411ca4300a501060208b86900b0f3c1c3470981d6058a37fc02b07191bbe0c081b08be32bcc10e45698db20fd2280c379163513a60728bf489cf00fc1f6839c87370fac1cd44cb85620daa23bc0b3083d0bce0c6818f05e5118e3f484310fc511860908a2e86c70f5418bc4b507e9092e1f08a6684770f6c1fa41f38412015208ec3d1023a018a0f7c4db03d700c41c641a587ae11da0aec19f12bd02c648d809f81d62422036c5f11305015e1e4809f0be201b402b8b2d1409015e04f85f108c207cc18b805707920f04058816d06c6192c2af8565140a13fc32f83a70166208c4148427104902c602b809f0bea17c40f581ef02ba118c23081f3062e110c222844708820f040a8862102f2020c11e86ef0ad201dc1668a050a02132c27f80b10512226421181a483d7111c2208b5b11ae233c11e823680db027c2fa85f103de057422284470792087403681ea83df111c1e483c1045220120f5c70903f105761dd809f08c62b1c5aa85f10bea11840f9831700ae110c22081510186031442a8a2302da057432f84410c4215a4502850103de132c27f81e3034b0eb40d281eb0dfe139c429823b036e0a7c12580ad09d11bfe46088bf0a422232273c8b1116a109c4594237815e053a04fc0570776027c11b816d112d08de18b8664813f0c5c04f813586ba199204fc057062e027c2238445026a19941aa8237158508ee4418885085622020f9c40b0dfe157402b83bb08c617c442781f3158e00ac1c684e7099608ec2b4c44707920f044678a310ad108ee11d8237846e2cc20f9c5f1109e15742218445088e0f241dd83c110960e3426d81f2909f0f242178a04909717c4222844707920f0400780310e1220164678a310ac91c26114823b043a0b340fe41f389ce061c265855f0ac628c40f946ff862e015c23881670cc91bce1ed806889f7148c402431780ae0f241e283c105720c5c03681110186171437984710136025400f84fb0dfe011427c865f0ac51bfe1e48709052913ee1e483c109f608dc2b146f387920f0432385650cbf08dc11d82948abb045427ac5f508e110be26b84f516e90c5e2f885a70527044423841f383fa08a410e40578222015a0b1c67f0cee0f9437f413594622f9c32f409f86ca1992045c02316f101b60c38a0480af015c5f0805701160d742fa817b02ee11c40368135081a17d41068215047a080422184410782281420e816303de0eac04f88e911b2239204fc1ef013d06961d5892f11b2248204fc3c108861104238841d02c60ffc04f81a483df0f241e084f50ac506961d58b0f070a27fa0b1c4ff0741027e287847107fe0eac1c28b0f0aee2762045c23d088e0f241e081f903f600540c38073145e058c5ad85f5063a11c42da8a0480af111c045805703de2d6c1ae85f5063a027c0d241ef80ae1104223808b150a0f240fe8019001e06040d28b70833f067c4eb82091389067e1038205139102e6101895880af015c2208447011607bc0cf80b90be210bc238419f8882111c045805703de2a14007819f155e08dc11481e283df2a145ad8335042208340a7829303c5015e045844708820f1402b831703de0cd40f98b59029d07be18b8057011602e42f8855d08e102e62238441078a235c0a780b9016a233c0f7801e8abb022c02b831708c210be21785a70cc910be223844107760f140b1835d06aa0d9402e814f017202d4550801e862f015c045844708820f241e081a516b607f40fd81870476053c05d8a050be211c420485a7118a287c1d2842e834b111c22083c506ba17d418e831908e216d419a814f017202d45778a0480af111c04583c9001e015c0fe8b5b06ba17d404f831c80af003c045844700ae08341148b1480af015c1ae884f02f5015e02b81a50de6022c2208447001e21240a780bb07920f045ad8aaf0aba087450f8b75006228142f884710b4e0c5a02bc1a50de6022c2208447001e21240a780bb0782015c10a802b02f62d6c325864f155e231450f83178a6e0e9c21741a587920f040d2884b140a132c2b1822903e20c5c013821c862f0d742fa8317013f027c238484b8be216c423846f381161104223800f1092053c05d8293150a0f241e085650452212c23085f50de6015c448821c8de705ec32a86f290970f241e0855f0882111c54284710cb6169c46a8a0490930ce419a8aae908f0c8412581b714a110be423842f109210ac425442f885e10b446448479186211c21b88c691af0ce4467489587b601aa427c0270105022e4278471081a022a389c5951755133e3518712870b008c539838082eb0f241dd8063001e) (ReplayFast.packedGroup 6 0x1441c286710cda1a2c36a8a95080215dc4df8a111686284c0a58c1b134d052e4f889bf15ce055411e814a827f2a3c07e8a19070a0ffc5738aad0aee269c200802d027e2842556c0fd070a008c028866d0daa2a54338868b0aee26fc4f88401168605545088a131792186254ac3ff0aee26fc2008b431422284c30c811b170d13d608d84f4943303f450c8205152a2a662bb89ce952b03f450c8a8f84022ad45734a198aee26fc50384b5115f0f5453f4087810e2bb2412c0e5104a22ba0c1c37d0306007a457c0e5172122262a784828a5716ac275425187e6271402889d30492094c128819f047a15141ae8563115e14ac44448c18a9207e206fc12f01bd212e15382948c3315e42bb8a188be70f8c35044138976110430c40df90a60b1407f83c901bd056e54d817a81fb056c47580fd072b24dc18ac571122d03f648b802700f204e411f83f3151e0a3407e8aab121224ac21e839512620c540098033007e2a5449186c715110c561ca893107ae2aac49584ab00f204e411f83f306fe01c40908b3111821b9c18a8413042a10544914395955624ac07e8909087a01e409c823f07e62a3c146813b10962f2c491801300660f5454a86c7072a13bc2bc85f312712a56495840109561b7c35d845d0702038c0128b231229235636a8b8a918301e435d8027021a26c454a89150026009459f471782761ab2120c111005a028c58a80c51662090454c46a7825e2c320f2c1bf03c91816197836888c316c4208439d882a1e9a0adc15b11d50d0635e8b5a82b7056c48b4215873a0e8427c83ac84072ab44d4415b921a30a4613815b168624c42bc8ae31271056e48a80250daa1b6c34086a70d761a341c083ff0c0a24ac2588027047a085448d8203068203d4460815b0242030438b8a2f0576004c58082ee842b151411e8109042a24240fd81f901d20aec00a8461019d181648a80250daa1aec1c086d30d9e0fcc1e8860507aa0f5c49188d5126118161ff8a6717aa0f4410a85790de224e43028a310c221c5c55f8931024210e42548486985326c4613c571126d2dae054801903612b96200892a89e713245b584f282ab0d040738ae508660552612c0030cfe2212611c003110930860128a80972f045c02d4b878bea12e423848bf820a03820bac41502e903660c088be816b01cc1df83c307e2007c0ff806f016a036245fc211117d2ba656e8ab095cf15c42bb8a168ddf08443774ae581ce2ba20a0c14704822b1209fc10715620234054813f02822b92242c43d09092b8e30886f094cf2b9c08183d1088e2f545338b8695930f44571448581d211720bac125087e1212084c215058a04245fb81751592018a5c9c08d0206028a350c04b0d41052e0908ac481b30cd406c814a907b111c5cb422f845e01d4198826c834f069c5c9483b9076145c41e4bb780762eda60fc43d01da117a354c3d70d4310fc350405580aa1aa41774c1d888e25625cdc1051735306e0a18ab08ddf00b413f86ee826304c458a8b2298330fc409d807496cf16cc1424a8f951e2d9a60bc0bb0529305615385c4971309ac13682af03d12ce60748b8895e3012c59c46cd8b2e2bc2156c0ed05590f861f086cc97ff0f545e145f387de17ca376c4bd0dd92b0e3198ac2952f0f8454b4057897e015a387c07d0e1d2d860128b60957f0fcc55f45678662159a579c51115e503f603c80fc967b0f845ff48538422214a217c547085d157625f855c963f082c58f413987e604e2599c3f316652a360998b3c8a2b14545464bd587a22f52402c02b10091bfe1e786fe96eb151c5ba4c13816629a2596c541165928962d28a24982304c44c14c0f865e090a606c6d5181712d411d431588761212161c557090d04b604682c306b203ec4ac82c5041a0f2458d81fd062a07ec0968015001e09ec0e24c09845209b2603c229112130161ed8a8094bf297c2af4bf3897611ba45fc02d117d12662708498909f2cdc4278bf4951700ac5454ab1820e2ac238ec6530e392fae223810b08e90b0e07f82c297c3129420a83dd09090ae615c85c297770f6c5fe4bb580462a025d7c3d9062d2eae049801e97170f5c25083f496870f5c5a14ae5962a2b9256ac37b15a92e1e1e88bd50232009c046844715ce028c23a85af0556084c1424b7980f62a925bbc10315592da646b8a38948f15145234b63891a1872450c44d11412d6e36b83168ad311741eb8a410ad120a603e8828968712a41fa4b2987b62f0a582cb050599159e0af84ca8ac3159c1e185609637023406d4b1586f2010c5a14a8987ba2a22583c22917d517a62e585e89283165c2e585e68dc325043704af38376155450e4af185ca179a577c5910a422b4615185b89587163c29185b8955306dc0e94aa38b3609da550c5af05092a1632a82b3147929c608a8286916707b40d74035806a1aca156c43d116629c402942878bea11ca01bc5a9055900d601a8037050d1716198836a855b0ab42e24a77855a16a41424a7387c22232533c30f08e91aa635486708d271a4c0e94a5186f20dec23b47318e62007a521c6471479287e159864f14ed03f609780fd1596017400983b700e11bb630a813d092d19f633e86ec93af0c241b640cb8246039403586790cda1a040278003019527160108b76933f080455a45f78bee162a4c1c44702162a8a0d5c27f0355))) (q (q (ReplayFast.packedGroup 6 0x22a044c45d18060ffc04440b181622454104891a8163001c058808b018b134c48a40b1816203b40ed40b19256001c100891516c21b0434784d306b2008c2b589370ae606cc361893902fa074446c8273032902461ea83f480db03b40b14069888204445f9401980460e4a003c935000e077c01680190461001e0038934806b03c4006c0d91235001e47b8019000e24341ed8a10800f0e14572802300a204441ed8c010bc20e141ff8a7f093a2c6412280b10cde1af41c184d10cda1b5433586c50cee19cc355868f122a05442598155084a10c449c893104960d942ae85eb11421104491891b08de1bb41de82cd006a01a4003819304e600345988177030a07fa034c4410dda0d9408883db00ce01b409080c501862ae45108a43012100d60c782f305e2211c18f829f069600d403440b187b629fc1c2845712560ffc2598155127224c42ae88a10161024629b853d072e21c2036c3db047601b40334019926a006413e80f1012109f600c82090116134413e8914826319d404540918032082416780e301d603dc4868915121224ac01681df17be02344508b2101220b2c26c84df0262162c2108b7e84db0bfc05442258cda1b5418b42038cda30320c3c44d12b1006600c891b11ee008c1b980d9009e1c5433683ff0daa2ca411d892b093a12dc27a893881b303940798909183a24aa00cc91b0032036449a4019803224d2036c49d0405006600c88f7121a008c1c186bd0dae1ae4100806d01161af436b823b093a0f6c08783590d7219dc0bb8891152901b611d849d07b6043c1ac867702ee09a40c389390aba17d40368661080a0c6433288510a5e14a45ba4187847612742b684a7126e24c40ba83ef088222044914177843e088c112806b02422cc40bb4019803223dc0c382010046013c33686d5122a08ec0c6849d121a043c1ac823d0fb609b41128a20830f00640c3424191f6242a0c3c90d0402061c54c41db825a24220c3c359048224dc138826d03b6089459888c3097e29d200cc02306e60134040810f111a0f4c47b8019009e1c5433683ff0daa0fd424e8b1914c1006610083c1076e0f4c0968a95021e0a1c49b822903662bec00c800f030a061c16382c116621a2a143c10f1212181c1fa856d093a0a1c49c46078daa1b4c33686bb0d9e213c24e84bf097624e43038930911b22345268a6186e62b9438a4a4d8046013c33686d50cd61b141b9871514c223dc49b823b02ea29344914a6186e61c541ff804d14f60202446ca8f111a013454c8080911b08040268081021e0d6401188f707b624dc0ba8545045206cc4918afb030a061c44682c10d722cc41c083ff14c12a3e0268081151e2a660968a95921203b44954a8f809a02041ac810f09a2080447b8a8f0d7219dc2b6893911b2157425f85f500da101404e8661063205dc428812109ee2ec44914a8f80460e041ff8a7b8aba29d62b689388c0f0f9c21f81290c0d29860068281140a29d418c8475058e0ef42c58a6103f129d600682810bde0bfc2c581f714c3023c00780a2949b10941254a19852a08b4137866786661592118c6750ccd08b611682309427041444f4a11896a29fa118c231052927ce59489f194f62fea4e8c383070213441ff89d093a728e42aa8b3c93a300b410b827f02362daa4e1c0f101e624624e0ca2104d526fe1068890934f28f42e185a708e9267e308898d84522b024c3c2f9014122464ac83c9112125961138ac48de31bc40d9427d83be09f24a2c35b04d11bc61198aaf0de208342ed89868be717cc369425180fa09443874717844e3062388c4f9073602f42af8a5f083a162430e46c38452083413444f789ee2dd2345cb7312ca028a096c959078a04b206cc1df01b10e4e02883db007219ac53f83850d8a0e4a33ac4d1164118662238091026304440168447168e0234098425186b209420d5c4fd0a6d04ce10b81aa81ff04cc07f82c515bd08f611e817a894b2c4452642418452090211ec0af02f108561f584f9047a02f410a8a2088e7008c602427d8302082c5894251842e09c2120c20d04d908f61f584f914ea14ec05e80430b7e0a5410ac2310c261582101c12102ed05d61f584f9148d052e1008c08827f07240e2410b888e042c2394087810e245a07ec4a502e9021e61380fd010e04fc0a580230af2094433786bd166e0ffc2008203040a067c4e6855d13a5080e2008155040624c20a5c0fd010e309c4cf857907e60dfc1c283ff0802080c0a5803f042a29840aa82411419052e49889510295080e49581d98e2e24e209fcae7027e021c07e85770c32273c10283850802284438b8155142504fe07e813f0aee284c1eb84a3133e29fa09fc0fd010e15dc30c8717151a284438889a6810f03f4011813f010e08140ec857113a1076610289ab096a067c100804d07e608f42a28abb112204844c680e5009e19c4345825302b104fe0438201027e2ad42b889c0827f03f40438201040e04fc01181d90daa15c45a1827d0d8619d402780e301ca2ad41018a1484fb008c1c184d1156a1bbc4f941d9840e0804011866d0d76013c5fd838301ca13440c0802d0dde06c40d689ed133209f40ec8ae8810f03f42b88087138215e44e18ae3137a05561eb814b894629fa043c0fd0ae212d453f8937009a021c4a2413f81fa04fc0a582051531052e50c80fd0046) (ReplayFast.packedGroup 6 0x8d6196884b07f2015404e817102be0a4c049809902ce05b41558181162a0bb45f38b51093e230411a81c9133e0bbc4b4865f12d5127e5a881f1137e0bbc49e896912d6252409484150fe90bbe4a780ef13de03bc49d849f12c50bb6141889f078a1774227869f133e162c0d181cd16e9015604e817102be0a4c049809902ce0604026891b05da1cbc58a80d100aa03dc075894b113e0f1434f861f133d034645080d1168a2f9a02ac09d02e2057c14982ed00aa249a068c8a112bd015604e815f02ce246c17682bb067e09cc42282ef00aa1a9400180230cfe24740688905171a227a422c16d02be059c397818104021a7c44f8be711820724391899e8d3f0f141e4899f03921a7a397c32d10950bb648d809d02e2057c149828302ce05b4196818108f20fe40fa884b10b203ac07b82830126026458a872f1392187c43d82ed106e1fec23f88448c3f0a0c0d1861e8e5f267c1e2889f133a197e20a872e8c3f073430f85dd113e240a30fcbe7113e2dd45b741f5865a28c42ed865f10962b540f881f50c3e267a1fcc16702be0cb41fc884a90b3216442d886f090221d242dc47f08fa21ca42cc85b10b211ec42e49c98baa1802115c03d045601ba149cab1052617545f349c18126026404e899f0e621cb452884250e5d115622b87e308aa1f8222bc7eb105a115c41b461f8026073406e83c1089a158c30f49bf807a01ba1fcc09901262c54211858907f2227c5f3465f865a0a9c30f884b030a197c58149b5834e2d9a4d5c2ab052a07040de899f81322eaa2c8c1c10b2119e60128c048587049c21d83db096219e437382c300d5266625880f3075d003e0078b5292af0f6c35c86bd0cee1b1436b8bb1049611f41fa494184522bea0cec19d10fd16460de801e8803164428e85b8875f10041d78a80848706fc121454780620604592820b11820ef42a384db03de162c2da81b092170ef45ed48fb8566269a46cc9a5024e25da46ac37906ee0ea2452c5191149228e29185170a3a228a294c52914c51c8637e87209187063c4e741e3851e0a240f148bf82062b1a0cac3db032922b65d88bc7012122ae33688d4915303940b1866b09d1225e44086b5879229ca267c63b05ae0d2435a8940857f133c15f487f85522a8243ec59514b21c4a43dc87b115221f424088ac90f7225c43d847b10fd225e23e847f115522365a18bc7170921c625d88708d230234348441388922e5209ec13d08251c562a2871487f70a8c56140b7816e0fea35fc3c91751175e2eb83ca895b048c2568401087a2be435f8c250db9213633686d517f910fe097807d10990f96094843f09460f92442c447005e102c5588a4b02c22ada438c44117d9213e03f810d004e2d3a412c07f1049211e23e89ee8d530f6c35443e781da0f9c0918af10cd62f340008003167120f603d8086842b0e8c10a4825821a2d2a403c21f159d200e552803b046608bc4e047ff954a08fc5ec40bd817a2d923edc3d515011c561068c068423084457e46ed89be029a2bac9ff140615d44ec46d9814a028224fc43d093e04a41f246c986121b0e17c81fc86730ce411b46c1840a2732302c25b055e1812228c40b14cd0b2622882c88d5702345be426d84da2faa354c4a307ea1b2454b468f889a284a207c40f0dfd1a2e0908bd08ce7021c041466f88822b5a30cc66b09e918561f7899e8c0f12f459d44cd838e133428445f782462ec2136c11b011a09b441e43e587ca10545af824a8bdf0acc2d286590b8517362208b5d14d61ab22a6c377079a2f8a15ec5cd057913d6076804e805300a45ee44df8b4e170a26cc803049e1ffa259c333065a177a1f6c03f07da0e7a253c3ef15b511be28b8523100d01e603c845d879e225a1d7c3af0d7d108609180e51816107636a8bf90da506560ca86d31651065633b867f03290d061078bd4862f00bc00f42cb8db22d0a164c08d059222fa0bec14312c904c633286610b7e185414a40d98b66162a006c90d09c603641cb83df001a23ac495817d17861b54336804f004200d658f8914801b2bdc27088eb062e1b543368035122a0084104800d009d00d601a805281b3036448f88eb059624aa06cc39707be23ac48f8023026224541a082091236046c06c8bf50ada30042fa893886830f7c5084131923e008c1ef802d03be04c448d834113a104c6078813084d3089c13443e3844e26fa1e9c38f152109a6017811b161e102c57b83cd09ae13742988a0504d211d41838287011e02a2099c1df09c204ca1d5cb0f15ee13841d542f3804e0bca1cbc56b1269049625481248727023445f41d38546074a1c1c0eb03e5049621f812501ca011c1f18825009e002433586cf0d52153c24341f3804207ca1a5c54d072108961128050863302cc21042f384362e5a178c3f1176d0b364b380e712ad0b2e4f88bfe8583122c20e42878bde17da13ec20d03f10906202808f0145076e12080f301ca240a0bbc17701d603dc4d14177933203b44f6408b800e022c0bb81da8463044430c41dd977a03820edc02300a219bc35e8b611229075e2b9893883a307740eb8294832b048c5438884832703c448d417d921a03cc495408b800e022c0bbcb07016315ac49b408b91ee001c058808b02ee2d8410486bd136a1b5c6054177804626ac4e480f10406013a045c00701622454269890d01b2)) (q (ReplayFast.packedGroup 6 0x88a0eec1dd1235069e3a4801e833306643f0419b8e4215ea0a4c52d006d036e06d803d013a05241b6817102da059c3f080a508c5066621887e882932a6c5bd40db85560664071884b0662036c02a809d0556069c58d81490dc211c4485819a832f065c48d80f501de262a0cbc91b1376039c4d1414981c60bb402a803d034e0db406d8149032e02640fd8062832f084c1aa41838506024c04c899f03060f141e38a51032d0d5653b865a85db0aac5508ac905562a842d780550c02174457f41f581c607d422b423581d6256a115c90311ce03ac48c41e9923603dc0778942834f01540a480db10960cc40b68355034e02940718b1b013a08d424a8a51059a07a411582ed0732295c2c485d307d2107a1ccc82d06a710c442042ed85da0b7440c843110390bb622c89f5132a18d4064881c83d31254052881b106a20e417684970896295c41b82dd03d10bb615583c307d211dc2c28a9f05090b361db83bb092d08d60718b1b046a27bc2ff8a0f10360b7441b4235827e288c2c285890bfa08d440d882b0fee20dc064845b05ba265211ac22b08fe210c218882e84571fcc0f3c4310ff104fe240813f0ffa11ec3fa41ab929627ba0d3c0e3013a242c155847103372a7c550413f88fa11fc41940db865e212a022c32f0392212a01ec03d012e036c052819b027e01120cdca2d012e00f404e87e0827f10c412d803d012e28b43f140db8556079a022cb7b02da1fa201ec0450336038c0d38055013a0aac0498b1b01c2057c06d83c1078a0eec226844f15ba288c111803d136a0e8457a83a6808b066c0d580e3008a04fc11a816d04560e6209fc19b0356069c02282cd06a205b404c809311aa0aac42589ab027e09aa0fdc3bd03f50a4e07880eb130908d604c805a83cf0d94063419b83ce0aac11a8b6703361384149805503560fe2149c1ab034e09ac19782ed0749079e0d580e300aa0274155826703be21fc0cc809908e2016c0f38a20846b06ac11a853714ee2c4c052817f06a508d60d58235145a09aa0d5c0e3034e0274155826504c22dec0b88351175a0f24149847115ee0eb454281aa87930d440d38b4b113a29dc1d681ab874a06ac425429385562eb402a8045034e2dec1a8815f06ca0a4c13080a50792127c23780ef093625b2237c2ab129a11bc14a449f834e01144b3849b909611be29b822309fa0ddc1d243c996f601540af8293079203dc07688fe87932dec02a815f0526246407589028527038c58d420b877e0f14528833308dd069e04e82ab034e16bc04b820b033211c2115c85504ca2f52105c1a70b66082c04b80930b52011402a822b02da099c132825f0a7a273c149839901c20f240fd429390be21a40c688648457069c2d9809d041602641c580970b52011402a8b7b06a2057c4258b1b04560ea414987de8753288429e4293939e0ea40128929120e03bc602897c84b705c45bd420b8506069e155828516f605b41b280a509360d4404980990416095c12d884b02fe07240d681830526069a105c2ab050a0154105449b83be14f429d81a3046a09aa240c839106212043fb420b84162b32237c49b09890b3623782cd129911be237899701e22622237c0eb01ca26ca1fec91b0bc627ea1ccc3991366265c07489ea87330e644c480ef13710fe612f8acc8753266c4fc80ef13d10e6607a80e713410116287803700890bbe42f87490a32088c435429386ee13920eec86d10ce0b6c432404580aa0774022825f04ca2b320d0c1a10a46145c43041a190c6146443b40db8662036a0cbc3fd0bbe162a0a4c333109501160a481dd034209ac0cb81a309f601120a4c045034208d423740458342011411a814905dd08d619781cb1095052602281a10a1e0aac0a488090a3220fa0a4c22d1491036e06d814883cf0cc41a88b1b0dc1011602a81dd008a2b320ccc171018d01160d0819703ba143c155819903461f2444782ef0446267c1cc85090a1601142a083f3143106865bd81dd0342099c0cb82ab06a228cc41d419783ba01540f3825b04c2065c0fb40b589a2147405a41e783ba00b433a81dd83ba079c42541e98c4627d20f3c2ab0a1e07a419982ab050a160c53b8b670a1e0bbc284850707d626320eec2ab0126026453b8b6700aa079c2c8822305dd036e0ee80da8447071c11a41e7803a0f1c0f3825b03fd079e17781cb078e073e00e81fe816b1da428f87c880ab0aac196805516ce0a1453b8099012e16044258be7030a0bb4149850f03ce088c1d483bf002e0ee41e283c7113e07e42b3815f04ca098405a81cf029a129c2c343a9830a024c04c899f0b220734177c8a3114e229446d41e78a1e0aac176809714ee2d9c04e836702be227c0f383c50776267c57a81cd0752144a149c32d00aa0aac142884b0b0206141768be7012e024c04c829306ce05b40af8acb113e0f141e4899f039208740fc42ed85560de4020899e85270cb41558055050a16045f38a7716ce0a4c45080c68527212c0c28223012e024c04c8b7b02da057c44f89bf078a267c2c881cd0a6e24bc49086a911e908d60e6899e816b061401e80b483eb116c22c882a81a3165c2ad84f280ab025c1b0872f05560cb402a83670302082c11188c105da2f9a02ac18102e2057c0b3809901260a0c02a80d107f207d411a885902ce05b45a8897081a30cb40688b151095) (ReplayFast.packedGroup 6 0x189c39b447f86fa0de43ce8a630ebd11c6244841a88df1f3c28e87c688c7173c56a445d803a00445298a250351116e3bb86330ef111663d785230ec1115e13283f088ab12bc25b89b688970f1c1e282b309660daa218c4310f8218cc3e144378ea618cc3a844318c7218fc3ea44058f5218e43d844038efe18c43c242138802084c3d044018c8218ec3ea43f98c821f021fbc93907e31ccc319873487931ebc21587a687871cf421b87ae878319dc36289d28767145c28c87688387070c28643b1860207f21cfc7650a461f221cdc12112a90e660118381070a1ae412488d287270ddc1bc83a50e550d963d4842508660d563d38a510e790a261f88ae0845308a4144435387de157a14bc62f052e0d2435986af0d361c6c13b857d0c150d3e263835b0dc1004e113801286970e8c1cd43358b9e168c32385fa864f06342cb852115de1c2c38286eb0dca13542bf86cc84eb0a84200870705f5091e19f825509b1062e2cd818b04ea2e9c123419984ea066451342798d3209e2160c63b04aa0d220c2c0bb0581035606a833503090676187819c86330abc130836685f70c841a44247848e2aa214dc29b15450bbe00d801101410bb6153830306d1030e06180368397157c0e5856485bb1334284837d003d01ae21d83db009212c416183b50aa2153c035867d090d0b1e60e891a857f138437742b9840e246a145cb07010d09f6114827c85131514557827d14622c12016caf7005a136a141c58b162e13da136ca0508062bac5f7426b851a0a240a6425b805e0f34205826c846b0cbc0ff422f85fa07f2111c5ad0821084e319879e83a7174c55941bb836e09340e9406f8376156c50e401380fa1a9c097801300dd07ee2208a7080cf0f6c0338bc7165107de1ed8c0517fa00045ab41f5894210ec2b4409187de1ae435a809083d3086409f41e78c9e186a048c6b90d7a220436b849d01210216043808483bb15241638210805b023c016811b04fe101405440438086140c1cf41d1895629f20e4c3f3100501ce039803b04d608bc0e841c5865a195c17d836a83830acc2e041bd8566196426f41b5844e021a0d5c5a7057106861828c1483331bac34e418586022ee20c1c41507660ec425181830dd222220c1c41507621b2c1a5417f86ca181a0a8c465082105260b28070827f01ec14540f9853a21f206dc6b700160e8c1cd83bd0a860e1c1c483f7162d03462ef8ad4818f11341c94099865e097c1b740938666187202dc37706fa13aa01ec3330c9e0dba01bc09d006e0c0c17a82ab007a16a42e1834f0132212c04980d080ab021c4ec403d80b603e406d803d00aa00dc15580c706b2277a06dc05502e2131a01eca2d006e0c14183803c81a3036c0c281c903ed016e5168055006e0c0c1828307027e05c404c827f00b6034401e8150827f03e45168055006e0c0c1828307013209fc02d813f02920546360896e8293131c01e413f898e034207cc03705560d7406340db830a23240fe40d1901e2044218880c80ab096c01b8305060e0274238403d83ea115201bc03d0556036c147836702e205b401b81bd0382270201bc2ab007a036c147836702ce057c0b6817106d2015404e803701a216bc550864b02fe02640498b1b01f2246c0a48183027e05445288043003d060e4c880ef01d6277442a895c8293246c58d82cd10ae01a40f48235033103e6147836702be059c0bf83690caa192c0b6817101f2052400f8041039a15840a88183092a0b3420f80690b1218020c1cb1b030611741d2853b15cd060e0d5890b03fd054623c8319027d0526393824d0e4903e614781c90e62071439684310e65034601b82ab007a036c147836702ce057c0b6817100aa027423880d114ee287c58d80f90292060c0fa8150830705fc0e4818282a3054416e899501921fc412687ee82a32004126881282930aac01e80db051e0d9c0bf816702e20274238816d00aa246c16e8183008a07342b081f51042204c2ab89e081f30aac01e80db051e0d9c02a815f02ce05c404e8471006e05b440f80f908ae052207cc2ab007a036c147836701a229dc0bf816d01f2202a0a4c19901921fea07cc09301320aac01e80db051e0d9c0b68735003e0934022881681a3034407c82ab007a036c147836702da015440e82ab007a036c147836702da05c402a8431103503e606882ab007a036c147836702e200dc1b4862102be05b40d0845b0b320b740a487190d0a054407c80c903ce1fda0d0c2ab007a036c147836702da05c441b80d1007a0aac06d828f06ce05b41a941999636263a068c2ab007a036c147836702da027441682ab007a036c147836702ce05c404e847102da20ac01b82ab007a036c147836702ce057c02a809d08b2034444388bb01920b7458d899481a300dc22c82ab007a036c14783690c420d9c0af8055013a163c06881990a36068416e891a834302743c58223117106660b6862108b2163c56887050dca20640a4c2dd0bd1034643c888b064e032416e85cb057e17a201bc037007a036c155828f06ce05b40b38171013a06643f1403783420aac01e80db051e0da41b3816702da06d402a809d14ee287c32a818902fe00dc0fd8183008a07740a487eb0fba1fb43f280d10fcd077629c8bad03b907ee0bf81cd03050686155803d01b60a3c1b381670a1e00dc17781a111aa)))) (q (q (q (ReplayFast.packedGroup 6 0x11a405f80711272168c1be837706f60a1c56a83350baa100c0c789c705a21e34318879082cf02fc0b387830f6206a4536876a83530ddc4624167818601c205fc0710106017c49c80bf06fa0ddc23481670a561efc32187c882cf052432287be817f01c449c80bf0c761f2a05fc93900e20524200407180ba24e41be8377017e01c427583710b561202038c05d0f3602fc041805f00ba24e41bb80710426272c0d4875f031e06343bd81670edd06a602e828d03d901c61e3837d003a0dec23487990c5a18fc3d1879f0b460cd44288070817f017c00e8011017e06a40dd8311062606c20d4c1a90377017405f8939042606ec05281bc837700740088a53116506a6041805f00ba24e423487990c5a18fc3d183350f3d02fe041805f00ba24e405f81a908d216ac2fd87990b9e18b43d141a980ba24e41be83770426169424084e4817f017c05f8313042e017449c8377090215d205fc05f00ba0f1c05f81a905fa08420d4c939003a00440d48a25042502fe1e383010421020e02f8083078e01740dd80bf0f4106ee02e8377041606ec1b8879b13fe144428f847e83770ddc49c820b13960ff402e81bb02921e6c146875f031e0634130428d8a661e4a130c76f061a1dea105c9390bc20174109893906ee0ff42f083c7003a082c117c30d045d082e02e8377003a00440de8575042e11740d841bd9272007400884810f2614cc0d740838186020a0ddc9390bc206b602e821283230dec1bc8470818718ec49c4083878e020c02f80bf8bfe0c4c00e83b08107020c20089388107017c04180bf02be030c0b3c30d14ed030e0af80c30f0605243e58377118a1daa0b2c5a7082105261be83770291057e1be837702be16941a384e482bf007400880a5035e030e53687b0817f020c1bb801d00221dcc05f80c3036206b452981df04a62762061c01d0022289405281a8817f017c1be8377018602fc0a4c5a509d5030e1e3801d045e29da05fc0830f961dcc1bb87830322272a041c05f078e00742ff85a30bf21754038c31303f9017e02e89390e8e017c0388751010618f431887530eaa168c2e785f88107020c3a28071014a1d42041c74f0022006c13980a100e21d4402e874712721c7431d875280e3017c02e8747127218dc321862b0ea61d3c3aa8be90b5a1d2c21a8739098e1d3c0b7872280bf01743a3893900be19043a8405f80ba1d1c49c805f0c8a1d3a02fc05d0e8e017c38e873908ca1d2c1e283b906f60de44d3828d083e10a43a6405f92720f141dc801100361d4c23a86370ea206ac36c405d80be06ec038816b00360174199801102e2020c24d8368810706ec038816b00360f140b280dd00be017451883c7003a07fc0dd807102d6006c1e2816501ba017c02e8a31078e007412b81fc80bb06ec038816b077200440b9805d029205c40b2805f12720f141bb837b002e006c1bc80c30bfe12ec47d841b017e082c49c83c7077e1594302808306be1292061c1bb00e205ac00d801102e2017c49c837701860ff43ec8627014606f43ea40c382d60ee40b983c508ea06f41f8407180e2057c061805f12720ddc2ff83fd0f8618b43ec407183760444038415f837601c40b4816700be24e421885ff08d6057c3e08743086a1eda0afc63f0e65030e0dd805f066a0acc1dc807102d224e41e2837709be11b41fe873480e3017c0dd893906ee004400d820b05ee01c415380c316e22c1c1b4407192720ddc10581bb00be004400d80a1015208d415885ad0bf6173c02f82f706d20efc4c6405f837609841e3801d0d860bbc0dd805f069a0d6449c83c50022005c1df801b06f20284054823502da05c40af81ab182601c42498be501050bbe1e3801d05e909861818309061608d649c8011003602840548171035610c20ddc23512720f1c1bb801d04160bdc0dd82b304c106ee49c837704160f1c11a801d04fa24e41bb820b05ee0efc1e381bb046a0e7c1bc836b051a0bbc12b85650b9e17ec2d583a507510c1e1838a4484c309f41b541bb837602940dd82a7046a0f1c00e826107ed06ee49c81bb046a115c17742f7878e0efc197866685df24e41bb820b046a06ce00e81b284c3099425741bb83760acc008801b0dd9082e2b68a00837706ac15981bb078a0ee4130846d02360dac2e2820a84c306ec159849f12720ddc1b5833308aa131c3e186250f8906ee0dd82ef078a006c1b080dc83770bbc11a839f0a1e24e41be837700220dec00d80a903560bdc20681bb0c6618943c087d706662144265831b04c2085c3b484eb118a1f220ddc93906fa0ddc1bd87830faa0a7431385950fb20ccc42884cb06360b3c1308257042e09dc3b5845b09d61a743e58695031e06ea17bc23500c624e41778011003602a40d58437069e10c2031c3b9002201741328062846b004400d836d0966275c18182f7046a2c241b74235878e007411a44b3878e0074259836f065e07e2259c36d054e0ac41e3801d0022006c4c381fc80bf0ee4008805e873f24e41bb857313fd02d605a839e895f02640fc449f878e0074364449b854e02820a4c017077e05cc0a442f585ea07f224ac37706f20e9202fc06302d2017a244c2131271121e064899289031e4c2968212868f14b43d840a78022006c0534345856e28f20a8c5ad02a10d0e1a189d5068e26ba1a1c343068a26b2041c0830e66) (ReplayFast.packedGroup 6 0x1c0c38d832b0eea0e4c12f839302e6021205fc6210ec20a8c291837d06f6095405f87b10b5619243d9832501a21c3433483490b1617ac16785ab01b21df402d89c90ee20b4c3c440d9859e16ac16889c90f1103462dc859302a21e9205fc33f054616dc1be837b0bc20fec32e87050e1a1a6433480d10f12176c42880d90b621df43d282e3017d0576213843506a902d6287837d06f216ac0ae80b4833f168c231415f82c206a40af416b85a2246a0a8c37706f6054205ac37d06f605ac05a81990b56293a0ccc37d06f2059c282419195ce27920c7c6f50aa614520c5c37706f616d4208405b8346016a0b8c023047105ae1d987670a461f3a0b3c3c70022005c1df801b06f2072c16e855e82bb298c0b340d986fa0dec06c40b99236067c05c815c82cf11bc28885170f91016e2d9805a81fb14bc07e416586fa0de40e1415f82ca1d040af873e82cb05940af842d0f6d05963dd84330f6905861e2837b077e0de420d841f0176125a0afc429084a1d0a07ec37d06ee169427240e98ac6155450b40e3807a18843d787890efa0b6407c40e18546075452d83fa81a30a7c18f82d705810326287803d0c420df41bc8a290a96066c30440c3863e0b5c1a440bf8b4209da053c4b903f502961ee80fc8147009c5c9404387d6010a01ec5e1007902861f5871081070ef435f407781d212b2038c4b90b99018e1be83790a5100f649c863300c600f4399807700e201761e3801d00b901de01e807100c6097c3994063807a24e405f8029010a0fc202ec26503f100f603882b3017e02841be8379007a112c1b5828f06660cb417b8ad5014a1e143c8850d0b1a169416c87b314da018a01ec071056602fc05083c7003a0b3c02e88d514da149c29680a50b8616342c08063066600f413e81e680c71db43e987cd0f0a0a640c7819880bb02843d98071056602fc01e805d022e018a02ec0bf00e20b3c159803d014e1cac05f8071056600f40518083078a0ee400b83bf013202041328077091a0174261858108ea07040d0850f0ee21dd43b0877d0532062a053c2670e55028e49c8405017e01c415989390142032401e8333078e0f141bd83bf06f2028c2e384770b86149c2c080930c36124c2b180af0459028e03882b309be02fc49c80a101920ccc1b580110036029c06183050145030e31c877e814f09cc0534071891201c4061877b0b3624e43c988d514da14b428785270ebe1e6c3ce8299031e06e426486030ade13ca061c0a5091102fe03880c3127202fc31c8798817f030c03880bf010602843d181910f2e057c3ca84290e75030e05f80c302d6020c00d801102e2028a061c0bf01420f141bd83bf06f20344148833306620cb4061834d0f8a1e443ae84970b52108c3c287bd05b2211a068c0d1017e0acc1b483c7003a03840fe82f9078e007417a823481c3034405f82b306d20c24176823481a324e405080c906a202fc15980d117e2079a068c3c70366095c0e789390142032405f8377077e0de419b8a47080a149c1d340c98c721f1205fc0bf0c6624e205fc93900e21e7c0648430814324e405080be819305cc39940c3878e0f1419680d0817f189c31287d4814324e405080bf0106032405280e10f0616842e385ef01861ec2070c6251271030e53685270185032631287b8818724e431287cb0f061dac3e88299031e154c28a82790ded02fe312862d0f85028603889390c4a1e82038c33f1272084c06180710f6214b446a4071818624e43e5807101061ee42ce87b111aa29b428785270ed602943e8829f04aa06e43c184c9031e180a041c011003606ac26f8a7906ee0dec233816480bf1a1c34b405d867a2d8a014c05d0052017c0718011003602a40d580a080e318ec32287c280bb0294014c05d1272084c03881b1035a017c02e89390052020c2ff40298b5e118c00d80e3078a03841e3801d002200a43d187870c521e6423280a3017e0aac3cc80e307720a1456383770192057c149895301ce251a0afc16f0e5103261bb899312c20324072875702c226ba014c5af08c6006c07183c501c20ee41bb80110c56059c3c8846505aa028c15580831326057c14280290eb906c602f80e300ba24e4008801b06f202a40508c1303621194320879708561e620d8c05f01c6004400d80a9035316b41bb837b0821057e16a848680e3017c071805d1272004400d879f035201c423280a91272017c02e879f035211940d680e30022006c0af80a2835b16bc2ea82ff0bf5057e15585af0352038c1e283b906ee006c070878f05aa020c142899301921d6c014c161068626bc01480e512c1020e1e3801d017d01c61bb837b044617fc02f83c7003a01c42ea8083017f0c3c0fe408381c6004400d80a880e3017c0718011003617e42d780a880bf01c449c8641017e01c4041805f1272057c23481a98c8a1f020afc1ad017f06a4038808300be24e405f8469066a191431787c4817f02fc038815f127106a60388939035202fc0afc63b02bd02fe041805f017e06c408d8a76836302fc038808300be24e40d881ad08d216bc52e816683630f1c00e822e835b06b449c40bf80ba24e405f8213017e01c4041805f127211a432283f882cf059c3e2862b0f81059e32186310fad02fe0b380bf00be020c234807112720d1432287628353020c1be837b050d02fe0b3805f0106)) (q (ReplayFast.packedGroup 6 0x443d2803700221e941b280170052188432c864d0ca61e4c3d987b1064a0074276876104aa05442928198803b005c01486530f6219343d985c90cb21e4c19283c706ee0efc3d5805913fe0074031876104aa03243ba85650aae280202cc50f0a2206643d6403782ba1eba00dc12700d5004600d8011002e00a41bb837915aa27dc02c87a7082a27f425c803680b3005c014837b077e0de420d841f0176183c55c401b8b62169c00d401d8f66005c1e38377077e1eb42af85531401006e008801700520ddc1bd837913ee1ebc3d5851d13fe0074038841b073a27f2008c017005218841bb837b0352006c208818b0b4e1ec43d787ab0efa147407c89ff05d60b8c174801d0e921e4c3b882f7072605a400882650612016418c85f0807b2424495890d032a23da00bc495002d00de1e283bf0c1e124200ec53d02ca14d200dc37706f6118200bc0370f5200f43c986451272016c33086630b460df400e801106f6005c00d85ed0b1617542f5878902d61df448d82d5034e025c0af405b80ba00f401b87a90f26191449c805b0cca1ec41be837706f601bc07e85a509ca05243b088510a1e14940c4829f0f121eb406181b90d261aca037c05d00b600f401b87a90f26191449c86650f620df400e801106f60de43d5859701321d8414f851f00de02743d68a2b0eea0c84267878910a216a42dd8166813b1eac3b0851f07260f1c1df84ef099206e429c8603031a1dc412c80e90ee9026602d805d007a00dc3d487930c8a24e4332839300c61eb4288806f04ba1dd457985550dea1bec2bd406f86fa0dec1bc808713ca276c4bd85bb0b161aa430789e280bb016c01e80370f521e4c32289390cca0df41bd824504aa093c3b087750676021c121860d0b16169c1b287a480b700f43c980370f52191449c86470f5e0a841be801d00220dec00b801b08c617b42d585af016a1eac3be87130e0a1c3434c86690b3e1dc40b5878903e21dd4127827502a60b843ac80d5034d00f601b87a9007a01bc32584631272168c31f87ae807b0e4c01e825f00b900f602d87b1007a01bc1bd83790132184420d40998f6200f403780990eea193c3d7837906fa28ac3d68517013a06fc29d8190813b021c60740998f6200f4037864f006e1ea41e187b1007a01bc32787af01321d8422c824d036e038202ec05d0725016e3d8803d00de193c01b805a81330e4c133816d010901be01b87b30f5205843d3847b078a0efc2488393085a12d439e816d1379016e1e487a8806f026405f87af00b601bc15082a5053a1e4c39e877d013a00dc3d280b3084e1e9a037c7af0f66189c49c80e3072601bc3c9826702e6195c15787b10b1e17242dc87030e0a1c6c372832b0eea0cbc1b382cf0bcd01be3d787b30c4e24e4071833f0cba0344381870d0dea1a8c33480d9031e1e242ea806f03361df2037c18f0f12175416787b3078e00740088017077e006c17082df034e1dc423481f1161615943ba87ab02ca01bc3d6419b86fa0dec2d7858a831f0b44169877d033a1dc206cc3250c4e0d2412782530eea1dc40f882bd0f11016e04c80bf0f5e038c06c86210c9219443d887930b1e0a842dc87050e1a1a64334818f00b60aa415a877d0e7a0b8c14d418f87260914131825d0ee21dd417282fa81c70df41bc850f0a2e298c3d6405b813202fc3d780d90ca21e4c1e3837d077e0de4071805b14c622643d681bf0a2e158c3ba824f0aaa279a02dc099017e1ebc06c86490f6219443c9858f0542188428785b90e0a1a640c7805b0ee2094c48b405b80b6224c3be418f8f5e163c150850f0b721c2c37e818e81c702fc3d7809901b219443c982a10c921ec42c7862103361e940cf850f0b721c2c37e818f017e1ebc04c80d90c921ec42c786510f260a84310850f0b721c34334837d06f616c442887890186094c3b8805b01c5067e3d8858f06fa0ddc1bc8a630f5a145c2dc87030e161bd4375819f11361eaa0cfc37906fa298c3d68af3144e1dd40c481e483371cf421a87ae831f0df41bc850f0a6a28ac0b287750a96093c2bd40d9872624e4320879304ce05cc1578a54817f02fc3d9864d007a067c3d840bf81320adc05f87b10ca628f205fc09900c61eb42a9849d007a18942e480fd0cb21eac3c98597064a233438f86d10dca289c2f385e5004a0b9c1d740998ec202fc3d780990f6200f431086590c9a1e4c3d98255064a03640cc81518f5a154c28c819b1199036605f87af01321ec401e86590f2619343d983250b921d8412a829f0c42036416086af0e360cac30487750aa603243d640d98ec202643d880bf0f5e00f432c87930c9a1ecc2e4832501b21df412a849d07260f1c00e8011002e0efc00d8379059e0b941738a770ee2069c0d180590a7203242b287750aae25d44578a0881b30a7c2cd82e30d620b0204cc0bf0f5e0e4c1e3801d0ca624e40cf87b30c5e1e4c0b982b3013207140ff40bf8ec20e4c00e80110b6e148c05f853d0f5603643d881511272190431387930f6605cc199830702cf1df40d788c282a318843248aef0f660664381818f0f5903663d58523093a0de401e863307f61c2c50386fd01b219443c98255064e15ec4f2877107be29fc107897281b31ecc0cc81670f5a154c50b40bf817e24e401e86270f621ecc2d58462817f1d8405f87930cae19443d887b307f6) (ReplayFast.packedGroup 6 0x8a2003c05d122a014401183d51502018c00380bb121a00341b18a110daa08243368bf509d202d205dc05100460f54540892b00a2018c0038013121224d403e8b6d036a24dc60c80d9126102d648482c7125a1c544e140b392b2246a052c0bb1262185449c4051922a014407480a50166008407c40b380422e0c05982091346246c35482c5018e2832052c90d12560294104802112361aa45dd89310daa03fc33680b481f3080c5e640e980a2018c47b892b01a300841ea84ab01fa0fd410082090daa246c3368227112202d627a890880a324d4028890d004202d410480d11706246c60586d30cee2ec409089831211034603180b50412080448f891b04d223da05ac051016a2432028c051071e2a444ff405181f2018c48f80510402082448d83cd022a0d64587802f08162bdc26e84d70a6228141388a4b08ea05bc120828680a300841ea805114fa19ac1e086770d8a2ec4125847d01a203a449840f980c623dc48f8b6d126e15b449c84bf0202242406c866f126103661ea83750946060c2f983f481a319bc49940c580461f6a031c91700ba24540318205003201e205ac0210165018e031891681670f5411240638ae2018c49b40a5804203f2031c91700ba018c48a80b3138a19b436a820500420f54052888314fa12d448681d9126102ce48a820500420f5453e84ab1255018e03188f6814b0f5407c406380c602944ec85450d5215344f140a580ba018c05289cb0042081435480e91239029635485450a9a24c2031c91700ba018c48889c50042081433586770d8a2ec41ea8a7d01d2092c23e892680c701745dd86d50cda271448a405d802223aa007c00f173d01563078b16809b2c7459684e104da0e32025c05512f500a60598b8a802300440148119004e0f445cf8916802300a4008845100ba247a008c0290022012c014811907a22b1c1c780628097009c55588f68023019402e802902320f44026804b158e0e3c008404b923e19bc025893080c70134008c577002101760148855107a0f4447b8571126e151406a86a91261012e47b83e5121100a603181531256018c01c80650052213c486888d00ce0654090804b1746040c01e404b923a2f444804029925600a40258153023a2432014c04b009a0e3c014890d00ba021c08b88f680bb15dc4ef404b80960dfc1c783a700ba018c412807f06e20314413406380ba15dc48b405d926a012e026838f0a1e00a402e804b021a2d5202ec05d00c6012c4958bbb07aa1b4c33b8a39043e2b4c610891480bb018c025891f0d520174498406380c601e604388f680c701341c7850f005223dc03c891e80bb10bc1e783ef02bd012e49b804d071e143c014810d004e0c5403f8b4e8053004401488eb121a017402583d5016a2f0a02ec9b111ed00a601488eb00c60294486805d07aa0dd45ff86d30cee1b1447b804900720654033888d14722cf44d281210ab22e745e740a580c6243450683e112fd018e486892b096223dc456812117a200f202ec063130100a600888eb017600a44ff81e9032100a648680bb00520f3c48f4029896a0f5448f84e103d60ffc4958bc30daa1b7c24288bf121100464758011121a034409f8149121a12d41ea83f50da61b3c06c813f02c22a4402e88f3014a00a44764161896a0f541fa86d30d9e0f4448e88ef014a0fcc480844701b901761f9805c81b3243406c813f0293019401484b5115a048c46c40d981b2215209fc3d10a8a035206cc08500f623da068c011126e0d0418a40bb8292021a008c01111d5018e01c84b1115a22340ca8121142a2f444d4404b8072223450683630da619dc2fb816117610046008893480670e9c413401181760044486891f079e00ac0258033126e15c40b189168097019401e4033879e0f8406c89308023243405d892b0962247c47b8011122e003403d813f126e086c031891b119e24e2008c90d184e12c41ea83f50daa1b4c36286cf06ea0044498843b15122f84019839a80231b7c1f983cf00222ddc484804b090a14fc1ff80d10dfe112458b416382062e7a0b0c68b1345057e06e80d30892057658b86ff081e2d0205dc90d125602ec08ec065022f00e44468067024200f45e88930817724344958117017604720a9c4e311ed054647b8149801a24da08ec4e312f1045e49580bb022e00e4446819500ce04844898bd111f9045e04389788097012c5df40fd87aa074207cc4a314f903a61f783d500a229f4335849d112d0046008828881c700440e940e180222d6206ec011157903660088a3e81ab00445f140d380222e92068c0110795007e008801e819f184426040c9889a2e6a061c56b000d02fe269820902e102ee01287da816b1b4c33b8b688167058c36940938cf6033a03ac43b0942117a01dc23307e601d45528015109215140ff803b14422634378826f0bb6050c3ff80928157086c007811c813b086c08b8a8a80c708cc1f987010132086c5bc803b00f608fc0318b32813301ec0e4409782322e7a039c219046601ec1f9807280df11045eb406b8c220d4a031c7ff04de07845108b990c26130456c405d80220f3c2178abd088a110c5028b1708121bfa02dc011011a0c5a02cc0fb163500de0698005015500a608c8bd5088e0044046802701ba1a440a68b2716b1007600881c7039a007a00bc0110bb2175c30e4011892a))) (q (q (ReplayFast.packedGroup 6 0xd421e802107da139c02486e309fa122c51685e10261006651d8937005e00fc484893111d624340928227001e008400f8915011e151a00bc91f0012005c1f18008802f05f401f805b001f060448d88eb1262014448a40098012005c49b8b4d08a6003c01e40178012005c00c808111d624dc04488f7121a24d41ed857312720d6c38a89090246052c02040198012005c475893711ee02240198019126100ce38a80331211006e10687151282237c15d8129006d005e00b88eb123624dc47b890d011224d42b989390c2a0f6c07b804b1261005e48d801711d624dc04488f7003324d42b984ab177624e436a8a8d02fe1b7c05a8908802f23dc475801712620f6c07d809a802f03dc1ed8931002e2422004c019013a00641e7800907d20e5c1d18323100a135c0698094801323dc0438453169a24344848931032e0b0c091801b0d0200245c7401991d601540368075030e0e5c09988f7121a242448a812307ce00842a88019146e225203ac06d00aa0e5c25580ff02660d642b68909122a24e421e80ed0042083425e86e30bc2024418e86610502183c141406d80aa0e5c099807500da23da03ac3a3005e0414164820d12b22fdc2278b17071101b64988909122a01b4010861880ab0154475891b01ee23dc486856b126a080c01ac1f30069015605083d908a623dc475891b121205dc2b68939002e24c425e83d9002e24c421e856d127212ac1cb805507fe208c104803480ab0e8c24c8055122a04841048040802f1c24094866b0dba0104027807500020b6c00b40a181f622841ec88f711d6246c498809b894203dc11d81f50daa10741ff866d024207cc44f8b8d12290256203815c8123101c2094055805e0e8c1c5838708260154166400d96da0032044c08907de0e8c1a584f90832105c06d855f14be185c5108b170a7102261d182150141021e0158ba0801f0f3c10785451282003c06b850080ff01fc179405989f201642b0405181ee22ac0f9404981da19ac338867f14820222020c0ed055a000c0284039894610540c1837508760ed436386e70722154c241401d922e005601c891f010e23dc0248015010a215400a80491262243447588a91212111c454890909520f5c53f820701650056003804900a600741e88041141615c400a8a1a8083012400e8571000e248c1e88057126d0076498804900a624e43398087000e12fc00e89230082246c08a85f506ba19840bd8179067a08c411b404191d6081c0aa401d897e19cc0438007124602e408a855d0bea0d7405d80911822042c11e817b0b7e2d9402083b7052a02541d0809b003902e605c821d0946203a00ac3eb09f2151400a4091822a12fc1ae8179047a05ec0a7833903c60242024c039123e24ac4988087018a031c47b837300922e2c36a86d3076a19dc29f8c050002201c37940c7810e23dc33c8914818b021c49883d7018a301401188ea818b2ed449f4039807202b60038922807300e402983a3100a02b4613403980a6031447589310ae224dc0568b4909c200e448a40c5894624c205ec6ab1561028606d80a0817712fc2fa8134816b178460f40ad874613e41f580bd0695015e1f5805701b9018e2f18062812313641238090801b28ec00640a5864a0a5a049c4ab075d0246126881480c703dc371405f8cca033c32e40438086305c0208b2e80bb00fc553403987ae00e202cc48f074101460028b80809b008c4cc404b9776049c20e40398042081453e403381da00a2016c4d302e1006627a8bcd1315005e0948092802308fc5c440078032004400b8007126e15ac58f89348033012c008c033003200445dd892a802300640088039002e017400386d50da619b433b86c517622cf409084ef009a017c0168051168e01641dd85dd089e07bc5e984db16e9017e00b8007057e245c029c57712690136032890d00c6223401e868f126100ce019801680632d0c49840198032005c003803111ee2c1c11381510a8e1c3c203808f04fe043c0544019800e005c0188019079a013200cc92b07aa213400c404d91ee245c2b88577126e013449a4051921203b41154019802e01740288019005a246c07b80eb12562214484402d80be014a00cc051002e0174003801911ee077406f890901da00b44954019802e01740038053003223da028c05d00a2018e486805f0326014a02fc2b9122d014602e890d002e23dc02880f301ca242412d892a80a301740298017000e006600c82bf1269006610080070ad62ad449b4017923e017400b806501160e5402e801700ca022c028891700ba0064100800707aa0e642bc820704920ffc49c891b030215140fe88530aba0aec48480cb1219005e02e800700f2022c0258151126e15ac00b893480a3247c49580c500b901361f9804c80972c1c0034033800e0e3c1d5401783be094200aca5f002e157a003c05d122a0f540038577004200545e0803300c60f5401080151782243425580fd07ea082436a866d09ea034448d812d12ed00ce2b58bbb0d521b54369866d0cee1b1427a8a3917622cf412580ad065213c4110805f025500564958015000e143c1e94015800e00cc2b9891f16c2134c04586bd002a029436b81a4806715dc4ec804b0ad62d844ab89370122278a006c07d00190056003850f071e022c1b8807d006500365958aa7027208fc1f9812f002a) (ReplayFast.packedGroup 5 0x240068013121a138c48d80f517a2048447b83db00350086013808d02062e7c1dd8bcf0d2209ac0a680af1766038200dc4b117861b5436d86bb0d1a055c06080a307fe0e0447b800100cd004e495800d0012245c001801f121a001c4758bfb12462594455814312610036004891700060034009819711d62fd449588ab126100360048917001a004e271803c801b002448b800311d6008c495891b1212243421e84b11782018c1ec89390c2a24da005c0c3125a23e44f9890e8013002448b80610006245c004800b0026007a005c009122e018448d8003122e002c475800d0e1e022a006c373011601f451d89151212248c498895104120e0c075866b005a1a8449a8183007624da005c009122e01840048917000623ac005808a8013245c42789170006002400f8917087e02b2004c003122e24ac010801b11d6000c48b892b004200a4004800d126d002648b854b0df200244914029925601f400dc08b11be2374474801b005100860108717003d008603e801f811623aa00dc22b01da03bc47140198d5a04dc25f8611027a0fbc0348111077a072c598815a802f122c247841701061592005c07d152604ec41484bb0222005c1788bcb016e05e4534800b008a02a200bc07d183100161e88113150621c41f780e3000a01c2007c3f3046600fc02c8ac48007000c48b400587a203542a083eb022621c425d8a830106038c20b806e8007247c05680050056000c00b892a800b000c495801f000a2c1c4758233158a01740448935122a2434010840b00322424072804f0cda1b540d28573126224e42a6806f0a82003a002c92b005e001447b83db00322424210890c800b23741ed88e107d60f3400c88df1816048c36a86d30d0219dc5e2854501ba00142a68439019a23a4073801b11c500be4958089126a0f3402b81d6803f000c4958b35016224d200cc1070179005e1e78096801f11041e6848b08da299457b4003922e000c0564009808e0f5449b80391261000e48f800909c6247c00b800f0012000c475805d14de243422981db0956024401f8233145e0484484893500321a240ac8573067e24e451a84a70a0613fc1de854315d62e645e985bd15ea07bc532805e803319b43408c231799000e007800904660174475890d007e28bc0908931121222ac5e6800318061a0c165400f801200fc1198a2f0286016c38a800e802f247c00b8009126e006400f822712ca08340a381450ada0e5c49c8a211289007e00c8a3b11d624c4484890d024a008448a8133072d006651d8019126e12ac22986e1023e23ac048802f044e1be44b28547024205142b683971272242448d89150746)) (q (ReplayFast.packedGroup 4 0x245433b88d70de5004e00888eb08e624aa008c011048a01e2008c00d122e00240098007002e086c00d88f100f608cc03980990021006e00689170012004c00b88d111ed005e46388f8802b09142bc8014801b15c40068009002e245c007c21b17a9003600480170212003401e800f002f15c4009c0070016248a007c4e3122d002e00680090006002c00788eb121a0b3c01886d50cda13a41638908801f23ac006890d12560134001400b801a002448b80030016007c00983e906fe00fc1198a2f001e0eb427388b10236005a009c01f11d6243400986d50cda13a460d8908801700340018917001224ac255800b0036022c47088dd00ee07dc06488de803711e400482cf122e000c1bf803f028208cc517800f075a139c0218417091e06141ab827b117a232c05288b6801724ac00d844d116a284c090800a803723ac01181db0125002e00581f711b900360568009122e01fc48b8a3b0041002648b800d068202b448d80030036002448688eb01e22fd433686d50061006e00d8917000605f400f401b922e00341a0801a8043007c001401b8006245c00f8007122e000c00d892312360a2c4758175122a027c05f89348037246c00188eb013e2fd433686d50012004e49b8baf121900364958013001a002448b801b09c6008200dc003122e) (ReplayFast.packedGroup 3 0x15a0004001891f048a15e449c800d126e014c27c80db00d60072000c00100a60022000c009002a00144868009048a0214008800107b6110460584b50daa19b442a88eb14fe13a410380b3121100160048015000a001c491800d126e0004007800b1271003e54e80a6801715e4004400580120054004800d126e0914000800511d619cc15c83850af20ffc00c8938801300040088065122e0024007800b000e004a005c00f0012245c00080ab0015004e04580ab11c9003e0048917000200340038925001e002a000c92b002600440068937180a2eec00080250da6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17571 : (runProg 6 (evenMask 217) (s17571,get4 s17571 0) p17571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h36 h38 h44 h54 h56 h68 h74 h85 h104 h108 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6017 u4 4) u54 54) u68 68) u118 118)
  have u89 := (R (R (R (R Z6018 u4 4) u54 54) u68 68) u118 118)
  have u59 := (R (R (R (R Z6019 u4 4) u54 54) u68 68) u118 118)
  have u123 := (R (R (R (R Z6020 u4 4) u54 54) u68 68) u118 118)
  have u40 := (R (R (R (R (R Z6860 u4 4) u54 54) u68 68) u104 104) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s17571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4787 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z7766 u54 54) u118 118),Z1095,Z1095⟩,(R u44 Z2128 44),(R Z3209 u118 118)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5269 u36 36),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,(R u74 Z1352 74),Z2401,Z3443⟩,⟨⟨Z701,(R (R Z6769 u4 4) u68 68),Z701,Z701⟩,Z1536,Z2633,Z3854⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z7170 u54 54) u118 118),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1734 u36 36) u38 38),(R u121 Z2931 121),Z4460⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4848 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1170 u21 21),(R (R Z2221 u108 108) u123 123),Z3264⟩,⟨⟨(R u74 Z506 74),Z5400,(R u74 Z506 74),(R u74 Z506 74)⟩,(R u27 Z1401 27),(R u40 Z2437 40),Z3575⟩,⟨⟨Z724,(R (R Z6852 u4 4) u68 68),Z724,Z724⟩,(R u27 Z1558 27),Z2662,Z3884⟩,⟨⟨Z924,Z7384,Z924,Z924⟩,Z1817,(R u57 Z2956 57),Z4548⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4901 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1194,(R u101 Z2304 101),(R u56 Z3282 56)⟩,⟨⟨Z565,(R Z5714 u36 36),Z565,Z565⟩,(R u85 Z1475 85),(R (R Z2483 u104 104) u108 108),Z3639⟩,⟨⟨Z764,Z6917,Z764,Z764⟩,Z1620,(R u101 Z2738 101),Z4092⟩,⟨⟨(R u91 Z970 91),(R (R Z7486 u54 54) u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1895 101),(R Z3100 u123 123),Z4664⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5083,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1238,Z2361,(R Z3314 u120 120)⟩,⟨⟨(R Z669 u69 69),(R (R Z6716 u4 4) u68 68),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1512,Z2583,Z3746⟩,⟨⟨Z810,Z6982,Z810,Z810⟩,Z1650,(R Z2854 u120 120),(R Z4276 u36 36)⟩,⟨⟨Z1033,Z7676,Z1033,Z1033⟩,(R u37 Z1971 37),Z3158,(R Z4759 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4796 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,(R (R Z7794 u54 54) u118 118),Z1112,Z1112⟩,Z2160,(R Z3233 u59 59)⟩,⟨⟨Z406,Z5329,Z406,Z406⟩,(R u91 Z1379 91),Z2414,Z3470⟩,⟨⟨Z705,(R (R (R (R Z6776 u4 4) u54 54) u68 68) u118 118),Z705,Z705⟩,Z1540,(R Z2644 u123 123),Z3861⟩,⟨⟨Z883,Z7303,Z883,Z883⟩,Z1761,(R u121 Z2940 121),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4865 u8 8) u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1178 85),(R u44 Z2227 44),Z3270⟩,⟨⟨(R u74 Z510 74),Z5481,(R u74 Z510 74),(R u74 Z510 74)⟩,(R u91 Z1422 91),(R u40 Z2444 40),Z3602⟩,⟨⟨Z739,(R (R Z6870 u4 4) u68 68),Z739,Z739⟩,(R u27 Z1570 27),Z2682,(R Z4008 u8 8)⟩,⟨⟨Z930,(R (R Z7395 u54 54) u118 118),Z930,Z930⟩,(R (R Z1868 u68 68) u108 108),(R u121 Z2976 121),(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5014 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u56 Z1205 56),(R u101 Z2313 101),Z3293⟩,⟨⟨Z621,(R Z5771 u36 36),Z621,Z621⟩,Z1483,(R u57 Z2490 57),Z3645⟩,⟨⟨Z771,Z6926,Z771,Z771⟩,Z1628,(R u101 (R u85 Z2746 85) 101),(R Z4152 u36 36)⟩,⟨⟨(R u91 Z979 91),(R (R Z7519 u54 54) u118 118),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1901 101),(R u57 Z3106 57),Z4684⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5151 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1249 u120 120),Z2371,Z3339⟩,⟨⟨Z675,(R (R Z6726 u4 4) u68 68),Z675,Z675⟩,Z1518,(R Z2590 u118 118),Z3754⟩,⟨⟨Z817,Z7003,Z817,Z817⟩,Z1654,Z2858,Z4304⟩,⟨⟨(R Z1039 u68 68),Z7693,(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R u101 Z1995 101),Z3181,(R Z4765 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4810 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1126 85),(R (R Z7837 u54 54) u118 118),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z2164 u108 108),Z3245⟩,⟨⟨(R u65 Z443 65),(R Z5376 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1388 91),Z2429,Z3509⟩,⟨⟨(R u74 Z710 74),(R (R Z6800 u4 4) u68 68),(R u74 Z710 74),(R u74 Z710 74)⟩,Z1545,(R u56 Z2648 56),Z3868⟩,⟨⟨Z901,Z7338,Z901,Z901⟩,(R Z1786 u36 36),(R u57 Z2948 57),Z4512⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4876 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1183,(R u44 Z2235 44),Z3274⟩,⟨⟨(R u91 Z546 91),(R Z5542 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1426 91),(R u40 Z2450 40),Z3615⟩,⟨⟨Z753,(R (R (R (R Z6875 u4 4) u54 54) u68 68) u118 118),Z753,Z753⟩,(R u91 Z1585 91),Z2689,(R Z4024 u8 8)⟩,⟨⟨Z934,Z7438,Z934,Z934⟩,(R u37 Z1880 37),(R u121 Z2980 121),(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5026,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u56 Z1214 56),(R u101 Z2322 101),Z3300⟩,⟨⟨Z643,(R Z5780 u36 36),Z643,Z643⟩,Z1501,Z2541,Z3663⟩,⟨⟨Z777,Z6935,Z777,Z777⟩,Z1640,(R u56 Z2810 56),Z4180⟩,⟨⟨Z989,(R (R Z7564 u54 54) u118 118),Z989,Z989⟩,(R u101 Z1940 101),(R u121 Z3136 121),Z4704⟩⟩,⟨⟨⟨(R Z348 u69 69),Z5169,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1253 u120 120),Z2378,Z3376⟩,⟨⟨Z685,(R (R Z6739 u4 4) u68 68),Z685,Z685⟩,Z1525,Z2604,Z3776⟩,⟨⟨Z822,(R (R Z7028 u54 54) u118 118),Z822,Z822⟩,Z1658,(R u56 (R u40 Z2869 40) 56),(R Z4332 u36 36)⟩,⟨⟨(R u85 Z1070 85),(R (R Z7727 u54 54) u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z1999 101),Z3196,(R Z4770 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4840 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,(R (R Z7850 u54 54) u118 118),Z1133,Z1133⟩,Z2214,Z3257⟩,⟨⟨(R u74 Z499 74),Z5383,(R u74 Z499 74),(R u74 Z499 74)⟩,(R u27 Z1396 27),Z2433,Z3564⟩,⟨⟨(R u74 Z715 74),(R (R Z6833 u4 4) u68 68),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1550,(R u56 Z2654 56),Z3879⟩,⟨⟨Z914,(R (R Z7350 u54 54) u118 118),Z914,Z914⟩,Z1801,(R u57 Z2952 57),Z4528⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4888 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1188 85),Z2276,(R u56 Z3278 56)⟩,⟨⟨(R u91 Z555 91),Z5675,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1430 91),Z2464,Z3632⟩,⟨⟨Z758,(R (R (R (R Z6882 u4 4) u54 54) u68 68) u118 118),Z758,Z758⟩,(R u91 Z1596 91),(R Z2696 u120 120),Z4052⟩,⟨⟨(R u27 Z945 27),Z7475,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1890 101),(R Z3074 u59 59),Z4616⟩⟩,⟨⟨⟨Z287,Z5065,Z287,Z287⟩,Z1230,Z2345,Z3309⟩,⟨⟨Z656,Z5820,Z656,Z656⟩,Z1507,Z2571,Z3692⟩,⟨⟨(R Z801 u8 8),(R (R Z6956 u54 54) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1646,Z2819,(R Z4216 u36 36)⟩,⟨⟨Z1019,(R (R Z7649 u54 54) u118 118),Z1019,Z1019⟩,(R u40 (R u37 Z1961 37) 40),(R u121 Z3143 121),Z4732⟩⟩,⟨⟨⟨Z381,Z5199,Z381,Z381⟩,(R (R Z1331 u10 10) u25 25),Z2382,Z3384⟩,⟨⟨(R Z694 u10 10),(R (R Z6746 u4 4) u68 68),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1529,Z2626,Z3823⟩,⟨⟨Z827,(R (R Z7092 u54 54) u118 118),Z827,Z827⟩,(R u101 (R u65 Z1698 65) 101),(R u56 (R u40 Z2879 40) 56),Z4416⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z7755,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u121 Z2102 121),(R Z3205 u118 118),(R Z4781 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4788 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,(R (R Z7767 u54 54) u118 118),Z1106,Z1106⟩,Z2148,(R Z3210 u118 118)⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R Z5270 u36 36),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,(R u74 Z1353 74),Z2403,Z3446⟩,⟨⟨(R u74 Z702 74),(R (R Z6773 u4 4) u68 68),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1537,Z2639,Z3858⟩,⟨⟨(R u65 Z866 65),Z7296,(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R Z1735 u36 36) u38 38),(R u121 Z2932 121),Z4464⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4859 u8 8) u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1175 85),(R Z2222 u123 123),Z3265⟩,⟨⟨(R u74 Z507 74),Z5403,(R u74 Z507 74),(R u74 Z507 74)⟩,(R u27 Z1403 27),(R u44 (R u40 Z2440 40) 44),Z3589⟩,⟨⟨Z726,(R (R (R (R Z6853 u4 4) u54 54) u68 68) u118 118),Z726,Z726⟩,(R u27 Z1559 27),(R u56 Z2665 56),(R Z3980 u8 8)⟩,⟨⟨Z927,(R (R Z7385 u54 54) u118 118),Z927,Z927⟩,Z1847,(R u121 Z2973 121),Z4552⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4902 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,(R u101 Z2307 101),Z3283⟩,⟨⟨(R u74 Z592 74),(R Z5761 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,Z1476,(R Z2485 u104 104),Z3641⟩,⟨⟨Z765,Z6920,Z765,Z765⟩,Z1621,(R u101 Z2740 101),Z4096⟩,⟨⟨(R u91 Z971 91),(R (R Z7487 u54 54) u118 118),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1896 101),(R (R Z3101 u108 108) u123 123),Z4668⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5085,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1239,Z2365,(R Z3315 u120 120)⟩,⟨⟨Z671,(R (R Z6720 u4 4) u68 68),Z671,Z671⟩,Z1513,Z2587,Z3749⟩,⟨⟨Z811,Z6983,Z811,Z811⟩,Z1651,(R Z2855 u120 120),Z4288⟩,⟨⟨(R Z1036 u68 68),(R (R Z7679 u54 54) u118 118),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u37 Z1972 37),Z3174,(R Z4761 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4797 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1122 85),(R (R Z7795 u54 54) u118 118),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u74 Z2161 74),(R Z3234 u59 59)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5354,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u91 Z1380 91),Z2415,Z3472⟩,⟨⟨Z707,(R (R Z6787 u4 4) u68 68),Z707,Z707⟩,Z1541,(R Z2645 u123 123),Z3862⟩,⟨⟨Z894,(R (R Z7304 u54 54) u118 118),Z894,Z894⟩,Z1762,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4480⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4869 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,(R u44 Z2229 44),Z3271⟩,⟨⟨(R u74 Z511 74),Z5487,(R u74 Z511 74),(R u74 Z511 74)⟩,(R u91 Z1423 91),(R u44 (R u40 Z2446 40) 44),Z3603⟩,⟨⟨Z747,(R (R (R (R Z6871 u4 4) u54 54) u68 68) u118 118),Z747,Z747⟩,(R u27 Z1571 27),Z2683,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z931,(R (R Z7408 u54 54) u118 118),Z931,Z931⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R u121 Z2977 121),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5018 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1206,(R u101 Z2316 101),Z3294⟩,⟨⟨Z639,(R Z5773 u36 36),Z639,Z639⟩,(R u85 Z1493 85),(R u121 Z2516 121),Z3647⟩,⟨⟨Z773,Z6927,Z773,Z773⟩,Z1631,Z2806,Z4156⟩,⟨⟨(R u91 Z980 91),(R (R Z7528 u54 54) u118 118),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57),Z4688⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z5152 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,(R Z1250 u120 120),Z2374,Z3372⟩,⟨⟨Z679,(R (R (R (R Z6728 u4 4) u54 54) u68 68) u118 118),Z679,Z679⟩,Z1519,(R Z2592 u118 118),Z3756⟩,⟨⟨Z819,Z7022,Z819,Z819⟩,Z1655,(R u56 (R u40 Z2865 40) 56),Z4308⟩,⟨⟨(R Z1040 u68 68),Z7719,(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u101 Z1996 101),Z3187,(R Z4766 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4814 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1127 85),(R (R Z7843 u54 54) u118 118),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2170,Z3246⟩,⟨⟨(R u74 Z488 74),(R Z5377 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u91 Z1390 91),Z2430,Z3510⟩,⟨⟨Z712,(R (R Z6801 u4 4) u68 68),Z712,Z712⟩,Z1546,Z2649,Z3873⟩,⟨⟨Z904,Z7343,Z904,Z904⟩,(R Z1787 u36 36),(R u57 Z2949 57),(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z4882 u8 8),Z88,Z88⟩,Z1184,(R u44 Z2236 44),(R u56 Z3275 56)⟩,⟨⟨(R u91 Z548 91),(R Z5543 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1427 91),(R u44 (R u40 Z2452 40) 44),Z3616⟩,⟨⟨Z754,(R (R Z6876 u4 4) u68 68),Z754,Z754⟩,(R u91 Z1586 91),Z2693,(R Z4040 u8 8)⟩,⟨⟨Z935,Z7440,Z935,Z935⟩,(R u37 Z1885 37),(R u121 Z2981 121),(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5029,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u56 Z1216 56),Z2329,Z3302⟩,⟨⟨Z644,Z5789,Z644,Z644⟩,Z1502,Z2557,Z3689⟩,⟨⟨Z787,Z6936,Z787,Z787⟩,Z1641,(R u56 Z2811 56),Z4184⟩,⟨⟨Z1011,(R (R Z7565 u54 54) u118 118),Z1011,Z1011⟩,Z1958,(R u121 Z3137 121),Z4708⟩⟩,⟨⟨⟨(R Z349 u69 69),Z5171,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1307,Z2379,Z3378⟩,⟨⟨Z686,(R (R Z6743 u4 4) u68 68),Z686,Z686⟩,Z1526,(R Z2616 u59 59),Z3780⟩,⟨⟨Z823,(R (R Z7031 u54 54) u118 118),Z823,Z823⟩,(R u37 (R u1 Z1666 1) 37),(R u56 (R u40 Z2876 40) 56),Z4364⟩,⟨⟨(R u85 Z1073 85),(R (R Z7730 u54 54) u118 118),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z2000 101),Z3197,(R Z4775 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4842 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R (R Z7852 u54 54) u118 118),Z1135,Z1135⟩,(R (R Z2217 u108 108) u123 123),(R Z3259 u123 123)⟩,⟨⟨(R u74 Z500 74),Z5387,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u27 Z1397 27),Z2434,Z3566⟩,⟨⟨(R u74 Z716 74),(R (R (R (R Z6836 u4 4) u54 54) u68 68) u118 118),(R u74 Z716 74),(R u74 Z716 74)⟩,Z1551,Z2656,Z3880⟩,⟨⟨Z918,Z7358,Z918,Z918⟩,Z1812,(R u57 Z2953 57),Z4532⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4889 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1189 85),(R u37 Z2278 37),(R u56 Z3279 56)⟩,⟨⟨(R u91 Z557 91),Z5677,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1447,Z2465,Z3633⟩,⟨⟨Z759,Z6890,Z759,Z759⟩,(R u91 Z1597 91),(R Z2698 u120 120),Z4080⟩,⟨⟨(R u27 Z954 27),(R (R Z7476 u54 54) u118 118),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1891 101),Z3089,Z4624⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5066,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1232,Z2348,(R Z3311 u120 120)⟩,⟨⟨(R Z665 u69 69),Z5854,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1509,Z2577,Z3696⟩,⟨⟨(R Z803 u8 8),Z6976,(R Z803 u8 8),(R Z803 u8 8)⟩,Z1647,Z2824,Z4244⟩,⟨⟨Z1022,(R (R Z7657 u54 54) u118 118),Z1022,Z1022⟩,(R u40 (R u37 Z1962 37) 40),(R u121 Z3144 121),(R Z4752 u8 8)⟩⟩,⟨⟨⟨Z382,Z5214,Z382,Z382⟩,(R u74 Z1345 74),Z2388,Z3386⟩,⟨⟨(R u74 Z698 74),(R (R Z6764 u4 4) u68 68),(R u74 Z698 74),(R u74 Z698 74)⟩,Z1530,Z2627,Z3826⟩,⟨⟨Z829,(R (R Z7115 u54 54) u118 118),Z829,Z829⟩,(R u101 (R u65 Z1703 65) 101),(R u56 (R Z2881 u54 54) 56),Z4428⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7756 u54 54) u118 118),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u121 Z2106 121),(R Z3206 u118 118),(R Z4782 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4793 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1107,(R (R Z7788 u54 54) u118 118),Z1107,Z1107⟩,(R u74 Z2150 74),Z3211⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z5274 u36 36),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,(R Z1355 u89 89),Z2404,Z3458⟩,⟨⟨(R u74 Z703 74),(R (R Z6774 u4 4) u68 68),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1538,(R Z2641 u123 123),Z3859⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z7297,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1752,(R u121 Z2933 121),Z4468⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4860 u8 8) u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1176 85),(R u44 Z2224 44),(R u56 Z3266 56)⟩,⟨⟨(R u74 Z508 74),Z5405,(R u74 Z508 74),(R u74 Z508 74)⟩,(R u27 Z1404 27),(R u44 Z2442 44),Z3598⟩,⟨⟨Z728,(R (R Z6854 u4 4) u68 68),Z728,Z728⟩,(R u27 Z1560 27),Z2675,(R Z3988 u8 8)⟩,⟨⟨Z928,(R (R Z7389 u54 54) u118 118),Z928,Z928⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),(R u121 Z2974 121),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4903 u8 8),(R Z139 u68 68),(R Z139 u68 68)⟩,Z1201,(R u101 Z2310 101),(R u56 Z3284 56)⟩,⟨⟨(R u74 Z603 74),(R Z5762 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,(R u85 Z1481 85),(R (R Z2486 u104 104) u108 108),Z3642⟩,⟨⟨Z768,Z6921,Z768,Z768⟩,Z1622,(R u101 (R u85 Z2742 85) 101),Z4140⟩,⟨⟨(R u91 Z973 91),(R (R Z7509 u54 54) u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1898 101),(R (R Z3102 u108 108) u123 123),Z4672⟩⟩,⟨⟨⟨Z300,(R Z5092 u36 36),Z300,Z300⟩,Z1241,Z2367,(R Z3316 u120 120)⟩,⟨⟨Z673,(R (R Z6722 u4 4) u68 68),Z673,Z673⟩,Z1515,(R Z2588 u118 118),Z3750⟩,⟨⟨Z813,Z6986,Z813,Z813⟩,Z1652,(R Z2856 u120 120),Z4292⟩,⟨⟨Z1037,(R (R Z7682 u54 54) u118 118),Z1037,Z1037⟩,(R u37 Z1973 37),(R Z3179 u54 54),(R Z4762 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4804 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1123 85),(R (R Z7834 u54 54) u118 118),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u74 Z2162 74),Z3239⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5363 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u91 Z1381 91),Z2418,Z3475⟩,⟨⟨(R u74 Z708 74),(R (R (R (R Z6790 u4 4) u54 54) u68 68) u118 118),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1543,(R Z2646 u123 123),Z3864⟩,⟨⟨Z896,(R (R Z7317 u54 54) u118 118),Z896,Z896⟩,Z1763,Z2946,Z4488⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4874 u8 8),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1181,(R u44 Z2230 44),(R u56 Z3272 56)⟩,⟨⟨(R u27 Z531 27),Z5493,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1424 91),(R u44 Z2448 44),Z3613⟩,⟨⟨Z751,(R (R Z6872 u4 4) u68 68),Z751,Z751⟩,(R u91 Z1580 91),Z2687,(R Z4016 u8 8)⟩,⟨⟨Z932,Z7424,Z932,Z932⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),(R u121 Z2978 121),(R Z4572 u36 36)⟩⟩,⟨⟨⟨Z247,Z5021,Z247,Z247⟩,(R u56 Z1208 56),(R u101 Z2317 101),Z3296⟩,⟨⟨Z640,(R Z5774 u36 36),Z640,Z640⟩,(R Z1496 u89 89),(R u121 Z2529 121),Z3651⟩,⟨⟨Z775,Z6928,Z775,Z775⟩,Z1635,(R u56 Z2807 56),Z4160⟩,⟨⟨(R u91 Z982 91),(R (R Z7554 u54 54) u118 118),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1936 101),(R u57 Z3118 57),Z4692⟩⟩,⟨⟨⟨Z331,(R Z5155 u36 36),Z331,Z331⟩,(R Z1251 u120 120),Z2376,Z3373⟩,⟨⟨Z680,(R (R Z6732 u4 4) u68 68),Z680,Z680⟩,Z1520,(R Z2593 u118 118),Z3757⟩,⟨⟨Z820,Z7023,Z820,Z820⟩,Z1656,(R u56 (R u40 Z2867 40) 56),Z4312⟩,⟨⟨(R Z1041 u68 68),(R (R Z7720 u54 54) u118 118),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u101 Z1997 101),Z3188,(R Z4767 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4815 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1129 85),(R (R Z7846 u54 54) u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u44 Z2175 44),Z3247⟩,⟨⟨(R u74 Z489 74),(R Z5379 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2431,Z3512⟩,⟨⟨Z713,(R (R (R (R Z6803 u4 4) u54 54) u68 68) u118 118),Z713,Z713⟩,Z1547,Z2651,Z3874⟩,⟨⟨Z907,Z7347,Z907,Z907⟩,(R Z1788 u36 36),(R u57 Z2950 57),Z4520⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4886 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1186 85),(R u44 Z2239 44),Z3276⟩,⟨⟨(R u91 Z550 91),(R Z5548 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1428 91),(R u44 (R u40 Z2453 40) 44),Z3619⟩,⟨⟨Z755,(R (R (R (R Z6878 u4 4) u54 54) u68 68) u118 118),Z755,Z755⟩,(R u91 Z1591 91),(R Z2694 u120 120),(R Z4044 u8 8)⟩,⟨⟨Z936,(R (R Z7441 u54 54) u118 118),Z936,Z936⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2982 121),Z4592⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5033,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u56 Z1219 56),Z2341,Z3303⟩,⟨⟨Z647,Z5793,Z647,Z647⟩,Z1503,(R Z2563 u54 54),Z3690⟩,⟨⟨(R Z798 u8 8),Z6940,(R Z798 u8 8),(R Z798 u8 8)⟩,Z1642,(R u56 Z2813 56),Z4188⟩,⟨⟨(R Z1014 u4 4),Z7633,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u40 (R u37 Z1959 37) 40),(R u121 Z3138 121),Z4724⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5177,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1329 u25 25),Z2380,Z3380⟩,⟨⟨Z687,(R (R Z6744 u4 4) u68 68),Z687,Z687⟩,Z1527,Z2621,Z3784⟩,⟨⟨Z825,(R (R Z7034 u54 54) u118 118),Z825,Z825⟩,(R u37 (R u1 Z1672 1) 37),(R u56 Z2877 56),(R Z4384 u36 36)⟩,⟨⟨(R u85 Z1077 85),(R (R Z7731 u54 54) u118 118),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z3200,(R Z4776 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4846 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1147 u118 118),(R (R Z2219 u108 108) u123 123),(R Z3260 u123 123)⟩,⟨⟨(R u74 Z501 74),Z5390,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u27 Z1398 27),Z2435,Z3568⟩,⟨⟨Z717,(R (R Z6843 u4 4) u68 68),Z717,Z717⟩,Z1552,(R u56 Z2658 56),Z3881⟩,⟨⟨Z920,Z7364,Z920,Z920⟩,Z1813,(R u57 Z2954 57),Z4536⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4891 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1190 85),(R u37 Z2285 37),Z3280⟩,⟨⟨(R u91 Z558 91),(R Z5710 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R Z1469 u21 21) u25 25),Z2471,Z3635⟩,⟨⟨Z760,Z6895,Z760,Z760⟩,(R u91 Z1598 91),(R Z2699 u120 120),(R Z4084 u36 36)⟩,⟨⟨(R u91 Z964 91),(R (R Z7480 u54 54) u118 118),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1892 101),Z3091,Z4648⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5072,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1233,(R Z2351 u38 38),(R Z3312 u120 120)⟩,⟨⟨(R Z666 u69 69),(R (R Z6713 u4 4) u68 68),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1510,Z2581,Z3742⟩,⟨⟨Z808,Z6977,Z808,Z808⟩,Z1648,Z2850,Z4252⟩,⟨⟨Z1026,Z7673,Z1026,Z1026⟩,(R u37 Z1969 37),(R u121 Z3150 121),(R Z4754 u8 8)⟩⟩,⟨⟨⟨Z387,Z5215,Z387,Z387⟩,(R u74 Z1347 74),Z2389,Z3390⟩,⟨⟨Z699,(R (R Z6765 u4 4) u68 68),Z699,Z699⟩,Z1532,Z2630,Z3829⟩,⟨⟨Z830,Z7124,Z830,Z830⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2915 57),(R Z4432 u36 36)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7760 u54 54) u118 118),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2112,Z3207,(R Z4783 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4794 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1109,(R (R Z7791 u54 54) u118 118),Z1109,Z1109⟩,(R u74 Z2152 74),Z3219⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z5282,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2406,Z3465⟩,⟨⟨(R u74 Z704 74),(R (R Z6775 u4 4) u68 68),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1539,(R Z2642 u123 123),Z3860⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z7301,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1760,(R u121 Z2939 121),Z4472⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4862 u8 8) u36 36),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1177 85),(R u44 Z2226 44),(R u56 Z3269 56)⟩,⟨⟨(R u74 Z509 74),Z5409,(R u74 Z509 74),(R u74 Z509 74)⟩,(R u91 Z1421 91),(R u40 Z2443 40),Z3599⟩,⟨⟨Z733,(R (R Z6869 u4 4) u68 68),Z733,Z733⟩,(R u27 Z1565 27),Z2681,(R Z3996 u8 8)⟩,⟨⟨Z929,(R (R Z7392 u54 54) u118 118),Z929,Z929⟩,(R (R Z1867 u68 68) u104 104),(R u121 Z2975 121),(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5013 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1202,(R u101 Z2311 101),Z3291⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z5765 u36 36),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,(R u85 Z1482 85),(R (R Z2487 u104 104) u108 108),Z3644⟩,⟨⟨Z770,Z6922,Z770,Z770⟩,Z1626,(R u101 (R u85 Z2745 85) 101),Z4148⟩,⟨⟨(R u91 Z977 91),Z7512,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1899 101),(R (R Z3103 u108 108) u123 123),Z4676⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z5128 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1244,Z2368,Z3322⟩,⟨⟨Z674,(R (R Z6725 u4 4) u68 68),Z674,Z674⟩,Z1516,(R Z2589 u118 118),Z3752⟩,⟨⟨Z815,Z6988,Z815,Z815⟩,Z1653,(R Z2857 u120 120),Z4296⟩,⟨⟨(R Z1038 u68 68),Z7683,(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R u37 Z1974 37),(R Z3180 u54 54),(R Z4763 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4806 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1124 85),Z7836,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u74 Z2163 74),Z3240⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5374 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u91 Z1387 91),Z2427,Z3495⟩,⟨⟨(R u74 Z709 74),(R (R Z6791 u4 4) u68 68),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1544,Z2647,Z3866⟩,⟨⟨Z898,Z7337,Z898,Z898⟩,Z1765,(R u57 Z2947 57),Z4504⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4875 u8 8),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1182,(R u44 Z2233 44),(R u56 Z3273 56)⟩,⟨⟨(R u91 Z544 91),(R Z5532 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1425 91),(R u40 Z2449 40),Z3614⟩,⟨⟨Z752,(R (R Z6874 u4 4) u68 68),Z752,Z752⟩,(R u91 Z1584 91),Z2688,(R Z4020 u8 8)⟩,⟨⟨Z933,Z7434,Z933,Z933⟩,(R u37 Z1879 37),(R u121 Z2979 121),(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5022,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u56 Z1210 56),(R u101 Z2320 101),Z3297⟩,⟨⟨Z642,(R Z5776 u36 36),Z642,Z642⟩,Z1500,Z2537,Z3661⟩,⟨⟨Z776,(R (R Z6929 u54 54) u118 118),Z776,Z776⟩,Z1636,(R u56 Z2808 56),Z4164⟩,⟨⟨Z985,(R (R Z7561 u54 54) u118 118),Z985,Z985⟩,(R u101 Z1938 101),(R u121 Z3132 121),Z4700⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5165,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1252 u120 120),Z2377,Z3375⟩,⟨⟨Z681,(R (R Z6738 u4 4) u68 68),Z681,Z681⟩,Z1521,Z2594,Z3763⟩,⟨⟨Z821,(R (R Z7024 u54 54) u118 118),Z821,Z821⟩,Z1657,(R u56 Z2868 56),Z4328⟩,⟨⟨(R u85 Z1069 85),(R (R Z7724 u54 54) u118 118),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1998 101),Z3194,(R Z4768 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4824 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,(R (R Z7849 u54 54) u118 118),Z1132,Z1132⟩,Z2207,Z3251⟩,⟨⟨(R u74 Z497 74),Z5382,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u27 Z1395 27),Z2432,Z3542⟩,⟨⟨(R u74 Z714 74),(R (R (R (R Z6826 u4 4) u54 54) u68 68) u118 118),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1549,(R u56 Z2652 56),Z3875⟩,⟨⟨Z911,Z7349,Z911,Z911⟩,Z1799,(R u57 Z2951 57),Z4524⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4887 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1187 85),(R u44 Z2242 44),Z3277⟩,⟨⟨(R u91 Z554 91),(R Z5610 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1429 91),(R u40 Z2455 40),Z3620⟩,⟨⟨Z757,(R (R (R (R Z6881 u4 4) u54 54) u68 68) u118 118),Z757,Z757⟩,(R u91 Z1592 91),(R Z2695 u120 120),(R Z4048 u8 8)⟩,⟨⟨(R u27 Z941 27),Z7447,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1889 101),Z3052,Z4596⟩⟩,⟨⟨⟨Z285,Z5039,Z285,Z285⟩,Z1229,Z2342,Z3306⟩,⟨⟨Z654,Z5799,Z654,Z654⟩,Z1504,Z2570,Z3691⟩,⟨⟨(R Z799 u8 8),Z6942,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1643,(R u56 Z2815 56),Z4212⟩,⟨⟨Z1016,(R (R Z7640 u54 54) u118 118),Z1016,Z1016⟩,(R u40 (R u37 Z1960 37) 40),(R u121 Z3142 121),Z4728⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5184,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1330 u10 10) u25 25),Z2381,Z3382⟩,⟨⟨Z691,(R (R (R (R Z6745 u4 4) u54 54) u68 68) u118 118),Z691,Z691⟩,Z1528,Z2623,Z3786⟩,⟨⟨Z826,(R (R Z7065 u54 54) u118 118),Z826,Z826⟩,(R u101 (R u65 Z1692 65) 101),(R u56 (R u40 Z2878 40) 56),Z4412⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7738 u54 54) u118 118),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u121 Z2093 121),Z3203,(R Z4777 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4847 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1148,(R (R Z2220 u108 108) u123 123),(R Z3263 u123 123)⟩,⟨⟨(R u74 Z505 74),Z5394,(R u74 Z505 74),(R u74 Z505 74)⟩,(R u27 Z1399 27),(R u44 Z2436 44),Z3572⟩,⟨⟨Z721,(R (R (R (R Z6845 u4 4) u54 54) u68 68) u118 118),Z721,Z721⟩,(R u27 Z1554 27),(R u56 Z2660 56),Z3882⟩,⟨⟨Z921,Z7383,Z921,Z921⟩,Z1814,(R u57 Z2955 57),Z4544⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4895 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1193,(R u37 Z2291 37),(R u56 Z3281 56)⟩,⟨⟨Z560,(R Z5711 u36 36),Z560,Z560⟩,(R Z1470 u25 25),Z2477,Z3637⟩,⟨⟨Z761,(R (R Z6898 u54 54) u118 118),Z761,Z761⟩,Z1606,Z2700,Z4088⟩,⟨⟨(R u91 Z967 91),(R (R Z7483 u54 54) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1894 101),Z3096,Z4652⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5078 u36 36),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,(R Z2353 u38 38),Z3313⟩,⟨⟨(R Z668 u69 69),(R (R Z6715 u4 4) u68 68),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1511,Z2582,Z3743⟩,⟨⟨Z809,(R (R Z6979 u54 54) u118 118),Z809,Z809⟩,Z1649,(R Z2853 u120 120),Z4272⟩,⟨⟨Z1028,(R (R Z7675 u54 54) u118 118),Z1028,Z1028⟩,(R u37 Z1970 37),Z3155,(R (R Z4758 u8 8) u36 36)⟩⟩,⟨⟨⟨Z393,Z5221,Z393,Z393⟩,(R u74 Z1350 74),Z2392,Z3441⟩,⟨⟨Z700,(R (R Z6768 u4 4) u68 68),Z700,Z700⟩,Z1533,Z2632,Z3830⟩,⟨⟨(R u65 Z859 65),(R (R Z7160 u54 54) u118 118),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1712,(R u57 Z2923 57),Z4444⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7763 u54 54) u118 118),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2117,(R Z3208 u118 118),(R Z4785 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17571 ok17571)
