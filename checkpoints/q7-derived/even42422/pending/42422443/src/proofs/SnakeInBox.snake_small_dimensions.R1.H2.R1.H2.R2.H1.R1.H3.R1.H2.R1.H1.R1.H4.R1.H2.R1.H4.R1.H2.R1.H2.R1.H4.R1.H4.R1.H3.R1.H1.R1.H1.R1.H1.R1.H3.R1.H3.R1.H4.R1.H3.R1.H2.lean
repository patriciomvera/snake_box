import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s35256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 9371720695450234617886) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165199) (lf 7674584199774221926408) (lf 13893165199) (lf 13893165199)) (node (lf 1056873) (lf 999889283538518052) (lf 1056873) (lf 1056873))) (node (node (lf 1155211) (lf 1144021518340046878) (lf 1155211) (lf 1155211)) (node (lf 12685058213) (lf 8264979113515059462196) (lf 12685058213) (lf 12685058213)) (node (lf 68725987057749) (lf 7305604284502109274124) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 130857453863016) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893321) (lf 1008913531397734458) (lf 10268893321) (lf 10268893321)) (node (lf 35738221912093) (lf 16577036300) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821457) (lf 8707908114877520871436) (lf 17248821457) (lf 17248821457)) (node (lf 70927023841345) (lf 9445804931310846591046) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15100780697) (lf 1117019164512288870) (lf 15100780697) (lf 15100780697)) (node (lf 12027664488512300269574) (lf 114361222430788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 9445732842930482954254) (lf 136904835899561) (lf 136904835899561)) (lf 3522871))) (node (node (node (lf 1335435) (lf 878296495538143256) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 1008916278968844328) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 8117414143935113560072) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 8707854084876131860516) (lf 2056371) (lf 2056371))) (node (node (lf 11745353871) (lf 1026913083346157608) (lf 11745353871) (lf 11745353871)) (node (lf 1368215) (lf 9150593972437638709312) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 8781388846397831544844) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68726792364093) (lf 8707863105269526151228) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069837) (lf 1116999922857476160) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 891811142040076302) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076773038304280644) (lf 8117306060842591354894) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8657838145) (lf 8560289170271767347292) (lf 8657838145) (lf 8657838145))) (node (node (lf 55528894341157) (lf 7896161310237346398232) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699792520) (lf 1112510067527876678) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040943843) (lf 129752707727386) (lf 16040943843) (lf 16040943843)) (lf 3162439))) (node (node (node (lf 1155205) (lf 1135014318682636312) (lf 1155205) (lf 1155205)) (node (lf 131404458745999) (lf 9150620980841263448104) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951430) (lf 8117504215927661133832) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 130854501072956) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 9150593983432754987092) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 8707709956493916209164) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527037) (lf 1044956066809086020) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14832345229) (lf 1008922874092453972) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 1153057304628690970) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611172) (lf 8117414147233648443406) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162371) (lf 8781713156148537688168) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565637) (lf 900814493943431196) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695939) (lf 1071977669606621276) (lf 1695939) (lf 1695939)) (node (lf 1067481769849749676) (lf 8117504225823265783834) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3244381))) (node (node (node (lf 13356032135) (lf 1026906486276390940) (lf 13356032135) (lf 13356032135)) (node (lf 434227) (lf 1117002670294368300) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 8781713103371979554824) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 140750776959046) (lf 2023655) (lf 2023655))) (node (node (lf 954862087250788484) (lf 1144021519413788718) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1126003273486450842) (lf 936823494652878856) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329693) (lf 9445624755439914237964) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985919) (lf 8560226107782356140102) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14966579351) (lf 1026943869671735392) (lf 14966579351) (lf 14966579351)) (node (lf 17248559295) (lf 2023492) (lf 17248559295) (lf 17248559295)) (node (lf 1908841) (lf 8781541969884674048014) (lf 1908841) (lf 1908841)) (lf 3260687)) (node (node (lf 11745419399) (lf 9150449837458353291292) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 8781280757807751200776) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 103365099356196) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3457383)))) (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 1044936279962468516) (lf 6862999535715749363752) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712209) (lf 103363220307976) (lf 1712209) (lf 1712209)) (node (lf 1007733) (lf 7674737337554715590692) (lf 1007733) (lf 1007733))) (node (node (lf 1206980094170578948) (lf 878297596123529256) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730989123072213014) (lf 9298023803242437673012) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 8559982881516640485388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 140753461313646) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393353) (lf 1116999922454822970) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810925) (lf 1112497969007476748) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181492323) (lf 9445795892225754628108) (lf 7181492323) (lf 7181492323)) (node (lf 8658083937) (lf 8781641085360360095824) (lf 8658083937) (lf 8658083937))) (node (node (lf 1581209) (lf 1135043458626453624) (lf 1581209) (lf 1581209)) (node (lf 127008023060679) (lf 135804584968260) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425576) (lf 9445795893325266255886) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3350935))) (node (node (node (lf 1597603) (lf 109964250251288) (lf 1597603) (lf 1597603)) (node (lf 130304812884133) (lf 1135017068535447592) (lf 130304812884133) (lf 130304812884133)) (node (lf 7852433477) (lf 990866690986770440) (lf 7852433477) (lf 7852433477)) (node (lf 9224480056518695862450) (lf 8781650068370359042084) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026924173) (lf 1116999921246863400) (lf 14026924173) (lf 14026924173)) (node (lf 1515577) (lf 9372062987713613070400) (lf 1515577) (lf 1515577)) (node (lf 9298167940976408625308) (lf 108861046964236) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768221) (lf 999907975236206660) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10537361549) (lf 116561655914580) (lf 10537361549) (lf 10537361549)) (node (lf 139100905971869) (lf 1112511163281424398) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678076773038304034852) (lf 9445471634152094990350) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358969569) (lf 8707908158857985982556) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 99517145063587) (lf 9150548914451132366872) (lf 99517145063587) (lf 99517145063587)) (node (lf 127557309112456) (lf 1153030368271532102) (lf 127557309112456) (lf 127557309112456)) (node (lf 68726792478821) (lf 936833390257668122) (lf 68726792478821) (lf 68726792478821)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 837755301926486044) (lf 1006706695) (lf 1006706695)) (node (lf 130854635823246) (lf 9297969755648862617644) (lf 130854635823246) (lf 130854635823246)) (node (lf 9076798001593970114710) (lf 9445669789237164769288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 14764703812) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147990675) (lf 1035935128222482476) (lf 12147990675) (lf 12147990675)) (node (lf 12416524441) (lf 9372063005305799114848) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 990868890010025996) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131196) (lf 1044957166320730180) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832607389) (lf 1035944475614822484) (lf 14832607389) (lf 14832607389)) (node (lf 12953575583) (lf 135800692441124) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 936826793187901454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 7084333436405832597532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 1112519965682810988) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 8781587012478017601562) (lf 1957999) (lf 1957999)) (lf 3277151))) (node (node (node (lf 1188963496369373188) (lf 1134992877333479452) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1482931) (lf 8265105209906579554348) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 6936615359831718608908) (lf 8255135771) (lf 8255135771)) (node (lf 141303956283625) (lf 129756331606096) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838725143) (lf 954870335466537012) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026797) (lf 990890333439754248) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838173) (lf 8707800028486463782924) (lf 8657838173) (lf 8657838173)) (node (lf 140204578824415) (lf 8191345269503022563398) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 105014032031887) (lf 1117015862219309152) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231151800) (lf 15570722920) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274537) (lf 8560226076996030562318) (lf 7047274537) (lf 7047274537)) (lf 3440927)) (node (node (lf 1384489) (lf 1117002669220626460) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 639585918440816648) (lf 5436465167) (lf 5436465167)) (node (lf 909421) (lf 120957285662756) (lf 909421) (lf 909421)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 7084387486198430908456) (lf 1417261) (lf 1417261)) (node (lf 1008921229322191048) (lf 120955406614536) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056437) (lf 8781541981979301953572) (lf 2056437) (lf 2056437))) (node (node (lf 10537246853) (lf 878307491728326696) (lf 10537246853) (lf 10537246853)) (node (lf 1515671) (lf 8412580091001303466042) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 90169349013516) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 1062952873400762428) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957988797898440714) (lf 954870336271843392) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139101174472891) (lf 1112511163147206668) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 8191048001141289992206) (lf 1876069) (lf 1876069)) (node (lf 70926889590881) (lf 8781650092559614853200) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1008911880251736216) (lf 900805697581842456) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 7896134315035445444742) (lf 135805524607044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 7674584209669826576410) (lf 7449976939) (lf 7449976939)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 1008889888743620632) (lf 2483101701) (lf 2483101701)) (node (lf 129754989961380) (lf 9150539916047970631720) (lf 129754989961380) (lf 129754989961380)) (node (lf 1761367) (lf 1071931485487398920) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 9445804912619148918820) (lf 8121131093) (lf 8121131093))) (node (node (lf 1155209) (lf 878297596391964716) (lf 1155209) (lf 1155209)) (node (lf 8120639541) (lf 1117010368754810966) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 127552744914956) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067049149) (lf 1153030364848504900) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12684861595) (lf 125357748478052) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697948) (lf 1062947927880466446) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081112293) (lf 114358739402766) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751809) (lf 9445795936206219739228) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125906229436579) (lf 7084306414808068325404) (lf 125906229436579) (lf 125906229436579)) (node (lf 647179) (lf 990906275217506384) (lf 647179) (lf 647179)) (node (lf 13429788191944845590572) (lf 1062934181703090202) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 109961632899100) (lf 9597689991) (lf 9597689991)) (node (lf 4362461225) (lf 900825490133614636) (lf 4362461225) (lf 4362461225)) (node (lf 8120967255) (lf 8781641045777941495816) (lf 8120967255) (lf 8120967255)) (node (lf 16443547829) (lf 15972810820) (lf 16443547829) (lf 16443547829))) (node (node (lf 14295474329) (lf 1144021519279570988) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 806221308240166920) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 1071933684510654476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 1062977062656868420) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915343) (lf 1135023667417153620) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 1044933530847346724) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 1062927584633323534) (lf 131407277777063) (lf 131407277777063)) (lf 3195149)) (node (node (lf 1368103) (lf 9150395794262824747036) (lf 1368103) (lf 1368103)) (node (lf 1925259) (lf 76974940848136) (lf 1925259) (lf 1925259)) (node (lf 61030076833839) (lf 8781641055673546145818) (lf 61030076833839) (lf 61030076833839)) (lf 3375461))) (node (node (node (lf 13490004103) (lf 864777999202385950) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 8117206980551277395980) (lf 14832853147) (lf 14832853147)) (node (lf 9445854497302812360888) (lf 127558113624156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671546515) (lf 1026927929504596020) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504349) (lf 1062947927477813256) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 8560280119092047478796) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106302) (lf 9445723866517553774662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302685) (lf 1144037463741677664) (lf 1302685) (lf 1302685)) (node (lf 1728707) (lf 17181335680) (lf 1728707) (lf 1728707)) (node (lf 8121032745) (lf 8191345238716696985614) (lf 8121032745) (lf 8121032745)) (lf 3309873)) (node (node (lf 31338833158153) (lf 9298167905236374257692) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449862223) (lf 8707502788712033533960) (lf 7449862223) (lf 7449862223)) (node (lf 8657952849) (lf 130852890460196) (lf 8657952849) (lf 8657952849)) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 702645114081869848) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 8265006128515753967656) (lf 4094009357) (lf 4094009357)) (node (lf 14698602707) (lf 130851011411976) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 8707800041680603316260) (lf 2056439) (lf 2056439))) (node (node (lf 9961593097067773902854) (lf 954870334661230632) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466519) (lf 954873085050912832) (lf 1466519) (lf 1466519)) (node (lf 139103322218701) (lf 7674584201973245181964) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492573) (lf 8560181066288524214332) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043618171440365453450) (lf 1026926277485690944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138605) (lf 1112519959240359948) (lf 106115557138605) (lf 106115557138605)) (node (lf 57731139018789) (lf 6936714440123032567822) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889394241) (lf 9445777915210640457808) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1351717) (lf 9150359763266782461976) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 140754065293380) (lf 128107132035271) (lf 128107132035271)) (node (lf 8255299691) (lf 108861986488346) (lf 8255299691) (lf 8255299691)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 1035911486507892760) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 8486511172588747358248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609976631495) (lf 8191246156226359771144) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 120958896275516) (lf 8389566517) (lf 8389566517))) (node (node (lf 114358739894408) (lf 864785695783780396) (lf 114358739894408) (lf 114358739894408)) (node (lf 8120639513) (lf 1117018065336205412) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 846753700323491852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653533) (lf 1062963868517138500) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286285) (lf 136352865214584) (lf 1286285) (lf 1286285)) (node (lf 4362592315) (lf 1153057303823384590) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 129751902421006) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157564759124410560) (lf 9445777922907221852254) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125906229469349) (lf 9150341751067296202780) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679555) (lf 1062963873282097232) (lf 1679555) (lf 1679555)) (node (lf 130307497500845) (lf 8117459189826991996954) (lf 130307497500845) (lf 130307497500845)) (lf 3260753))) (node (node (node (lf 10134610055) (lf 963856091493089308) (lf 10134610055) (lf 10134610055)) (node (lf 368681) (lf 954873083708735532) (lf 368681) (lf 368681)) (node (lf 6510256153) (lf 9445732839631948070920) (lf 6510256153) (lf 6510256153)) (node (lf 1040503) (lf 122059079008326) (lf 1040503) (lf 1040503))) (node (node (lf 14295670917) (lf 1026916381881040942) (lf 14295670917) (lf 14295670917)) (node (lf 138001528610971) (lf 16577003528) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371950412022486253726) (lf 8191246158425383026700) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 1153051255569743940) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671579279) (lf 1035945575126450262) (lf 10671579279) (lf 10671579279)) (node (lf 1581121) (lf 1153019921904435236) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 8117459183229922230286) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326221)) (node (node (lf 11745435815) (lf 9297996768450533867548) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 8117197971152999383048) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696983758) (lf 8707908122574102265882) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539301))) (node (node (node (lf 7379454317793297612932) (lf 1026907585788018718) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11363716797751741530148) (lf 9298023799943902789678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 9445372553860781031436) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 127558247841886) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1144021519816441908) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 806222408020246540) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821471) (lf 8560289126291302236172) (lf 17248821471) (lf 17248821471)) (node (lf 2105473) (lf 9445732873716808532038) (lf 2105473) (lf 2105473))) (node (node (lf 1581215) (lf 1135032459752079460) (lf 1581215) (lf 1581215)) (node (lf 1459221259480481796) (lf 1112497972228702268) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915977) (lf 9445723835731228196878) (lf 136904835915977) (lf 136904835915977)) (lf 3473717)) (node (node (lf 92919941079177) (lf 7084306415907579953182) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966989007) (lf 7674539163777948139528) (lf 14966989007) (lf 14966989007)) (node (lf 8657936465) (lf 8707709969688055742500) (lf 8657936465) (lf 8657936465)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 128104447385737) (lf 7084333437505344225310) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040845519) (lf 8117306057544056471560) (lf 16040845519) (lf 16040845519)) (node (lf 860241) (lf 1062939679261229092) (lf 860241) (lf 860241))) (node (node (lf 1171595) (lf 774711504212951080) (lf 1171595) (lf 1171595)) (node (lf 16443154597) (lf 9297996781644673400884) (lf 16443154597) (lf 16443154597)) (node (lf 53332555767837) (lf 7674539165976971395084) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 140753058660456) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893321) (lf 1026922978950807610) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311917) (lf 98415686483980) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564942032) (lf 8781695091172493295628) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658083961) (lf 8191345275000580702288) (lf 8658083961) (lf 8658083961))) (node (node (lf 1581213) (lf 1135033563021803622) (lf 1581213) (lf 1581213)) (node (lf 12027736546106338197510) (lf 135803645329476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474212521) (lf 8707908115977032499214) (lf 128108474212521) (lf 128108474212521)) (lf 3359035))) (node (node (node (lf 1597579) (lf 878300893584719896) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1026930677478359080) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933445) (lf 8560136001704948105224) (lf 5704933445) (lf 5704933445)) (node (lf 1859795) (lf 8781641061171104284708) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574514024582) (lf 1026927928699289640) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2023591) (lf 9298167925027583557696) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 9445471633052583362572) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419804) (lf 8781713131959281877052) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569883) (lf 1135012668542779456) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 1112497969141694478) (lf 139101174472861) (lf 139101174472861)) (node (lf 107598678076773038304280612) (lf 8191093037137563779086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002361) (lf 8707863122861712195676) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88253503491431971867082756) (lf 8265096191712208519192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044949476249747592) (lf 1112511167039520838) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846282987) (lf 846761396904886298) (lf 16846282987) (lf 16846282987)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 104465350049934) (lf 6862999537914772619308) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108007568553951382) (lf 8191291192222633558024) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 140750105870396) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 9372081013107238862932) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 8781496932788888633356) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664395965) (lf 1062970465587003460) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832607389) (lf 1008922877850550356) (lf 14832607389) (lf 14832607389)) (node (lf 8523341871) (lf 12013830180) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 8560136005003482988558) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 9445795942803289505896) (lf 3252619) (lf 3252619))) (node (node (lf 125906229436549) (lf 8264916049926136627228) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794255) (lf 1062971569863491678) (lf 1794255) (lf 1794255)) (node (lf 1135037413930401964) (lf 8191291202118238208026) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 1026927927893983260) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 483379) (lf 1144024268058640428) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 9445795890026731372552) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 120960238452816) (lf 2023639) (lf 2023639))) (node (node (lf 954862087519223940) (lf 878304193998700596) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1126004372998078618) (lf 936847137911209992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338129) (lf 8117504218126684389388) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 8707800060372300988486) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12819095695) (lf 1026943873429831776) (lf 12819095695) (lf 12819095695)) (node (lf 12953559225) (lf 13289021510) (lf 12953559225) (lf 12953559225)) (node (lf 7047274597) (lf 9445624756539425865742) (lf 7047274597) (lf 7047274597)) (lf 3326223)) (node (node (lf 15503581351) (lf 9298023790048298139676) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 9445363544462503018504) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 11006410788) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3506535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 7084360464600666636328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 184724396580942) (lf 9127362568) (lf 184724396580942) (lf 184724396580942)) (node (lf 958563) (lf 8117459195324550135844) (lf 958563) (lf 958563))) (node (node (lf 1206988890263601156) (lf 878300894658461736) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515699) (lf 1135017069340753972) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 8707556834106585333772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 891816085010546748) (lf 17114816747) (lf 17114816747))) (node (node (lf 12416393353) (lf 1135014320964337722) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810909) (lf 936847138179645452) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 9445804899425009385484) (lf 15504023779) (lf 15504023779)) (node (lf 8658083905) (lf 9445723872015111913552) (lf 8658083905) (lf 8658083905))) (node (node (lf 1843353) (lf 1144050657881211000) (lf 1843353) (lf 1843353)) (node (lf 127007083520135) (lf 127555362160708) (lf 127007083520135) (lf 127007083520135)) (node (lf 1049465172316979368) (lf 9445804900524521013262) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 954846693215076376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1144024267790204968) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804051) (lf 999873890375729160) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 9445732855025110859812) (lf 2007157) (lf 2007157))) (node (node (lf 1171593) (lf 1135014319756378152) (lf 1171593) (lf 1171593)) (node (lf 4362543157) (lf 9372081002112122585152) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 114358605185036) (lf 1826911) (lf 1826911)) (node (lf 141304224768189) (lf 1044943972181000260) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12684861595) (lf 117661167083606) (lf 12684861595) (lf 12684861595)) (node (lf 139100905906333) (lf 1044933529370951694) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132963) (lf 103363622961166) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358969537) (lf 8781695135152958406748) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125905424130211) (lf 9150593950447406153752) (lf 125905424130211) (lf 125905424130211)) (node (lf 647235) (lf 1153057307581481030) (lf 647235) (lf 647235)) (node (lf 8389501029) (lf 990876586591420442) (lf 8389501029) (lf 8389501029)) (lf 3162443))) (node (node (node (lf 4764803079) (lf 878304192388087836) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 7084387488397454164012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272597) (lf 8191345235418162102280) (lf 6510272597) (lf 6510272597)) (node (lf 16980549845) (lf 14898937924) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474323) (lf 1116987274916986924) (lf 14295474323) (lf 14295474323)) (node (lf 16711622825) (lf 9150621013826612281444) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 999876089398984716) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 1062971565098647620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 1117009265149542484) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114341567) (lf 891811143516471332) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 990869989521653774) (lf 131407277777123) (lf 131407277777123)) (lf 3227913)) (node (node (lf 8412526037914533249156) (lf 6862999529118679597084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 1153051258992459884) (lf 1925315) (lf 1925315)) (node (lf 8523735143) (lf 9445669799132769419290) (lf 8523735143) (lf 8523735143)) (lf 3318163))) (node (node (node (lf 1188972292462395396) (lf 1135014318951071772) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1532083) (lf 9371909854331165917228) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 639588117464072204) (lf 14967087323) (lf 14967087323)) (node (lf 136905641238713) (lf 130855843250256) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893331) (lf 963877534721294388) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 999897532694511624) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313297) (lf 8781587004781436207116) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824383) (lf 8560280150977884684358) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122606218043535) (lf 1117015865977405536) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 15839158380) (lf 565315) (lf 565315)) (node (lf 8121032805) (lf 8707800029585975410702) (lf 8121032805) (lf 8121032805)) (lf 3490079)) (node (node (lf 2751782921) (lf 1135017067730141212) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 7674485120582419595272) (lf 6375989319) (lf 6375989319)) (node (lf 8657952873) (lf 122056797306916) (lf 8657952873) (lf 8657952873)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 900822191330246696) (lf 4094009381) (lf 4094009381)) (node (lf 5839167571) (lf 122054918258696) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 9445624768634053771300) (lf 2007267) (lf 2007267))) (node (node (lf 11611119757) (lf 109962438205480) (lf 11611119757) (lf 11611119757)) (node (lf 2023609) (lf 9298023806540972556346) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 6936714439023520940044) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 1071960072789721148) (lf 16846119099) (lf 16846119099))) (node (node (lf 6862900449933387776138) (lf 963877535526600768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399665325) (lf 1044933529236733964) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162520133) (lf 8707556835206096961550) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590849) (lf 9445732879214366670928) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11208532131) (lf 8264898033328603856920) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 130853897093188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742819) (lf 8707601877799440515098) (lf 7315742819) (lf 7315742819)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 1008913529116033048) (lf 4630585349) (lf 4630585349)) (node (lf 129753983254668) (lf 8265105207707556298792) (lf 129753983254668) (lf 129753983254668)) (node (lf 5839151175) (lf 1152996279988027400) (lf 5839151175) (lf 5839151175)) (node (lf 8121131061) (lf 12617023548) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026907785) (lf 810742500255236140) (lf 14026907785) (lf 14026907785)) (node (lf 4362543129) (lf 1117015866312949856) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 129751768203276) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 990906273405468740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832345243) (lf 125357748936804) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401632412) (lf 1062927585371848718) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307766132901) (lf 120955809267726) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224555201) (lf 9445804943405474496604) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413531813) (lf 900812294920142876) (lf 99517413531813) (lf 99517413531813)) (node (lf 876635) (lf 999913472794427443) (lf 876635) (lf 876635)) (node (lf 139104127639781) (lf 1071941381092048922) (lf 139104127639781) (lf 139104127639781)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 109964250284060) (lf 10134560903) (lf 10134560903)) (node (lf 385065) (lf 8265006130714777223212) (lf 385065) (lf 385065)) (node (lf 6510272537) (lf 9445723832432693313544) (lf 6510272537) (lf 6510272537)) (node (lf 16443416757) (lf 17180917828) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147957893) (lf 878307492130979886) (lf 12147957893) (lf 12147957893)) (node (lf 11585104751533025091634) (lf 630578722608611336) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194654) (lf 1152998479011282956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 1071984262045827140) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399830) (lf 1008923973604081750) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 1062947929356861476) (lf 12819226783) (lf 12819226783)) (node (lf 128108608413863) (lf 1071934784022282254) (lf 128108608413863) (lf 128108608413863)) (lf 3244301)) (node (node (lf 6912548903) (lf 9297969746852769595420) (lf 6912548903) (lf 6912548903)) (node (lf 8634058124478226382986) (lf 630578719186059272) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826438291503) (lf 9445723842328297963546) (lf 69826438291503) (lf 69826438291503)) (lf 3391845))) (node (node (node (lf 11342651529) (lf 109964250300446) (lf 11342651529) (lf 11342651529)) (node (lf 11363464596172608782372) (lf 6862999539014284247086) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967070931) (lf 8559928838321111941132) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284664) (lf 129757136912476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 1035935128759353396) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 1071955126732570632) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321437) (lf 8707854071681992327180) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099733975230) (lf 8560289158177139441734) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12953313437) (lf 1035953271707844708) (lf 12953313437) (lf 12953313437)) (node (lf 1859779) (lf 17181892736) (lf 1859779) (lf 1859779)) (node (lf 136904835916005) (lf 8560280120191559106574) (lf 136904835916005) (lf 136904835916005)) (lf 3375413)) (node (node (lf 57727112224777) (lf 9150611967044938924060) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989263) (lf 9445372551661757775880) (lf 6375989263) (lf 6375989263)) (node (lf 1056879) (lf 846766894463025188) (lf 1056879) (lf 1056879)) (lf 3473779)))) (node (node (node (node (lf 1335431) (lf 878287699444989976) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 9298023796645367906344) (lf 7315365933) (lf 7315365933)) (node (lf 14430134419) (lf 140746616209416) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 8781587017975575740452) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105863866925062) (lf 963877533915988008) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564839) (lf 1008916280579457088) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 8117306059743079727116) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492541) (lf 8707755018878469062716) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618172539877081226) (lf 1026927930309902400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557138589) (lf 1153019920293822476) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 738668408778031118) (lf 64328745918533) (lf 64328745918533)) (node (lf 8658034785) (lf 8781713142954398154832) (lf 8658034785) (lf 8658034785))) (node (node (lf 29140078370853) (lf 963880281621315608) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 936857586157355078) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 114359544709146) (lf 16040960235) (lf 16040960235)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 1035935126880305176) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 9150593959243499175976) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 8560181037701221892104) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 122058407919676) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237139) (lf 878307491996762156) (lf 1237139) (lf 1237139)) (node (lf 12953526453) (lf 1117019164847833190) (lf 12953526453) (lf 12953526453)) (node (lf 105785658223678075989245982) (lf 7305757406889440149516) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224653501) (lf 1071971067906097220) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1548445) (lf 138551888470140) (lf 1548445) (lf 1548445)) (node (lf 4362592287) (lf 98416626008090) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040484) (lf 130851414065166) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 1157564759124213952) (lf 8781713150650979549278) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125905424130181) (lf 6641602571436743295004) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794253) (lf 1071971072536854608) (lf 1794253) (lf 1794253)) (node (lf 139104127393965) (lf 8560181047596826542106) (lf 139104127393965) (lf 139104127393965)) (lf 3342673))) (node (node (node (lf 11208351879) (lf 963877533110681628) (lf 11208351879) (lf 11208351879)) (node (lf 532525) (lf 963880282963492908) (lf 532525) (lf 532525)) (node (lf 8120868889) (lf 8707908112678497615880) (lf 8120868889) (lf 8120868889)) (node (lf 974951) (lf 127556637229126) (lf 974951) (lf 974951))) (node (node (lf 810733705035399300) (lf 1035935128356700206) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 855787295844221082) (lf 98415418048520) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 8560181039900245147660) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 1153052355081388100) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12819095707) (lf 1117010368419266646) (lf 12819095707) (lf 12819095707)) (node (lf 8657575997) (lf 1153057305299779620) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266394278) (lf 8191246159524894654478) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162383)) (node (node (lf 15503532199) (lf 900825489059872796) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 8190984947447971807240) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983726) (lf 8781713113267584204826) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3359079))) (node (node (node (lf 106507) (lf 1116979578335592478) (lf 106507) (lf 106507)) (node (lf 103916265447589) (lf 9150593962542034059310) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 6051225687487578062860) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 129757271130206) (lf 8523849851) (lf 8523849851))) (node (node (lf 7895918115861830975622) (lf 878307492936286266) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738221977645) (lf 1112467182681440268) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345474257) (lf 8707863078881247084556) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841401) (lf 9445777909713082318918) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1843359) (lf 1135032463510175844) (lf 1843359) (lf 1843359)) (node (lf 11953940565910645915652) (lf 1071960077420576828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915945) (lf 8560289127390813863950) (lf 136904835915945) (lf 136904835915945)) (lf 3522869)) (node (node (lf 128104447402149) (lf 8264898036627138740254) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040730831) (lf 8559982879317617229832) (lf 16040730831) (lf 16040730831)) (node (lf 1056877) (lf 891802890871013412) (lf 1056877) (lf 1056877)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 128105521160329) (lf 900814494748737576) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966972559) (lf 8707601867903835865096) (lf 14966972559) (lf 14966972559)) (node (lf 1056849) (lf 1071946878650187812) (lf 1056849) (lf 1056849))) (node (node (lf 1269899) (lf 878296496611885096) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759972) (lf 8265006135112823734324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057693) (lf 8117261023746805940236) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 130857722298476) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253513) (lf 1026927929907249210) (lf 1253513) (lf 1253513)) (node (lf 68723839311901) (lf 135799081828364) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 9445777877827245113356) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808609) (lf 8560280156475442823248) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1843357) (lf 1144040762276560998) (lf 1843357) (lf 1843357)) (node (lf 12027736550504384708614) (lf 120958292295748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835670185) (lf 8781695092272004923406) (lf 136904835670185) (lf 136904835670185)) (lf 3391803))) (node (node (node (lf 1335443) (lf 878307490654584856) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 1035937876733116456) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820741) (lf 891787497708224520) (lf 6241820741) (lf 6241820741)) (node (lf 1859763) (lf 9445723847825856102436) (lf 1859763) (lf 1859763))) (node (node (lf 9597722761) (lf 1035935127954047016) (lf 9597722761) (lf 9597722761)) (node (lf 2023575) (lf 9371954901322555981888) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 103363488743436) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658419772) (lf 936857579513495620) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 1135014321366990912) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 936847138313863182) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598382910851810972958756) (lf 8707601871202370748430) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304359002337) (lf 8781650099156684619868) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127556839325832) (lf 1044943977214443590) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941613) (lf 8781496940485470027802) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 1351813) (lf 878294296783290396) (lf 1351813) (lf 1351813)) (node (lf 130854635823270) (lf 7084360466799689891884) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108003719927611542) (lf 8560226073697495678984) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 13288128580) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161240211) (lf 1026915282369413164) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 9150593984532266614870) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 891789696731480076) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104127525053) (lf 1071977664975962180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12684861581) (lf 1026937272601968724) (lf 12684861581) (lf 12684861581)) (node (lf 12953575611) (lf 846775147242684452) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 8781496933888400261134) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 9445804952201567518828) (lf 3547567) (lf 3547567))) (node (node (lf 6641602578041397330052) (lf 9297933718055750565916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925327) (lf 1112518865231642718) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 8560226083593100328986) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342685))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 1122313) (lf 1122313)) (node (lf 417827) (lf 8265096202707324796972) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 9445804897225986129928) (lf 6241869851) (lf 6241869851)) (node (lf 8658034793) (lf 122059750096976) (lf 8658034793) (lf 8658034793))) (node (node (lf 954862087519273092) (lf 878307492533633076) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1548349) (lf 936823497270362120) (lf 1548349) (lf 1548349)) (node (lf 8657838175) (lf 8191291194421656813580) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887615) (lf 8781587036667273412678) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966579343) (lf 1035951068926492768) (lf 14966579343) (lf 14966579343)) (node (lf 17248559293) (lf 13960110160) (lf 17248559293) (lf 17248559293)) (node (lf 57731273498665) (lf 8117504219226196017166) (lf 57731273498665) (lf 57731273498665)) (lf 3162395)) (node (node (lf 15503515783) (lf 954873082634993692) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 6051171642093026263048) (lf 6376005711) (lf 6376005711)) (node (lf 8657952877) (lf 108862657576996) (lf 8657952877) (lf 8657952877)) (lf 3539303)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468488) (lf 900818892795314216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101206733) (lf 108860778528776) (lf 15101206733) (lf 15101206733)) (node (lf 111830139851395718072385586) (lf 8191246171619522560036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1206988891270258698) (lf 878304193193394216) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1564857) (lf 9298167918430513791028) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 8781343810401557757964) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 990895278289092668) (lf 17114816731) (lf 17114816731))) (node (node (lf 32437673631771) (lf 1144021520219095098) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714830349899516968988) (lf 990890333708189708) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 84671925010446) (lf 15504007331) (lf 15504007331)) (node (lf 70927023611969) (lf 8560289163674697580624) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15101075609) (lf 1144052856904466556) (lf 15101075609) (lf 15101075609)) (node (lf 127008023044231) (lf 135805256138820) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020815994978472) (lf 738675005847797786) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408193))) (node (node (node (lf 1089541) (lf 954870333587488792) (lf 1089541) (lf 1089541)) (node (lf 130304812884109) (lf 7896161319033439420456) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443482325) (lf 1044909887320522760) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 8781713118765142343716) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026924169) (lf 1144021519011135528) (lf 14026924169) (lf 14026924169)) (node (lf 3825639465) (lf 1008922878186094676) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 120955675049996) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 1062958370958917700) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832345243) (lf 117661167542358) (lf 14832345243) (lf 14832345243)) (node (lf 7084401006900703232156) (lf 1112516660839645198) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474425509) (lf 9530015758) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358772929) (lf 9445777921807710224476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 99517413499043) (lf 6346391615862070296604) (lf 99517413499043) (lf 99517413499043)) (node (lf 745551) (lf 990906273405468723) (lf 745551) (lf 745551)) (node (lf 7315693613) (lf 999883785980379162) (lf 7315693613) (lf 7315693613)) (lf 3195211))) (node (node (node (lf 4764852231) (lf 864776899690758172) (lf 4764852231) (lf 4764852231)) (node (lf 4362461229) (lf 900822191598682156) (lf 4362461229) (lf 4362461229)) (node (lf 8120885333) (lf 8560280116893024223240) (lf 8120885333) (lf 8120885333)) (node (lf 16980549813) (lf 15570108484) (lf 16980549813) (lf 16980549813))) (node (node (lf 14295670931) (lf 1116999921515298860) (lf 14295670931) (lf 14295670931)) (node (lf 16711622809) (lf 9372081032898448162936) (lf 16711622809) (lf 16711622809)) (node (lf 140202699514015) (lf 1044912086343778316) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445872513899808129212) (lf 1071978764487606340) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 1117009268907638868) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 936847139790258212) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 999877188910612494) (lf 128108608643271) (lf 128108608643271)) (lf 3326217)) (node (node (lf 8412526040113556504708) (lf 7084360458003596869660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 5682227753418909384712) (lf 1925339) (lf 1925339)) (node (lf 7449927727) (lf 8191345245313766752282) (lf 7449927727) (lf 7449927727)) (lf 3342687))) (node (node (node (lf 1188972293469052934) (lf 1144021518205829148) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466531) (lf 9150593961442522431532) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 7305550241306580729868) (lf 14832853203) (lf 14832853203)) (node (lf 141303956185273) (lf 140751448047696) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671562903) (lf 1008913530995081268) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 1044933528968298504) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838161) (lf 9445669791436188024844) (lf 8657838161) (lf 8657838161)) (node (lf 140203773386943) (lf 8707854103567829532742) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592719) (lf 1135030260728823904) (lf 122608365592719) (lf 122608365592719)) (node (lf 581699) (lf 15972810803) (lf 581699) (lf 581699)) (node (lf 7047258153) (lf 8781587005880947834894) (lf 7047258153) (lf 7047258153)) (lf 3227941)) (node (node (lf 2751766537) (lf 8265105201110486532124) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 8117206978352254140424) (lf 7449731143) (lf 7449731143)) (node (lf 7449944145) (lf 127554355527716) (lf 7449944145) (lf 7449944145)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 9297996775047603634216) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 127552476479496) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 8117504231320823922724) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 109964250382376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564851) (lf 1135017069743407162) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 738667309266403340) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 1153024867290349628) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043492070650799079562) (lf 1008911878976176192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021045) (lf 1071955127001006092) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971973) (lf 8781343811501069385742) (lf 59930430971973) (lf 59930430971973)) (node (lf 8658067553) (lf 8707908152260916215888) (lf 8658067553) (lf 8658067553))) (node (node (lf 15235063971) (lf 7822194189957278826520) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 135805658841156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 8781388854094412939290) (lf 8255283307) (lf 8255283307)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 1026904287253135384) (lf 2483134469) (lf 2483134469)) (node (lf 129754989961356) (lf 9150548923247225389096) (lf 129754989961356) (lf 129754989961356)) (node (lf 6376054855) (lf 7674737322161552801800) (lf 6376054855) (lf 6376054855)) (node (lf 8389566565) (lf 108864268189756) (lf 8389566565) (lf 8389566565))) (node (node (lf 1712269) (lf 878300894926897196) (lf 1712269) (lf 1712269)) (node (lf 8120705081) (lf 1135030264822464608) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 130851279847436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 999913472794427460) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 126457260564582) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 1112518859862933518) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705812644005) (lf 122055320911886) (lf 134705812644005) (lf 134705812644005)) (node (lf 141303956119745) (lf 8707908159957497610334) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 95119098552453) (lf 8264898035527627112476) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328519692063621130) (lf 999913474472263760) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127590605) (lf 1153006175592677402) (lf 139104127590605) (lf 139104127590605)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 954848892238331932) (lf 11208302727) (lf 11208302727)) (node (lf 532527) (lf 9150449846254446313516) (lf 532527) (lf 532527)) (node (lf 8120885273) (lf 8560289124092278980616) (lf 8120885273) (lf 8120885273)) (node (lf 9298276040562678857908) (lf 114362497499206) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295670937) (lf 109964250431534) (lf 14295670937) (lf 14295670937)) (node (lf 94905178124558541550665754) (lf 806234502379896840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161129118) (lf 7674737324360576057356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023726687) (lf 1153049056546455620) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10551960982613777367054) (lf 1008923977362178134) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325167) (lf 1071955128611618852) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 1152999578522910734) (lf 131407143526599) (lf 131407143526599)) (lf 3260685)) (node (node (lf 6912598055) (lf 7084387479601361141788) (lf 6912598055) (lf 6912598055)) (node (lf 14832771277) (lf 7305541231908302716936) (lf 14832771277) (lf 14832771277)) (node (lf 140203773452495) (lf 8560289133987883630618) (lf 140203773452495) (lf 140203773452495)) (lf 3424613))) (node (node (node (lf 13490135177) (lf 963877533244899358) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593337380) (lf 9297969756748374245422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 8707502790911056789516) (lf 16846151899) (lf 16846151899)) (node (lf 1121531563521933496) (lf 130856648556636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546503) (lf 1116999922052169780) (lf 10671546503) (lf 10671546503)) (node (lf 33539064438813) (lf 1153019920025387016) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490641) (lf 8781641047976964751372) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445881518900173848766) (lf 8707863110767084290118) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1302681) (lf 1117018061242564708) (lf 1302681) (lf 1302681)) (node (lf 1459221260487139394) (lf 103366106054716) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608659657) (lf 8707854072781503954958) (lf 128108608659657) (lf 128108608659657)) (lf 3391797)) (node (node (lf 3825541129) (lf 9298275991627431346204) (lf 3825541129) (lf 3825541129)) (node (lf 7449731087) (lf 84671522357256) (lf 7449731087) (lf 7449731087)) (node (lf 909393) (lf 7305757420083579682852) (lf 909393) (lf 909393)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 878294296514854936) (lf 1597575) (lf 1597575)) (node (lf 7315234829) (lf 954873083440300072) (lf 7315234829) (lf 7315234829)) (node (lf 14698569875) (lf 846751501300236296) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 9445669804630327558180) (lf 2056419) (lf 2056419))) (node (node (lf 9961593105864873598986) (lf 1008898684836642856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564823) (lf 9298113881832055013440) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 8191093036038052151308) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889361469) (lf 8560280145480326545468) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1286173) (lf 1035935129564659776) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 1153057303689166860) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 7305649321597894688782) (lf 59930162274341) (lf 59930162274341)) (node (lf 8658034753) (lf 9445795929609149972560) (lf 8658034753) (lf 8658034753))) (node (node (lf 55528357437477) (lf 1008916277895102488) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035209) (lf 1112503470458011718) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726115) (lf 120956614574106) (lf 15906726115) (lf 15906726115)) (lf 3293509))) (node (node (node (lf 1122437) (lf 1116976279800709144) (lf 1122437) (lf 1122437)) (node (lf 7449468943) (lf 8486529186987256873000) (lf 7449468943) (lf 7449468943)) (node (lf 118211661586583) (lf 8707754990291166740488) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 127555966140476) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269907) (lf 109964250415148) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 8265105231896812109908) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 8117414146134136815628) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224522429) (lf 1153035862406725700) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1810589) (lf 139651400097918) (lf 1810589) (lf 1810589)) (node (lf 8523358271) (lf 936847139119169562) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004452) (lf 140747018862606) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 1157564758855778496) (lf 9445795937305731367006) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 99517413499013) (lf 6862963500321660567580) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925325) (lf 1153035865829670992) (lf 1925325) (lf 1925325)) (node (lf 1135037413930598604) (lf 8707755000186771390490) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277145))) (node (node (node (lf 13355835527) (lf 1008892087766876188) (lf 13355835527) (lf 13355835527)) (node (lf 532521) (lf 1026930677746794540) (lf 532521) (lf 532521)) (node (lf 8120967193) (lf 8781695088973470040072) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 129755660517446) (lf 2040055) (lf 2040055))) (node (node (lf 954848893111255172) (lf 1116999921649516590) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1126004373065261234) (lf 135798813392904) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338141) (lf 8707754992490189996044) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985967) (lf 8117504250012521594950) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14966579355) (lf 1135024766928781398) (lf 14966579355) (lf 14966579355)) (node (lf 11806492703664705601592) (lf 12617932860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076843046387410583718) (lf 8560181040999756775438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211535)) (node (node (lf 11745419427) (lf 7822284264148849655836) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 8559919828922833928200) (lf 15906480269) (lf 15906480269)) (node (lf 1076488969238724782) (lf 9445795899922336022554) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3408231))) (node (node (node (lf 122891) (lf 1116999920575774750) (lf 122891) (lf 122891)) (node (lf 12685090997) (lf 7084387492795500675124) (lf 12685090997) (lf 12685090997)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 130856782774366) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253401) (lf 109964250529850) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 806234502648332300) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101305041) (lf 8781650055176219508748) (lf 15101305041) (lf 15101305041)) (node (lf 8658083965) (lf 8781713137456840015942) (lf 8658083965) (lf 8658083965))) (node (node (lf 1286297) (lf 1144039659006836836) (lf 1286297) (lf 1286297)) (node (lf 1630279) (lf 108863664209988) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 8707863079980758712334) (lf 128108608430249) (lf 128108608430249)) (lf 3424567)) (node (node (lf 128104447402121) (lf 7895981169550786134046) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972615) (lf 90169080578056) (lf 14966972615) (lf 14966972615)) (node (lf 893009) (lf 936838887815807012) (lf 893009) (lf 893009)) (lf 3449251))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 828755251310133384) (lf 8264916056523206393896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040714383) (lf 9445471630853560107016) (lf 16040714383) (lf 16040714383)) (node (lf 13577380159482921549904) (lf 1153011673150816292) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1155085) (lf 783718703467708456) (lf 1155085) (lf 1155085)) (node (lf 417831) (lf 8412580087702768582708) (lf 417831) (lf 417831)) (node (lf 68725718556701) (lf 8191048000041778364428) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 140753327095916) (lf 16980599003) (lf 16980599003))) (node (node (lf 1515673) (lf 1035935129162006586) (lf 1515673) (lf 1515673)) (node (lf 33538661785629) (lf 891811141905858572) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181475939) (lf 8781713105571002810380) (lf 7181475939) (lf 7181475939)) (node (lf 70927023808577) (lf 8707854109065387671632) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15101075613) (lf 1135043454868357240) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821735768159698950) (lf 122057803939908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 9445777878926756741134) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309885))) (node (node (node (lf 1597587) (lf 109961364463640) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 1117002670025932840) (lf 103915460010125) (lf 103915460010125)) (node (lf 7852499029) (lf 936823494653018120) (lf 7852499029) (lf 7852499029)) (node (lf 1728691) (lf 8707863092075386617892) (lf 1728691) (lf 1728691))) (node (node (lf 1171597) (lf 1116985075893731368) (lf 1171597) (lf 1171597)) (node (lf 9076653869361316282518) (lf 9298276011418640646208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 9395798028) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768237) (lf 990900775847247940) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1286299) (lf 1144021520621748288) (lf 1286299) (lf 1286299)) (node (lf 139100905971885) (lf 999897533097164814) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678058756990325784612) (lf 8781388847497343172622) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304359002305) (lf 9445732885811436437596) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 95119098552483) (lf 8265105198911463276568) (lf 95119098552483) (lf 95119098552483)) (node (lf 1044949476249747592) (lf 1112516664597741638) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501035) (lf 891797393312874522) (lf 8389501035) (lf 8389501035)) (lf 3260743))) (node (node (node (lf 1105927) (lf 878300893853155356) (lf 1105927) (lf 1105927)) (node (lf 130853629116558) (lf 900818893063749676) (lf 130853629116558) (lf 130853629116558)) (node (lf 1108007568553853078) (lf 8707800026287440527368) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 13959299140) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147957907) (lf 1026927928967725100) (lf 12147957907) (lf 12147957907)) (node (lf 16711688377) (lf 9298276029010826690656) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 936825693676273676) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131228) (lf 1153042459476590660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345229) (lf 1026937276360065108) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 98417297096740) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798918) (lf 891790796243107854) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178761)) (node (node (lf 8412526040113757855906) (lf 9371720694350722990108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695883) (lf 1071986465699643500) (lf 1695883) (lf 1695883)) (node (lf 1135037413527748780) (lf 8707800036183045177370) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3162463))) (node (node (node (lf 9740061028098481635332) (lf 1116999920441557020) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417811) (lf 9150539918246993887276) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 78074720927756) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943288) (lf 127557308317776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2080579607) (lf 109964250480692) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026805) (lf 1112503466297262088) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321745) (lf 8560226075896518934540) (lf 6510321745) (lf 6510321745)) (node (lf 141304358756543) (lf 9445669823322025230406) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966841503) (lf 1035951072684589152) (lf 14966841503) (lf 14966841503)) (node (lf 17248559289) (lf 16577593424) (lf 17248559289) (lf 17248559289)) (node (lf 8121032807) (lf 8191291195521168441358) (lf 8121032807) (lf 8121032807)) (lf 3195163)) (node (node (lf 8486285992611741450374) (lf 1008916278163537948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 78074452492296) (lf 7449747535) (lf 7449747535)) (node (lf 7449976913) (lf 114360215797796) (lf 7449976913) (lf 7449976913)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1044936279962452104) (lf 9297969753449839362088) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15101206729) (lf 114358336749576) (lf 15101206729) (lf 15101206729)) (node (lf 2023669) (lf 8707755005684329529380) (lf 2023669) (lf 2023669))) (node (node (lf 9887652997285959254020) (lf 864783496760524840) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1515687) (lf 8265006138411358617658) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 9445426597056309575692) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 1044938474622844988) (lf 17114816699) (lf 17114816699))) (node (node (lf 85232590831888008332066826) (lf 109964250579008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557187757) (lf 999897532962947084) (lf 106115557187757) (lf 106115557187757)) (node (lf 8634112179769926238370) (lf 7674539167076483022862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658067577) (lf 8707863116264642429008) (lf 8658067577) (lf 8658067577))) (node (node (lf 1843393) (lf 6346382606463792283672) (lf 1843393) (lf 1843393)) (node (lf 8486466157489772093634) (lf 129754385449028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 7305649328194964455450) (lf 1925227) (lf 1925227)) (lf 3440961))) (node (node (node (lf 872488965) (lf 963877532842246168) (lf 872488965) (lf 872488965)) (node (lf 103365704188044) (lf 8265096200508301541416) (lf 103365704188044) (lf 103365704188044)) (node (lf 134155184283858) (lf 1062924286098440200) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131109) (lf 9445795905419894161444) (lf 8121131109) (lf 8121131109))) (node (node (lf 1712271) (lf 783720902490964012) (lf 1712271) (lf 1712271)) (node (lf 3825639449) (lf 1008923977697722454) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 122055186694156) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 1071965570347876420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361549) (lf 123158725681248) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808194401697964) (lf 1062927584633184270) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497681061) (lf 108861181181966) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751841) (lf 8781713149551467921500) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125905692565667) (lf 6420223628153316507676) (lf 125905692565667) (lf 125905692565667)) (node (lf 876623) (lf 990906279244038224) (lf 876623) (lf 876623)) (node (lf 8389500973) (lf 1044919782925172762) (lf 8389500973) (lf 8389500973)) (lf 3244363))) (node (node (node (lf 4765048839) (lf 878307490923020316) (lf 4765048839) (lf 4765048839)) (node (lf 385069) (lf 9297996777246626889772) (lf 385069) (lf 385069)) (node (lf 5839167513) (lf 8707854069482969071624) (lf 5839167513) (lf 5839167513)) (node (lf 16443547861) (lf 15838576708) (lf 16443547861) (lf 16443547861))) (node (node (lf 12147990681) (lf 1135014320024813612) (lf 12147990681) (lf 12147990681)) (node (lf 9150449853405299277976) (lf 630578718045208584) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161194702) (lf 1062926485121695756) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9335178535360133824700) (lf 1153043558988234820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 34636696870927) (lf 1135023663659057236) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 1112503468176310308) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 1044913185855406094) (lf 131407277777095) (lf 131407277777095)) (lf 3178765)) (node (node (lf 8412526040113757855876) (lf 900818891990007836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794187) (lf 6051162634893771505672) (lf 1794187) (lf 1794187)) (node (lf 8523735087) (lf 8560280126788628873242) (lf 8523735087) (lf 8523735087)) (lf 3514795))) (node (node (node (lf 1188972293469052932) (lf 878294296917508126) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1466515) (lf 9371954890327439704108) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 7674485122781442850828) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284712) (lf 122060555403356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429659287) (lf 1026919680415924276) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504365) (lf 1112516660436992008) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212113) (lf 8191345237617185357836) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099734106334) (lf 8781641079862801956934) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140077751713934) (lf 1135030264486920288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 15973376110) (lf 1630403) (lf 1630403)) (node (lf 66527500738601) (lf 9445669792535699652622) (lf 66527500738601) (lf 66527500738601)) (lf 3309861)) (node (node (lf 7046766629) (lf 9150593952646429409308) (lf 7046766629) (lf 7046766629)) (node (lf 5302181903) (lf 8559928836122088685576) (lf 5302181903) (lf 5302181903)) (node (lf 909417) (lf 129753378816036) (lf 909417) (lf 909417)) (lf 3391859)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 7315234853) (lf 900825489865179176) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 129751499767816) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 8191291207615796346916) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 954855489308098600) (lf 1171471) (lf 1171471)) (node (lf 1466535) (lf 9298167921729048674362) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 7305649320498383061004) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8117459208518689669180) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 1008913531800387648) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100906021037) (lf 1071933685114978316) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971941) (lf 9445426598155821203470) (lf 59930430971941) (lf 59930430971941)) (node (lf 8658067521) (lf 8781695128555888640080) (lf 8658067521) (lf 8658067521))) (node (node (lf 15235080355) (lf 8264916047727113371672) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 140749501890628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960547) (lf 10335322138) (lf 7449960547) (lf 7449960547)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 1026927927625547800) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 8412724196293774934056) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839052823) (lf 8117459179931387346952) (lf 5839052823) (lf 5839052823)) (node (lf 8389566549) (lf 114361826410556) (lf 8389566549) (lf 8389566549))) (node (node (lf 1712265) (lf 878304193461829676) (lf 1712265) (lf 1712265)) (node (lf 8120639529) (lf 1035953272043389028) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 140746884644876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719037) (lf 1044949469739221060) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 136352864755832) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 1153019920428040206) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079461) (lf 127552879132686) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564759124410592) (lf 8781695136252470034526) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125905692598437) (lf 8412471988117571960860) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695949) (lf 1044949474772582480) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 7674737332057157451802) (lf 139104127590573) (lf 139104127590573)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 954870333855924252) (lf 13355786375) (lf 13355786375)) (node (lf 4362444841) (lf 9298023798844391161900) (lf 4362444841) (lf 4362444841)) (node (lf 8120967253) (lf 8707863076682223829000) (lf 8120967253) (lf 8120967253)) (node (lf 991351) (lf 120959567364166) (lf 991351) (lf 991351))) (node (node (lf 14295670941) (lf 1008901983371526190) (lf 14295670941) (lf 14295670941)) (node (lf 105016045559963) (lf 12013600776) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918370892693662) (lf 8117459182130410602508) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 1071986461069115460) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671579287) (lf 1026938375871692886) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 1112519960850972708) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 7674737325460087685134) (lf 131407143297191) (lf 131407143297191)) (lf 3293453)) (node (node (lf 11342766243) (lf 900822190524940316) (lf 11342766243) (lf 11342766243)) (node (lf 15906513101) (lf 7674476113383164837896) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452463) (lf 8707863086577828479002) (lf 140203773452463) (lf 140203773452463)) (lf 3457381))) (node (node (node (lf 13490266249) (lf 1008913529518686238) (lf 13490266249) (lf 13490266249)) (node (lf 11363716799950966136882) (lf 9297996778346138517550) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 8781289767206029213708) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315186360) (lf 140752253354076) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429708439) (lf 1135014320561684532) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860077) (lf 1153057303420731400) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321425) (lf 9445723834631716569100) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 8781650087062056714310) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15100797081) (lf 1117018065000661092) (lf 15100797081) (lf 15100797081)) (node (lf 1459212463387459588) (lf 135802303053884) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608659625) (lf 8781641049076476379150) (lf 128108608659625) (lf 128108608659625)) (lf 3424565)) (node (node (lf 7046766601) (lf 6420223629252828135454) (lf 7046766601) (lf 7046766601)) (node (lf 14027448519) (lf 693629113969360904) (lf 14027448519) (lf 14027448519)) (node (lf 893033) (lf 8117414159328276348964) (lf 893033) (lf 893033)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 774702708119928856) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 963880282695057448) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 7305757404690416893960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 8191345250811324891172) (lf 2056403) (lf 2056403))) (node (node (lf 11745222791) (lf 1008913530189774888) (lf 11745222791) (lf 11745222791)) (node (lf 2023615) (lf 9371900858127027437632) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 8707601870102859120652) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727329366077) (lf 8781641074365243818044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025421) (lf 1116998270033264704) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 98415820701710) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328208785445) (lf 7674584203072756809742) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926620958785) (lf 9445804936808404729936) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528894308389) (lf 1117002668952191000) (lf 55528894308389) (lf 55528894308389)) (node (lf 127557309112518) (lf 990900781685899334) (lf 127557309112518) (lf 127557309112518)) (node (lf 16846266603) (lf 127553684439066) (lf 16846266603) (lf 16846266603)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 1116999920173121560) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 9150611973642008690728) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 9445624753240890982408) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 129754989428796) (lf 7852433461) (lf 7852433461))) (node (node (lf 1728659) (lf 954870334929666092) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 9150548947436481200212) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 8560136003903971360780) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527069) (lf 999920069864292420) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12684861581) (lf 963886881576763476) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 1153019921233346586) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260004) (lf 846754799835119630) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1157563659344150720) (lf 9445804944504986124382) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 125906229502117) (lf 7084324429206577840156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679499) (lf 1062970470351863900) (lf 1679499) (lf 1679499)) (node (lf 1135037413930598572) (lf 8781541976481743814682) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195229))) (node (node (node (lf 13355901063) (lf 1008913529384468508) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474180087848) (lf 1035937877001551916) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1549304248956272724) (lf 9445777875628221857800) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2089207) (lf 130855172161606) (lf 2089207) (lf 2089207))) (node (node (lf 954862087519273106) (lf 1135014320159031342) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9224227824150620029082) (lf 891811141637423112) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051153) (lf 8781541968785162420236) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 8191291226307494019142) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10671546511) (lf 1144031966183538774) (lf 10671546511) (lf 10671546511)) (node (lf 12953575613) (lf 1466436) (lf 12953575613) (lf 12953575613)) (node (lf 9076870067985174806694) (lf 8707754993589701623822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244303)) (node (node (lf 15503515811) (lf 8265006121918684200988) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472298815628) (lf 8707493781512778776584) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1144045712696787118) (lf 9445804907121590779930) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3424615))) (node (node (node (lf 221195) (lf 1134993976845107230) (lf 221195) (lf 221195)) (node (lf 12416622757) (lf 900822192135553076) (lf 12416622757) (lf 12416622757)) (node (lf 1810525) (lf 693631312992616460) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 129757942218856) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253527) (lf 1008908580441292858) (lf 1253527) (lf 1253527)) (node (lf 68723839311925) (lf 12013633548) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821469) (lf 9445732841830971326476) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841377) (lf 9445795924111591833670) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12953297049) (lf 1144039662764933220) (lf 12953297049) (lf 12953297049)) (node (lf 12027736550504854511682) (lf 135802974158916) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899593) (lf 8781650056275731136526) (lf 136904835899593) (lf 136904835899593)) (lf 3473719)) (node (node (lf 101716168319113) (lf 8264916051025648255006) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 738665110243147784) (lf 16040714439) (lf 16040714439)) (node (lf 8657903697) (lf 990882084149559332) (lf 8657903697) (lf 8657903697)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p35256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116424746db8db61f3c0aa4c879b9a33bc0918c869b9b047c0928dcca043056481050778d1a1bca83ac6e50482177a839c8851176094445850718c3a168c2ae85e2a0df086465950658c5241541b983d2a04b409c81247df8ffa1f7a80fc11d20ca338c091901f1905419608e811f024a4192836c11d19d2047c8108dc6a0c30474676811f20c141ae10d8e68a0d310543144f6583ee3d923f7c7ef0c19419e020812f017a038a832d01f1b81418e00d81c8902b006c0e247cf902a1dae3e7876aa0c340846e5505f87d6399282ec0370a2a1d0a3a5c7bf0f6901be3fa874b00db01bc000806ca0b710947f34fe58cc63f92222c4cf0cc603dc222505188d6414282cc1d904890b7613582dca0af0b34153500588d640127f1c6631fc541562d185a10c51414e0b29010a0a304f4252504f8396413613f82a6a097412477283f11dbd41261f383e51ded411e2748488a08b04f4250504381fa0372808c4f92021410637684d4a07f1b8c2ef503d8c821b3a81dc68905b940e61b98628a06f0b0c1b4503582120a9a819c21b04323372818c7890eb140be08280dc8f7f200c3df502d8cc61112815c46b09a9409e23586e3204d40a6235902789e21352812c4f307b6050423584d50942129437490238c961b22810c0bd0da1407e05e847702294076017808aa037198c32f84d8a0330eec1db90178cc6197c26750158a9e1772335c66b0c51404e017806aa0231b8c26a46ab8d561adc314500f8486178a806c3bd076e153c2ec500b86c20d9c153500987720efc803c26f04da00aa7f6c1631ea53ede2738cee9f53139c79047718f961dc2793c16509a10e561ca8fa909c6139c7934fa9872a3c2c26e8f12872b139427684e91e05075e1b78f57054e0e4c1ca81d7078e0ff4015841b0885135e102810900f1058e0af8163054d074e0e98f4889a7135c1e184d2933303cc22149878cbe0d447d446f38cbe1bca491c2cb0419247e491891f0e2e261a43fc0690eb71d6c400874690e321c47f68fb7133225a243dc17b094921c60bd887110fe1c4c43d500589e61292801c0492003022c3a888030e9201a23d8c7b107693ffe3cb87b49ffb00dc7fdc08b08161d643c487ba9ff30b0406d4ff786960da2339c65d0ce526ae32e89aa9feb1fd43a546778cba19da7f9c24303c617627b1c65d1ec53fc61668f6285ab098c16a480f8f162036407880c9fdf072c1194fed9f6e247a087c46702a2043a7f5c8cb01153fa63ae879790061e5a7f3c36b1fbf00dc7ef8088935716144d54fe581ee3f8e20a84449fc30dac0458fdf86ee232e3ac87890f3d207e46088cb08ba207a7eec7a50fea1d7a405c7c710021eca3c8c7910f26202a3bbc7fd0eed1e0e40787829fb70764121828d04113f661a982429faf0c547cc4fd583b615727e9c3471f8d3f4629586289f9f3ee413b4fcd8e3621927e5c65d0b0219c27e4c6050bf617cc78d4fc783b2090a7e2c61f0d953f0e1aa85dc9f433e8438e871b12291dee1a88fc28e8b1d143bd427784c209da491c70f0e3a248a7e1c08504d61a3c1714fc1839608ba3fdc7fd0ff53efe32486ca85b7021413582da9f7b1a0c3644fbb845e16dc0e54fb98eea1fe27dbcfb712da1c4c48a4fb78e221c7c4914fb58c3a1b1a7d9c64d0d953ec63a2879085b70d1416d47e18fda1f827d7c65d0c8e0b043384fad8a1615727d5c78d0eeb201c3ba4fa98d1e1bca3edc80f0fb51fae3f687ea9f4f18841534fa58d0618a27d1c551054d3e8648f872112d13e7e07d82a69eab09ac7aa4f9d84d6197c3478628916722cc0ce819b11dd22ce462819f11650a16134828485a719fc13182d29eab1a3c7aa49998e32261a124c6830de1091e123829b049126564cc845713293e6e0c981e68da311c408a46cd8da218443664f9984d61a241704f978cba190c4d24f9384d60b6a453c65d1f25225e44e88a708ae225a516c65d1459150633081df0a1a156a29dc53b0c2615027cac6b90e7e127c7c9c2cb0c8a19d27c8c64f0a713e3e164820c9f1b1b9439e47e78fce1e663fa8798946b0a6c1b44a33858e19da1c9c36f072528c632e89ab859619da107c20f053a1bd24d4c6110c3e10ba075c2c904de03ac7ab420f8cbe110c30f86ee8417082c147820e934b0b2c33a49a3934626944d4844b135528be1668676945b0b3433a49a7934e28d451d844b1461269e4d38a33089a28ba4d3c45108ae28b24d1c9a1134e11344d149a188a2115c4d04f8b8c8619ba7c4c0f709960d5c221861f0de53e1e1b5851500660de23a1c08b0ea61d0c3cc83789f0b1d547c1c7e90f853e061b5851d00720de27bfc4170c513df60ef81dd0bb93dee01881f300d53de62cd83d29eef041406d4f758f3a1dbe3e5876e9ee711cc3144f718b3617027b7c04d1edb08f404d4f6b88ee0f4a3b6c0350eda022e03d808a9ed300e47b3c1ed1ecb012c0354f638c8219ca04dc07d01353d8616582068f4320043d04f5f809a026a7acc3570d063d627aec74f1eb720043ad410382060a9a3b2c8010ec91d9e3b388030eb91db60d287530fea1db27acc65f098a1c943794f578cc2076c1534f5586a20b8a16fc3510d1e0b7a7a9c407014506ee0d581bb00553d4632f85d71e9f078c2af4a418ac615b45204f4d8ac614142914f4b81de110a7a4c5050a913d1e0d381b50055) (ReplayFast.packedGroup 6 0x43de840808ea1eb1acc31450f387b21ae42de50f18832131c22150ef889e0e0a37bc73f0e7a1a0c37b50ed82e2028a7e8c5311fa1439687283788f57148c3e987aaa1d71c8c36547e1876e0f142e042898fc20a22874c4150885439e06b81c6a15b0fd485650e58a221702871c1f700d643868368376a1bf101426a411188ca0442085c10b0205437621f80faa16f118c85b50dba062022286cc74f0111435e1c090d586ee1e843ca50d38a320de2868c19d06f112de25b87c90f4d433e3d190810111433632586caa1971e843a350c980661e6485150c78dc64032855c7f10dc642aa862c6e3099d03d607880f50055430e7ad8098a183118425090bf88420dda85ec6230a7d42ee1ac8190a173153c1c750b789ba122a7b5c4031ed542d602b802aa16741b41bc50b1857e0a12857c7470f420e02812c403204942b60248f6ca1570f342ec5049832a4122854c7cb0fb9429e0939094870b178c269854308620e12852c037214710941bb50a1832600aa84fc42101b940ee093903aa13b11dc3f8509b8dc61cea843c045210d42662a28272a12f01240345095817a0452849c02f0111423601b8376a0eb10d47ef501587fe4052838c0490131417610e901ca0b703fc08382a6a0a70ffc1c850498a5a152c28750418092026a81fc40100ba028a81dc0bd01b9409e347835105b9408611e8f5ea0230544087800501313fb601280da9fcf153c1c94fdf809a0e027cac0490e9e3d6c04d4f4987b23e524d0c0831fd9201e30c9070900b01ec7ef480380f6416a400c36b20b91ff603d8fe68e870dac3a147f5880e41d226bc03d09ad1fce201903e8fe3100c80847ef880e414a3f6c4032081043e03f810e83a7196c0e9420f8cbe083a36cc45d1341199e32d8f488a8f196c2a345498cb615221bbc36b06ed0dee1b5837a86eb0dac1ba437986d60de232bc6570ccd1b5e32c86d8870f196436b438586da0e1a088c07f02210dfe1b6837e87070db41c2427386da0e0a04ec07d01390986130827284eb098413a427984c209e204cc07d01310e061b68380811301ec044408d80f60232047c07b011d1fa609390208faf09ac81d46db8db60f8c82447d58806409a306c7fd0c191d063fe87408f131ff43ea47638f121d8a3bfc8030efd1f4e3f687d68f97201c3f747c7900e20123dec8070fa51e1640387848f0f1f2c3c347af8fd21ef23d2c7f50f491df6400877c8017200400547ad90021f1a306c7f10c191eae3f9860c876b1ebc1da477f8f5a0ed23bec7ab07690a263bf82888e831df4144400b8e82002a7afc3ef00fa3d7a7f8c65d1fe13f563308fd49333106c4cc42498cbe09227e5c2cb1f953eb63308fac8da302143684f898cbe3e22517c65d145d3e2e32e8f8a9467197451949a58cba269208bc085022d044e04281128233021408c411b810a046a1cbc36f072d0e3e1b7838e9ea7020c7a940a38106028a377c65f0ddd0b8e13582e285c309ac17046f78cbe1bda378c65f0de104560428114883f0dc420f40958102025233ac65d0ce919c632e86708cdf197433746f58cbe1bd22aec6610ab93d3e3308f4e8abf19842af45598cc215622adc6610ab50e461b783908a1f0dcc2874f4b8cc63d2a220c6630881112633184488887198c22144478cc6111a7cbc5811f2d422e21084a08f931fa43e45087854e041c13f80daa0db1e5c3a4506b87fe0f4a3a8c46f0ea140860419020a0c310d41da83810f5a200c3d1505f876e0f0c2504f27880a11ac2798f26a09701140e44743806e088c28e87429d37014c74d501f8a86162a74dc055054d2716201846b09e613424d6c44f00d1263e034874d8f121d323c9c04b2025019e0338e3707c617f474d41cf84020a9a0e3c1cf0026071a367c6490d9d1e0615d82c501b51d6620b847c8ea311b431443b1806e1d0a033c0670762417c03383b11ca91b6e82583eb07da3c421d8c3e307ca17f477a43aba0aa1762102c205054d0cfe14487930f01019e04183ab02ca029c055833f0d9a422c1f19061203e41b48358067046a27140c18a5680cf0f8c83683b1075a09741ad8ced18920234017804b0eb21d443c488030f8a1d24246848f08b2019a19fc0a702ca0eac255809701060f8437c84f9210e407c72a83ed21261b8c808906b079a11dc23a823520ea3e4c81e8183031226b44e3898f137a039c19f86590db540f639d903d0e79421e1f1908ca0db1a743508f1ca0c33c1c2fd8f0a988f00940704a1584a628521d5c08307c20ec42358165014e02ac27984d1210e422c1f1906b20c233a48368f1d188e0234300802f0eb21d4478a878910061e7c3d4874907c6311c02584310756425475c5061a1160f8c83583e108d6134404183b10bf617dc6768c4920c23c64017808d0eb21d443c488030f3e1ea43a483e31892012c21883ab1d7a42561bc838500d614442a181e9212d421e1f0846b20a6421c1f0846b20a6425284bc3a10b1542561f1909387da39aa848c42b0c51423e01f8203039d42362fe8e5ca117422c77186051dfd422e2fd85fd1dcd422611a81cea10f421c77183e71df9421e2f485fd1dc942160fb806ca1071d24840c8030ea141fe0db820aa0fb0dc41e9507b843a38fa7b2c02f1ec93a5674686991d290b7e13582dea0f3245c493870512411f0e3e187e90f35373623584a08f9f)) (q (ReplayFast.packedGroup 6 0x382623c045188e0732532ca6d08b62992930c0930469497e16e8118a4bb1ee4205525b8316037a835c36f20d542e61ff90b8a4b303bc81652578f7a1fe292ac00d22c9494e2fa8f44a00301240179000a4a30114070924f804a072a926c6b50d7e3a1a925c3ef1fbd49261f4840aa48f01bc3a9524588e2429a921c15120e149060f4806ca46b087c04749bf8292037a4dec4950c961b1a37ac4c506ae1bd2183c3db02960252180c44313450bd6180830705ea29f24ddc9bd148a26ec17389be948b26f417582f1148948a69148a270ace289287bc049238601aa52eca5d0ad62982660cc7d044a3682525c3e509c6102a521c54f0bba090c02e8443072d26f64de8a4305fa292a52bc26b04d248d2527d0f7198129269208a5714920b9c5275241a482292c1798a44a4830bb417f8a429b7735740a88dbaa47f00cc034523d806e022a91dc3e9013548e608f800290ff0fa4024887f013548de0a186bd094548d60a183650d7a0cc287bc21d1bf140463b28f5b07e64042087c52b0ea1000e8a2810f0eba000c87b4bd5809201345ea5157806e455a919c0f300552abe2718435155d48b62aa83969bf3086410a8df8998348b46608213193d267e35a864f0945266e4cd9233133a11444cf523388aa114c559499b955e266c22e8ab0813b0fa404e52318a2e288a54ac30b05e22a52917c2191fc148b610e82170436324a915c3cd077616f28c7c633231d48a62b8856915753f8601b8fe0a44f0f341e192258cc2197c2ec522380624886024806aa43f017c1c9521d808a036a871c0bb01b52b1601990e295830f241e7829900c6401a55fc5790ce91d9e7ad8f5e821f45143b3810e9347268c36c8abd957a114c2278ac0957b2afc22c8ac48db3116c36c845515791e7602280df01ba09a43ce521b9d3601e290cd2190ada15c455c5219944e15ac51152178e9e022a90ac3fb0821430e861874ea427053426852119f0a122a907c4250911483623183e50efd482e3a990810f321ed41bb840b0842136c25144a9809a09ca251c4a3077612a2904c4e70815481e36a84b8a40b11dc0ae84d0891f1f0c247520386ee1f0c245520184fa036a8ffc04b070147f6273842508163ffc1bb51fb824247e601b80888b8f16144d245bf8b7e0ef42e351f78056401c0ee82a68d0b1a1434383d286870d0c1c351f5801a006c0e651f38736015c7f351f187b6050425051ef8e7a1cec32089a487630dac1d851ed8d061c9436351eb8d020b528f4c67b070d479e17f8276a3cb1c0419e835ca3c70cec1ae51e18b36170a8efc6830de547761eb8410a34701f40a88467234602628edc46b08060f4a8ecc0350446022a8ebc7bb1ebd462e8c59094a3ab0f342e051d3825a474623884a0a39f0f3425051cd89e243128e5c041028e02528e4c7bb081546e601791b8a38f46cc20551c588e20462862c4032189470e8618746a383049c0ae9094a37f19742c451bd844638fa8ddc6b909fe12941e685bca373022c8dbd081236e1ed420551b780961d3c3a987a11fea01a42298380a36b430c3d947bb8ec61eea8d9c74d0f7546c635c849ea35f1e943db51ad88ca1dfa86fc16521bd46ae2a982a6a3533d6c8cc51a7803201e2851c033214546962cd85dea3471d8c3d851978ca2465a8d0c1ff03f23d1c3cec0bb054d06961bc879d0f3e1dbc3a681a5233f001c0354f759eea06928cec74d00d5466e01c851d06f5466602683ef0131410e019837700d210848215197837e0a128cac6e30bb1464e11e809ca32304648ad81149edb0fd47b6518f8562195a8c6c4a50942192c342862886a31a3c1a886f0a3170d3c08c51898f8e1a928c3c44b070146160a69094a30709c40d1518181ee111a102c1fd040945fe1f8877ca2fb107c314517ba276023a8bcc23f04820a9a8bbc42b226d05ae0b5816d054d45d609980bd023142be1f58435215d45ce235849ea2e31d248409092a2df10ec20f516d817e45ae21c841ea2d306c4015516780b2016c153509987da4262402c36d1009459600d81caa29f0dbc8a7516380c20a9a8b0ca050ae229828afc0991eba02228aec3d90d7e10b42534f6b8b3602147b5515b869e1f5a8acc0370a2a455e89d80889fcf0ffc7f35155808202528a9c54f0b1545461ee822b008602528a7c59b20d5453610a808aa2971ae47b1511d8c8e44728a4c6d10232451e252815b0fad44e689c8f5e900b1094402514587e6054404e514381b6194c06e514189fe129289fc037042a146489ec08b2277232c1bc51398eba420404551378b3e1674314513584e608ec2a185dc8f831e943e05133886a0e02898c01f01b944be81887b0a25b1d44314859f07a544ae14e8248a253020c20391138b3614cc889512787e64102892c1e900d5448e21290e2a243166c80a50f987e643e288fc1950a9a143a88ec2c10ce5446e05f841ea23300940e45117842a07b487dd0fb0f2544561398fdd1ebd0396017821503da40743ab87530ede3fd43cc901300da0ddc00380fd0842068c13880df81ca004406f5113a092441a888c21503da420e80e90832025443e003876ca21b0844045510b8d5a18a2884c4790c51148e3ee87bd0a45441e1ec85bd220b1afc83ec6ad0ea241f4314510382b2429a880c34d0fad43fe87d8f64a1fb08547b490fba106407287cc1510131) (q (ReplayFast.packedGroup 6 0x246413088c5049a0204010800f25c20b1c88e8673039a184452782d3049e2362169c085068e060c171833485a3098412d88c484c3098416a891905b625d415a82d312f21c4c18782d112060ce41a1878f06b90d0e13082d512320b6c4ba82d312f21c4c040830f046a08cc1688777102d0c3e16983d1077e16f2169c2d512320b6c4ba82b50102020c8f1890305a60c3c117832711de1c74319825511b207647ed82430ac20d5432b897d0fee20341a1430f84c20b6c4ba82d512320ad40cc82d3036623bc97387750f1a478c48183390e3a0d7216dc24d001e007c88e82db061e3fc419580da861f25e412682db223a0b5448c83d1077e0204010800f078e020c2de871704660b440e592d30f0a26ac10192c701710b6e88e83d1077e0204010800f046a08bc0e582cb1ec616f216ac24d07a20efc04082d525e225d497082c70ce6191416d85bd04690b6e007801f063e038a16ac24d223a4bc44ba4261849a0b94130891903060b6c0c7818910c2240c4b0883505e223bc88e860884c30b9413088ef12da0b4e12e88a084c30b9c8de424d8df20b541308903049a0b463bd897d23c625e4040823504660b94187831303322464477833d055618e47d5424d84c2240c46282d105b6253c48c824d11b10b46462825b06ca246213ac34d04850986130891906ca0b54130891904ea0b4446280810042003c1698a4e85a30204964427584c2246416a808104ea0d9411a427584c2246416a8021001e23140e6808106ca293a130c275118a0ba4168833911de0aac37c835d0f1e1ddc13b82610c5618cc45989751142171c49847838c8a171a168c275118a0b4412b88a08c1311744ba42d18102020c16889611262103c03b80b885a707243c1860905a51e0e03b89308c130204041850101710b4e4b082d192624b5c96c858512e909d616a860910f20b443c5878306721e3c3bb827505a625e24a2c62d0ae2195a13ac0810e4625d415a8945064e23bc3198275033208ca4a2c081046921e617682e705d625e447788610e4a1c8c067896125d625d2168c33905a20204010800f010608d411988790f0a0c940e5825511b20d547e3487981021be411a832711de0aac1ae4817833225e43c2832511de0aac31c82748f0b0d64198825d0366228236bc63904ed182637c897d0686205c7d888110f0a0d6436b8861030a258439d832b0c111b5e19c82eb0dad0b5637c83d1077e02142de85c10d763e6448182d512ea4b84391872f123225f44b083390c12218417583431022205c3c28fb10daf47ac1ae810d056621e40ba883486871a0419c808306860e1c46c85c9048d18260428f9912061a0419c817d02e220d443c82b309621b5c40b8fb106ba09741738945114206cc47742d5810a0f441df85bd0d763e6448185c10df24bbc48c82d510c206140be92ec85ab0ce415a82eb06ba1e3c3c587770ff61e0c97a82d50c1209dc32b88ef0ae225b445052f5821a21e40bd817525d94bbe1e883bf0b7a1ccc97752f392324bc60c792ef83124bb64b092eb88ba20d2974c2b50c5a0bb433f835d0f231e4435252e78c6609d2972c2bb25c7193414252e18e620b1c7b1494585ce23bc95f897505ce0bac4778861019e035c41a845b128946f617f890323c625e2652cde1237a329296fc14325954b76320866e8687173c38586810685253e042894ea5b70d3417152d9a5ae25d432389a4a5af115c22e894501aa20d27d5c2751f560d7296ac34d0bbd4b4e010800f25a3447451881caa3c7021418b8f98901f203c8f152cf89e60642966c4a70a2210841bd52cb8d7a12928b8c02f009245c403552c9863208d2963c18508214b162889156a5870e647f352c18c8e0b0433a52bf8582191c14252bd87de44d24b6c3d1077e020415e81b3046e0a14328864d0b791206240896d090e250295dc3cf077e4ae627e84a0929f0d347c944858d8a170a240c481090612144a7448190aa120443443b58f320ed295bc36f06e2496295ac7231ec54ace163872b1fed4ac60f1824aa55f1b9c0b384d4a1333f7484c47cd8ec61f32748ce910432333a956c10500f14aae0a5929ca5530494046514d806a4532953c1fb0aa63e6a952c6c30c514a7e23583f9253d4a8e35e928ca543129425083d30d861ac42159038a53f13bc26a524387e6490a94ec04325394156314905506e6476a94ec22701294a6e16482068e971d2c24651c3a38601a2368c0bd214e11e43689299a28610bc06e5063801a418a2a0c01b0a820e4a94bc05707254a562858558a52703f403652918182055c08a528f85020712946c13b06ca0cda945c1f903260712944c0bb02020382943c5370a5e18a2942c17b014547561dd91d4a5070ea41fb83a4a503101c02e8555072549fe0c291509fbf0fbc7ef45998b2216643d5527d8b360f648ed907707a549ee29983dd04563dc289ac04d1eb61e8489a809aa4f300cc1bb527789da102a909c5050a2a165485486669fbf1e847ad804d1fbe02642189212a4eb012c139527383da01aa938c21d0115422e08e908a8f870ddc3e18488a4df03dc221526d8a6616fa86dc48d0f8b436c3e2526b8242200a908c6bb0b7d46c623584f123614746908808ca2c7017c8b14135826a4742934d0110e9d49960ba84d093bb277493289dea4cf047c808526588ae2782931c0250026) (ReplayFast.packedGroup 6 0x17240cc856102ca4ea49e69355279e01740b6903f26d208fc9ce53cf9dda4e2477f53cd989e4e24631539d8a9e42ac5e5939d1e614f2e2fe93c4a7930f949e3c4e31ff94f163018e7ea64304b499053c386ca04ac0c84311868a0c443eb53c1827a128a9dfc51b00961e841d783b323fe104c90953bd8392072c11a832727654c261f59308a77740c493853b98bd217dc78b53b786e606540154205969a2d3c1025183a30603829dac6490a7d4ece0a184a2a76317d46304599842a383a2cbc5970b3112ee36984baa75f45346f753ad85760a9a9d5c2151bdd4ea6913901aa70b029c9c253a5884a4e929d3c42508ca048c35093a5891e428a9d1c3f126114e8605f842ea73f13cc23587eca73b153c82484f308d610fc21c84d50dd24e6e31485350cd54e169c28caaa733073c0e553978272036a9cac40502ca028a9c9c5d70b114e4620a80dca71f09fc06f5385814e4e129c6d02d09b14e2e8d7856ea71305943ea53878c0a34229c2c5fd19654e0e09e80452703037430489a1820e416c12089a08cd70a9c0e7866b0b114dfe0558bd0a6fb0764104537b868e0da23f3d2e301bd16c61bc87e70b6111a61d684690f9609ca9bcc7a111654dde327842ea6eb3e046f353738bd239aa909c36b0f421df49098272a33f009490e4f8180663e0428e8217102f07b43cf88170e9a467a9b8c43512594dbe034806b01fa07a4928536d8476176a82ac6a90d6a41529b5c69105c14da61c883970a9e0ea29b3c557072d4d963da879724f21edc7fa87b30f420f8c8ff844f22fd4d8e3a487470f2e1e848c39278a6c31e5c851535f80664d761f191fca6b74d547075359832a143a9abd0a31ce54d561f1804b24ea01ac0f58522a6a70dd42d48488a6a31ba434a534f83964d3601280e2a697038c01281cc809f0dfc02785238a0a148c2a447cb8f961f740e953498f2e49e299cc10926714d1e21780e0a68b0304015534384d209b40e5534184de09a4070533f807247f299ec03d020202ec06e50a986fe0e04000804f06f20ddc333863b084642a299dc1ff03f20a9a99cc27f24394cde0e581c9050208d299ac101017603ea999c5f50c063d02998c42106e946ae1cd84d723560e4a997c025038926fe14089be82db05b4996c241207d4c4e2009312a65726640155329848205b47a941cf83f6073a993c0c102354c9623884a69f3715447cd412f817a04bc06e5323817a04c490e532188e2045a984c07f26114c7e8c683d2a63b04bc3bb52d787b64b5a8bac47122e945a60e19168a233004488c531b84d209b40e65319843e379a98bc4650242123298ac3bb079a170a989c6610cc601741cb4dd182b2045a6d2cda5023e04946e84da59b4a048474f5311882a10ba465c08f11960dda61cc3e307ca30e2987c661072d44b61ec912ca61b0f642de83cd093d4bb61db92eca6170fb48ff530988ce1df2920c0fd24814c1e23284631b850cd6134826b066903c6137826b023103b607880ed24394c162128fe0a21311ec884530387ca47f2980c15b0c12421a97fc3a907254bf600a802903894bee13d81c6a5f3184430e853ca5ef1aec8ef51bf8cc246fa97ac3d90d8a050c80252e98c9214f2963c3791fff3ffc52740f381e64b1a40bc039102d0d76380835c8da3049c36851a387e6468a522c71325d10bd617a8a44a3770f648dd50ab880642aa3c5c2b10f15120608e8480a5a73e2c96952af89f24aba4a2c70f128941d61f790748db303f436c4ac1852e2b02979c03121a5437602f90dc85b7158c16d5289807a4a22973c2b125cd4a2e01f928a89530fbc254522d87fe48b255fc645157d427627f92368acb057484e41d38aca074a8e5c3db23954aae1ed92aaa5cb0c7497252f18e5e3fc2977c0ef1fc541262d090489333198c4cc4fcb8c863f2a976c3c50b854bae14081c6890b0f6424252d986de0f4a96bc47120d5448e238812d0949202e36291228973202c25c51b9808a46e2964c42123d54b1e077843d25314a3e8a1842ea4bb194429c523f87ae3dc28f5c03d020a40ea7e1cfc30bb1479627984a0a3c700dc8e0c3e923f946f6022928ea3730a04304905b2439422e846908b23f1467627d8410a2ff012c91f513387c649d2891c471026e129a16bc12b05ae056c089509982ba11dc09581149edf01341f790991edd440629981c8a1930b3433950a18f6a3fca81cc22f1ee13fce1f492089fb700dc8fe4fc787fa0f4a7dcc9ad07013ec601991229f57031c015449189220f4a7bad0c90ea5293e1f284df081525f62108fe092f30874400497586e240e24b6c1f70f223e1a4b0c03323f9253e11585c492630eb420549198c8a19ba481d2bd0e8d23be1f191b891b311dc8e048c59fea1edc90448b3809615ba450c04b0e9e21e63d0856e90c3122c1f28f8324b920d63ca879f1eb61d3404d825300d504d61ed8134902f3dd41bc409987e60262406c42121191e468ce879e8f1f1054220478d88c645fa2f0c3172201176e2f083c50bb51e2e9738fb9231d1e161ee80948eef02f4089460986de0184850456f87d644ca1aec67b0f2247921a1c6350cfe16ac352430f8c7a09da16dc1d50b9a199a16ac62f0ade0adc32b42d187a20f1c0418ff3048d05be07b816e84c30a040e6424d84c20f441df85c1049a25d416892f285a7062406d424d85a2)))) (q (q (ReplayFast.packedGroup 6 0x378a57fcb0115fe0a9a974c37307720f2c2e192e90b814fd61f383e519f93f1630a8fc4a7e700dc3cb93e49f4f11ac1ec84f11f4d4a9608d811502560b727d3c6b90b291ac635892a48c3318647d3432d82760a0419653f1885602fc06e53e785024f9a822c3d920894f9e02293e6a7df193c21786230a794fb61bb93eb88424792751c13d1d454fa619280e0a1170f547dc84ef0e9e1e5484553e786f20ddc288842126954f961bc85110b7d4c6698c8e36a7c70f8c20553e1a3ee078415353df8d7213fc98653dd824a200a962c3d90b7e4c5496284a4a7b7048480852d989b60fa47fe50b181c642c406e5283a5064b641d24fb987f213bc7dc53d987de144a9ebcbb31fc14f562ec87230b11004e012801324c64f4e0be80e2a7a300f499e80e304de0a9a8f2c46b027a4792591c3a10b192c865908b230c5146de1f191b6a79f0f9c6bf501f8a22407a781c0371e054d369d49248a0073f8401b900307d24d3254dc71715354b1608e92c49b9b13bc6e653cd817a049c06d53cb889e492a9e3c39b07214efe35c8e42a77b1b141ec85c48c37186c21753b188761342903c3f508ce0544903536d8a864db29d7d11d0ce6190c0e553ad8696177a9d4c44b249544d61f78403226904c60989094a7470b8c197539d84d209b40e25391829a46629c2d38506ed4e267f09385884a30429c1c11927030314314536f92320b3a8adcf630ce61914253504f808a4d0c00d8059209d0ebe922917522b60eba9b4c26927594d6e3a690969f37016c7cd53558e5e44729a6c4591ff94cde092811f1b8142ee09390ba95cf2b9c85145b18a3a16c2897c591225d2bbe1f9877c95db2bbc57682a6a64b458c21f8396a64713f41ea84a4a38701248e153098cbe176a980d2130761491e2318488a427147428a8deca1530a048545173804a004c071515384d209ac196513d884a300a85fc39922a542ee05e9086a153467c8de4fb988d63f7a781c08b07d201343a78ffd1fc21e848c34ea388e24a4409e8045010a11c485380bd26013a86288913c9bf30e244d14dd78cba197c39e4da18e86347a623c74317f9310e85f909c986b442408d4c018ebe1e9483a4bf98fae409c39d4bc7a60a31025dac3e509be3ff25d9c4251cc52ec629a864d038d2eb62128d7695cf4de43ca4ae5a1021e5c8454ae180ba0e424d0c42518a5165601b849f094a108408e88ca826f11c409b84a48a370a04991451380963ee2234c3d523390ebe099932483bb0f54277917282db4e44221406783ba39a405581dd270a019c9ba87431801019e0b68dd7080e4e1410e80ab03ba020c0228fe108421094033836f00ba4c4c9b49007133218244d080dd027a398a033d385043a0ebc80e874f0f423f84212816d03ba019c76e88b31e05019e0ee8e550fd24e1410e83af203a1d4c7fa874f0f4207746eb83b10a2614447f0842308521084022816d0b92021c03d88b30f26012c5d98bb51b8607a40f58469178e019c90943af82da375c05581dd270a310c5708ae715c62b9402284070b92087401b808324e20ec47f088010e9e1d4c2898421084a1e6462087e9027a2fe41d78c3500ba4da44cc9380875f1e841b583eb086a4c242ca90a882db4e1410e8fe1084a108c9c281dd0156375c10e8fe108420ec42888165080e021c0418045181e0ebc1b7805d262605b49b4903f087e401c11f917920b609fc62380df027608d21d7c03724e21d4c7fa874f0f4208741d88fe10b9201ec28d83af1b423b745d88bad0f2607ac9df4da19e4e10c48ff8e548a37236401b92710ea63fd43a787a1043a3f8421083b10a26146c28885c900f60dac6d08edd17622eb46e08793009611a49b7877d0502019a6d0d3891e4e10c42fd8da11dcd375e0ee93729b4347fc025806705024dba5e5c1ed248e45325e3c28102924d3499b41dd8bfa2f1c9c281dd010e18142fa8f451c5a453410a87531fc24f247fa8421084a3cec79787e9015613cc09e909d1bb64ec411c8bcb1d452f1e2fe8bc6987305948554bc7a70a4f2c0ee80370c0a4ebc3ab874f0ea61dc43d08ff50f320de48468421084a2f1c10a8df91c4242747174bc7884a108431d808727922f1c7138f231e7a13fc84e813d0fd202ac11c8ea11bae315c5e5c11f03da270c22c806c978f101c2b080ab02ca4f349d48bc70a9e05b481f90ab047608fc7178bcb1e6207b409e905b09e642ec12f4bc781564f342e4803726b643f49e741dda7964e1401b8c3903ba084410c821d0c0a17d412c8f451d462f1c79d83e523fa4a8c7974bc79e8a0d94055816509f2305c5e392790ffa1e7c08e874d252606425e3c421084a427473945978b2e4e8a0eed3852796158461c8199006e021c0458fe127921d3c3a98421085210943d08ff50f320de42fa85110c0a17f45e48bc71e763cbc7a280ab008a10140b284f3027a11ac9e09029182e4abc393935503223bf407f905b207e073c0ee93bc987317f401b86051872084410c8e871c7e368473d83e523fa39cc951c2812545368674393890aca39cc9358da09873181405584070b9206642b080370106022c7f0874f0ea6108421484250f423fd43cc8379273a30e402e931326d226649e48bc327063c8a61cc03701161d4c3cc837921021ed47fa874f0f423f842148c3926aa292c77a4c3998ae30e49e3539d880e) (ReplayFast.packedGroup 6 0x19a8c5c0bd2315507601e941ca2db11cc8b6539f82ce4e7a99ac053266925163229310856f0adc4a24bb98a3e2ee2521c3ff14854a860a492a0870b100c1c251b9827646e20ebd16303ad3d266eb8f48a31b0f348c6544b8d160f4a54dca9b156951263ae9081229901be0fb806e976308d45d854478dba176225bc15108ce138c25b5093805e46dc849544588d647c29d4c7a12751510e2578e3aa88301343718403222b177c2ec823b0a8644527bbc3e91eed50fe1f5804b1f8f138c7e351ab80ae46aa850d081214150f646c8da2a4e700c4939543b8456472a896c52b225950e60ca855516a150de09c9150a44707b491150d180663fd43cc90d1244150d67b487490e8e3fd43cb87a10f6e0ddc8ff844b081550ce0df80e0a86308ac2e0542d9f86090aa15c5d91f8641da9b0d0ad26c21d72a12c5012429464e4d490cc878b0f142de5175873248528a3c3f5232543868709096958749148a391748b3308742cc4a9f851a090a54eca9d153e1c5c5614a9d8dfa1c2c54e53ab843a4eaa52dca5914c2113452d5421a8423b443008ed8a84317ec2fb8ed4a837447406d4fdd9fba492aa0bc6d30969504623284dd2767054425b4dbb9b763bca7dac6491f6a14fa9c5c215043a388292fc4471335490630789bb26752b3638e8acca3631c0c38586fd154d45961a9824a959b1c5c56651558532189c2214a558e061c2c52a5141807a1b4284dc7530f3242927f3c47115c93f1e9c5840a9eef138c20591af20e92f0635c9140974b100c2ee4b7b80ce02e25b7c477010a0dbc7e34307845a0c1a5b5c22d22a92da63a78f5b21591eae27c909a8cfb1aec8f045a982921292283c5070b5219f43d54b6387b246c2286c1df0a1a157225bc3f3086a12dc9254ac9858e190c39a86728f97196c28287ca93ab0f5c2e1461b817a4ce4042860f137626a401f8e9b0c36035408082a72676064c0e5802b0c9e25d230dc0bd1352450c28d842f082e497a307c60f0c3526ee3138617085d0bd64dd82f513aa272c17489cc93ab0bec17789d4954b2a945b18aa10e162b225b1c7090e422aa2552c71d0e361c0c5524b5d808a09825a8c59d0a1d2d2e23590c51fca1f5258ac03f22ca01e2261c4c3097a0f4a589c3d90d72478240bc039102e0de257ec12101110266024809895e719143394aeb8b363942048c29705165084048853304192ba609f91508a3f147c5af4aaf8c2e189c134826f085e038a52bc3e92081287e30b8627007a10bca0e4a17807a3dda506c0392605147e5b5941b0a3e18142fa8603141a285c50f85330066024458a8b1b0b3643cc58691fd07c20f8c5ae8b06812309b41348090943f0a5c145820d28422c4a50bc297052a0a2c14c8af315da49ec5684a0da8362b5c301860516d6506c28f8b69141a40747f0875308423fd4022942324824d02506c08704222bfc2df86bb16e1024611591510122073228fcaaf143e0a2c14b8207081218142fa851f075228340f68b6f0066185c145859b07fe44842a785d9285619cc9c9851106f21e7c818874d284a488458d80a7166d28365ac942b16a9147e30185f50c0a189c14c851f141a2d645aa859b21720ffc2a79195088528362fa803303da283428883790f3e1d3403580471fce2dba506c26b142609a450686170516189c2c6858b0ce6153c50b8b7b14ae10bc5e084251439285e17382f3142e1cc4514451f8c4a185c145826b04d214f433a8b5103da28345098a23144e147c15886570ff21dd418782e705e2285c0c189b2943f0a2c14b82070812189430b862705320e848168ae90a7a19d490c8b51174a07b41f19365143e289c228840a95d32ba41458297040e2d8c5758f6922fe2bf407e939695d700cc3a487470f2e1e841bc901f22652ba63138299205a00cc1458297040e505ca128fe10e9e1d4c3d0879906f214442c5854322662d2ca088bcb089e287a56fc6c527652abe57986050c062bd4a168adf07c62b5401c84090c4e0a641d0902d23fa2ba41ec813d0d7213fc8028aaf15d550be1bf854318714e5e134826f00824e5aa16c28b05320a5414b8aed2857166c1ff8b5c96d314cc5b454298ce61622a13c165207d5096a0b808aa84709b41348045039550861368269008608ac0e2541b807a506a995c12d2655507e2cd83d923b550760829340a837185c313826904de041406d9341027a10baa07d40f01355066135826f0256044aa0bc215168550560f68792a82708a4197520b806e455c045811d24152d7614b82950c4e0a642a7919514852bfe57f821916b90eb61d69202a11f08a4299908e96a716dc29f4af195e207b45a9541195be07b45a5403b810200ec85a51a9a3521d3aa07cf5b0f664822a06c4530815502e1ec914e95ff0a5c14a828b05322bfa85ac26d04de0dbc85a49e393c60bcc4ea532b88e203c2579c5f515e544b6298912c8a830174200836f01061502570d2c10601150657085412655502639f873b0cda1b9c15354078ca218a2998c5112661043e298810ea80b00bc140804500961e4c03481e901fa3fb67f691bc931f263c3cf54038d8a4fca986c5112619500635c85be8dab0fb421a88b30daa1e9c3e484b4a7ff22cc65753fd85e6390a9fdc8b319fd4fe6000856ea46b00d491a42239bc6088c65353f7916a067c46340ef81de111a580ce33043e)) (q (ReplayFast.packedGroup 6 0x1496292860b0a51527e11e8e50a757527c9d58cb2a93f4eaca4f55198b360f64203922512ea1d447bc5517a9f23de2a8ac4250f85544e10a9304a51b1aec14082292519426e01b909b24e1544611485beaa1f00dc938550d88de1a14253550b82ca0642a84c28122e653b2965c4ff259552dea5b8bc09a2b0fa41f38d14aa0f0d943d554b7821e46ea2c8c421296d00267ad85910efa00247b6445f8cca117a98fc751263d54163318661071d540e1fb839923b954062fe851ea9ff08449f954fd8aaa4d62a7dc3d70b8116ce2d985b507a54fa69f480dca9f311b41e783c3225953de15d82c30395443688685c2a9eb0f2c1dc822d29e7539c2e154f184ba0f240138093108a0c1417588ab111a46447cc54efa9ce08a4a4b54ed84522d72a23c145253914d61e5837306e20f0429a8575288e18a2a75c6a70d6625d2a74c9ab121d539e35786c112e9069601981a4a1cb20d487254e583da00c4a6550238d0a408a937c29b051a0832750c0370d8a12142de82111d411326264926e8ba707542e98666a9b7166c1eb9472a5bf11ac96f49318f361e647c187b7126212228dac3e92382482400091b490c3137c23188608f733e0c3dc8a4ea8a3100c3ca945129b5538e02b839b00f153861d49280906b01241f480331069537e20c84c708f9537616181d9040d536e3ca87991fbe1edc26d93e2a9b310e41cb54d787f211cc1e954d587ae14c457785c2a2bb0f348ae9176a8af13c4a2b45078c6a141a868c04921a21d7c91d5217806e485a859c033216525b6024896ca16742cc91054d391661f0485b54d180c2155c1c954cf8bea148c8995217a57a485aa66c51121e5532e02492210eb63db2535c4e71ff507ce0f98a6aa99300341c849038096240c03554c7806e0484232920295df1abc314449980fa2bba248c4990921531639191de8ce30b1c33854c3858e1cd4579534f850201149a7504ba0964afaa60c645219152fe23a84cea97b0ca47d952338e4e0c741b440f981f248ca907c3b309ba483a36ac4e50da952ee1f483e718ed52e610894b78a220deaa5ac497085d24ae24a842e8f6316441fa87b080772c2c01d8b9a904f24ac41354b39eba0262a58c6e3207952be7ad87b3149d4bfe210941c955746c45668aaa8803017420092fea0571014279816520553e567ca901c942f09a41378a16915f09ac134836506610ac615888ae95db147c5b24ad5a7720a5c14a828b05322bb40f78ad48087010c9a154ad847648eaa55d155072d52a626390769fd7087465349f586e60f2ca52437b806e3fac1bd49f193ea27c44f749f58e361c544fa54a78d2a25d2a52c3b90b8614faa51ccad042a37a2a50c34b0de514766798cc90a3a326aa4fc21719214e2e9c58cf3042e326aa4ec3cf079200aa111c2231c9d526e10a93c8a93313a426e8cfea92f0ee41e585c490c7218c126802a90a32144429802aa92b14cc2c44ab78afe4b02520cab71481524e1ee85bca9230efc1e784a0a91b0edc1dd84d4990f321c71d485590aa21929b3c06107fe4d9a4f8c70f13e1215642a845710b938f642a8865089a216265fce3d191232fc0918cf09c7b523471e548f87720f24250548d823e04946e7548b9b5e3a3c08f8ccca6d3197432f87369d2b14cc2c64acb95963a5471f4acb8d3a1a6c76149f193ea1c6c4f8455b8c12156a55dc10507512ae632f834b26d12ade2b1856b157528fe288856b147d290655c8567156d28fe454856d12ed28f651e8a41147e2b2a512ca25291615a455b548b944628962b1856d144952262fe85e91d753a46748821b043a32e2a43c5cd0a45521610c821b19f53eae0698faaa2cb07640509164a90746bc9255459824251628a0c105228152062d183d2a8ff00d47fd547d807247023e7c4650f9e4c5aa3dc4e90d324c5aa3cc22b039151de1f7924b288210c41e690c4a11711ac84554759f86477a89dc0332276407288ac04d07de4452a39c66f1f1619042de547187d21e543cc8f5b0f421edc8cc924b095e102aa37c1b314d146068c089990882106408d468b8d161bba1d6c425075a47f2a2bc3d908d61ae45b184a50842515a22fc43509ca117aa36c1d904953de604184071ef151ae27f86b9094551a6373835309a9473e1de91cea31346243fc5333a8d24ccc601546983de07b462654678a3a145c760546586de0e92546ca8d05ce2a8a260c4c12301518e311861d08f916c601c85b0a8c3188c309842e947f15a451f4a3d8ae2159c2b58a3ca8bf15ec7ea438d933200ac1c680f9088d2dae0a28b6aa8bb0a6c1468206a8b7054487b496d806625b2a2cc03715fa51363fe9081289a51623ddd1990f764f8aa2cc7b527c5515e08e87fca8ab05840b3933aa19f00bc86784a8a3730b5c8dc54539fbe51461e692bca89f0fe4208544da7521d3a7e7c2411ea52dae1ee8b6a94d748843a4879725e529a615e92e2940309a415e82a693ff0c2417b8a7c925724dc22a892a915f18cc7e7918e910f22bc12c824f110d22be4418253115d27f64fe8a6913fe12cc53749fd94d627f42568a0094d712bc2588a6a95070ba418182fb15053d9e0188f66a77307b4999c1f71bd941ee10c907a97830f645e04f9b83f63e6a96bc5fd27712af62fe9332948b021496b43398672291236cc6d9157951162799444a87314bca1c40a98152) (q (ReplayFast.packedGroup 6 0x2bd657a890b06de03c477383e917562ea4729803700460f043018efb0bea47f42fe8f011de2444c77f4af586de03c47738e531216384c10a8bab175200dc1e5837300460f042fe83b11dfe144488391c11de1242e7298037002a009c1b78b731216384c6b1914d042a02ac3ab8753187e1dbc7fa8fe103da2f2c939842101fa001c8c1490b96e6394c07883cb0772242c05580670b4a2bd470e8b5b16b2301c5cc821129e654fa57ac0f11ca6242c055806716e6021c1e583b921fa085457b8af5076214442e085bd29ce08ba485cb731ca603c41e583b906e6008c1e08d6f166e2ce4694821512160ec428885bd220e539c7174b73967e2dcc69e4e2fa186390a5b9c36f1cc203c472980670b4a147c05581991836180c5cc953f1d062dcc29994ee9733180c91e83b11fc243ec3a7863b03d61e84a674b3f81e239b24d6c52321dd242e03385fd1b1123a61b7839e90473c642f78f1e84c307dca654225924a23dc173890a81e3089407880b7005200541b78261104624a44a683a5223a26ac2bf88e91132072c4d6894690470dbc13080b7044a03c400a802713420e9459f882308b2116c4b5911d01c1208e01480151066115c41f911d135615fc41181cb103a26b441b4b3f816e0dbc11282611d6226841d283c906e20f0492c8b3f086a49947674b3f805200544aa845712b644744d5857f11d6072c44d8957135b067c7034261844a02dc59f826128ca2686497844b08b2263e49692b71051098659f80b5084a0984078898f19ed098611283c10772104459f84251fca268401480151c5e26b487e81e90b062e6487d821104c254fa4d6c225084a3f940198ed9173226b428883792276455c3cf82112a7e047483ec74d280926b60258029002a16242a181c90422022c3a787530f423fd44d683829fcb03c41b7898f1de13b665e581ed08b2116c51d4e2f844a0f041dc8411167e10944d08029002a44744d5857f03962e645e581ed08b2227a5ccc0f1131e389259fc0b706de03c449483a5044a00a400a894d135644742bf889911d2072c4a3819f016a328c12c8fe093430dbc05b822501e200a400a89a1125225341d289ab223a15fc44c88e90396251c0cf8c06934302dc07889a1131f04f459f422581e20054013818503160372078cfe5027a3f9427e80b5131e02dc1e583c907720dcc01183c106de4c8c2168e2f172e3ac46198b99005e4a8483e89751c863b6434180f1044a023ca5f874f26f23b3a717c36f016e108405a898f006e0ddc3cf874d20623f9421683c926460dcc86c86c51c5e14fc7f08211043a3bfca028c62a1b3390c078953f011d38be01486c5006e022c108821d042a2d747174fe5816a263c210801506e2009c217864f0c96194c7f2914321b200dc1bb879f206206240458211066e54fa86cc3c9004e0dbc7588ec721b204846da811511b205dc9174fe586de047409d8fe51d8e3ac486cc0b7186600bc1e483c129a63b3c27b80af1aaa3f7c86c4fe59c8600a400a803706ee1e7c8189235011e084411281cd292e37ba4c7c0b7002a0dc4013836f19a633845f1804b0066555c7f2842f19ee450c85180fd131d3f9666980b717c600cc1b78ce1163a2c6c21083cb07920ee41b98023078213f4991842d254241f4364868306ee1e543d08fe527f5555e09e811d19a602dc5f1803306de33842108371085e33dc06881270c8a428c647879508ca1e84057920318f2492c9ddc45308a220fa4a6c943129a4ae61b8836f08ba11444169259127d4a663248538a45f0dbc758837108823b3c21a84dd12a9452621294c6a1874f746bc4ddd9bba256c227883e9bbb113422d882e968300541b88027020a4a6259fc3c907724ae2078c2e50792009c1b7811f024a02bc8a48b3f022a05340788ec71de201341f780370432430c04540f1804e0f2408f8125167e046407883b9264613f434484a10842192c4ba922f17312cfe1e583c907720dcc01183c11b6a2d046e98b3f006e4c8c27e84a1084210b4846907d0f3e4eec6ee514987920ee40138d791a2e13f48a45555909e23ec17c8924a9031014041847529014f1e08090dc837b06b40de802a93c7015c9e349d993c60b9c17f89d8aaa70214238940aa97f13bc7f2d29f1fca52faaa8c6dd0d29553e2cd83fb0bbd553624f80d709494e8606f93a101b5552e2998cb09fdb0114140822902763fb2aa4c6051a09551e01992c6aa8b055c9934b6f88862dbc81647c380922b12270c46309c21f0aaa1d5231f5a1762aa0c6610cba48a2338c7310ce129c6239928694df11d49434a6d94e229bc3818a6caa7f08647214a718e121c6c538553d853615747e153e981c24fa495f48a7a582229c070553b849a15ac49b535b80ae07942ae534591664d6c3d442878a0a1f7c30682870ccd299e34186410e461b2224ec49d219926564ca845908ba299a46fc8df0e262372029c08500a64d12a9cc417085d521e31e81d5290d54de3ba82788d9f16dc3675535864e51baa99d163072d459e8b380a2aa63062406f552f803e003c06d46d7855e1b5aa96c1892a5154ae1638672aa53009c00a80daaa4f0aec18c8368aa4b19840f182a6aa4717640f185deaa4300d410f808aaa3f14342ae8373005554762cd85d8a0cb10ac2169064a8cf3b0ca338dfeaa371d6c910460b8d4e16f2294c215194d) (ReplayFast.packedGroup 6 0x53bc11787d11f760f2c1dc81bf0b793f9694280b88fa33eec78081fb246a1694078837306de16dc48d82530be63f9446981990a4a1f443ed81d3123a3d449fb4fbba9de07ec0f48029002a3eec0fd81e901e20f2c1dc955711ba51cc7095557845e53be78081fb01e20f2c1dc837304563f9447294ef0b7a384c32194970a7953be2db891b033e378a7f2c0f107960dcc01183c104d24afc7098ed90b6e3f9432f9106a93f04346d153f7a23a3b620cdd3f7033606744785497921e15fc709546f8afe24eaa32c7190e3e2622a26d46513121c7c4b7534787960ee41b985c30b7a08a486152e7802a009c0704f0184ba07ea46fc8df29ce2b740f68b48925711344aa48df95b607b45a348dd8052005429981ca8deb02b412141fb8dea07ec320865d07960ee41b9801506e2008c1e080271ec644747f8828b220a4d1a0fdc8dd0dea07ec9fd92350b4a03c41e583b906e60dbc46f892b1ea217042c485e12a6a1c744bb8981121223d428282ab05ce18f4a26492b81e23c0476c48df9e0203c476c86f527f607ec2d283710cbe0d543418fd1052e53cc057824291bb3c0444886f501e2237457a8ed891bb3c0437a889103f603c41aa91df11ba2bd449048dd86e21c6c48b84bf1226113448888898c9624aa37acf0127f603c4a3786f48e03262c38089888deb3c0407888910e2e22aa0fdcf0103f6224412a888883f73c049fd80f103f61bd446988dd25ce237a46ec0f10e16238432f83cb0782539c14a82490bba1c742bd88dc8deb07ec78080f10dea525c76c865d29dd525e32f94eea90f0d5c12446f59e024fec078801d0782556c9738a690146521ca4b89890e3e1c1c4b786f51319525e07894650e261c0437a898aa90f03c449289210df61c4449386f5122d07ee78093fb01e207eca37ce1325cf0f2c1dc85810b7929a6a4f8d2c83f703c49fd8f0103f64b9c53487d701625172534c1fb01e24fec7808a6925cd2bd61658f6294d329a4a378e3306b62bd2a37d55728de38cc45a88fb05f6238aa37c8bb0e3a2332973c22f21b2555caac88bb119a29a438388d1204e22dc45a8e3283f74fec1e583c9077214cc0fd85bd0fae3e641a790a683f74fec780923501e20ee400a81fb045604e404a41fba92e08040fd82030a6606642d283cb07720f042e0946f2aba557c472891b290e14942bd857d0fb224848ee8745030a0bc4973555f879614cc1dc85c128de00541e080272abe17742be91dd030a062c06d555f86b617cc749548791ca234c48d94871239557600e83c129e602e4051816321da2ddc1ad82f0a92f14cc1e583b90b793c069fd83cb07920ee41b8949705863c04aae8369053e0a541a583450d2a3f442de555da7f6525c7809559045203c41af955d03b2090c05594dcaabb556c2f98e50aab70f2c1dc83c10bba15dc2de555987960ee42e14f01a92e0b0c9fd8f0106d20c8c362801516c22abca73555787960ee42c085c09e030b0c078829f052a0a6c1a594e71e0251bcaaac027002a53d60c4818301b552fe0c380da9e030f2c1dc85c10a661604780820701624362a4bd497115a52fc078870325c222a2a79c51f1701525ea4b94bf0cbe0d2c1b494ef96be539aa4bc0f1058e22a438d9496a97f52fc07854d388aa2072a5fc8ab0e2a525e0c7889ea8f31c4448b54658e261c644b5544d8a421f643a28276a7f748d47264a35851e28d29bcc4bf088148d630080f0a45f26042b58972a307063406d5113831e3f5a872c65f0d0625d286ccb011972084c64a454586de2dfc2a28b9491bf237c46950c38c8614f284fcfcb0389403e9128b949fcb03c47d992bf1e393f5e7eb896b0e1e25ba7ebc7150e36262278fc4db1ff53c763418ed891db23b438688f89e03234438188cc9db33b64385871d13153b6649387031241384e63189250e1e2482631c71d0e2e2622624c71d12d52eae49c845112592e66414845d12712cfe2b3856911512ce60ed855e95eb024c178c8fb109e5554178946f11c9242e47282f311f5240e451857112ed22d645a88bb05de239245ac2e905ce22d2411c921104a115448941ef8cc20a7c151865f201d04a695e87b281e3240c0538d3d01e20dbc4118561120602c41d18af50252082c48581ef11292bd607886030bee3c72485c6031c3904a61159151117a04a409f81831c86243c174830305f623f449d8fd711cd240e4858cb69047242c65b8e53167e208c1e583b9002a0f0401380b112062bd40268b39173200cc41a83790a222eac7188f71257a024c3a39042975700cc1e583b9045643925cccc65180e49ec62f4b39967e17f47434af586de3982481c36f1cc22cfc72985fd007202c441183cb07822bd46318f4503da240a57acb3f0bfa147c57a88231d112bd6729803907960ee41b9801500460f0401392bd222a48943ca94f506f20ddc288842129263dc4883868301263ecc0714823812e394c07885c915ea019401994e50172532c0f485f51046387459c85e91e392ce601480150a6651e257ac90b01e217d462480b119d9242e57a890b1ca62ce45acc03706ee3f843ca824f0ecd2ce6729890b15ea2d645b9811d16720054013909e96e751348fc4b5995ea394c0788b59023a04f44028f0a96b32ce472980f1002a009c06e80db08423f84a9f82150502387259cc0871216025c07881050171))))) (q (q (q (ReplayFast.packedGroup 6 0x3c22f2c37324b9052e0a58181028a17c40fd80f10bca126c53386218e421c2c4b8414b830203c4310814b0e2e22c20cec029002a427c0e6414b828a17c40ce814b02924afa0a5c19d030205142f881fb01e2052c389877301e2126c194885a829706740c081450be207ec078814b0d36126c42dc64d1f7a1c320a5c14b064a215e11188cc8d3703c40fd8e4f13121a6c719419d864203c40ce8e13033a06040a285f101e2126c38fc72118911c3638689710e0e25aa386c71f0e1a262a0cec5e5033a17c40a2849b030203c457a8721113d188632e814506e60dc4358828b1ec506762f286410be2051424d819d0a2206040fd80f110ae18845a386c90656066a42bc6410cba0dcc1b886b112ea299c34488ed033e37cc17389010e1a24322f2c5e51276215c4d588aa90af09740c045e5830209e638b80f0833b06040a285f103f603c40ce8373093609e49da89630e3e25da13cc85b0e42258a0cec18101e2067438b897a833b03c40fd818110b6318a0c0c32103f603c41b98181033a14fc29d8649292d0676190891b030205142f8832103f603c413c89251c2616ac70188571122067c0ce88e50bca22ea42bc32129d109e61b983710936245c384871b124e248432f8a6716be1ac20c0c5f1005200540c0885704f20ca419581cc90af215c13cc321030203c4709886d223a09e2436c029002a4b4242bc1450be20c840fd80f10936245c384871b124e299c4904181828a17c419081fb01e2060442b849b0c921b2448b868310bf1c244934857864207ec0789497124a393c34d83731d1e14e43218665124106062f8818106560c840fd80f1292e50820c0c5f1028a0c840fd88bb02961bd20a2c5f1064207ec0788029002a051442f89250d9a0ca41958857038a07343248fcb0301215e190885f124a07ec366832b11760ca44728fb510ae246a42fc32103f603c4436885f0a76246ca3386991c9d217e07881fb10da217c5658321137a216c48d8a3f1122067c0ce88d2947f161448749bd81e21a5c1908e1291a722ec19288e490db03c434b83211c261a5c88e832103f6508413cc0f100520054a4b890f0b0a072a0a2c2790289217e70186991bfd1b1e1b8836f26f109e607881fb1c9e1a6472441458be20c840fd80f10052005413c885f0d9a0ca41958145039a19240c0cf1d0d8d05160fd86cd065603c40a28223119a1c7c38388c311a247b432588bf08b60604410414583f60514366485f84f217c43b980f09037194429f4773a8ca06144b742798be2206c42f88b104f2179619292be84f322c447b82ab10da23dc0fd885b12f618f407888ab033e380c46982cd0cee24ec13c85790ee6260c3ed85e503a5234e1b888d311bf191421748d3802a009c9f4485b86e6216a458c1fb06e622c4321946f0a7122c60148015223a072c436c9ab1275217e40d825b119d216e321853e903703c4385881a90af06846f1481b8be207ec3668329065600a400a86410e320734363868311a223e44bf85ad11a51c661b985390a7e160497e45f1864207ec078884f0be2206c43388570e321c34435886d0c821a0c36348579036219c42b911d108d215e42f8015004e09c406d881b10ce0c8442780f125e21c5c435481b8be20c8442781fb01e21c4c38f870710d6217c43691ed0c96215c22d881b0316217a2f8c321109e03c42f8885b10ce1c7c42f849510ae116c0c5881a90b70c8442780f110b61c8442f485b8642213c2f892f11036125442b83c907720dc41b7915b052240b4227885a8be303c41e483b9002a009c43584a70e26219ca60941a8643063c0c18321002a009c0c480db057617c47fb911d064207ec07882351d2229b22f8c1fb01e21d1405a952711be17c2190c321030654b43a281fb063a1bd4078911d11610c8618c831f0642240e0788015004e036c071818d29823f5a47ac9bd01c5237e1e583c10bf30d1c9d645f18be217e42f28eba8be33ae42f88ed691a7068470148c78b56231a458c8cf0e1e23323ecc18900f11f4632580e28e8b0ee400a87448e2313144c346ff947e240a37acfeb1c9d07ee91a81fb1c99157e0c782a98552157c4b886fb12dd157e382871113190aa64c4898b0dfe25aa0fdc6f507960ee40fd85bd0a6254ac1e583b903f616f429885330dea157c0788fd70fa20a140c682a88fa30f2c1dc85c3063e0c640788fd7002a009c8c1455f8dea0b1415d82a981e23f5c00a8027297d07ee154855f03f51d160c1809483f71bd40fd80f104b2233438d818f1185157e1e583b9055217040fd81e91f761bd400a801d058e15fc12c825311624dec0c4807911bd0aa637a92e10dea0c8451a81fb03d216dc91a85a501e20dcc1e0836f0b121f442af91a5068e4deca9382a911a61d144bf870312ed1d160cf863d0a4a1f643a2827891a723d438188f88fa307ec0f485b7237e1bd419083cb07720dcc00a80230782009c1a586832a4e0da414582c5220a433407046f59e0207ec0f480f10fa2440494286f51db2197c70982530be6539c2db88d327262e4a37ac65d0fa244041148f0103f6169412988d327ee539c46f8295052e1bd4a7953f79e024a1407883cb0772525c2de52858fa248d40788b8d1716539c9a38e12a2033c040fd825911751f4678081fb03d21f4445d93fb1f7638cc1098de29f7700a400a91008fa3) (ReplayFast.packedGroup 6 0x1c9449d862d0e5a243c15a86f90ac2195c3fc87c706e60dc43278f9d11fa19fc17686a504b6169445e893f10d90b6e49d862d07960ee41b9836f1faa24d42b386570fee1ffc3ed87d305b624cc3278f910a7a06dc2e142db86de0dcc7ea89350b560b6c7a688d503324df2408c82908b624e23dec37306de161c7a886fd84aa23522b1c563127a1ca40c38c631275158e74882cb0ac624ec3978f628ac73a440d089350b96136c34b81870dfa19ec2c087351266243c2d586350ac60cf48f4881110261ef43e387eb1e9a1a94351860700720c141d64ed984ba243a751c0f10e3a368a748cda31c27097444a46318cae18c444489289b9b0dc432794b49b47063c487498f889a116c4c74c638c8231268728b4b85164ad2463c37306de231a59dc2691673193431448b785f622da566cacd12992bd6341864121d5248646986c9105d1c7e489844b1221188638f89170e3624820a5c14b0c42245a495c833129a4adc4954acd92d6112c4ad492b88ae24aa565c913095a249a468c8d111591e0600a80270f011c26384870312d522261b888889593192c8724a3f8e061c6c4b849ff86e60dbc48185588b9b173c2e648d191a212c443749bd85460a5ca75498d957a4b5c78a497792ce11444ac48d1895612b4468889a929f0dc4329842e928716ac4a8493f837e206a482c3cb077216f48cb85c290c716ac43182f91209243601b917a8fbb1f74455422590ae0892485c909033e16ac47b49098b5622aa481c3cb002a008c00e83c1004e0dbca91951f0bb1218e0148015003a009c2d5886290370dcc40d490186e60dc4134940690af215c48548f98cba197c39c48f592ee20dc22a895691db48bc458c5630ace25da2c0c581116123961b9836f1671231e0ed857d0ab920fe14882a1041920ce4a6883308b611644b5483390661dcc41f482f91ca20bc463882c91cb23944638453128523964aa8459127d237e46988db91b6233c4aa845d12b5236e419883f08a220ba469c3c906e20f041b78441205a03dc26a48d186e20dbc07b8448919f1154229896a918f113c22588329177194429e427984f2061c49248b187960ee41b987d10c8606dc2e18538910b21f446388ce90fb16bc2d6897a90db061c37c893911fa239c17982b090bf12bc4af45cd8b9a261242dc5cb11b5215e17f82ed11c51f7644582ff11211f461b990c2855b0a64156414b89b6052a38cc6430e311dce22b92b88e8b02ec9e3460b8b3e182a389c14325951c461b894d68e1b0d2c919470789e24b7a382c3dd129d0c0e18189fe8e031c2c56646fb806e0de2296c52d223d1a6e1fd91dc8ce30f546e6412f808204ba323c23f1f3518fe03092a68be3190433844c9883213222afc3ff29a1061e34b8186892f375ca04434987de51021a2c05b209d0ab61489324840b080c10242a9877a46320fdc4f11695074e9958ea283430dcc1b7945e833b01d41d0419b8336228c44581a11109061e13c818701e2067438a8916833b061c13c82a903f6074c49386c71226062c488844f1049061e154819d030e07ec0138015031a03720cec2a903a60f241b883c106de067414e829506960d241a282ad06be25c4486888109aa191c22488f912be0bcca21419d8552125c3a280f10abe0f2c1dc85c3033a4eaa2afc7151185125e15482c706d20c7ca938902833b44740ce42a98d36444c07841d384f203c436981d30552125c37d818f1241125e36980f103a609e42af8924855b0f2c1e4829f068a529a0e9c0f1092e17c40fd82ad223a1c0447b863f14662b240e9893a8e031bf407841d3935615e40e942ad8dfa25420e9c0f10dfa25ec47b88ab13060ab40cf85cb03a654dc3ee45f18dfa1c244b7449784f203c437e892484f30d640788e1304f224ec4d5832184ba22aa0fdc015004e53045798ff903030dc424b88de82ef103c1cf414b8c42217a0a2c1770296051408e8015004e038ca6080da82ef44740a5c32101e2384c2f88145030205dc48481fb004e04741e4811901e221b47ac887d021a2cec872814b0c9a215a0bbc1770ee517c619080f11c260c840bb892083f703c41908ed88297051408e8015004e052a0c0c145023a0c840fd80f1002a009c38087050e0e06042f8470781e20c843808705028a04740fd8015004e248449386fb124a0606344818111e91c1638690788e030c84078837306e23e743808705289a2484a3c89248e0b051408e81fb002a009c0c087d08e03051408e8f550792009c08c8711022917c638087130e0e26320bbc85b03f606040a2811d064203c41dc801502ee1b341938281116202541118707117505de134864d21ca009c08e801502ee249c3828917092a03740c5891682ef09a432690e5004e04741e48119002a1c1c386890d092a037445885f102ee2202458c2690c9a43941dc8015064e0a0404a822311a1216e0a2811d064203c400a802706de038c06d92ef10b6125438e891308a2245a42dc14510af047400a802701c61b263258371085d17c6175949e8297125407180f1028a0c84490886d092a07ec0c0811d002a009c0a580dc8303193434483150d91052e436811d0792009c08c890905d6052c6d1810d02ee21f20a5c3b9002a0c9c140809510ad05160c080f10e3a052c0c081450be203c442d849b10db1c844b5485b82961dce190869b9c26)) (q (ReplayFast.packedGroup 6 0x40b41e583c90772008c941807511b5188646d80d112562b32191c19d0296061c20780f10e4e09de469818911b503c60ce814b030e103c1e4837107820dbc07886210d021a0ca508277101e439213bc277033a052c0c3840f01e218843258183291d09de0ce814b030e103c07886810cbe1a0c19e86210a72005401386cd0d920c8c071423386e64a620a5d2e10c82312411980f1033a1e040a5423384ee190432e8539033a0f2c1dc8373002a0dc41e0872f0d5610441458295052e0ca42e38675268615e42ec80b5015e092c11993ab20e509de0ce83b90f8e1cbc1e084110a72299c32083c911a6133c43a85c704ee1c7c71d87f71596097446847f7922e097444f471f865619041dc83c10822171c36488d30dae1c64175825d11191c6638f891684ef19040ce83b90f8e1cbc1e084110b8e14e4194832b00521c6413b904a8e3314e4014801503961fdc38c48758c8214e40ce83b90f8e1cbc1e0841106520cac32e80150d52204c19e828b0cea16149a188750fee066c4088b4490eb190429c819d07721f1c39783c108220ca43548813002a0a2c33a85852686197419e832b0792128421080b5046a21444088ca51fc121ce2bf818690a300a400a81cb046a066c4088c928f8f14e453380f110ea1e040ce4539833a14e43c0c40f030d14e629c86830f022d2c40947818f8e03c429c86830cbe18841a594a110a2539c0c1878106d121461e4837107820dbc407c29902f240b426847c78a721a0c32f833d0d7253ac3648015004e4f4c9a045398a721a9c35987c710260a2c33a85390d4e1f1c32e833d033a0ee41e084110d760f2c2c2857f11ba170405a822e8f8f0f0429c86b907920dc431988d30d92133c3e394eb054a062418047c7802a060c557468980ee083229cc0f10d0221d4078419d8f8e214443b819d029603c20cec8510f8e061c3ed8075033a1ae4490419d830e1f1c42888770c661f6c03b819d002a1904194934310261aa4439432986e615fc29c419d90a21f1c43b86330656061c3ed8077065206743fc92bf0d121c66408819b1bc11a260498236865709ac3448812865321dc4288dd70f8e18cc0ce818706e600a400a837106560ca435d86ab0e320734407807703362d0a43bc183033921d6970814a833b061c00a8027033a1f4c43a865d01b60cf4354911c90eb21440c387d30f8e237a0cec18706de067442887c7124121ce03a892090bf0054013818501b921460138185030e1f4c00a888901b9211e1b7839f074201dc2c448138cba19044ba4811916a23ec45b88e2901f0ee400a8b7b0fff04fc04a47f986e64ed23fbc32b24c10bf617e884705d6238a17ec2fd05ce212a3e3c18706de1f1c564829905163f8c3e992b51376125446d47db86de0e823e9c36f03391f1e0c3836f033a197c341833d25cd1ef647481868eeb0f241e086df099d1c2644f889b095e21ba190c32112491bf6299860a8bcb14ec2f292fc8daf211412e884e856b0ad44c446cf847a00dc89c46a5833637b2340c709147e262a319c6210e7a03c2318c4b112e2217c44044b1896221dc2568874896312c425989548ba722a4158888a8ac70f241e088d3099d126e2c688e50b0d0e1e48488a2867b0dcc1b88b3a85f701cc94d42e986e24dda15ac5af11990aae31682b52312195a13bc32524c1082632490e4830f061c4878277125e0f2c1e0872101e2082439d893d0e7a0cf412e825504b6225446a88bd0342174c2f095350bb223f447391650d020ba41558873101e0e1a104c20905f6061c13b892f121e1c84078873f1bae0f041dc841107960dcc1b8825d04aa225446a858106aa16f4033946d0dba18a432289a112510bee0c38277125e243c39080f10e7e24ec1e083b908220f2c12e88950b0224cc2de85ab177108261048187121e09dc497872101e2375c1e083b908220dcc1b890e529d61aac32688e709360b9c71f85fd1c6d082613b892f030e243c39080f10e4624e41b9836f04d209ac14582970c2e239c47e825d04aa096c173889511aa22f42b38f510f1606641048b530b0d061e13b892f077200a400a801d0782009c0c382fb06961c9c07884110ac609ac14588fd06d218140bc818328322cf4439810d10a1174e1b9836f0b92172c7a789348ac71c9c87280f10c821c6c49c41879276061c17d872b04ee24bc0c48b988937409c47e42fb84ee24bc469892d08a60bea16dc8d3175509de748856312720b6c13b82b50572243c17dc189105109de6d18939127a1c0c078856706e60dc41ac87390c621fdc3fc87db0eea09dc17282e911fa09ac34482fb11ce1934314829f0fad0bee17488fd0d120b9449e83cb0052005400e83c1004e0bf417d8851117a126c2f086cf0bbe235449988e50ba624d2174c2e705d2239ca9a88bc84ef096c45e953511ce18cc13b42db9d22158c49c85671d461be4392872d1276243c31682b50cae1fe43ba82db057a0b24473882905fe1b5a2b3c37306de15842b38fd512690b6e748856312723a8c396890f05b601cc35286fd1f1d1a9674882db00e6158c49c8ea30e5a243c3de86a50a66081c37ec1d90df91a962b189391d461c9449d872d121e18b415a86f90ac2195c3fc87750f7a1a9412d88bc8d4b24fc8f388e685b7158c49c8e911d461cb448782b50e4a1be4408892905b61ef42b189391d46) (q (ReplayFast.packedGroup 6 0x67413c81870e7e1e0c2c28224815b067412b836f06e202b492c87bd0e3209740c040ad833a03c413c82570e76061c0c083210166052433483b9079602b42de88f9002a0dc41b78305073a05dc9a18af0860b0674078827904ae1cec19080b3029219a41dc83cb015a16f447c837106de2ee40bbc9750dbe11040bb882e850f137c3dd417786e603c40ce827901660524334837104ae1cec7ce832107720f2c05685bd11f20f2401183c1085e553495081771c7d095e05980f1033a09e40a4866906e2095c131c4ff085d095e1c380f1033a09e40a48729030202cc1e580ad0782095c4148841108620dc41685790cf618dc21185d90f9620ea12bc19d0302217c22782868303095c1b7886f04c6130444d81811132061c3e3844f10390606078819d04f205241318729115a22ac05688a30c6a224419087bd0302207442282b3060a0d72131c0f1115602b4451863504ae21bc0ce8891064202cc13c81490cd20ee41e585bd0df20f241b98371030e1cec2bc8f9d116e2294446889b0cb61414131867f05da38fc1a188090c1a104c44c85a9085d095e19080b301e2067413c81490cd20ee41e580ad0b7a23e41e4837306e2008c1e0836f029a1964259873b1f3a1e0422084af04ae22ac446870911320bb45e1842f254238fa257c7d1096619640ce8911122e1ef4229882484af1f443c084b30cb20c8405980f1033a09e40a4866907720f2c05685bd07920dc412b885f0fee3f8421784af094a051c67d47d1833a0dc41b788230f030674078827909661cec0a680b3029219a447c83c906e20f041b784d10b9f1b7c816829912e912ce32c80b301e2067413c81490cd20dc41b784b3088213c4217885f113112ce0ce87d30f0203c40ce827902921ca41e483c1029a10c426c84db064202cc1dc83cb015a16f41b7818700ce15e42ec87d109663bd479d8f0f1afa173c8eb93e28fa30674493825d115919663e88851050f03c40ce827902921ca426d832107720f2c05685bd06e20dbc2128287088213d427880671dda3c1c6ba948327c50a1e2148423084a0c840a480b30ac202b4078819d04f21be44ae895712be196433d81870d4615e440489590b960a1a428c7d108420c8405980f1033a09e40a4866907720f2c05685bd11f20f241b8836f0e76127c2128bbf12ea1b7c411c4410fa7244c12e889a8fa310942098421029a0c8405980f1033a09e40a4866907720f2c05685bd11f20f043e88729030e15e43e3840f0bb22ee44ba8679089e10a440e883b108620dc3e5c5cb16da1f2a3e8c431064203c41dc83cb015a16f41e483c106de127c2688eed086a3c8a3dec0b301e2067413c81490cd20f241dc8371085e034425283878f8e061a190c321070e02b40ce85ab12350e1e12e80ad01e20e1a190c0f1033a0c820a4c0ad01e2067413c81870e7e1ce43e386c711ea05242d580b3015a16242a1818701e2067413c873f0e721b1c3e384db0f7a1f4c3e893e30f6a1e5c6ee83768fa3061c078819d04f21cfc39c86c70f8e1f441dc83cb015a16f40338d6b1bba435425447d381661ef405685890a86061c078819d04f21cfc39c86c70f8e136c3e883b9079616f40148015000200dc01c88230fa633a470c9447039253c471f47d387c64f8c8d782728f7b061c078819d04f21cfc39c86c70f8e136c3e883b9079602b42de836f1dc6019c6af83e924921ed43d987971eb6208c6ee83770002095404d414981e2067413c8739030e1cfc36387c710ed02ce0c383b9079602b407885bd033a09e41e48373005200541b880230f7a4a0c3e8840f01664b0439d81cb044a10843228f9d085e05dc2528149194a3f8442842258f7a1f44960802307960f241dc8187250601d497340ad844a02b4078819d04f20f0417487d30fa215fc23447d390e602b4078819d04f2061c3e985830afe1cfc363882304ba22044544823833a208a439c0ad01e2067413c88730e71217e12e89108fa303c40ce8279030e103c39f422581e2067413c80ad030e15fc39f81870f8e217a0bbc19d01e20892056c0f1033a09e41b780ad0fa2061c0bb873e90af0f9c1f48d448fbb0f2c1dc85c30bc902b60c387bd015a03c40ce827907960f241dc837100460dbc20792830e7e01d43218675052240b441740ad86de02b41cf8186815b0dc4327842f06e63e4421080f1033a09e41e583c90772008c1e0836f09f647744ea84a52a9a23e439f873b268e3d249418211012619d47ce80ad1fc2552c145828f12ea3eb436e88dd10ae1f742b4898291bb0dbc6348cbb1ede330a46ac3cb06e60c6414094a4833b03c40c7819d002a009c45a94f491a30c7c93048b786e20dbc2658440916b0f241dc889f81ae12944a74881a9a6226a43bc95d1312115442048759286251a407c5ab106d1f1e20787d28e3f052c73f46a5a5fa14ec352471383b21772366c36f016a02c41d14681830e103c3ed45398afe16f20cec015004e06240c180dc82970dcc1b788ed1faa1bfa078c19d0296061c20780f10c960c8e1b8836f12562534419896b089649644ad40f181e206740a58187081e14e41e483b9002a0dc41e0802706de0c8c3198dd70d06439419e8299205a1a041ce88db0c4203f455780e3016a02bc0ba871308421344366907b1fc11b361b78ad115f22c1c587803326891a061b8836f0532) (ReplayFast.packedGroup 6 0xad20bfc27705a609e410480ad1c9a00740568145002a009c16a80e10f8e05fc39f42d587720f2c2de8dcd07720f2c2de8533012602b40a2873f063e08ba169d55904f302b40c38e4e84ef061c10342099162158400e8279167e01dc83f4207803a02b40a28015004e038c06d87c7040e2e3c5c880b303121cfa103c0ad028a0f241dc8371040e10bc35c84a4840f0f2c1dc864b0c9e16f20c3c207003a0dbc0c3858300ee0e920c3c2070a86061c13b80ad028a0dc41b782090e4e0a645be85e9205a2e4c3718b87086a1f4a13bc01d015a0f2c1e085d92912103c13b8632830f081c2d2801d06e6005401381870a7e206c3278323056b1f1c070421b8fb600720c3cb3f040e16940bb801d015a05140ce88cd0fba4bf40c385e905b614d4a44840f118622d43b9419d803a02b40a283cb0782086c0ce9489244a14d4178421b815a051400e840f0e7e169449f9554840f150c056814511620b54103888505a61624747821b0e6e1cfc813830503320ad40c18862860b169400e86cd04710b4e44285a50462221400e81b3108e22142d2801d015a051400a8027081e1cfc46882d2856b22c405681450df226244bd88ab0c5e0ad217ec64d21ca18ca103c5e9040d068600e83cb07920ee401181a085e302b42fe8eb6840f150c45882d5040e0074423801d05b6103c19180b3815a05141b8864b016610ba103c01d015a05141e5801506e20f041b7826904d60a641458297171606745c98b750b12103c1ce85d9040e40b4393931b0c420bf417842d5803a02b40a2837306e20b5435e85e905b61aac0ce82f7881e0ba64dd832285b702b41e583c1201d0b562a180ad028a086c111c3650e7d086e00e840f108d05de10881770466086c43e8224844302b41108e3304220ee400a80ad0ffe088a10dc177042208cc056821b1c9d08960568e4e844302b41108de28437084405680150436085c16a931b044a38ca16ac0ad028a0dcc1b88b471be62d2435542b585aa141492b852684af02b40a2837306e22e345c58ed10d56086c747423387960ee42e04225815a05141b9837116c21aaa0bbc25902ed061e1b980150c2e4e7429f41778422007405683cb06e600541128257046605dc30b8b8b294a160c9ce417784ae08cc1128211003a02b40a286f902ee160c0c38ed10a760ad40cc85af11ee086c3c5417784ae089405681450df222a40bb82db1036174a16dc233115616bc0bb8e3f015a2e4410881450df20ee400a92fd120219e415588910636025437a4177815a08cc45585af172208442f2801d028a0dcc1b8830905ee222c446865110363e7429a8177115908ce1088543003a02b41e58015078208cc3fc8583273a08242ec88ad0b96394212bc22504220074056814507960ee42e182570b062e2c5c694ea84af0f2c1dc82110b860b6c2a180ad028a0f2c1e0820929d6176412b88ac85b702b45af42b9815a051435d8b7516ee53aa112c211044a09e62b080ad028a0f2c1dc837306e20f0459f85c325d2192435d81b904f2489448194eb0e4e3e744088b7484f302b40a289bd0ac200742a294eb05161a22112c561042200741e583c90772008c2f281a180ee4a0a0c3c651037227d20c0c17d094903c62e6885b11c1007600e892901e2007449489a1015a051439a890f03023e5c7094181815a0514397893b0e521cd448783cb077216f449985ab030206847094181927a02b41e583c1126a17640bbc5cb1dad03c64c7893881671aa44ba401d82ee03c411280b3030e02b40a283c90772005400e8279030206744ba8f970d5201e444a80d1094a530c76c417781e202cc0c380ad028a0f2c1b790f304f205dc0ce89751d5a03dc49684351d9613c43ba40f7815a05141b883c106de110481680f70dbe40a2158c80f1081089611280f18c9e191407842258166061c13c819d015a05141e5837106de25d411286df088224b415890f302ee0ade75684351d950ac60598187044a02b40a28279033a25d435481810e561604709890e844b02cc0c38279033a25d411289ff0ac20ac42b98180856302cc0c380ad028a1aa449d867904f211fc37c83cb21e603c44998177185e068431a88950d4620243c481ed0a4908960598187127a09e4056814507960f0449a85d90b9630c411290f302ee3b5a112c5cb015a05140598279030e06744ba86a90302160444a85691da6089476b853303da3812112c0ad2911060613c80b3030e06744ba8181044909e605683cb0782198432f9225126a24f412bc5cb1729089649c847f015a051437c86790d5224ec31686a310121fec15b88950ace195c8c782b911ce035441441818166061c0ce8181092a2b2416d892e830324e41b985a51f22158432780b3015a051437c893b030216bc6e688bd10a624fc473830b056106760568148830302b40a283c907720dcc1b8893b0e6e55347ce886c81e302cc0c380ad01e206040a58b8d02ed061e056814507720f048ce418181e202cc05681450782161c234866102ef02b40a289330b5624ec32586a912ea0526a808b8081e302cc0568145079643cc1b8836f1d5a24e4499856b1da2126c0fd844126e23b2a059c0ad028a1be41e583b906e21b24174842f129e16f4322893b127224cc473856b05620c2c17f830910a6243c46888bc815b02b40598077030d02ce34080ad01e2)))) (q (q (ReplayFast.packedGroup 6 0xee4059857f0b7a009c27c8eca804f02b40a2801506de0dc401384f90881009e07b801d06de0054207839f0afe02cc0bf4015805202cc07b801d015a05141e583b9034215fc33485bd040e05dc00a802703023b2c0bf80b30296114c22582b101aa250c0c3418187720f2c07b801d034202cc2bf85bd015a0f241b7819f086a3ab40a5845309ba0ac40c08ea6833f02b40a280f7034219a432e801d0afe081c0bb801512ea19e42bc856101661be44ae895512ae256426e85ab0a0a1a8c29087891011005601480ad002a0dbc1348b7d26862e1c5a38435033d05de10380f70cba02b40a283c9218a1dd44ba81771725081e07b865d015a05141b8836f0882173c46941a1803a0f2c1e483b900460dbc1cf819b816e4a0a014c0f7003a0dbc03b85850749009e05980f70cba0074056814507960ee4014801506de15fc33485bd039625d43ba80271c0637ec700843502ff25742d58956804f02b40a280f70cba19a44ba87750052005400e857f03960ee41e580b30b7a0f241b880230782009c0cd819f034210bc0bf80db028e4a8411b419f91d6255c0cf889a83430ee41e580b30b7a02b41b7818712160ada0c3c9630896251a0bfc0b307920ee41b8842f01a212920bbc0b301ee007405683cb07720a2c30b86750afe16f42f48b8e816703dc00e80ad028a0f2c1e087230e5e158c46981770af217640598295052e2e4c5c380f10c62028412540b381ee007432085c7015a0514397872311a6158c19587310cba0f241b98371004e204c35580b30d5220bc0ba863102363afc6d68e3b024605f436b4177815a051407b872f0e46234c320865d02ee19d4417828b016505de00e83cb07920ee401180752505052e4b785ab12c503de00e83cb07720dbc07b817f02ee052c20785bd0aea0e7a0a5c17f029602b439f814482ef05fc0a580ad028a1cfc0bb801d0f8e20ec4c0814b02fe02b40a287390d8e11544ac417f829603dc0bb82b902fe24740c3826904d623cc1738906830f05dc0bf818712ce03dc05681450d660f241e094eb21ca198c80b898512b212b45c4418782ee05fc4c080f7015a05142d2801d081e2224a79894929d6198c226895882ff03dc05681450d72169400e866129d60bdca79414b81ee02b40a2814b0e661ae40bf8661030d05fe056814502961c9c0bb898501ee1ae4399817f030f0ba4a75417f815a0f241e08663202e2e240bc84b0829703dc0a585a50306081a0a5c2bb07960ee42e18319120903de0bb801d01ee052c0bf8583118e23244b985ad044905fe0a580f702ee00740bf8575114a0964464417f81ee05fc442822482ff02b472780f7029646fc00a8029039202b40a2837306e205fc134864d25ca1aac1428187057e22241108821117e116c466417f81ee005401481c9015a066c6f1414b81ee02b40a2837306de06842f286ff0e3e052c5c686a5110a15644ff86dd0679052e0bb80f71192052c38f825710f903de00e837301ee103c0bf839d00ea08247c88832841303dc0bf801d073a01dc05686ff1c9905fe07b817702fe260400e840f12ce0dc41b7897708ba496441d417f82fe03dc00e840f0cc20c8c00e80f7081e02b40a280b5160608d4059822282ff05dc07b8225003a103c056814507960dc41e0836f0412309410d817f13021764371844112ed05fe04380ad06de05fc2fb8eaa82ff007446380ad06de2dfc07b840f005200542ba817f1fdd086e108901d0e9e3d6c056836f1d5e42b40578d46841303dc1128211015a082410d85e91861086e10880f702ee082405683cb07920f04013821b185608cc5f484a9257a1ea43a78763011a466408e814d02a204545fa4233815e03da10dc01d081e02b40a283cb07920f041a486e309aa1fcc0508be884130074207817700964074017874f0ea61e847fa8383119e01a207bc01d06de03dc1d0419d84a63d7a07bc19d042203dc08e80930bfa007403a8177015a0dbc7568ccf07c602343a790810f421ed41bf93bb081503de00e807501ee54a20cec01d06de0e7c2b080ad1d72082410d807500ee03dc5c08b8306e6005401380e1016608cc327819d0a7d08ce01480151fdd0826058821a81ef0074056814506de03dc5c183a102fe13fc0c28b40830f09a4056814505fa1cfa07bc5fd01ed05fe13483c907720c8c059889e81ef08440bb801d015a0dbc7568eb907c60e8403a80b1199e03dc1bf82730862000478f88da81ef02b41b78ead07c62e4413487a30f4a42043db808b081600d426d84e71c060a0c46d8ec301ee25d20bbc27904660f2c1dc85c3003a08cc056814502fe0aac48282bb0e7e103c1dc83cb0b7a06fc13b89010e721b741b786df0db6136c33c820902ee0a4c15a8e371be6061c049947f19710ad6149817f07720f2c11985bd015a0514155890505761ce41b9865106e23e7439f8185109e212c176886a852705fc11980ad028a0aac48282bf07920054013811d05260372155c17f046600740568145002a009c18c83250e7e1f1c06e817f015a05141e482939782253a0c3c233030e02b40a286f910ce213c155886a84ef0ee41e585bd0ca202b40a2829311f22354482423382fe09a42a180ad028a09e410486bb29d60a4c5c692e30a6608cca9a858882ff09e40bf82b504ee02b40a286b905d253ac0c18dd6856b007400a80271112) (ReplayFast.packedGroup 6 0xf8c0538273241234ca139c0a70b4617f429387b71fea159c2d4927b07c610241be83a104e64cfc5f245a986fa095c5f845a3814e0f8c2d192091a95168e2fe85270f6e3fd45f48d511ece49ec68d458597e23d9c69245818806142423486cb0a9646522b3cd7517da49ec7b38d208ac70eec1db86ed02ce13622adce4b0692394a2acd29121751516273842526a514fe09c83490dc60ef41e685a3253a1fc40bc903c8a13100c284453988ea0c62293c0b10bea14fc293853918c114fe29385e701623062293c5fd0a4e17d474245398a4e14d62fa8c188a4f04e48a880a70bea37c41f18f671fea1edc2938ff31ce9149e9048d768a4b08a497545218b1e01fa284c4750b460c62261c0671d8513069fc91fc8797101c1ec859b06de489411b810f079512d6201846b202e0f6c04083210b46051c83291ce8967102425642098b36082420392248963090c2ed44af8812393c256c0671a71126e69280671c05099e1338746892b100c913901689230e84139448fa4f23d9c9d48746891b00448d342738f6e3fd40258033224a1ed43d987970f420de480f827288d3100c19183ec889b118c21a84b506fe1b4c213c5432a39104e2a58b5084af1edc7fa804b0066449412b43ed880648947b98318857f04bc83382bf25c501fe03f91ac87a7326c7b48bd887971b142de43c989c63fea1e0c0d503950e160a6823b070906f6273947e802b00540de4053802a014a1dcc01529010ebe00a85b2873b0054a86438d802a4c7a1c3c01520450e0e00a849081eb005407a4373802a4f8207cc01501f10dc600a8faa86df00547bc435d802a0e321a8c0151ed50d0e00a84c2867f0054a0f433d802a44b2195c01522d10ca600a927c864b00548034323802a1a12190c01523b50c7e00a91f6863700548d041bb802a06ea18cc01507a50c5600a8f468057005401543138d8a0c2e1f1830b04223f847fe920b0842136c986430ba7e61ed49f184db25890c26114926c860b0a048474263811a42043da8262846f00541ec8f7929f208da17ec59b22690bde247837485e3119c9d942e9a04e176a16dc7b31fe50b5680887b285a7166c1a442b98d3a13ac3a59248850f054414342b78d260b8215ac46309be1232158c42509ce480a155c41d250d082600a859b07ba3de42038081283e0824a7c854b292643cc0f8d4752a39002e018804b06da1ecc00587b303e21e8432d91328527198498441f180fa00c402583e306da1ed43d987b71eb61e847fa8f5f233244cc8ff806b03aa0d0407481f10e820cfc3b487e50a9214243bf920d04f311940a9427786961c9c8ef426780963d6c3d0923b26da44ca132c6e32a8505ae0b5916684c70f8c90442578066019420487b50f661e5c3d0837922660e8480f424b88d6473211bc22f23a908cea0691fe844b07aca67422187ca516a10dd1b3149d082600a859b080e020c1ec9517220d081e27384251262428a0f3c61508f9077e35390f4839307240e381950ca618a20edc1270eed002e13282670015068617282e105e9067e19392e28337076c2bb8fac830f1ae41ec92c50422165490583cd299906060c089f904a6280a0c0c25d04aa27da0bfc4190836453c2ad41778c9e41a20a5cedd09ba3b7a09bd1c5062a04da099c13308e202f48c8924507b621ea0a2c3d910160eba07bc6031d0503c600a8351283e261a059c01503be079401540ad802a0d549f040558ae63eb2014c01520ee512c3794027a4323eb4914402386da118c830401d80aa079a00ac0b301e20054315801d01ee008c2d28329015a0f2c1e483b906e20f04014842f028a009c160954d157e103c2ec9488828b0054315801d01ee008c2d2832900522214078865d015a0f2c1e483c10c6a18e434f897f11e209a41608975157e1a542ec89730626172c74940f1802a18ac00e80f70046169419480ad028a0f241dc83710e521c8c014842f2a9a009c31a863911e100a600a802912f618ec4a84029802a18dc0144027802a25ec31e88f6804702b40a280f7004e1ca401180b3002a18ac32e801d07960ee40788b871d9625d42de86dd0afe3b342f78ec881e300543158176804f008c05980150c5603dc32e801d015a05141dc837106de009c20794f3073e25d42bf860b1d9613c42178ec3084e2544014c635128d009e01180b3002a18ac07b801d015a05141e583b90e76158c1638ecb0a7219d2011c0b30052008c1e583b90b7a0dbc0568ead095600541b88441086a009c4ae4023803a03dc1e583c90772008c2bf819a8053005431580f70cba02b4a798975095600740a283b906de00a421a839f1d5a15fc3054029802a03dc00e837106de02cc220839f12ba15fc013c63512ad005607b801d015a05141e583b906e20f041b780b3002a103c394839f0afe15e42de85d9005212ac22080271d5a3b5c21a89590b96257a013c029015a051407b801507961ca41e0801d06de103c1cf85790bb2009c21a8eaf0bce3a92014c0ad028a03dc00a801d06de103c1cf866906e2098c01480f7002a00741b7840f073e15fc05987c701e20ac4227887481e300a421880ad028a03dc00a83cb0e520f0400e836f081e0e7c2bc85d9077202cc2bf85bd09b60f247568ecb1dae3ae41f684d901e2173420580a10f661d9c6a84029815a051407b8015079600741b7840f073e)) (q (ReplayFast.packedGroup 6 0x4a401c85fd046e002c28e849b1a0634140558c7305a633e4a38837706f2108428893df19e20a1c8f58c888937181401c800b07c6126c34e86530b363ddc34f83490b091a7e8fe8cee8ca7002c1f186528d3b181424d85fd0a3e00e400583d90d3a166c34f83790a22183234fc6050bfa147c005947128a22c4432c8cfe8d3b002c34e449b8bfa147c01c800b093618ce319869d9632196468546338c662bec63c8659827a52da28ec37d0252002c2048d070792342432c837706f23ddc67d803d020a1a24212851c8d13092c3ea813d27e205848164659801651c4a288cfa87a747f41e94653a3fa33d2306cf710c1a16f22c2d1fd19ed126e1f1800b015647f463843c980ce31d211bc12907c600dc8fe8129093608dc2c283c91fc244f4112d23d0ea63fd43a787a11fc20ec431d85fd044a1e4a2c2c12907c600dc10a8f03093608dc2fa91fd07c6453410a86051fc23ff43a787a1222e31445f68c532792112ca178c4a846f126c09485fd0ca608dc78182110c0a093c12c8f5f0eba1d7c3cb8ff50df61e4c2888c052802301a11bc6531bda126c2fa81290bfa102411b82190c0a161418586c5277d16160338d24846f0f8c2fe851f00163ff491e84db0ea618147fa85850616061c3628e3116b608dc6944653893617d41f181290bfa147c0059117229a08543a98ffd1e063fd426d86050b0a0c2c0c386c518ca317c57b823717e5126e24d81290cb20f8c01b86528d0338949088df6893704a42fa86590d0217f42048f030c0a126c91e874f0f423f841f180370d0a1a248fe8e248d0300dc2fe82151e06453430286810e9e1e847818fe107c600dc3428689015647f46bc46898156109e7f083e31ffa10949e4844b1ae20dfc20186e3084d1a160558bac8d030f8c204867fa3fa130a32cc5f50252002c32c8ded0cfe0c2c36286b90c0a38c4a9f86331e0634a233fc5fd1bdd19662fa83e3025217f400582151ffa3c0c1d886050cb2002c0948f030a220f641f18ffd09b6061c18586c5207219ee0558d8a8cb33f84210840900ce362484e8239027a041406f92bf1329161620480670b09194e8fe83c98016528a094c5f50c56194c8a690810f6a085401a812907c619641e492770bfa3b3476d8ed70cf311ac32dc13d178119663158653042a00d409483e314d63b1232bc6a70e71194e09485f51be1054e0a986670fbe1da231ed37f18cd18de865930a8c5b236463d41298c6e002c0948de3222e18f40558c2d0c6617f4316463d8c6e378c10a9117006a04a405583e314d630a2094c63702520f8c1be8d1b006a08542fe8ffb0792354430284e71a9a35546a581fb16c518e62cd90f287930f8c1e446378252002c6358ccd192a18dc66486330bfa333a31bc00b07c6139c20587b71fea3d9c0558bd28c67169428f83ca8c630f8c7b390cb23fd18be21894168c5b380c88b8c2e8923002c6584129825218ac2fe862d08d6100c2798fdf0c0a1d3c8a684911c0518b67bb8ecb0b36156e302855a8c57002c65346218016102405c460d8d8a08ba305c00b192104a60948e488b9f166c3f941299eee173c2fe85e71c02380c2018ff30b3604a22f3d0a1229917969548df28b9f002c65685fd0b9d174e1b2822e8b9f002c7bb8ff30f66333c17e8cca870b01347ad87a101360e148cc45cd809a3fcc2e5c7b50f6e42047fa901d0b8f0964809448f9ece123c8e34545a15e3d9a261c4c31ae90ece1d985448b671bb42ef41f3806607ca2d6c6051a5116a628494b089230b4c70342d585aa293a09bc253244104ce92280bd08e2051c1ed804102ea05ec06d84a5026e4642054c3e31f8d002e2fe800b0266393a005c1330bfa02a469c8491026617f400583db106a49e421091e50b5912d627984b4892302c42fe8c170267124409984b78c063932248c1330016051c8a891cb042202c405383070066012c30193b91bda01ac0d287490e8e3fd428886050f2e1edc8dd927927c64ea46c343078c063052099c00b00820c1c09980a7092212dc293c5f51ca112de040833f1a5a365c25b8e4a8923149c005814722a202c42d2851f010217d4302849127c6136c2d485af1c620cfc2718e2a8b5f1ae49b494b68b53012c1f193631ed1149e00581470162149a2d1c60518c9149e2d2851f15b252dc290c605183509ce24793e28017180c0058273014e34da005c6030b46180c00542678a7648c2005c0b10b5209cc0058ded157a16a41398f7704ce492426d84eb0bfa149c7a1426787c60db43da87b31eb61e847af84a90476150c73c88d9174a14846cf400b957a3ddc005924909d617f47a18c5b1e6a1b8c1338f668017172403e800b182916a63018273027202c48a88ded0c0a16a474094e5182916a62e4807d182a3a0c00582d3149e39e22d1c2731ce114fe9c7879c8a4f14fc79a448f906a123a132c40304c913063018e7084e702c413942db949e1ecc3d083e3098109ce1398527027216bc2d1859b0b524d7c16d8f5b257a46641e18403029a4254609828717e916a660885a30a4e49ec2d7827309224f8c41a927927521d1c2d4449187c610241be84908b4716bc2fe85a326be305a2d7c2730a4e158472485af24f6302c2cd85c90b66293c92484eb0ab516ce03e800b1bc516be2fe8e4e8b5b3ddc73d45a99ece37a22d1c5fd1ce5159e83a8f2284e7) (q (ReplayFast.packedGroup 6 0x12c09481990812019c30182250c0a09642e585c71b121e4c9f1811d0d7a1d2426d84a30f2e203211bc44b081208dc04b800b060a02e211bc305046e10242fe849a846f013c11b800106161ae418285f50b4508de027800106161ae42d2851f060a04a4301860518be2fcc57b9128809f098c02782371c9201340008b590b963c0c9f1825927521d1c3c9444d83d24462131c04f046e1734000423784c60c1411b8c0a88970c146054263860a3042027c3050002113402782631d1a30a410c88ee84c7013c000844d04c60c140928c1d287e18aa131c667009e113418280011852307410c8262809f013c226935f000204a40cc860309060892027c44b089a17f4000830502520f8c2618c21043248f47f08ffd07621d3c3d0804e89870494604444b8bfa00048fc90810f6a4f8c3a787a122ae1ff4094804f8c7606641f185f50c06461c225804e8937019c5f8444d8bfa18f42268e49023a147c18280010252002c1f18121098600bc318855b1d961bd424d4631800204a41f18229118a5012261c04517d22b745fb808302b2440c05e851b07860b5c07f810706e70dcc8b3444d8c7a047418280010252102401b8237098608a49f3879f0e9a5014318844d0c6919ee3028f2c8c7b0c14094840906fa0e8431e8667185230bc2738229008a0a0409d89e7031e062c19b86c12741199e84980008c7b0c1420480010252002c3fe91570842144409d950916f518d63028c528b8f00048fc87531fea012c2e346318c063132305c0c3065512be140813b24390c162fe8304870b0f341c243058bea0c1211bc2370001113629992108867180c0558d82884f04eca768281020a467a182c4271c9e109c182844d1ca204a429986390c15109e2138433095d12ce082868888670c14226851f00020c4c18586b90966000418586b90866181433d443380020c2c35f81290a660f6410183e320923dc48df875104223ff47f084db07a50c1618284331c9d156e09088d91b6110ce1828e51060a10cc2cd8f770ab518ae0928121287a38ea305c6051ca5141e10c8e32860b109c2048305000200dc1f1867e860b0c14213c0011e062d641278f5f0ebe3d6c3d287b326990c16226842700020c14283851584323902283c6851fc112de1018524884f1134000803707c60c140558605096e47f4241923d0e9e1e8421344b79c5e0002241c2191c710c161828128889b12dc2268483278a0004189830b0d7212ce78184a98c0a54fa241c44d0966180c000830b0d7218140558d86889b12dc226800109062d6430184211e5251648f58dd88907180c2414491820a146a241c0011e0608445b98b59043218141278f5f0eba3d6c3cb87b30df64f8c28884830b7e3a7435d8f2c889b180c0558d36886702ac69643c9a1021e5c9f383b3823a47e21c0c6c52a210d061ec880a85d310b48bb427984524ef212bc6e9100d0756114921081530f0c853407f98f217fc63940018bfa02a40008631001601fc7bb8cfb05d24e1a03fc51f01520004318812900160f8c2cd83d91eee01fc3d9860324ee0754aa5904921e616f458e8cff0d5a1afc84891e483ab04a400586032a96054a054c5fd000218c40058409079218f402581d50d4a020c19f80a90c0633e20eac3d90b36147c094800b209214cc87985bd0d5a1afca8c860518f1054e31c954881d310ac09e902e80ff18c40058f5b0f424664925814d086227146574001801632b40008f7701d218c42e483e306da3fcc3da87b30f7e1e5c7ad87a11ebe466492584a9068210dc0ea862b084a0ecc1ba807f0a2a054a074c00b195a03a42b0849081d300047f987b30f42492c7ad919901d23d7c1a084a903aa1ed43cb87bf09ce3ddc31885c902520664315842506ea199c29187e30c6a1dac13c8488800317f4005863102520f8c204851f0792166c36490490a66000402580a904ae31c46648cef01064d9493b8cf70fde0eec16dd22b0d6611a212bc40906fa01941d086310252002c1f1920926be1ecc34f8b0519961e84323840702ca49d48ff854308623f0c2c5905b04ae073a000c6310ac2002c1f186a309ce102c3d987a10f5a0b6c30583e309ce102c3d987a10f6a1e5c3df81290332002c1b68ad3159e2f4c5ed842523fa0dd4000838111b210cc5e6846500fe141c24442db89ce002c1f182db089a101c63546c9801618f4354800b26be329a363c13b269d124630184908c7b002c31e46ab89be491a1e4c3c9199d1aa63018cf08d4b180c63946a398e202ac5ec469f80164d9463546318bea18c234ec40508d60c6409e915d23c9167e008924e8a73167c29c46538166547a319c419088118c60058cb48c1702ac63342e98faa092c0a684311fba4662098c0bd1eb61e8495e8f5f233212a41e1823b029a150c09882e9023504a630181288b0b363446c8e008a3b144437d449b89be3fea247c3571f9d0f4e2109044850f042c7cf42739a864bd46bd42578176016407d4237806e4d72094c129046e182a094c2370252002c1f18039050e095ca1a8bdc84af04a411b85f50c0a0a1c12b800b04e60f4c5f08be305a63ddc5ed43d387c6123a139c27300720f8c1e987491fea1e5c3db837727c647f40058bd9089618c21e9c03900160f8c1e942738bfa147c005863284af17f4005840906fa34045ef83c904ae09ca143c6050bea) (ReplayFast.packedGroup 6 0x348489f8d728e971a942f391f321b21d2c3b4c6031a9d1d2e8f9874b0ecf180c760474ba142022c0468035024a37ca352c5e723e61d0435286a98c0637b2352c6a528fa1aa23a0c6031999179e2f380a5195239141ec859b1d4202943a08215043237d23a0c3d9247a1d4c3cc822f0a3a3dc22f3c0a50bce382475280a519aa08549828edc8bcf02943a585e7006e1d04052874b0bce0294a898e568bcf351c6fd85e71d4d1d2e6368cc519ae51f464b47419a3a470470541bd87d206f239ac6031df51c967d685da8e3f029472a46d7814a32a2355c3e507d2356a34fc045050204ec07f90e28ccf1ed43df86aa8c6304943184665a5f20c2c37995428c7b03d415346359d36030c01546318a32243230dc6bb2a0d0f8e11492fa86833e1415a42d387b204f42de93f12215081601f810523d6049c368815b0c3504c6000868919c90296052820524f650ec16940eb8246320a052c0a5040a04c4169837d06820f742cd808108060c6423992250a122dac02080a702722b047e894930b02193432586410742037c07185870b1a51740754341840a04c405383e3009a00046f380011cca303c318834087c7000431a8d1e840b08141f141318162029433382050002326466380390c7a10941bb87950002166c098869e8c7b00046418c99198e00e42cd80ab18de1094344837719ca44d43ca42858e362782052c0011bce0294102828507c6166c1ec80810642029c31ac00117d6359c2a2c04b0a8918c63d4874d24e50296142820500020f8c0528d30850b0f641028001050a0d443188e65000204cc64c8bd7006207b445990cb244118c6000845f816232aa142c59b07b208141f1808106420004732868905090d064598c0e854b08b424242858002366a102c00106fa18f4152871f0dae0a143188471265604b49488bc1088e08141a086651ace10d41cf8ab1146244745178f8b16290d060008635043238dc1a08e650842117a31ac0010c6a19fa22fc04d000215bc3d387af1cce117c736467f9d6e180475e420588e206641ec859b209214cc2de820504f21afc3569381232118c638f80011a621b5c31e82a5000219fc10882191c6e1b14392803727ca18c43ca467f8dae19fc392c0010e4a3ad233fc6d70c6b000431a42858dae18f4152871f050a19fa392cda90d130134344467f800219fa142c0011c8e166c00086df07b200dc91e874f0ea61e843cc87251ace0fac21a8fe11d420de41bf84210a22041409e854301be18e42de864d223a0a1415e85888e4b166c00086df0c6b18d491e467f8cfe399a36fc21104321b7a2c8c3d90b7a164424f46d78e3e18f415283d9010e00041be859b08060c849cf92f509e638dc10c8725045e1cd4723846b00020df491e839f0e9e3e9c36b8fdf0cc91cd6010800f0b3614cc101863903964474a938fa11d7a485c6b747318a2218e2392d39f0b360f6497a8e37064213cc5898e6d06b622e40bc818306d22714a4882911fc51c7e055863c8ccb35a43328d6e8e3344a41e5470987b20dbc23786390a5e14dca8c46ff845e2c4a36fc4851c6d1b5e96989368d0b04843e7463d8c7a000434290fd181d18f6000863d181d1a8e14691de8c7b18f433383d900020df42cd868507421a8c36f863d0cce04f436b46df8096082c6f6849b11263d94190874710f2385a36bc0011cce00bc7b290ff0e92084410c879727ce38da351c04b07b200042cd85a50b9215847508e3704321a8a31ec63d000245343a98ff50f3250548528c268c7b18f434246cd843238da31ec001181e00046f380010c7a200c85293dd042204743cf907d1c6d198629984af845212bc0128b5c85fb05640ed42a58cce02ac17e42058cc20a9414f865d169e0814a4a42fd8b36000472390a5100a1e5409087a11a6241d409882fd1b851b260b387ec8d4748f487d913b1fc21d3c3a981eb0c761e847fa852321de45fa1f6c50907d91a7e05580b118dd1a2660090f88c6b1d3c318c7a1249610d473244918c0239b2169c0011cc618d416983e30d0a19fc00084910c434f7471b4491800218845d987fd024212446cd42d38c62013400094370d1237f43008ebd05a63ad483a87a901621d347bd8c268d1318c4026800101623ec4607467f8cfe1a160008e468cff000489f8de68ccf000473146318002399c00086311a6118f600093051c8d18d60008e668c6302ac310462b978e309a310c001181e391c0258bb31589173610a8de68b974be4a31847d0c2a14f22e3c0bf017a11f22d1d4630631156e04280bd0055141e39291de898750b42ee43718646079e0f386ca868b06540228083068a4edc0e583710192033429f44a9936e15ac4dc449ba772303a0b4c3510de605a47e7801902250c4e28c831288970a2c14b820d27390f8e0008caa87730dbc1dc8a70862700cc3c8837886170a6c7d68fc2860b3cec46c8dda84c708a47b8423798120494608423382422fd2094c0970171002e7f5901c8003000411b802f236e002a027c3d90b362c4c203942b06dd002e0058237000240740948506801708dc000901d0252013c00582110bea1bd45758484825317f40948097060a1882094c129046e00041199081247a098c11b80010466420491e804f06161ae4254423387c61d243d187b5046645fa131c2191c7d08961ec8f70825300040278313046e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc2cd922501020f748a785a50a3e524c159c197056644220cbc3ff0aaa143c0cb84c2843f001404083dd229e169428f859b0126087c2db82b584be0ace32582be855f180c33d425f87fe489423d86cb22121fd42aa850f0fae177401280a10225087e002808107ba453c1ff859b244a169428f807f2926087ca7081a3a212039e328864f20cd01b62cd92250b4a147c23c91091fa2142c2ee823b00da0fa4024809b0eba1d7c3df8ff51ef63b2415a8ec080db352c6a687b90569013e34b82f708420afa01ad4ff2039001600280e71bcd001607380050e3d001e851906d24e500160738cab00fe02e4002804f07fe153ca8e912104761584073807f0b4a172402e83cb072e085417280350c56022c3ab87530ee21dbc7fa81ed24e62f2c12f800705661db40d1830f0ef21fac30386f91f120b9401a862b01161d5c3a987710ede3fd4809806d000e03f43b681a3055e097c1ac830f02761de40c887eb097e181c37c8502800b013c03f800501720f2e2a783ff010601741e5833f2955087e1ff859b244a14c429585b9022344248a7400581ce38dc10f807f0c5607b41ff804f0a9e54748909027045e039c71b821f006a08ec03f95210eae1d3c3a987710ede1d947fa862b2026001c002876d0346144413885bf15ea4e4ca6e82f5023a049c25c8e6304be0b9c08844b99b524c146e0420787e643da027c0e7009e391a0dec7531fea4882027c0e7195644fc03f80b901ce06f45db804e837b039c65581bd00fe039c60741bd81ce06f4979879f206245320decf05042a054e7ba901c81cf169428f80e702a60f2c0de415382a61aa2027c083067e4c4c1ff83d90b363a8425c85110df61e7c818923d0422170c02785552209054e0a986ff01ce169428f807f040e054c03f85050c0630b2282c0e707b2166c10a83b10a223a8425c415381ce169428f807f02a6081e1e580b882a7081c3a0820701ce4ee4301815304222c4caa44153834a14440a943298b3648941ec83190652043c31c420781ce08541ec859b0c1a14440f6820689730f6481c4207a21e420a073c07f01ce2ff40738de901ce324410380e7014a3792103c20701ce378a19dc1211b19081e073802f2606081c6f586a907fe00bc2a7951d0dc647042d642078d524c4c02e83ff0b4a147c2a7951d072e37ac37484391fa24c1410885bf0d2e081a17dc9870eed05561f284b90815039e0aa8e4901ce055417d94a327910bee30186d702aa39bc1ff8e710a9e1814a8e86e31ced0b3646c8bf482ab05540dec07f0171055607381bd01ce1b5c03f860302aa0b341ff8c150a9e54743718520859b08549828c2a82ab139c36b80e70c0601fc0aa942701420b342a790ab042a18149828e52859b082c0f682150c0a3a0c27c861b045e281a0aac0e72a26392a073ccad01ce118c26f83e50c061b5c2ff805d07fe293c3d987ad1962153c31740e789ce1bfc0f686d70bfe180c2d2851f0dfe01fc018931300ba025c1ff80a50b921a94890854f047e0904a8e8397195e059461c82ad0dd212fc21c91791fa20bec4fd8a390b1228dc16382cd0a0a28644c985470676039c3f1876b02a90bee17d94dd032204741d6860519a51a9667c820b0752288430284f91a0918bea8e862f072d17fe36b86ff0bfe319c01891c08bff166c63583e900921a9466585ff199a405411d940e8bff01247bd85ff0e8e334c7ad94ad0b9d1a9602483e90b361a946669015047652bc04d46ff80fe2f4236bc6d7014a395a36bc6d72a261bfa0dec4df07ca06f210dc21b24451bfe0528e448d4b086c7bd467f8242366a2f3c42d094506f610a947e80ff02ac03f416fa4d247e2095c0391ffe434a07bcde5042638d203fc0b100fe179c8f9805701ee04ac0b78e470ece06f2139c3d91d4106f68f986a48257179c07b955307b201fc8f98e370dfe19fc352812b1a3e364410c811f247a1ff43a784212022479470b412b9c6e399c28c821f076103de07b807f0bce47cc0de82730d4a1d2c5a68e151c3a1094274812a8e9747cc89f8e668d4b339c3008cec84e7186c6558273169a385470b842509ba04aea63812b1b2109ce8f9913f176e3c147868215084a118c26e91d1024204ac6e240f780fe03da0dec07f1c8d03de6558e4726324f5a03fc5e723e6015c0de80f70d4a0b940b7807f0c0637b46a7949b04e51a9607b85e7037a47cc37f86030c0a361a07bc5e7037a47cc02b80f702de1a943a5876787b2166c750474b8c06181476a416f8d8a050c97a95530c7213fc1b2899f0e761cfc29e8a2d0dca48b40b7819081ef179c0de86ff07d2554c8f980f70d4a180c6f68215247a42043da93c90e960cfc279822f118213b4741474ba4ee3ce2352c603196103de86c8ca70d4a0cfc279822f1626230427680f68d4b180c6f68daf29163b24934914c8983058486e427d8c8619d20dec5e70d4a06f48f987690ee647cc3b486032a2637b20dec4c10d4a179c13e81bc8c1f048493491fa84fb47cc8f186031bda08549e486051e42186c796412b825600f408286d1279a47ac05e914302b6055c13e860f262217969b382a6837b1a942f391f30ece06f410a8de2837b06f46f144c18d4a179c8f984c10e961dcc3ba9304898347cc2f291e30981179672483e91602139c9248ffb0f6a00d484085e48eeb085410c8d188ee7) (ReplayFast.packedGroup 6 0x108415c921919ce3f8475b42f787fe166c002804505ee0cf41a9821f820a487401281cb00ee087a1b8c36126f60d2c8d2421f820a037ca9793cd00ae0ffc2cd8fc30b4a414c4a289a904420d7417285bd0dda0eec2ef92af068e039c721821f01e50d4e146829b041a49547e780b886870ffc19e86ed03c10cf61ab83530bbd0bde00285a50a3e0ffc2cd9225008a0ad49e6921d01be3e4c00c8025017602fc0e5933b05720ca417b80b9207e0cf41d4839320a6175c110834301ce0d6610f8e428687097c4eb89cf27fa27aa19ec3ff054a43a409542f787fe0ae417b4329a44a40dc1b3900b06273d5c38942f78b4a147c1ff859b244a0014a1c80b902f205ec05091a506061cfc17b830f0c0a087e189821f19ed0c4e092811f1ba50c3e39f83078c0a390a181c64b1f490bde39f89f11c8603ce4ec89d1139a274c19c89ca81db02ec079810101da03ea075d33701d6338a15acabb05690456884811485df05dc09542bfa62203ea15cc94502550ade2da80451f7e0c8c01081c4856b157c82d42a58dc613e439e425f93b61c744f442218c964c4210fc123191d081e25485710ada27ca0f0c3ff0bb20e2426c41a590ca216422a8818828f011430482a722c603cc1c89335075104ae1d48390806300c4524830315120bbc549410da622414a073d1b115561c043878aa880ff455c75f406d9d8e455c67b404fa4c64a2481a403186b22a0c5244005809e029472a800507ba02042cd83ff229e01b419f846d0062153ca8e8fc302560ca2018c00516d6013c03f8c0f009e01fc002806d0b362914040833f07ba453c0d282b71bce039c24d820b075200c46cd8a13021a34c41038e6481cf126c105814701cd06960278b6500da00140a3808107ba453c2cd8a45056e013c71b807f0936082c07383a926260ffc1ee80810b364a04509910505f228a2073c3a9136501b60028b6b000a039c0364133884a0bda073c08107ba453c09980e700ba0782099c3ff0b36153c7e1808107ba453c23b8479043e04ae14c8297148501b603f804f181e013c6f3807f00da013c24d8e471a6201241898e6681ef01241f992210eb6026a027c0a502563794095807f014a30342cd804f000a0884152812b014a04cc07b85a50a3e0824040833f0d5639640f6825f1a8e0ad439881a484bf07b401890f702a23662099c04f02660012110c603014a396c095c0050102013c19f85a50a3e0f742cd83ff229e11b4110812b244a0cf431c42218d5201fc1838603000a02042cd804f148a01b4018833f03da34dc6cf82211cf1013e0028b6b009d024e36085c4809f029402780931bc904be34982dc8127169428f800507ba04bc1a8825f0126078212fc04f0d5104be00285a50a3e04bc10fc093057e0782049c08107ba453c02e809301cd04be002808107ba453c1ff8041027204bc2e5821f245504be1ee8081229e166c05e847908f604e402083ff05ca4c740ba928f025d013e0028b6b009d04ae1ff859b0a9e50aa027c04f0256029403f8c0c825700142d2851f02560f742cd808108060c642398509009e029412f92251fa2524c2c086b30c0a398215ac6051ac5097e052804f0c06396a095c06d009e02940958e568437199c527412b814a34bc10d8e58809f01fc00283dd02560d4403681e1009e097c1ee83510102453c23085a50a3e304415a860317de2fec62f8123057104ae03f800500da04ac0f0804f060d078604083dd229e0ffc2cd81e0825701b400285a50a3e04ac15fc08107ba453c23c847b07fe166c2a7922528563f4415f9492825701b4027807f000a0ea4608830f0c0a04aa187c3ff2a0a157c04083dd229e169428f859b0986155488486b324564fbc3289066825730cc62f812b18b10b9681392d505b90afe35981972211097e3018c2282d30a3c2aa84c2812702041ee914f08f211ec98983ff0b3644842a78fd104824754a49951d05ba024c0b4808107ba453c049859b0b6e1acc12f42b382ce1bb426942af808204e43c2404f809e01b4159800501020f748a783ff0b4a147c03f859b056a0784157406180c2130a157c20b07524ee4a398a270c060abc74184eb0e0628841a18a2a856b0ffc2cd922501020f748a784730a12173c37185d92a4615541218629068e1acc39c864329250ace036804f000a02041ee914f07fe166c0208139043e524c0f085ca843f0c8c1b8847d0b8e1acc20b90b083c344842a780e703c2130a073c3ff0a9e54741cb868d29bd01b60538004809f00142d2851f07fe166c912808107ba453c23c847b00fe013c03685111fa2082c07386490c9e170c10882e5277239241d48a29090e2872073c0e7000a02041ee914f07fe166c91285a50a3e01b4884850b07ba02048a7847707fe166c23c82138986068e150844326cd039e002806d01ce001403f808107ba453c23d83ff0b3648942d2851f08f201b47e894e1221101b600285a50a3e013c1ff859b244a02041ee914f29260acc2cd80052926047404083dd229e169428f82b4809f0ffc2cd9225000a02041ee914f08f211ec23b84610b4a147c03f81a30b824c542888fd10c921a5c884850b0bba08eca70806d009e0b9486882131a81068e1ff859b244a001404083dd229e11e42d2851f043e0afc187855503450c3e1ff84c305422dbc9b342e5a772069215fc21f000a)) (q (ReplayFast.packedGroup 6 0x166c91285a50a22084428485b90b6e07040df81af036e02e40c2817d01060174876849d06de0ee4015823f0b8e02ec30c868d059e1ceca39401180224cba287c59b07fe17e491291e1262a0efc13f859b22c60da419580bf2aa24a1a15ad26f058603ca081c59b0172127400283ff244a006429b8045155e040c15a827f27410c1e1838e368223021408845098a3e53cc585913b15c50b66172868f05b2548c30c426f8e4e0ae20b9c99920a5046e39f873702e6409c08d932704de402a282c73b0e7e1b9482b44eb9c6e040417b44d38b36489435986a722120b949c144b994aa271a17cc1591ba2044c23c868704de2ce42cf42f385e62a5453f82f9151512a638d8721154d12761ff833d2659095624e825504a626c224ec9af04ba2722248d02725aa3e4a243c487158e1c7455144878e2e1c543878aa085e727ac4eb82f3139d0bb64ec89cb13a60bb44e6445b928225a422d8830885f0e541e54371aa7e32da189c03711950bfe23a9350843f198c98741d187fe4c4c0f741158c061242063c65721ea1ce200cc00500320ffc2cd811500ae3f0c0638045020a06140e880c901ae087c03c92c11bf10746063801900ae166c1ff8115067a061414e81d100ee414c17f841508860884376948d0b790bfe00c805703a201dc82980c707fe04540c2828d06e20414002804501c2266437691ef0cee10ba0e8c0c70032015c2cd83ff022a06141468371020a00147e1811d008a01e40e392510712084421089a9157e0acc17280cb02023e341ca849d0795045600c8057000a031c08e83ff0b36489402294390b4a0454134828304fe032406b80cf043e033403c92c1015605c40c282510aae548c51e868303a218a48b6831284a3015c1ff922509860e2414341d1833217240e886090aae093431d8523107211644b24115822a00141ff859b244a00640558105018e060c128874505fe4cec920941c85ff01149a181cb24a2064c12182a70b9e4dba128c0c7030a060c002804507fe166c91280190156041402b943904a207e403b824320a646948aa899926760384453843d135203d43794251818e060c08a8005008a0ffc2cd9225003202ac0938f93020a015c08e934300f2072c92880250326108418981010486130c8d28389050e0b3c57a82ff090e09441738a7904a6286a128ca89141e094453a4487942a29da17fc2ff05e60bb4543856d14150bfe24382ff152215b4508448794fa28241288a7287970f2c5468a9687970f2c17f82f3151d0f2e54082ed15090afe2b6856b147504063018e3681970bdc75b8ce7260a3c1200cc3ff0b36040400280ed018e0ffc2cd922500320a0c13f80c901ae033c8b192c1019503362de85bf077e0052065c3ff0b36489400294390172061404190ed025600548bc843d0b7e10fc31483a90d4e0e545598aad08b6267200cc00501da0ffc2cd9225008a0ad41c980191246033492840198b3600141ff804501da031c91282b5022a006406582be87270a3c0c980f303950afe00283ff0b36489405c8183030a020c02e90ed005610042eb873d057e069c1c942bf8802175c02e82cf22f20afc1d4864b2432039c74143938e7a0f2c71b8e6d14da08646554019800a011406380ed07fe166c91282b501c2494400c859b07fe03cc16180b9030a43b41c9873d085f10bc5528e6c885f06141e5c73d06510e4e2eb84008653180c3028e8281db0a5c07642b9aa46090c2ef4147861e38da08ac171018d03d639f86dd21e903b6145820d2845033649192550571031e1ff859b244a0014a1c80ed04d20a0c07a833d028e045405e80bf019a031c31486eb0bbe0d1c0c892c10cae0ca403b8393197e180c0754393932227a422d89e48653007c1ff8fc3091a0e24281856307d9045600280ed04d20ffc2cd9225028e015c07a833d265a09fc14180452872045410f92c1020a01e406e8421085e105c1a18329190e0dc4075835387ca0cf40c884db0a06102c37287390f6a1ecc2ef86970f2e3d6c11d821b06a6352c8a28daa86a742346564329840e0c4e17b8ce70ffa3ada17bc2f70ffa3b244308ec085ef33e44308cf0843f06a40d9802b077e17020a3c0f50b360ffc080c33d265a02e207ac00501da09fc141826907fe166c912943901ea02ec05f82a70c524d9ca9186e9133103d60768269000a01141ff859b244a09fc0a380f5020a458c10280ab25820a0c06e842113524c449b38287210e090c0a6816102f205ec8d286d30de61cfc34b8101002a087c64380eb02ab086c2718a4b02aa1ed423387971b564234642421f840e087c73384e31f5104060d28c870202138c075c0eb1c6d040646b8253113903d613f826922c60a0c02281a9267606cc080933d0b820efc05d80f5057d087e4e182591369073615383a90abd051e0768269000a09fc05c810387fe166c9128005020602ec15391790aae1772081c083008a18240b1814681e720fc189820c81db001402282f701da087c02283ff24de0d4a076c00507fe166c91280ed020620fc17b8e37008a50e42d28aaf056a4f34a97921d01be03ac00c8025017e0ae47c981cd065203cc2dd864b064618a2081c3ff0b36489400280452686072c15a919e81db040c0fc81ff27a2490402b804501d9040e0229343039600940c980db2672040a1a9c1c724aa072c10891730752) (q (ReplayFast.packedGroup 6 0x41ac0b0801f21b9032e0028229007e0ffc02b821f01960784099826b065904ce0fc83ff00ae087c055859b039a41ac00f81330d5e4a1c21c82ab050e131415c40cb800a00fc1ff8057043e50e429b8111045207840d5859b0b861abc06583cf0d920b8c19641e18452166c9ce81cd20d600848de410d8032024c00d810d000a0ffc1af80ab03c108fe0c48fec83c308a42cd826f0b85043600280190452024c33e8503021905fe1ff8057043e157c0858078821b001400c8229012619f400d83950b36170c357810d0356032c460825b1229043600c8005021a006a095c987065904267c581088127001400d8057007e00641df83bb0b6a402409580930a6e08a4a1c859b0c363e2c084818f02fe06e40c2833682ff0ffc02b821f007e06140c5817b066e0ccc03c81e106563e741a184bf01861792084c1ff04f60d8c0844093803604ac0028019007e015c80483bb077e0ffc10f861b0d92024c7c586e9250e10e49b384d1021605fc0b0933b054e0d8c167412b800a006400d83bf00ae0ffc08681bb133201dc1c8410d820a3fb2084c109059d006e08680050032006c1d4855f025506c62cd92250b7e1b04577412b841a1492086c0050032006c14783e31f1e12ba00dc01b000a006408682b704a10436002810d003600641ff859b0b6a0a2c912823f0bf20b7c0d8812a85bf0d8c00c423f87fe166c912800500320a2c2da83bb021a006c11f81b1055604ae8b1812a85570cf437684d883630ffc2cd9225000a12fc21c81b10bbe4a1c1a682fe847f00642da8005045209ec11f410d800a0064114859b021a0aac2e042b795d20012155c019000a2ba40028019021a006c128c28b000a0ffc2cd9225077202e20e6c47314dd06c621f81cc821b001400c810d0516006c80c83bb045250e41ff85bf0d821abc314843926ce13441598161054e09ec8fa812a82ff09ec0d881c30c79043600280190516006c80c83bb07fe024c37686e9250e10e49b384d102c20a9c1b18019000a006c14580930dda4064374928708724d9c1ff83bb09a20584153827b240a16d411493a282071c54254409387760ffc2cd9523291a177c86f8fd88037024c00280190452040c33e83ff0b360a2c00d85c50d5e0c74a50810d038d006e00280190516024c11481030cfa50e41ff859b0a6e09443578045063a528491282b5038a1764314801b004205fc0954251800a0064081813384524782086c2c30265024e0818005003208a42cd85c1000a00641148103012614dc15582510d5e11f420e828102760432155c1030b3641ac0e8c36f010202e2049c005003208a4a1c859b010a453c0e8847908f60a2c884928701250a2e114826d05160a5c10691bc850b096412e8a5284df4bdc15c4251800a00641148281047f04ec19b415582aa1c84142415593de1c744ef41478c060bda099d26f107e08347ab81d90bc5040e00c813b02060064002828104521b042da8b5d004a0432081c3ff0b360064002828104520cd42df83370a6e0ad41874019803250dc00240cf94a2291c1738a4c81970ffc02b821f007e42d401582ab229d01fe6fc85d8803301fc08180050032032c02b803f0362156c1ff826904fe06fc2cd85f909220da428780ab04dd032e03f8103000a006429b8189030600fc9d0407f8196040c002801903724b0402b803f0362156c1ff81bf0a22166c24881470d2e0554067811d0192035c03c802b030a268c7d0845b071226542ec83710dc601fc7238e63260e04ca03fc4e309ce01fc7db41558032001408180570196166c1ff803f0362156c24881470b6a05547df83231352007c8174155800a00640818057019606e42cd83ff043e09a401f81b10ab612440a38697258209fc29b86a7250e02fc0158083020a0a9406e807908424c449b381a501d6321c1a98251048605348d286d302a9051e13f81bf04d20ffc10f859b23c24c541df832b017e02ec94382ff0d2a266437585e48197032c234800500320ffc0938185028e08fc2da82b71f7e3f2c1918fa1022b0454741423f87fe00642cd8491006238dc7218f8b09da121a0a3c103020a001406583ff00ae087c00c85a5028e1a9c11f8aed250d08fe02b803f0a6e02fc070841726220ebc1c8802100ee07120a3c469030a049c0818105019604741ff8057043e001401f801923c21eac39d900905be1b740189287017e038421084ea819711a408e83ff0206015c10f8005007e00642cd8211035e16e42db855b092204140b8818501963e2c0a382ff143e14dca1c83ff0b360fb41e7823f250d051e21781468197001429b85110f561cec39f86dd0cea0a2c94380bf01c2108406586031c8e243465544698032040c002803f0a6e04149d0411187fe015c10f8085216a0442187c011021b011407183a9243a157c7c781c50036043211fc43909a1040e0818183047d0bbe81382b8847f02e402e808302060064002823f01920caa11fc59b07fe001405c8103024e124411f804508960174041817d00320bbc018830e85df001402283ff0b36489429b94390b6a0ebc23483230b8e0bbc070430f9c6e166c1ff80050172040c11f8045089612740be81850a42498c0e280f305960c3a290c0050032166c1ff80b90206049c248823f008a112c02e811d244a50e421082ef05fe13aa11fc1030306040c002801907fe) (ReplayFast.packedGroup 6 0xd840e1800481db006c2dc8005035e14dc297803b007e0b7c00c859b11f203b4041840700a21c241b7954300561a34884841d08f903b600c839f01d90456a4e841e81db029400c8005003608ac16f88f9042208a408085b9036e06fc29b852f007600fc2cd81150e761b9436e9027250e0bcc08e817d02e2486c03c848d186a0a44147935b0486130c0c083c31b76111c20f860308423354752859501da051c7f08ea4822b13fc0c2818b274100ee002801b04520b7c00c80a50b3600ec83f926f036616f41db82b501e6040416587390e7e409c02ac01907460614179403b800a006400d822904560b7c052803b00aa0e8c08080b90b3616f41db85f9244a48ac1b3818302f2459c04f917900b74a447c982f30176033202ac03b000a006400d822b05be02942cd85110a5e14dc0e085b9074602e404184070e120dbc912954301ea1a34884847d083a1cac91480b3004d00ee052801905be001400d822b00760e8c31c821100aa4b0490c8cdb1dd64c147554055800a00641d18229014a015439c873f204e074202ac00524aa029400c822b0452166c2de8101074602e41db8639022a409c39483cb05e643b42eb8a251dc23bac26f8ef28077001400d822b0172101c00c80050746006c2dc81c1035e144416f88f9045602942cd95430dba4a1c01d846d083a015407a80b9293a1ca402d802680ab001416f88f90032166caa186dd250e006c0e081bf035e08ac20b841d0172527402c805b0a0a038200dc2df003200142cd85bf23c24bb4912830b00aa006c1df82250dba4a1c055836705ee079200dc00505be16fc8f083bf0b364bb491280190616089436e928700aa06ac1ee851116260294055801b03ca0bfc39f839f007e009c0c5828f24350796945826e838700fc0c4921a80373b8466d8eeb1de6006c75541ab807e07fc0d58635267503b666c8cd519ae31b416a8c8080ab006416f85bf23c208941ee851125da166c58980a5074603d419480550e560ad4128916080ab0ca400c82df0b7e1444589800523c208941ee80ed03720ca4052801905be16fc2888b130b36001407a83a325da48948f082250dba4a1c1ee83bf00aa1cfc013922903ca175c7f240558b364bb491285bf0a22001400c80ed03860b0418780bf0bba02cc02a40ed8032029481380ec86530b7c9468004861f02e404f860b22f10bfe16082f7817e3a6c19542e79f5e0e7c5188a2f16290b7e052801903c218043028ee0859f2e743018ba6856f0494156c6031db90a2e66281251d4d0a1e2cf921c84a3094471a427b873e09ea137cfad04dd09ee01f921b00f20aec40a426f8b360edc2614251843232a211fc41d0c5108962cd83b72a85084e65d8fe11d15078639a8ee683a30614179810082e72894099c3291dc104060808e98822b00142cd87050172101c32e80190bb2548c2ef855d124609041a24111880e166c2df85d92a4608a42ae861d05c903e65848b7f173a2e8400d8ba281eb3b8461d8eeb1de6551c75540ed865e00c402e40e981f2112202ece3719763a5c71d8e8b003700dc9634019800a169400c801b15da0ffc2a7951d0d06166c7e192250a6650e402e82ad0dc6073c2c4911d0c824954a6c862880bb0ffc2cd854f1f8654749128533224250e48ef8507298a1c9c9c980f50402073c21e9532803700642cd80050a6649ec2d283090b7a0f6400d851f29e62c2c3108bae803700642cd80050a6616f41df83ff0a9e54747e192252872006c15686e30dd2073c2c4911d0b3e49541cb843901d219aa00dc0190b36001429985bd077e49b41ff854f2a3a3f0c912943900361b7402e84c326ce2664074c0450c1101762a783ff00ba191c1cb8999062a16243368669054e10f4314401b87fe153c7e186f30c3e184410983ff0a9e3f0c02e8647072e290c4cc8291062a50a200cc5a515da0064074833f0036001407683ff0d5a1afc00f846b00ae087ca1c8629085645aa076c5a515da00641ec800501d20cfc010801f0036554ca1c859b25ea4e7c7c982ff08d613cc24f9005273e0ffc02b821f007e05f40b884c1138a4cecaa68177039503a62d28aed07fe006c02b821f000a0064a1c80e901da1afc3568629007e060c0c493f081db006407483d901da04260c1818f094903b600c800507fe006c02b821f01d250e43a88183031e179a074c3ff0036015c10f801902121afc00294390d5a18a4076801f007e03a2086c28f0985042600c810901da0f3c32d410980320f642cd85bd000a14dc076866f123e0452076c00500360ffc02b821f00320f642cd9439220a41ac237846d250e18e42e2875101da0c5403b817281db11bc02b821f08da4a1c0768283085a1952076c46f00ae087c2369287007e3ebc33b891903960a3c146804e812317e415c401b800a006c076801b021a00642cd809107b2042435f85bc82130014115801907b250e4084410d844a0062084c75100770dbc05c401b8036001429b8511003250e42d28091021200ec3a8410980320f640e8940a81230ffc2cd92248077024457f85088037001400c859b0452121200cc0050036006401d8426819729944cb40938832268a01dc0052872006c29b803f0126044400c82290cfa02942d28109021a032c1af823f0266147c01d94f3175e2cf45de84e9229104ce1ff8057043e166c0c481cd2676)))) (q (q (ReplayFast.packedGroup 6 0x11428885a5003602e41d180f5006202ca013c2df01e60a9405280190b4a006c00882df0d76166c0028027013e0944079805d00aa00fc35986b90d2e040407680f9073e29740c281b300e64e8207cc0a50032169400d801105be1ae42cd8005004e027c35d82510d2e040407680f300aa00fc02e8dd70e7a1b9499d839f2a76290452e850d1faa17542dd80530b4503ce02e85a5014a006400d801105be1acc4d240e98b3606cc0d485c10fc20efc15c953d067a188c07489fc80ab01742d280a50032006c16f801102660a9400c83a300ba166c93785a5014a006c16f80f9080e03cc16482bd00221aec0028027013e1a9c17281330d721a5c08080550b7606d41b780ed074629047ea93cd28c504ce937883f0e460b2c4918f5703b2176a02ec13305be017415241338b4a029400c801b0022001416f80270b36027c02e86bb0d721a5c08080ed073e486207cc59b000a009c04f80b880bb009c2d280a50032006c00882df000a166c32e872300ba001401380f9007e169405280190036004416f87230d6604ca0a3cf5b247634ba099d2c10cea072c147828d0a1a12c2088c6031dbd040e15b82ad0246320207cc5a5014a006400d801105be1c8c32e859b000a009c04f80b900bb101c3fa95230bb20d142ae4031a2a20e8c41f927f02fa497a013c005286e166c00c82df0b4a029400d80110b6e001435386bb004e06e40188083080e1fd491287d700a20e8c02a40318032009c0cd80050372166c16f82650b4a029400d80110b6e144435386bb0d7203e402e8f97017207e401883c700a21b9439e85db069a061417a40318b36130a013c019073e029400c85a50036004434b82df0d7200142cd82650a221aec02e80ed020601140888027053600c2088c0a50032169400d80110d2e0b7c35c80050b36099428886bb00ba03b435380f9250e040c2db87232a860f1c088829b1f5a0944502856914bd04462db85a500360bfc3eb80548207166c00c82df04ca00142d280a50036004402285110d4e1ae41d180f50172020c20380b30e46550a076cee11de63aac66d8eeb08c600dc26f812521b502ceaa0802724524a1c05f80b2819f1b2c28186831549027e1ee943080ab0944067810080772dfc5bc803b161101460d59286807708641d84031aa82009c14781c28037147c5cd40118032166c00d8403002200c437185f92a8648ac3f782b88063166c01d85bd00a202ac01d80510022006c201859b01da07bc00b80050a6e14bc01f80190b3600c41cf87d88063100c0fc819b1fa6095c2f186ed006100ee02880ab00aa014400280190036100c008803f077e166c2fc85bf2a4e08a481b803a80ab0efc00280510022006c00c82250b72197c37686e9250e06ac0c4827a80a3166c02885bd00a2006c04f805480a3040c00c83a7002228cc00d8403014a0144088410380aa001400d8019044a1ba432f92870806004402886ed07760e9c51980a502060a3c0138132820705942019167031e4ec48bc409f810600142cd852f0a6e0fb202ac005003614bc29b809f017101462cd82b48023006c2018019000a166c00886e30e761ce4aa195230bb213c4960855d0c26518451689a524a100c602a8628802300142cd80310022006c20192250b7a16fc1df810300a24ca418d8019006200441cf8005003202940a34103814a0064002859b006216f42df801b0806004491283bf02061bb41cf803f034e051e1738111a43204ca081c59b0b7a0eec20180192a46176415c855d053a0aac311902c806300641cf803101560042076c0050036100c00c80a50b360c6416781cc813f166c04083dd07d900c6002801b0806166c91280192a861ba4943830b002200c402ac1ff03f24ceca2a8e9b021610ec06180fa8063029400c8011000a006c201859b244a073401885b9063207847c5891e8063100c2cd92252a861ba494381cd061647840f283bf04fe00fc74d921b0656062c0ba841b09a1004600c83a7000a166c0088705003603b400c8403014a16f42df83bb042208a4099803103d249bc41f81b301e606d41c982cb14821574311861d05ba027c2eb9395008e044402a86030796040c7734111983e420c65d409f82ca4e32018c0a5003204cc90c8faf014a0064002859b0b7e05942de83bb24aa3d4c01885d702e500c600282290032029486f811103a10046002801b01da0064201859b244a550c37492870022066c2ee8083013e02fc0dd401181da166c002852f0106006c29b83ed07ba16e420192250032550c3749287039a0c2c0528165002200642cd830b244a001413f8083061e459a008c011254a0b8ca098031020103b600280ed045602e2076d1e107ba02e200dc019073e006a01dd2550b3e072c32981930985006e0db82df0b36001400d80ed0b7a0edc2fc9225077e00ec01f8147034f07fc0d3933b1d3602ec01541b7807602ac00c82df0b3603b42de83b704de0e7c0db42d5a76e45f2137c28d0dca54f439c86130ce906de0528019000a006c115821104520b7c2cd80ed0b7a04041db9225077e00ec17781b703fe3a6c18d41b7807e0b5413781b685ab1cfc90c84db1dc2336c75582c18d563ff2137c2c10387041490d41b7962a05f4179418185360d2c1a3872481db0b7c002801b007606dc0768019073e051e00c80a5028e55045d3414786ce) (ReplayFast.packedGroup 6 0x40632f830281f314cc13140f58cc605da079d4db002103c6295841281db1dec07840e985761c32068c52b29a9033e1ec9104801301f400440b380fa1ec203cc4e7075901c62cd822903aa1abc3f08055a9420242029c03b000a0044299927b014a00642cd830924da16f41db83bb012217e491292b3204e01543968071040616242a8805100a6167c08d811880a700fc0d68053157101c601d859b000a004429985bd076e024405280190b4a006c93d8309077617e4912902700e2073caa2805180a23912038c00500220064299803b0612166c2de83b701224acc591405d80e2391202ad52706d240dc027c2c503060a1a023c2a300b900ee0028011209214cc93d85a5014a006400d859b015200fc10191bf008e0f6431c82790b7a094435f86ad0ea218a4027833f0042072c88e85890aa201543768e4500e2108401d904c80ab166c023804f08064e7c15c404f814a00640028011015249ec023859b0a66080c8df9049009e16242a885a500360f642de86bf0d5a18a43a8827904a200fc7228ca91fc2108402a8075853a111c88d405587b216f435f85a50036042c169404f800a0044299859b07b216f431c80ed0d46452a023c011000a02a4101859b009e011c20186e305720a942e78403000a004429991bf209216940528019003619a43d5872f0d4e3dcca344047814a00640028011015249ec299804f03aa094410191bf2092169400d859b008e162402a86dd204e175403a86970d6602cc3148051010a460488484d3018a0c6420f85bb21cd0146067825100a232a49828edd09c63ba203ac005002202a4299804f03aa015481386e50406011c2c48551237e49ec2d280a50032006c39f922b09b601d406780511c8901560528019019e004400285330152080c02385890aa249ec02781d504a246fc82485a50036166c39c86570e7a031c34b86b309b602cc02a807900a203140ad8c34819f1aac76f83f31aad01e6002801124f6169405280190036166c15c83e10786014403ad545217501461288ca9247a3ff43a78edf1aae36dc0759010808f004400285330152080c02791bf2092169405280190036166c3368669008e15e403a86e50dba1c8c31485bd076e0efc02885dc80eb0044334866d014a0064002927b0a6607541288203237e41242d2801b0b3654742ed83b707860f1c2de86fd0d2e18a40598051053a111c88d842100e33f846544051807e090c74d82a1017e0c7a023c04f002219a433680050a6602a410181d5237e41242d280a50032006c2c5855100ea0a74372844700a21a9c31480472212031420f919101a2035c58a4047814a0064002801124f632a405280190022001493d80a9040614cc02781d50b4a006c8df866d0b16154403a86e500a21cbc1288697016600fc2cd80710786118419e91a50476041491e874f006e01e40c88047023a03cc0a3814b21b501c605280190022001493d80a9040614cc02781d50b4a006c8df866d0b16154403a86e500a2094434b80b3209219a43538629020a006414e844700220014101807081673a947538cc51d163aa41458341011901d6101803f0216486a028c59b00220014299804f03aa02a433685bd076e01449158669014a006493d8251040646fc82485a500360ae434a829d0c52111c7228105195201c6246897d083d013e0528019000a004493d85330152080c8df803f2092169400d80b30b1a16242a880e904a2033c0388fc500ea0c0c34186ed1f66013c0e540759f8a100c00c8005002214cc101858d0b360ae414e8075205a0aac23a90cd1f664942038c0a500320014008927b0152080c29980b30b1a03a412880c9019e16242a891bf0b3603d4376807081933bc467093051d6101c6128807100ea03e46548fe10842494429f80c9019903e63028ea481eb001400885330b3616f41dd84030152080c2c48551014a006493d91a50572039c7ec87ed1dce33846b192d91d61033e1ca850301ea2a9424380750d06477c06790cd053a185418040f59dce33841608eb081d300440028533096e02a2059c011000a14cc0548203237e00fc2d280a50032006c2cd80b301d22bd481385bd076e0eec88e81cb0326130c2bc8b150316042c364842f060d03ce7748db920223562074c005002202a429980e901db1904101911d0ce63fc4147828d162a090c2bc85da81d3001400885330b3616f41db82b9051a001400880a9040600fc88e8af300264eba059c533045200c418440a9800a004493d80b8813f32ec74593051d2d017614f8243052501563eb82e51f32056c054405185de124414e82d88077030c8b74031a23a3d8c10081c6804f166c0f840118b4a029400c801b00220b7c35d86b9000a166c018809f004e3aac7758e9927ba336a013c005014a006416f85a50036004435c86bb004e1ccc02a80310b36027c05c803f0e4e1acc0288fd3031209442e78183022203a49d04031814a006402a839f05be169400d8011004e1c9c2f886a70d761ae434b80050b36011413281812a860f1c018803b01663b847558eeb1de6109410d40558156006416f85a5014a006c00880270e4e166c20395230bb215740029543244a1fd415a834480a3001405280190b360b7c04f85a50036004401385f10d761ae4188818302f2076c1038103020100ee28885a500360144058803a8063)) (q (ReplayFast.packedGroup 6 0x4532066cedd20ea3592065c6e10e7903261f8912e8147085c10e8c988143028c73280a10c063cd2052ce650bfa39ea051c0a51cca00040508f3d17722f1477a8ecb09fe019c6be80a30102050405883db18ae00cc41a85f524f20de479d84210a220ffc8f884a3239e11b435a80c3832e0e32051ccfb0146315c41a908d0842427471d94852005030611d9014817f080c059c10529c5029673280a501423c8c76580671afa0fa4058896118ad02a64cc816c814b399405280a119f63c8c62b802f1d96019c8e08d7c814b399405080a380023bd48f985f51e7502862fe8e64813f1d8c05940758d161bbc346831880e30f6401b923d23f2084408e85bf262a4b3202ec0051969014e2f9805280b74c1c2338dc080a7181402940598c1e3642029c0051cd50146a59901c809f1f34903403b932a032a018c02f006e309a00dc3d9079a11bc23692870b7900660978f93010a0c62008c3b70789001605280190022001429990490b4a006c01d802700621b8c041859b09f205943f7948d05b500c6008800500321694052801b0076166c01380512092101c0419225015600c402785bb07da19041d080531d29013e018803b004e166c0088051000a101c00c85a5014a006c912804f00a7016c05d81ce809f006400280110076166c01380ab0a6616f41dd83a11d2a162c88e9255272a175c86f818b030a0a1a018c03b004e02ac008800500321694052801b24f6013c128859b00a2101c91281030a6649b401883a11d2a2984100836914a21c740644051880e09042d9404f800a004407c83bb0a66412400c85a5014a006c114803b080e06c418480270b36489432380ab02ca0e840188e950b0e080402786ed0bae05aa027c407234a1364120843b2a49009e00c85a5014a006c02780510d4e00442cd803b080e489400290490d6618a401385f90c8e0d9c805816300b2030c0c1818901f6105429f40518b3600440028533009e48ac00c85a5014a006c01d81d5080e009c2fc92250c8e02ac1b3900b02c601640c1818f01464a447c980512566175c1d0858680a300ec02c8011000a14cc91580190b4a029400d927b03aa094482484070b36489408187370d2a0e8404f866905e618a406180cc809f00442cd803b080e009c2fc8005003202ac027836905860b1c08d404f8022001401381890cc1009e01d80ab00321694052801b009e009c35980110b3600ec2039225000a412435386290a6607543fa810300a22bd402985bb06de107402e405395ea191c203904900a608040e7816300b2028c1d08f510b0d014e57a8647080e44648319393014643b40af908680a3009c00c85a5014a006c02786b30022166c01d8407244a001482486a70c521fd4a8e91a500a216ec1b7841d0832014c02ec11b00b7020c0e780590629014e336952500b2028407f80fa80a3004400280190b4a029400d803b24f614cc01381d504a2101c2cd804f0d4e0b94912810300a21cf41d0809f14a229340c282eb13810146008803b080e009ca8e80050032029493d853303aa09442bd857914a209745024027809e00ec2038011000a166c00c85a5014a006c912810324f614cc013805304a23f14028805b0d06477c8138fb3091e47d42dd836f05fa11f202dc019014a004401d85a50036166c20392250206013c0028083209214cc8d28aa5048202840c287d700b616ec1b7832308fa0be408980c1039d016e002803b009e004420391a504821f5c93d80190b4a029400d859b244a040c55281850142094429991d50972045c30280ea80a7009c01d8407002200142cd80190b4a029400d9225020608a40958503154a3982013c04f0076101c0088027000a166c00c85a5014a006c0419225020649ec320857900a6094457a86cb064601442dd8a630e162942029c011009e001429982290061013e01d80ab002200ec2cd804f000a49b41088309080e00642d280a500364894081927b00b61cfc1d0809f1d2a0804029405b802200ec2cd804f0fea001493682110612412420380190b4a029400d8083244a040c323927b0a6619b433483a1013e0a9c02c80530e762fe436e86290186005418a82f30b16175c8764053807600642d280a5003600442cd8407244a013c3fa80050c8e0a9c02c85330b7a0eec184818500b5013e01d80ab000a00ec008859b24da084420380190b4a029400d9225020649ec02883a1009d01467738ce11d623bc45da8ef8809f0e542818a9a807700ec00880050a66166c027838121e601449cf833f06d2003c01094f680a300642d280a50036013c2cd8011000a14cc1ec85bd0d7e1ab482485c1008e18a41c0803b21e628d40998091078e01441019037053a018c05f831480a3166c00280110a66013c1ec85c1007643cc2de813301220f1c00c85a5014a006c35f86ad2092011c3148751070249ec1088051007e0174210807506d2549c14892550b3e111c16a405180220014299859b009e0f6400c85bd00764b8408d404f8022166c0288403007617e400280a50032169400d853301221b8c029836905860aec02740538b36100c91285f9209214cc07c8229061206c41dd80e9038e47d40e7843b01860584268818d01f50146029803b0022001493d853300e2006405280a9040a0142099c34b23bd046e1d08e9482334dac2484111878650aa081c2090e31) (q (ReplayFast.packedGroup 6 0x2ac0018009004e169428f805b0262043c2fa8edb172a1962087c009004e043c099812f0bea3cfa098c0030012016c01380bf0012009c087813109fe061c099c3e9279d04c60138f390bda3cfa097c4ff030d043e00483e509c64f2420582110f6a4fcc36286b92a7d01c635c801b1781016e0018009004e016c725803700e20f9c8fe8e6e80e33c948e08d7e80b7000c004802700e2043c2fa8105007a00045ca8d531d5e3b1402694e31c0a07f48a6874f27b6016c6d9410f804e02fe2fa86031da501c60018009006e0f9427193c923fa102c1088219042a1ed43cb86fb0a221a04213848280b745049e6815b02ae280202cc105007a450409393cd258205e40bd815e800702ac0048e6d00e2016427f86b926d2000c5928658800713fc35c936900b6399411e84ff07b21ae489193690b4a02fca798da9296e04740a186cd000502fe11e84ff07b21ae489180bf061249b46cd8e37042248e205fc4ff07b21ae489180bf079a2f042e68d9b023a000a05fc4ff0d724da487986df0a2216441bd92ff021d016e27f83d90d72448c0138f111d762eec6e494b7023a05ba02cc12f1a6201647328e47007e00dc73180c1017e395202cce6500b23acc6fe914d0e9e3d6c9ed91471b5205348a04059847a04c402d80591c2a37048a68f5d2289016621284dd0266085402c41338cfe4742098ce63084a13746f3846306d601ec10a914d06f647443a78511024a3d6c3c68e37228e163c35d814d0b7a0eec853412f804e39aa038c027025e13fc35c9369026234c4732823d09fe0f6435c91230bde371475b91450eba42043cb807082630f6475d8f17177644fc9628e1b0422006c2ca412f9a623994013812f1cc604cc11e8205251a38dc0758219000604c2099c1330bde3c12099cde7020a00f410a914d0e9e3d6c9ed9147029a1b44098d3051b5104be7848f111d763c5c21284dd227e531c70d82051b91045e3018cec81ef086474f40c3842a1b3a051d0211a9102868d4808c80871e5c09d93e6801300240218e4e811717d43018ed723e63b42021c5fd1c8e0026033808b1a72022c7438009022e05041ed80810142010c04580a3278a00045dc83e509fe17d40618e5d182e00cc41a927906f21084288813523e2417c8e784a308da14b407b924d03d246fc1c640c380860284004808b0146045c2fa84ff02820f6c04093c500ce00045dc83e51cba04bc019883524f20de42108511026a47c482f91cf094611b492680f703d207b48df80c31c5903de87b80f702a208ec80a8dda825f0f94602803909c6102c3da91cb0f2e310c118412da486364a08bcb7b0147022c02180a3278a00fc05f816281470284021808b0162028c2fa811723e638b4a4d8d06822f02c40008cdd0b324f22051c0b10c0637b4a4d8d00811717f4021c0431cd1013610194e2808739b40338d310012022c02680670142028c08b92ab025a303c0979373009200cc0a083f309fe0dac82480470262026c07b875d03d21e5c1bb8379084214448f884a30d6a010c3a84131847640546cd858f234504be72a86891b3504b60a083db09fe11c45614117a6ea303a064c299052e018c19240b38a9207d414440a3809a2dea045c04d00ce05ac698404d9cda013400480b100ce0284051803f0406022c63780b301623354098907519061ea409684710ec646148cc408b80ce17a404591f326e5022e10e8203019200dc045874f0f4213fc6ab8d6d022e0fac1d88fe106fe14442108543027a4f0482f91cf27a9032601b821d01161d3c3d090751ca9028e02680b1025e47cc064804d025e47cc00480b10146019c050803701161d3c3a98799026638dc2f48d6d1c36499c0b941338ea61e6484e8421233617a470d412f801202c40508cab00ce368401b80b10146022c3a987990e9e1e84099812f213904ce01b80a301161d4c3cc874f0f4238dc93390751c1205b46db412f8842466c83a8e08809b117c4bc8e668013002472780091ce602840268009025e293c3da87972146305a097c0b1014201341f28067001204cc097813f00ae00fc301817704060e6c9564177a3c63402097c001025d04ce0048067014201341f28133027f3f6c63a4133941a478c64f412f9fb63372060c42521aa41d2026ce69001317f47238e6300ce34c4050846306d601341f981770012303c024809f1cd6428c3ca8f5b0932030404d4009801204cc02680a1181e395409f8e370d4204ba09fc463013e39ac019813f044e4a741db83bd257a1e549f3409f86d6027c8564177809a05ae607896d1ccd04ce0338d31009a379c6078049000d02a61c7921f015104be0118e54819b17dc2f48f0523e63c22026c0b10011008e026807d07d641d401187c1241d00262fe8cab043a391c0338009014248f43a787a1019a00c684d8e46801317f401880a10266391c0b591f3001203262f48cea8013019c051923d0e9e1d4c3cc812f06d6118c06483f300124f6c70d81739b9205b6964919a82d705ac2fb8ce682d704cc723921301460ec2099c031007e02fc0994031806232aa060c58f018100c6723803124e21d4c3cc8e632146303a0b1c0011cb9057e39e86f706ae06420a5d18b0ab1051e27f86bd044504ce2fb8e66825f17a4784412b84ba0c3208dc8a120b9045e21a8d568207177419e8fa2819301ec68f8d6d0192) (ReplayFast.packedGroup 6 0x10942738605298e23646ef928d1b29033606685f50066102400285a501ea0f949e491fd01ed03d671d93dd015903ae84087b51496109405640cd91b2102400285f51b4a1ff42128e74819752ec8fe4095a056025479340c7a88a2dea062c4030872153c1d5409588d60f6420280830632167429c8005284e10e41aa91370de241641228b6303c6191407a85890801009609c80410a9e1b8c1b290ab201a1eac0ba8025012902fe1f383e51e7d022e1ed8141200a5114279846b0102100c80b8387011607ea056cf25000a3c8a055ce730147001473a40a18cbe02b204ec03300f1026e1f483e71aed0236024809b23920124019887f013611649a4875c81170f6c04083210b420ffc0a0944509e6401415483870872092a03bc1d317ed01ce0ae932080b70b5c82d401985ba1a4400c405783d242a2027c6f90011013611a803a807f1d8c9c8403d87ca04ca018d3671332182200ec04f2289000e00e80530005007600e86050005009619380df0c964e8200ece690bf6000a008c23d1ce9000e0588011000600740128005006217d46854031800a00c497a846b09e654fc2fa8edb07a63f82018c0ab006217d46c540318bea3ccc8f18eda804b000c008801d0b4a147c002803f006200942fa86031a0500c602b83fd043e13e40184025807e015c00183fd043e004400e85a50a3e001401e8105009a0e6c4f194e309ae4a5c21f843903fa00947ab404d8156013402cc5f50c063612026c5f5017e0fa401b94570c0647f4795403f8022000400e8005007e17d466f403f8022000c00e8005015600fc1f485f500023abc01b91fd28ae3bba01fc0010bea3582013c0012382357a00ec011000200742fe804c803b00440138003003a17f427c83651bae00fc082813b0322059c50b816107fa46ac02c86bd0f562af202cc4f91bae04140c88167142e05841fe91ab0c063ca201fc00100b500760018027002200fc23f810509f204ec1b2819102ce05840a68dd7142e02ac02c83fd003a01da02cc0011d5a46d46af4027804e004401f8001009b3bfc3018f4323e6494a013c01100b2009c0088003007e2ee4659800100b601cc0458105007a013410c805707fa087c46c923d0e9e3d6c3018abd08663ca46ec87d5027a047c0a6817928aa095411d809c80e70864000805b0116015c1fe821f09f20414039846b027a4abc7f084212782037c99e92bf25ca01de8d582a5157901ce710913f0bea3ca48f98f2e80b73bb404685f51df900fe2fe8010804f004402c803f08fe0f7c0088105007a000c039812300ee013455e847f09f2009c11a85fd20de016a03bc011000240cc2fe8ead260a3372039c8d9198217f464593051b6100fe008803f00b317f471f403f847211fc1ef80110002000c27c8105007a4eac02c8123007e015c1fe821f00e62af41cd89e329c64a5c26b843f03fa15ec2fe8bb903ae402c37380cb207901ce23f84f900e500fe0918465000200fa039c02700b7139c4e14059a75623642558d9900b247cc2fe85f5060901662fe8c8b1b2636c43188dd8807f17f47568cdd006e0ac2008c0b1002100c61cd89e3026a4a5a012c54d0af6031a008ccab0062000c01f811d00224bd42358e371782028a008c03f0062000c0088f0b02420282008c0cd0d7613e41b2873b0dce1cfc08e88af26d2004400ec3fd007a04140c8816123564b0406f86452741004635d84f906ca1cec373873f023a22bc9b480050156016484c847702ba4a4401280c52786091c816810b00e6007490280110ae64a5202cc00500b6016410a928d00ed016602c812101d63aca03bce150242364202dcf090242016a01fc031000600fc33c8e6c807f39b4001811700621aec27c83650e761b9c00280ab020a04ec9468191029a132c266803f00ae0e441cb80772562095201fc1430e9e3d6c09f9147007e35944028d56828747e48a68dfc827f3c2477288051d7504d621f84390a9a154c80581df092d045e71b8e4704322ecc18940c7a0161b9c06340eb9dba1b3c6b24031806232aa066c8d901d5028e08f80a191b2372a018ce6d1cd200c49b9405b91b2372201fcebb01463a92018c00309f2100c24a86e30062016c5dc8f070faa092c9cf846b011a47cc21c8f151d7244fc70c803f28aa05fc1c485d907a20ef482a870720f6165202dc0310006016c05083650f561af406640a18062000c02d8e370142391a087c3890bb102868f9821d00061594050811f10023712050d1f322b2399a02dc05b06ca1eac35e8e6280b702ac050805b011a3592050c56501d6023601e84b280b7087402d8e548063000c2b280311b8e49ac75c405b8dc613e41f780a1011a05343a783850fe101666e48db71a1e1b3c6d4402782e2060c3f883cf0b51000e058805900060024013805b021e169428f813d0bea2c64a5b8d0a821f000c004802700b6043c2fa8cd0821f000c004802700b6045c001800900b6016401393f50156041401e84e308161ecc3d085f518ee33d483a91c119be00e40268ca080b7000c65540598006329c055800300b6002401393f5021e016408b84e308161ed43cb81318d7213fc09e93c1266246ea02cc00300b600240138059022f17d467e40598012000c087805b004e0162087c1171a0901662fa8c7719ea46d402c81511919016e0018009004e33ac2f78ce68007))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc6f182151f2a302a0efc207042a077ca7286cf016e080461b85f32a06140462941df816e077a103ce1f0bd238840e88e0b2a0614042f98e2483df07540f780b7044608169b08bd083df32549b080b7179d079605b8209040a086a01cc1f9013a12ac27b81ef016e00e40f2820726c2544c5fe42079bd20854a7286cf0402540c61b41f19fa253ea0f2c23d07ea077c0f28215229a3e543a782071eb6540c8108c2483cb07c4a8181e483bf077c6ff403983aa087c2129361179e00e42f48bdf2a062f541bb8fe91ed9087e1118c9483df07e404e80b7041207bc102c20529ca44fc60a4205842a08f41fa85ef1f2a30b20f7c20503de2ffc021c043100508260ea821f29ca082210fcc95084a087a111d4e517a5087e64a8ded0f862f3a10dc1ef17f9085e2f78c14841317bc5ee420583de300a100c5e9189d07962c28bff1bf600bc0f241ff88ca118c3168c9c83f303d402e8003229a1d3c7ad90ad013507961b683f500fa11940908afd219e1d3c7ad877d0ba24102061c6a10d0a01a204ec201040a11fc04e81ff0185075e84081f8818702dc27e80c317fa540c0eb82150d9e30320ebcc2528924082061c0b709fa0f540f282070186075c2f48c3c840f17a46174205840211fc04e820503df00bc0f74205840a02dc60a913f1815081605b8bfc840700bc8e1420188fe02740fa81ff805e07f65b494cb03f3096480e41f58006026a0f8c5e91c0507be9dc94ca83cb17a460241e387ae00120f0c3fb0009075604e81d5016a01e20efd4e518510756656809d8146027405a809f286e026c09f81cfa9ca03d204fc5e903350276633809d00ba04f427e80a317a2075404f81cf2a062c2458394b70be633820e7c13d03a22c3c58894b70be633fa04fc13d09fa073c0ef81d1013d077e27e83d503af0fdc1cc8410813f0f5404f41d5813a017409e84fd07aa172423583f923ca401421581d5178247741cc808d205a0a740b08249253d023604684d083ab01741ea813d200a028c5e884fd03ae075404f41d780ba02741ea84fd0732513a0ead0ad0ebe1e947fa823d07f211ac1fa85c90bd247fc667843122fe1344267845308aa091ca43872314f5027e66e809f1989073e1ea81cf199507466009020839f027c67d40018002126a0e3c0010b99070e0008bb28377000478d41b9800238da0dbc001161506d60008cea8363000467441ab80022ef20d4c00119d9069e0008e1883370004734419780023c1a0c9c00119c906360008f12830f0004613418180023aca0bfc0011d6905de0008ebc82e7000475b416f80023aea0b6c0011e1105ae0008b6682c700046cd415f800236420aec0011e31056e0008e5482af00047234143800239920a0c0011cd904fe0008d30826f0004735413580023822099c001173904c60008ee6825f00046204117800237f2085c0011c2d04160008e1c81eb00046f340eb80023852066c0011931032e0008b4c818f00045a740bf8002331a055c00119cd028e05b8002813b027405a85ef1961027e01990ad0eba1e5c860809e803b139400e409d8002398c2e4813d00ba02748a885ef131902760008d31000202c42f78c4529ca37b204dc001181d02561fe846b06310236a4384ce80f30004731405d800232aa02cc5671dd9000620480030001010e09082cc800317f4000403d8712133a013cd37047a3a02012c4c9032100060008e4f0812001400085268023153c1ff90b9243e110a000c5fd007a004402c85fd008620d493c8421002210240338001006600940138eed288a025466e4025808620d493c84210022102406380330086180c008802523823ca2012c0110bea00cc02180790812019c05c80250c0a47047984025804a017203cd1c11e5d01762a7808109f242ac863805c808717f4021405d82f216a202cc4090c0a0022021c409002212b201ecc17002310240028535007a00440a080430bea102400286051d12169428f8409000a13fc09885af106a0162021c0a7007b010c2fa803c802300442fa821100860abc01ec40900b9004603c80110bea023402180ab045a00cc20480050c0a470402c8d8b017e4842008c079081200142fa803d1aee026c008408d8812028a008c409000a0044046403d881200144b08857007a027409188d91a2902fe0198409000a14442998379106a205c69340ab8066102400280ca80f302ac2fa8043081200140538cf5014e00cc20480050c0618146818d0b06ca1aec1848ca123fa01e485181ed27ea04743cf84f90e9a4a4ca8540ab8bea010c05f8033015502fe0218409000a029c67a40ab814e10240028cc323fa01e49fa812311b2323204ac0bf2005010e0218001081200142fa8e5e808710240028043012a17d40668033203a1d3c7ad87531fea02ac7f084210bea0f642048005279247946bf409581d617d498980430b4a147c204809501e903de362851481eb084420480050c0a39f41f28a4b025e1ed4a01953e81d73f84210913b0a2217d498980430b4a147c20480950812001430293df27923cfa066cd3b017f00cc1f480ad849e0964a8d9040815704dc52b40438bea02ac06680eb042a08440198409000a169405f80ad1c46292c02187b4817f1814204800523fa0f9405f928d1c5103ae20485a5203a03ac7f040ab8bea102406685a5015610240029305042a) (ReplayFast.packedGroup 6 0x7fe27e83d522ea02ee0198045027a065c3cf908d08421284236819d200203f406e80df01762b820cec21127ce41ea0cbc03320621d3480e92210436425a05cc03312da08749388fe122764004982874f0ea6108428880fd1eb63fd491081e9217e017c79080452076490c6e7405f89fa0114928813d27e24b0411e80dc8023011c0e18011017213dc1fd805f032e337467990a328a61e520cbc05f09ee0fec654803f28a61e5485185fb19ed017e1ea803319523ee402f40b99966011c008803301720ddc65483ef032e1d1c91085130f521d8c0ce41978f424ffa05cc79501721e844598ca880bf1e549f640119966017c023803300ca070c1fd896d1f0237b41cc8247039e14441278c9b06f2004421281ff0f3613dca278f83218e0914651414b8732091c127801080bf32cc02381c307f6098482483992586153c85c855f2a0a073c006805f029613dca278439077a065c2ec86e9273626ec557817d2681052e1cc90b908620fec0e795050abe153c019836b22aa004420c841502961094851879f0e9a488484b81e904b2097407e90bf14b22a640df818301bd052e0248cef02960fcc64292432346119c0a887610b1e1f2425d85d884c3011c4b68cb0847b02ec18040478476305c11e80470476311a12bc511048d093e30a90bc848f0e642af854f217e3d842c34215806e016410a938b0182389a122c699208d011e11d8047182d090609e8670808f08ec11e81c3008e08749c483d5046b4fac7f04061a2ea0ef40304047806e025c10e927110021d4c3cc8c152092011c1209385012e13f41ea83b11fc214442108045027a4f04250846d15821d443588283046a4d2a120c21d100230541fd809707324b0c2a78061001a0ef48ba80a9831606140544059a47a1d3c3d0930500b108f65e8823b816e070a11cd0c722e9070e0e1815683eb04ec90041c383ea01740cd874301ea00bc0248045043a49c41d88fe120021d4c2888421038603f47fa8799027a26fc8099043046a113211bc03302760a049a78287084203f487041bd805e41740fb81bc807f0fec01f423187f6153c1cc838f0bb2487c878406187f6153c03092c28073021401c83ae845b03f4210845908b5074610881d0845702142388318844b007460c410f898e043a01ec03d0bb1088e1688204843f223c12c88b8842f1924101c50b0a7907f625e84c713450436086867283bf00141fd859b0bb20f5c2de873b0e6e15d4163827c83ab00141fd83d70b360c641c18111092637e40fc414588e2021418c82e90289074628882008253007473a408d88d613bc1fc808d025244ac7f141978dda0ef41fd840d067a52320c0c44101de4fc2097c21d00b903ae0c08197025e3e040754187aa463f62094c4ef08d6111494f40b98f3e40c4a878cae807f1b8c27a834928ee0f343d4803f09a9022600e8cb480e300747284043803a04da01cc47908f64a1c8ea401d803a02249b0801d011210940948037012e021c01c847f008a010c06080a303a204741198aaf010a02f46068ad9237208da021c04300e202dc60940ad810e02e2044c0970252021c01c801d08fe02b402183f50b9229a40c3802f1f2a4104108875d0ebe42043d2808915fa04740228aaf048e392c4598e4504c239345b08d970a6618fc8ea814a830f061c05b8c0a830f000c0c341d18f8a42da094c01d00e204a405a9361194d04a603880b517a202dc0384077995e32a4a088c7c80e307d400e936102ad007604b81d500ee07f400e80a31821007604b81d500ee07f404b804303aa028c0568087007204f4609823d03a22b6456b8c0d00e2074c60d801d17e901de04b81d50146055c0ef80771c92025c0438039015a14cc2e48a6909fa04f4a8191bb0252449c3af87a5116617cc75841298be630ca03bc09703aa028c0ef81290b92025c0568087007229a409e8077005e449c3af87a5116609845c58b8d1d5601c40e98ed5003a36ba03bc13d0b92025c0568087007229a456d8add185a01c47b78c33184a007403b41df812e07540438039015a010c5c48ebf170e04f403885f31d9d04a661481df1d8102b609485e9015a080c9b08c168407025c09481d503fa17a40568c1683cb012401b815100a2457c10190f70422047c07e81e9215238fa0e7c4fd07aa1042094c5e91c9d02b605b85c900863f240044043808602d4056804303ea50dc0e740ad808602d404f40438146025c0f280ad03fa010c04b81e5015a087c0fe812909ee028c10b95031822422c60641fd806e07f210bc0a3042d087e04b81e5015a00dc11e803901460fd410f90ad1f2a1d7410883c920f5087e2f48c16815b025c0f2823d01460fd4605802f015a3e52034c03709ee11ac1ea813d23ca2b9421087491fc201a4809821b842241ec02bc0fd00ad04a6051812882070a4c081404f800a013a0f1c4ff0b5d04461e6811081f3078c07c41e183c25472104c1e323c1081e0f1914e840b553c0024201a47e00120fcc69b000907be0f18350806b420401a41c9a6860722068c0d129f5052e093814a83cb07540518205194d077e01782608173000c05c409d843a066a01cc1f9013a01f401c81e503de077c100836b084a4d8405b8207042a45342f4837b0e9e1d542888f831826118c26e878d0912163c34b8c1707ae16f2103c20126c22ff2100c23d07ea)) (q (ReplayFast.packedGroup 6 0x5f40c181351f4208bc08c806d1c8606fc1e58c1b09ba526489d8ece826b07e400283fb07ae166c18c81110b96518c1c480450a6e06bc4d189a90055016e2cd800507ae0fec10485bd001607fc02d81890269016e2cd800507ae0fec10485bd001607fc05b805b010a3e840a389a927de017c114814a828f003c00f907f112e038c0df933301d71204075405b801600141eb859b0b7a0fec18c81470b3600141fd922504120f5c2de800b063207e405b83a503fe04442ab850b0712016c4d180ff020e05d48cb917302be172c17d816682bf00141eb859b07f60c64088838b0b7a142c2ab9225008a14dc557855b0056046415386eb02bd016e11492f927de172c29e85c71346185c02d41ff8e7e0d941b381830312465ca9780df0632051e3279538801700141eb859b0b7a07e405b83a5027a4f04991842d079e051c088800b0405051e09e8005264611bc1e783d70b3616f410483fb028e08bc022852f035e00aa0c3c185030d06466828ca30a32334a09ac00507f6166c2fc922502d24be49f794a12a4617642858134830f0004002850109fa0fec1eb859b012e061c10085bd031606440ce952f01be0c640e0c64b2a710676193822e83230114257919301be03747d9801f0645061e002850109fa0fec2cd840f031605a433293ef0abe037c26186510aaa14f20b4c00507f60f5c022853727420a040df82091f7e26a4898832282cf166c00283fb040a548c2ec8555042e14f4104865104ea0cc4117415f8412039c0a5c1bf1c860d64176413984520cb209ac53f1176037a096c00507ae513c07986e30082077a091cef119ee485c76340eb84ba2772065c2970985031e00283fb07ae166c2bc857f03c23f0ca6285bc817302e42eb857d04a902e64c381111f860c648ef88691092219419c884c8163166c00283fb03be0104054c0910e790266117800507ae166c2de9425016e0e9428083fb06ca1cfc321853d02d219d2026caf50099022e00283fb0b3617647e192f680bf261c96d820480b344241358112809f1c8c026c57903c10106359800507f6166c3918675040a548c54f402ba44a0c6401884c3071600ac192823e803700141fd859b045e080410b853d0986188c0d1400b841200141eb859b0b7a07041fd92250632006c088838b0649000600580b50002066a01fce6f1b3a0bc472b4001800202d40054001800206e4005804d007e013c02c88d900f2022c0ab400182ae013c01f80650016013402c80eb0272010455788d9080600cc2128f8121460004063815f0f2a1e6c3cf84651f061d341229097020a03f427c86e306ca1eac152819128a61adc336816102ce04d406285e480b304e41ed900500b2472c25a86970b1e08440a485b1019500061d48000809f00fc026800b11b2013c02f807902ae06e4045c6a102c6020623281232749017e045902502ea4e5a027c00b007e013c0ab405981020f6c190405788061b8c3f881870fe5013e09c8033044e4f9c3cf874d212e015c910404d809e17ec0a040478d321382000c53b04160004511921302e6145c08b403f801602c404d4011981a1a245fa400b8022393c00880470476070c02c805f009a00fc04c800b0eaa3e0c46c8d9728f6394a04cc5fb186500fe27b85650472302c024802f00161d4c3aa8ff51f06425c01f8da70d0a030c34b95071d15017e008804d1c92011c008823b0386016427b83d522ea1bd4605901d0e9e3ee4722404d8022011c11d804c80b3011c00880590476392c7278e4520ea1e8c840905d1815016602380110386025c02c800d80c24b0c006854f07320fec05440599c9a393c05b81bd1815013660581bd1c99011e65380118386011c024801100b2013402f8099017200740cc819700d61e7c3d481f703d6428c84686fb1dda10a41f7852324e9026627b804907aa422c2358ae500d21d249398e0e80bf070c023801100b20134019821d24e23f8480093050e9e108422787a12496090472b404d8092013402f80990173086c3a488d924e6364c9358e208133065c3cf90a30df6144403581e903ee42fc794406b832e1e7c019804900d645c43a4811d2102067480e405f89ee00cc02483d508d645d45728749244201a49dc404d89ee00cc10e927103fe3f8489d90010ea6108428880fd1fea48840f490bf24a208dc960804c80b3011c00881c30172017c0968099042a166402c4099825a026477a90fd1c4d026601983f301321d743af90810f2e3fd43d2901d211a144c2cc4099a48602640a692451b2643f46de412d806604b402c907b032e04ec3cf819c825b00cc03283fb012e13f41ea8045027a065c05d81810f3e4124846819d084240049e091cf2576128436c9225019219043a8405f80661d0c10e92711fc24004982874f0842113c7ad87a12496017c7068e0b248613f41ea91d31b1d017e01992710ea63fd491081e9043a3f84800844f0e9e1e849258f5b01fa44ec2888421260a017c7748045248640ec6ce405f87f613f41ea805f209246fc022942324a204f414192bb27e20e3205cc047002200cc03281c3017207fc096821b0e9248840a593b8843742043cb901d21464e2a096c033009213f41ea9175277201ac3a4874721022b947ad914d08e204b471341ff80ca1d0c4b6821d1bda095c89d40b9817207fc0cb879f26ad065e81883b3032d) (q (ReplayFast.packedGroup 6 0x34c2c489a7045e14440d08e3b00aa137414240559c92528c1d88cbc805705d40be859b000a0fec912802b00b23df4078403d800200141eb859b07f60c641188633244a1ae424981111346152c0c480cf052a477c5529115175100ee000800507f60f5c00d83230d2e166c18c800b046218cc230922509b613f428081c10b8e04442a58039081e063c0c580df01ba09a43268fb3005a0114884832714b6528ca8a8e530a52097c19d8c948073049c09d81e680534454758401b800200141eb859b07f60c6400582090b7a14cc00d81f90aea04442e9873e8037002c000800507ae166c2de85310a560fec91283190a0204440c284fd2a72062c06f82692212063c2bb84db0a2208241088231003600a41aa8255007e01dc1d881211b2d006e00080050a020f5c2cd85bd0a22082410880b707f6039c88a8cb7187e44ec758400b8002166c00283fb244a0f5c04b800b09ee513c05b83a50036007c00783cf007a1ba437180390076016c09e805480b7192c36489bb26224334268936702ea05840fa82a680ab00141fd84f707ae513c2cd83cf007a005c21580552a5e09a40748101259e132c9164055a5ea00141fd84f707ae513c2cd83cf007a1dec3718021001e06240ba80d51f422714721838905ea177426185b7045e07640e5403b8072001427b83d7289e02dc1d283fb0b360f3c01e86e30dd2003c00f904522da00ec0be94bd01c100ee1e79045001e007c00280b70b360fec9128139155e037410092870312082c09a4039800a13dc1eb80b707f6166c1e782090b7a00e4327803b027a05c498884d0807700141eb859b0b7a193c27b944f016e0e941fd803d0dc640149f7931124ca05a201cc3cf001e007c8228039027605f4a19822e8073003c00f80dd0312051a00dc00509ee0f5ca2780b7074a166c1fd92250632025400d81c1007605f408782b326ce416c7c78aaf008a0acc01c401b800a166c1eb871109ee513c05b83a5012a0fec18c85bd003605f49bb803b83fa01fa00dc59b000a0f5c1fd84f70412513c05b83a5012a16f40ff8319244a006c9f78005016e41fc27b83fb0b3600ec01280df0bf2549a01dc00509ee0f5ca2780b7074a166c1fd92250312059c37694a900734d9c4d38ad520b5006e0228aaf0399002e0c3800b00b600e400d803b00aa04ec0be919300bd015601d80390036093400082010422016c0058187000a0fec2cd8097027210844d490cd00aa08a47d081911fc2394a09cc085001e007c07180dd03120c9c7d0835910a900ee00080390402002c00d8021001e084402d8187000a02dc35d822f007604740be805f0842035c0e581e902720c4c08a8cb0827306bc653411586261f0c5e840819c920c4c656405f810a003c00f800104021a5c0fc8005016e0e944d1845b01c20e24a9a8a3d1ce2137471d8ec91baa020462a403b8002061c0fc8005016e0e9401c820107f6006c00586bb045e50e435986a7049a0214010800f0422016c2cd9225155e18a401d842104424d9c02f952f034a54d46438cbf057e1374656806d9fc2392202fcf8f078100ee0428021001e005c00f80e3022a54d41c48a3d197e215200dc0010072080402d800b030e07e400280b7074a0fec1eb859b012e0c6400d8111071207044d1817d0002002c02d8039040200141fd83d70646166c18c85c7012e061c00d81f9016e0e94088838b002a08bc02d800b000200141fd83d70646166c18c85c70072080404b8187003607e405b83a502220e2c00a83891346041c0cf80e3005a082c4d3933302ea062423082110d2e0c5c0ed803b02aa13a4a8a93b904662f4a01dccb727724c146194015808a08a400a919301c5006e00283fb07ae0c8c0fc80b7074a1aec35980130035009601289a2805705d482d862500b1004e00283d70b360fec18c9225008a50e4015826d035a3dfc009403980b6002c000818703f2001405b83a5012e16dc324806d007200ec02f82170116006a01dc13b02fa060c8c9803b1f420dc202fc08502d206247d0805f1f8a464c1ac8f4b1c79017e357805f027100e62db859b000a0fec91283d706320c8c08885c71f7e085c09d80450502112c01c875901c501b60058649000216dc288805b030e07e400280b7074a0fec2cd9225012e02c435d86e500da003c010801b029608849b3824302be047406b81c503d2068c8ab81afa2e2302a0d1cbd12166329a0afc00f0896007c843883f110d052e00586490002025c00283fb030e1aec0fc80b7074a016c036801b0a5e1a9c2cd92250b6e003c2258629079e02c4393911b0712177426181d9026b225c049c25d043d01b600281f9016e02c437286a70d7619241d2801b000a0f5c2cd83fb063219242db80b7244a01142978031089600e4314905b0eb2024a02dc00b0002061c0fc8005016e0e941fd859b244a025c09e86b90d8a1afc356805b04020844036949100aa08bc210842b1f4250e43148b1b1fc22e5a036c6ad0d7e1ae400280b707f6166c91283d70632075423684930222041c0d18f4b0aaa083431489a728462b5202dc6ad0d7e1b1435c81f9000a02dc1d283fb0b3648941eb85b700b60c64822801b001e10ac225928680b711b4088850b042e18a4022844a801700040c381f9000a02dc1d283fb07ae166c04b82090b7a0844288800b03fe016c08e81270276) (ReplayFast.packedGroup 6 0x7400d8009002213f40118029007100ee0cb87a920e900a601b8001003a00a484d8f3b01823bf2014c0010251008e000801d19ea33446838cfd1a16337c34c8022804b1e7c0cb8e2c8027136c000801d003600240e184fd07ee02dc0098029002e103c0c78185031605ec1c8820f004900e676b85fb1db500a626d801d0002006c00481c309fa02dc00983f7081a103c0c78185031605ec03a80258052009476d40298002007401484252292426c6ed8f450da2039c54e80d9003d00ae10e8fe08053000400e8f33004b039c88e801f81be19144a294c92741006e27b8010802b000400e8ed7037a3b4a009ccf519a22f846838cfd1a1610940198046802305bc0518b7a80131be428080088017004460940018002002c05a80048017000400283fb0b36025c0058013003e003c0128641002a07e400d8579009e0432012c013001e007c0058001000a0f5c2cd8097041216f41088643002a07e405b857f156e03cc0968675145a02c4a9780e1058e07d43bd811d027a10849f78081004a4c147198e4b09ba0f2a012d54b022a329a00ac0050a02432488e818501b5004e0058001000a0fec1eb859b012e0c640098641064600540fc8025067e04b4a9c804d009e04ec88e8ff101bd0096000800500160f5c2cd83fb0632025c0098323002a07e4063801b808203ca00ac64109fa13dc28090c926aa54e401c80de802700141eb859b07f60c6410485bd0c860054a9c801b03f202dc2bf8ab701e604b40588a2d074a037c36e8013024e172a00dc00507ae166c27b850128e615cc0884015800a0f5c2cd85bd0c8608241fd831909fa11ac0e793c108de02dc06383a51232004c04c400b8002166c00283fb244a0f5c04b800b002a13dca2795030036007c0078021079e015c07886c9004a00a401589a90c9626ec98890cd09a204ec0bc817502c254bc0fa8327054e040c0ec802d843e024c12d88828057017c0be8189027208042c1813480530f3c09e91e500b610ac1348299205a4994a974025812e006c1e78001000a0054005859b00ae13dc1eb950303de0fec10485bd042214cc298822f25ea04ec0128421262213440a6817902ea21c40d28123196e3f840908db4804b006c0008005002a082400583d70b3616f4299822f02764bd427b944f0b06084404b83cf00ae540c1fd805f112e06247d080eb0245006e0008005002a13dc1eb800b2a060fec2cd8319067e14e400d803b0382009409d817d03063efc0fe8201154a4454014821102464c146704025800200141eb859b07f60c6400a833f0076070400d8539004a062406f831d1f650096000800507ae166c1fd8319002a0cfc01d81c100361c4429c800b09ee540c912802501fe041c92c82b300561b2c7df8617054e15442ee81d90b1100ae00080050b3600541eb871107f614e400592250056454c0f8402b800200ec360800b01f2005400283d709ee166c1fd8319067e07040129503020e1a5c00d8461016e025c108819f22e603c41f680c9005600b401e951516bd00f62748b708077000400a80050b360f5c38883fb0a7213dca27800b244a025c2de857501963f42015cb9f161a485c5c2401b867e00141eb859b07f60c6427b944f244a186c37182a503be548c1b38361030606240e0853f0fcd00560008005001602dc2cd83fb244a025c00a801700424b0c078801b03f200ac01e80551f4200fc02d803b084226a4866813b011632dc2ba820104220c9c7f0952f01fa016201dc3cf010a003c00f805f02fa03bc09c803b1c7a03441ac405b827a1afc3569091292100fe14a8ba923be445201ec02b0002006c0fc800507f6002c00a801725860f3c1eb859b012e08242de82110a6615d411781e11f86130c09d86f305424c8c30f89a9088e0c0471e818909023e84091402b8002006c002800b07f6005401080f1002e4b0c1e78085001e007c2cd9225012e00ac35d86b90d4e1acc08c80550e7a1b9402d84210f1e26ec01f803d02fa05c406b80fb103e16dc9cc822e80b70f3c007801f00b605f402fc45b00be252c22e882a80bf08b422b883c80b72abc01d862880ab09dc048403f800a0fec2cd821104a2080495e85110a661e541ba90d8807b021401e803f09ba321c432845110b100fe0368cd7190a1a24677403d810a217447f8953122a321c21a82eb042500ee06e80ef223500ae00283fb07ae166c10485bd0e7e04240ff401b800200140058015002e4b0c007801f081e06140c580dd0f1e209a00ac001000a0f5c00580b707f6166c04b831908c208c4319801b0d2e0c8c01d81f9007a07042e389a302fa03fc01581110aa215d40318201002a08440ce80e3005a00fc02a93052932545202ac03f000200ec00283d70b360fec18c800b046218cc00d803d0382268c0ba83230b8e05f401581f9022215d41008055022608440c486d9016e169401480b900b64004119405b98fe332ca088cc480b332dc8008c3280532a94014403f800200141eb800b0b360fec18c8231003600ec0fc803d0056070431989a302fa0c8c2e38175022215d4100805502260844091803f09ca3ba467792171d7d01562f08987040900ae000803b000a0f5c2cd83fb0632002c1188633003600f40e089a30312041c07f817d0646171c912809701521aec35986e5005611f4313905b0aa2177405081d9008a)))) (q (q (ReplayFast.packedGroup 6 0x1cc024808100f60d6c08f8021005a01a4364800f0446217442692b31f9900b600485f3009100860048049067e17cc034400f89e607e4010800f25ea004c04381831f4202e488e89ab0afe3f04016401987aa0fe40768019069e4a7a009c023001302bc004400b8066435a004c09d001611fc004400b80f2002c04e8012819718dc3c9409d815e00140054025813a0092064c1310352445c082406f80de1d4a027c04f015e0632023c0af008d031e9628211247a16543a983cd0f3214742de40c3821643f40bf40c1816a008a05ec3fb039d02ee1d281ce8173246496e81dc81671b0c5d840b1a62604ca054c21900b90286029817680030004590409f80022cca04cc001165d025e0008b30812b000459a409380022c9a048c0011a2d02360008d74811700046af408980023542041c001163d02060008d0c80ff0004688407d80022cb203dc0011a5501de0008d2c80eb00046894071800235ca036c0011af101ae0008c6680d3000469d4065800234fa031c0011aa501860008d3680bf0004697405b8002356a02cc0011a69015e0008d7a80ab00046a64051800235f2027c0011b0101360008d5c8093000469e404780022f9a021c0011a9d01060008d24807f0004694403d8002347201dc0011b1100e60008d38806b0004691402b80022ca2014c0011655009e0008b36802300040084025825e06c2011c001027d007e0008005002100762de94b90b85006e0008d32802b00046c14013827a0f64202816508d640ac802901b1782092414a83d901061a72008c009027d003603d836b076a428a004c07900120032005c06702ad00260058009002204ec0228003155e026c140869f251a01141148083002605ac0b181590a36440c05e810707860b5c1b94013805e04ec232812115fa200c3aa81771f0613a498b848b0d2e1084a9883368023000c04d81c7203a1d4c3cc90a302ad003604f813680130024005c0a700b900260dc8079024a200c0ab4007801a13dc030400180520024008800b005e01240038001003a428c982879f0e9a425c91080fd03d2004c8888df080273fb428a40098016004400980290092000400e80092222388a004c049000e00241eb8001003a13f400a91111c22422c71488b30d121e8c7f38d94802b002427e8049000e0f5c000801d07ee540c88893b916aa2d5c6f6901322e205143e187471b2a10847ad811f23ca2b7c87c8e3a8027000400e8e5100160044000801d1cea001c00483d7000204f400d801323ca515c802842b0119004e0038009000213f400d813d008a00bc00e818100261d243ae9097244203f40f481f71fda145400a8fe10a6610849ef8287223a268a00ac001003a025c00a401b827a002427e8045005e019400383d707ee540c00d846b23ca40145729017084210ac35687491fc2488410881e908964a1c0e4401b800e002427e9503012e0004017801d00261d243ae922103ee005679b8027224d004e0038001003a420401a80f7203900460048001003a02d465a400b802a02dc0044007800e000400e80b5026d00260008042800f004411d8009001600a400e8001000e1a5c00e8001006e1d0ca87821d0eae1d4c9828fe107621e1c7fa8c511c46108428890972442011407e81e9207608dc9288e9f1b4a09c4095400b802208ec00e800103863944000801d0026002c77e8c61211643f479d803b1c59002e09e801d00020f5427e950f043a1d3c7f087a1084219c48e9800b003e40049e58ef680270074000801318c201248888e2d00d23cec1f9801d00022f2409e81e503a6376a009c3f70026073a00ac0010449004e00e800107aa13f41cc801b0026008c8f24013843a02ec980401180020222004c001001200440098015004a01c2014c00100e10096000801d006e009477e80291e5e03044028121060900a6000801d07aa448c8458ddb0d123cea012c01d000200dc05b80292a1e08743a787531fc24c143d08ff518a24f64777401f80020074a87821d0e9e01443d08151116636fa00ac01300220024000801d00fa33446838cdf06d60fbc00a8cf5016e2f8457390a319fa1e543cf83f91eb61e843a691ff24ea10c421b9205191a11943be8593004a007c2084025800200746688be10066337c1f78b1716da0e942b090712442053c0f580b2803f0eec7ef4015800200741ea9123191a1a248288cfc802700440048001003a0fdc05b8013004a3b5c6188015037a3b4c1cc802f24e21d547c187531fea1d3c7ad821d003a000476280492002488493980fd1c0a00ac76688d91b6651ec0618edb003e3a4a015c253224d00561fb81cf07320052012c0b7000200740158039000f318479780492146001c0124039805602dc01c909b00020074628821d1fc20ec480084590b562ad201cc01d00020e6484d89791e5500ae05b801d00020fdc0e78399005231847a081f303ee01ac7164029a782008e210802a803725e462e40138012004405b83f7000200746688d07002633d42128be1009225b401990a3000e340c3ca879b0f3e32841cc8f830e9a425c07e802319fa23646468465048a342c00d801f86ca04ec140801f0e7d008e1b584dd08c612642d3951480374e9c661401387ee000400e81cf016e0e645f0896d1a0500460048001003a06ec0b781b5043a3f849828421278205b2004c0130002) (q (ReplayFast.packedGroup 5 0x9ca9f8e43227e44ec08f803f0a222174a1c9106800f001c03480770052006c2128001018201ac01b859b00460fec1eb800900f2007434b951509ba44fc01a401d8002166c01180c100d60f5c00e40298036008c03d84250002166c01183d707f6002403c80c100d600dc01486970b86084411480548053002400080c100d600dc9d29515024a13742748e3b251a013a010c601012100560348007800e17240518046800f008c00080c100d6018c2f58048800301dc01180b7005a00ec0108039003244ec7f0901d0a2210843a787a1008200547c0802307f60064043803b07aa00b400484fd027a4aec25093c1239e0e74236802b11660004014807d1bda01340228031000e1b1c844828329fa1d42003d26f1f1e14fa000c46d004613f400483d5000e485401e904900021ad4059857d022100ae0048087007600b401180570056024c01a80072092016c31490fb03d202ca00ac0190046005405e8399011622cc00480508083008400c8039203a1d3c7f08423085244ec1b5800900d204f407280410bd2026404f80510b2e01d2020c02309fa0f548e9842100fd008601080228077019400d402d80ca008c03b802d011a02d44bc806a805b008c05b80770032020401d813d004602d403580e50082011404a809709fa00241ea8083247a3f8489d8753084214447fa93c12576128401691d3239e421435a87511c7e01d422c844f032a4d6408f835d13d9020e10892a320f5020601180b500d600647c3879f20624172032c0230042020410e80730032054c03b405580aa04947f0806480ab023c3a987550f323e0c85190b700a90206044842500ff00e47f0407b816e006201dc601007501e6230846308ca0c64042807e8073087401c4073816e008a02ac00900a9018e0098076808f003400d402f801238ea006c00d0bd201a2006c47f0022006403480c100d600e402383d707e2118c01784dd00ee428c00695150f3e163c34b90312219011e00480588087002401a402d89f648da00cc0470135004e1eb84fb001f1ae40634009801201dc00480c100d6003c46c8803018201ac0908080801f00240098073005a003c03c83d50e0e41ec004801900f601cc016800f00f20f54383907b08d613e41fc901700124794210842d1fc217a4041804300c607ec37180c5049501ee039802d001e01e41ea870720f6002403d880100ed01ee83d8009003101e600480ac80e700b433c800e805b002400d400f8012003c00d4021816a01aa007c009001e004e03580b50025003e004800f043a004c1ea91e508423f8403b400f801e002401c4019846a0222007c01309e611ac00492f50032) (ReplayFast.packedGroup 4 0x14c2c6815c803b00a400b837d001a008c21a80030012001436d801900960074210800a804700240118192805b09a496081e30ce500761be801d0052005c09e946b000600640068053019100ae00180190012064c0da86d5035100a600680030032045c0259111017d009e133819a8047000c00c80090185008600b8156803b003400e80cd0012064c00185450031007600180190096007400f9111034d007600180190012007408d810a803b000c00c91d90ea63fd4a0a40018162000200dc5410001005e0338000802b1fa40004013827a078a006c0a70001001e057800180e600640098077001a17240258001018201ac00385610b4a43f400a87490f4645fc3c988b303d6010c07c802f04323f8489d84291359005600080c100d642043cb923d03a21bea009c019001201a402c80c100d6003402584350ade032c0eb87a2801b0034003c00700c1003602f8001001a166c01182312586005c103400d80be004c0038023000202dc006806900e2540c28085f300d9004e003805f0002008c27e950300c1001e03b8001002a166c01183fb018201ac003856100e6006427e813d017609cc0118001018201ac00983fb07ae166c115801d0036008200ec0c100d61804a9f8fe1247a1164037401b80460004060806b00260fec2cd92250c02))) (q (ReplayFast.packedGroup 3 0x5400e800300320024002901d0e9e1e8445980a4803b00140124015801a0172005c00d00461084014801500120df400286db00060064025800b086a050a00ac01d00060df40228009027a06041d08023001a00a400a80a08053000c00c8009002e066c0bf811b017d005627f842d027a00545e086b9251a11bc0dc82e105e609fc06a802d1335008e09e8157002e51ac0018019001a00241be8017000a1b6c01183cd08c200ac014821904e606e2014c033203a3f843a787530f423fd42894023802e0f641be8003003a0e840228009027a06040069045094e1b140dc80a924b6447452d81bf036606b40e5911d2432) (q (ReplayFast.packedGroup 2 0xc0298005029205dc00980108007008400f8003002a002400c81f703da0ea400b40158016056a004c01500060ea401080050012006c02280f4802f05cc6f68009002e0114002801a802b00340cc80030032082c1d4813d002a02ac0728172802b0664006802702ae001489f85ef0369002e0058011001a) (ReplayFast.packedGroup 1 0x3802100a60024006800500220f6400081ab036e13fc0074001800a004409e800300160004a5b81408013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35256 : (runProg 6 (evenMask 217) (s35256,get4 s35256 0) p35256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h56 h72 h74 h80 h85 h88 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,Z5221,Z1030,Z1030⟩,⟨(R u101 Z1997 101),Z6798,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u24 Z2877 24) 56),(R Z7526 u98 98),(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4252,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u74 Z1350 74),Z5591,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2341,Z6923,Z2341,Z2341⟩,⟨(R u57 Z3118 57),(R (R Z7628 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4488,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1514,(R (R Z6052 u21 21) u85 85),Z1514,Z1514⟩,⟨(R u80 Z2481 80),Z7031,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3268,Z7796,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z816 80),Z4700,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1787 u36 36),(R Z6538 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,Z7166,Z2688,Z2688⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R Z5375 u36 36),Z1113,Z1113⟩,⟨Z2117,Z6833,Z2117,Z2117⟩,⟨(R u121 Z2941 121),Z7554,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4290,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1390 91),Z5735,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z6957,Z2377,Z2377⟩,⟨Z3178,Z7724,Z3178,Z3178⟩⟩,⟨⟨Z680,Z4544,Z680,Z680⟩,⟨Z1541,Z6134,Z1541,Z1541⟩,⟨Z2562,Z7089,Z2562,Z2562⟩,⟨(R u56 Z3284 56),Z7833,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z901,Z5021,Z901,Z901⟩,⟨(R (R Z1866 u98 98) u108 108),Z6580,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z7329 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4116,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1194,Z5409,Z1194,Z1194⟩,⟨(R Z2217 u108 108),Z6857,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7586 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4342,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),Z5799,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z6989,Z2415,Z2415⟩,⟨Z3202,(R Z7755 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z712 80),Z4594,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1570 27),Z6292,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2593 u98 98),Z7122,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3317,Z7849,Z3317,Z3317⟩⟩,⟨⟨Z928,(R Z5092 u36 36),Z928,Z928⟩,⟨(R u101 Z1894 101),Z6666,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2802 u120 120),Z7371,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5470 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,Z6881,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7604 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4420,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1498 u85 85),Z5997,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2438,Z7008,Z2438,Z2438⟩,⟨Z3241,Z7772,Z3241,Z3241⟩⟩,⟨⟨(R u80 Z757 80),Z4650,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1642 80),(R (R (R Z6412 u21 21) u85 85) u98 98),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2647,Z7143,Z2647,Z2647⟩,Z3386⟩,⟨⟨(R u91 Z979 91),Z5145,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1958,Z6729,Z1958,Z1958⟩,⟨(R Z2857 u120 120),(R (R Z7490 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1037 u88 88),Z5340,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2011,(R (R Z6807 u21 21) u85 85),Z2011,Z2011⟩,⟨(R u57 Z2915 57),Z7531,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4260,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z5606,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z6928,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),(R (R Z7632 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4504,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1518,Z6068,Z1518,Z1518⟩,⟨(R u57 Z2499 57),Z7035,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u56 Z3272 56),Z7806,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4724,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1799,(R Z6552 u98 98),Z1799,Z1799⟩,⟨(R Z2695 u120 120),Z7171,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4084 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1139,(R Z5380 u36 36),Z1139,Z1139⟩,⟨(R u44 Z2131 44),(R Z6842 u98 98),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2945 121),Z7559,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z383 72),Z4304,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1394,Z5751,Z1394,Z1394⟩,⟨Z2381,(R (R Z6962 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3187,(R Z7736 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u80 Z699 80),(R Z4556 u36 36),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1545,Z6152,Z1545,Z1545⟩,⟨Z2567,Z7094,Z2567,Z2567⟩,⟨Z3296,Z7837,Z3296,Z3296⟩⟩,⟨⟨Z911,Z5033,Z911,Z911⟩,⟨(R (R Z1870 u98 98) u108 108),Z6598,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2758,(R Z7354 u98 98),Z2758,Z2758⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4142,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5441,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2222,Z6862,Z2222,Z2222⟩,⟨(R u121 Z2977 121),(R (R (R Z7591 u21 21) u85 85) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4352,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1428 91),Z5851,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,(R Z6995 u98 98),Z2421,Z2421⟩,⟨Z3206,(R Z7759 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u74 Z716 74),Z4604,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1585 91),(R Z6364 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,(R Z7129 u98 98),Z2616,Z2616⟩,Z3352⟩,⟨⟨Z932,Z5104,Z932,Z932⟩,⟨(R u101 Z1898 101),Z6704,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,Z7375,Z2806,Z2806⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4182,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5481,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),Z6890,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3089,(R (R Z7609 u21 21) u85 85),Z3089,Z3089⟩⟩,⟨⟨(R u27 Z531 27),Z4436,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1502,Z6006,Z1502,Z1502⟩,⟨(R u44 Z2447 44),Z7013,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3251,Z7782,Z3251,Z3251⟩⟩,⟨⟨Z764,Z4662,Z764,Z764⟩,⟨(R Z1654 u88 88),(R (R Z6434 u21 21) u85 85),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2654 56),Z7148,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3463⟩,⟨⟨Z989,(R Z5154 u36 36),Z989,Z989⟩,⟨(R u37 Z1962 37),(R Z6738 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u24 Z2863 24) 56),(R (R Z7495 u21 21) u85 85),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5352,Z1095,Z1095⟩,⟨(R Z2058 u120 120),(R (R Z6812 u21 21) u85 85),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2931 121),Z7537,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z284 72),Z4272,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1381 91),Z5657,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R (R Z6946 u21 21) u85 85),Z2358,Z2358⟩,⟨(R u121 Z3149 121),(R Z7694 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z643,Z4520,Z643,Z643⟩,⟨Z1530,Z6084,Z1530,Z1530⟩,⟨Z2541,Z7063,Z2541,Z2541⟩,⟨Z3276,Z7810,Z3276,Z3276⟩⟩,⟨⟨(R u80 Z826 80),(R Z4911 u36 36),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1813,(R Z6560 u98 98),Z1813,Z1813⟩,⟨(R u37 Z2703 37),Z7312,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5387,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2170,(R Z6846 u98 98),Z2170,Z2170⟩,⟨(R u57 Z2949 57),Z7566,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4316,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1398 27),(R Z5765 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,(R (R Z6967 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3194,(R Z7740 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u74 Z703 74),(R Z4566 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1549,Z6158,Z1549,Z1549⟩,⟨Z2578,(R (R Z7099 u21 21) u85 85),Z2578,Z2578⟩,⟨Z3303,Z7841,Z3303,Z3303⟩⟩,⟨⟨Z918,Z5077,Z918,Z918⟩,⟨(R u37 Z1881 37),Z6607,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2778 u38 38),(R Z7359 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4150 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1206 24),(R Z5454 u36 36),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2229 44),Z6872,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2981 121),(R (R (R Z7595 u21 21) u85 85) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4368,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1447,Z5954,Z1447,Z1447⟩,⟨Z2430,(R Z6999 u98 98),Z2430,Z2430⟩,⟨Z3210,(R Z7763 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z739,Z4616,Z739,Z739⟩,⟨(R u91 Z1592 91),Z6386,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2627,(R Z7134 u98 98),Z2627,Z2627⟩,Z3373⟩,⟨⟨Z936,Z5124,Z936,Z936⟩,⟨(R u101 Z1903 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2819,Z7386,Z2819,Z2819⟩,Z3775⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4210,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1307,Z5507,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6895,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3100,(R (R Z7619 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z550 91),Z4448,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1506,Z6018,Z1506,Z1506⟩,⟨Z2464,Z7023,Z2464,Z2464⟩,⟨Z3259,Z7786,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4672,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6446 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2665 56),Z7158,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3550⟩,⟨⟨Z1003,Z5176,Z1003,Z1003⟩,⟨(R u37 Z1972 37),Z6745,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2867 56),(R (R Z7499 u21 21) u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1109 24),Z5366,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u121 Z2102 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z7543,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4280,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1385 91),(R Z5708 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2369,Z6951,Z2369,Z2369⟩,⟨Z3172,Z7701,Z3172,Z3172⟩⟩,⟨⟨Z669,Z4530,Z669,Z669⟩,⟨Z1537,Z6096,Z1537,Z1537⟩,⟨Z2557,Z7084,Z2557,Z2557⟩,⟨Z3280,Z7814,Z3280,Z3280⟩⟩,⟨⟨Z883,Z4963,Z883,Z883⟩,⟨Z1850,(R Z6568 u98 98),Z1850,Z1850⟩,⟨(R u37 Z2714 37),(R (R Z7323 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),Z5398,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2207,Z6851,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R (R Z7582 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4326,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1404 27),(R Z5776 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,(R Z6982 u98 98),Z2406,Z2406⟩,⟨Z3198,(R Z7745 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z4580 u36 36),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u27 Z1554 27),Z6168,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2588 u98 98),(R (R Z7104 u21 21) u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3312 u120 120),Z7845,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z924,Z5085,Z924,Z924⟩,⟨(R u101 Z1890 101),Z6618,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2798,Z7364,Z2798,Z2798⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4158,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5464 u36 36),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u44 Z2236 44),Z6877,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7600 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z505 74),Z4398,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1489,(R (R Z5980 u21 21) u85 85),Z1489,Z1489⟩,⟨Z2434,Z7004,Z2434,Z2434⟩,⟨Z3234,(R Z7767 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u80 Z752 80),Z4632,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1606,Z6398,Z1606,Z1606⟩,⟨Z2641,Z7139,Z2641,Z2641⟩,Z3380⟩,⟨⟨(R u91 Z967 91),Z5136,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),Z6725,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2853 u120 120),Z7392,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3783⟩⟩,⟨⟨⟨Z191,Z4230,Z191,Z191⟩,⟨(R Z1331 u10 10),Z5540,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),Z6900,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,(R (R Z7623 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z558 91),Z4468,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1510,Z6030,Z1510,Z1510⟩,⟨(R u80 Z2471 80),Z7027,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3264,Z7790,Z3264,Z3264⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4686,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6500,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2681,Z7162,Z2681,Z2681⟩,Z3568⟩,⟨⟨Z1018,Z5197,Z1018,Z1018⟩,⟨(R u101 Z1986 101),Z6771,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u56 Z2873 56),Z7519,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1031,Z5224,Z1031,Z1031⟩,⟨(R u101 Z1998 101),Z6800,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u24 Z2878 24) 56),(R Z7528 u98 98),(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4254,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u74 Z1353 74),Z5596,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2342,Z6924,Z2342,Z2342⟩,⟨(R u121 Z3132 121),(R (R Z7629 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4490,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1515,(R Z6062 u98 98),Z1515,Z1515⟩,⟨(R Z2482 u108 108),Z7032,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u56 Z3269 56),Z7803,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4704,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1788 u36 36),(R Z6540 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2689,Z7167,Z2689,Z2689⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4072,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5376 u36 36),Z1114,Z1114⟩,⟨(R u44 Z2119 44),Z6835,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2942 121),Z7555,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z352,Z4292,Z352,Z352⟩,⟨(R u91 Z1391 91),Z5736,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,Z6958,Z2378,Z2378⟩,⟨Z3179,Z7730,Z3179,Z3179⟩⟩,⟨⟨Z681,Z4546,Z681,Z681⟩,⟨Z1542,Z6136,Z1542,Z1542⟩,⟨Z2563,Z7090,Z2563,Z2563⟩,⟨Z3291,Z7834,Z3291,Z3291⟩⟩,⟨⟨Z904,Z5022,Z904,Z904⟩,⟨(R Z1867 u98 98),Z6584,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2740 101),(R Z7343 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5431,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),Z6858,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z7587 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4344,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1425 91),Z5816,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,Z6990,Z2416,Z2416⟩,⟨Z3203,(R Z7756 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u80 Z713 80),Z4596,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1571 27),(R (R Z6350 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z7124,Z2594,Z2594⟩,⟨Z3322,Z7850,Z3322,Z3322⟩⟩,⟨⟨Z929,Z5095,Z929,Z929⟩,⟨(R u101 Z1895 101),Z6678,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2803 u120 120),Z7372,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3746⟩⟩,⟨⟨⟨Z139,Z4168,Z139,Z139⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5472 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),Z6882,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7606 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4424,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1499 u85 85),Z5998,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2440 44),Z7010,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3245,Z7773,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z758 80),Z4652,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1644 80),(R (R Z6414 u21 21) u85 85),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u56 Z2648 56),Z7144,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3390⟩,⟨⟨(R u91 Z980 91),Z5146,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),Z6730,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,(R (R (R Z7491 u21 21) u85 85) u98 98),Z2858,Z2858⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),Z5341,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6808 u21 21) u85 85) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2916 57),Z7533,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4264,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1378 91),(R Z5615 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z6929,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),(R Z7688 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4508,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1519,Z6070,Z1519,Z1519⟩,⟨(R u121 Z2516 121),Z7036,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3273 56),Z7807,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4728,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1801,(R Z6554 u98 98),Z1801,Z1801⟩,⟨(R Z2696 u120 120),Z7172,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4086,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R Z5381 u36 36),Z1140,Z1140⟩,⟨(R u74 Z2150 74),(R Z6843 u98 98),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2946,Z7560,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4308,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1395 27),Z5752,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R (R Z6963 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3188,(R Z7737 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u80 Z700 80),(R Z4558 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1546,Z6154,Z1546,Z1546⟩,⟨Z2568,(R (R Z7096 u21 21) u85 85),Z2568,Z2568⟩,⟨Z3297,Z7838,Z3297,Z3297⟩⟩,⟨⟨Z913,Z5039,Z913,Z913⟩,⟨(R u37 Z1878 37),Z6600,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u56 Z2764 56),(R Z7356 u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z5443,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2224 44),Z6869,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2978 121),(R (R (R Z7592 u21 21) u85 85) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4358,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1429 91),Z5854,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,(R Z6996 u98 98),Z2427,Z2427⟩,⟨Z3207,(R Z7760 u98 98),Z3207,Z3207⟩⟩,⟨⟨Z717,Z4610,Z717,Z717⟩,⟨(R u91 Z1586 91),Z6366,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,(R Z7131 u98 98),Z2621,Z2621⟩,Z3353⟩,⟨⟨Z933,Z5115,Z933,Z933⟩,⟨(R u101 Z1899 101),Z6706,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2811 56),Z7376,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4184,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5487,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6891 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3093,(R (R Z7610 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u91 Z541 91),Z4440,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1503,Z6010,Z1503,Z1503⟩,⟨Z2449,Z7014,Z2449,Z2449⟩,⟨Z3252,Z7783,Z3252,Z3252⟩⟩,⟨⟨Z768,Z4664,Z768,Z768⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6438 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2658 56),Z7149,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3465⟩,⟨⟨(R u24 Z995 24),(R Z5155 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1969 37),Z6740,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2864 56),(R (R Z7496 u21 21) u85 85),(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1106 24),(R Z5353 u36 36),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u57 Z2067 57),(R (R Z6813 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),Z7538,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4274 u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1382 91),Z5661,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,Z6948,Z2361,Z2361⟩,⟨(R u121 Z3150 121),(R Z7695 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z665,Z4524,Z665,Z665⟩,⟨Z1531,Z6086,Z1531,Z1531⟩,⟨Z2547,Z7065,Z2547,Z2547⟩,⟨Z3277,Z7811,Z3277,Z3277⟩⟩,⟨⟨(R u65 Z859 65),Z4945,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1814,(R Z6562 u98 98),Z1814,Z1814⟩,⟨(R u37 Z2706 37),Z7317,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5390,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 Z2172 44),(R Z6847 u98 98),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2950 57),(R (R (R Z7578 u21 21) u85 85) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z392 72),Z4318,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1400 27),(R Z5771 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,(R (R Z6968 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3195,(R Z7742 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u74 Z704 74),(R Z4568 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1550,Z6159,Z1550,Z1550⟩,⟨Z2580,(R (R Z7101 u21 21) u85 85),Z2580,Z2580⟩,⟨Z3306,Z7842,Z3306,Z3306⟩⟩,⟨⟨Z920,(R Z5078 u36 36),Z920,Z920⟩,⟨(R u37 Z1885 37),Z6609,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2784,(R Z7360 u98 98),Z2784,Z2784⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4152 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5457,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u44 Z2230 44),Z6873,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2982 121),(R (R (R Z7596 u21 21) u85 85) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4380,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1469 u21 21),Z5955,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2431,(R Z7000 u98 98),Z2431,Z2431⟩,⟨Z3211,(R Z7764 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z747 u16 16),Z4622,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1596 91),Z6390,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2630,(R Z7135 u98 98),Z2630,Z2630⟩,Z3375⟩,⟨⟨(R u27 Z945 27),Z5125,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1904 101),(R Z6721 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2824,Z7387,Z2824,Z2824⟩,Z3776⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4216 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1328 u10 10),Z5509,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2313 101),Z6897,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3101 u108 108),(R (R Z7620 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),Z4452,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1507,Z6022,Z1507,Z1507⟩,⟨(R u80 Z2465 80),Z7024,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3260,Z7787,Z3260,Z3260⟩⟩,⟨⟨(R u80 Z806 80),Z4676,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6448 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2675,Z7159,Z2675,Z2675⟩,Z3563⟩,⟨⟨Z1005,Z5180,Z1005,Z1005⟩,⟨(R u37 Z1973 37),Z6747,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R u24 Z2868 24) 56),(R Z7512 u98 98),(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1110 24),Z5371,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2106 121),(R (R Z6817 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),Z7544,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4284,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1387 91),(R Z5710 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z6953,Z2371,Z2371⟩,⟨Z3173,Z7702,Z3173,Z3173⟩⟩,⟨⟨Z670,Z4532,Z670,Z670⟩,⟨Z1538,Z6098,Z1538,Z1538⟩,⟨Z2558,(R Z7085 u98 98),Z2558,Z2558⟩,⟨(R u56 Z3281 56),Z7815,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z894,(R Z5013 u36 36),Z894,Z894⟩,⟨Z1854,Z6570,Z1854,Z1854⟩,⟨(R u101 Z2729 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z5400,Z1148,Z1148⟩,⟨Z2209,Z6852,Z2209,Z2209⟩,⟨(R u57 Z2954 57),(R (R Z7583 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4328,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1421 91),(R Z5780 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2408,Z6983,Z2408,Z2408⟩,⟨Z3199,(R Z7746 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4584 u36 36),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u27 Z1559 27),(R Z6254 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2590 u98 98),(R (R Z7105 u21 21) u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R Z3314 u120 120),Z7846,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z925,Z5089,Z925,Z925⟩,⟨(R u101 Z1891 101),Z6622,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2799,Z7366,Z2799,Z2799⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5465 u36 36),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 Z2239 44),Z6878,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7601 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4404,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1494 u85 85),(R Z5990 u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2435,Z7005,Z2435,Z2435⟩,⟨Z3236,(R Z7768 u98 98),Z3236,Z3236⟩⟩,⟨⟨(R u80 Z753 80),Z4640,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u24 Z1621 24),Z6400,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2642,Z7140,Z2642,Z2642⟩,Z3382⟩,⟨⟨(R u91 Z971 91),(R Z5138 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),Z6726,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2854 u120 120),Z7395,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4242,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1344,Z5569,Z1344,Z1344⟩,⟨(R u101 Z2322 101),Z6918,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),(R (R Z7624 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z560,Z4472,Z560,Z560⟩,⟨Z1511,Z6032,Z1511,Z1511⟩,⟨Z2475,Z7028,Z2475,Z2475⟩,⟨Z3265,Z7793,Z3265,Z3265⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4688,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1737 u38 38),Z6526,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2682,Z7163,Z2682,Z2682⟩,Z3570⟩,⟨⟨Z1019,Z5201,Z1019,Z1019⟩,⟨(R u101 Z1987 101),Z6775,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u56 (R u24 Z2874 24) 56),(R Z7522 u98 98),(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1035,(R Z5317 u36 36),Z1035,Z1035⟩,⟨(R u101 Z1999 101),Z6803,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u24 Z2879 24) 56),(R Z7529 u98 98),(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4256,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1355,Z5601,Z1355,Z1355⟩,⟨Z2345,Z6926,Z2345,Z2345⟩,⟨(R u121 Z3136 121),(R (R Z7630 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4492,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1516,(R Z6064 u98 98),Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z7033,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3270,Z7804,Z3270,Z3270⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4708,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1789 u36 36),(R Z6546 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2693,Z7168,Z2693,Z2693⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R Z5377 u36 36),Z1115,Z1115⟩,⟨(R u44 Z2128 44),(R Z6839 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2943 121),Z7556,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4296,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1392 91),Z5737,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,(R (R Z6960 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3180,(R Z7733 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z691,Z4548,Z691,Z691⟩,⟨Z1543,Z6138,Z1543,Z1543⟩,⟨Z2564,Z7092,Z2564,Z2564⟩,⟨Z3293,Z7835,Z3293,Z3293⟩⟩,⟨⟨Z906,Z5026,Z906,Z906⟩,⟨(R (R Z1868 u98 98) u108 108),Z6586,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2753,Z7351,Z2753,Z2753⟩,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4128,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5432,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z6859,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z7588 u21 21) u85 85) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4346,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),Z5820,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,(R Z6992 u98 98),Z2418,Z2418⟩,⟨Z3204,(R Z7757 u98 98),Z3204,Z3204⟩⟩,⟨⟨(R u74 Z714 74),Z4598,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1580 91),Z6358,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,Z7126,Z2600,Z2600⟩,⟨Z3339,Z7852,Z3339,Z3339⟩⟩,⟨⟨Z930,Z5100,Z930,Z930⟩,⟨(R u101 Z1896 101),Z6680,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,Z7373,Z2804,Z2804⟩,Z3749⟩⟩,⟨⟨⟨Z141,Z4178,Z141,Z141⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5474,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),Z6883,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u44 Z3069 44),(R (R Z7607 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z511 74),Z4428,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1500,Z5999,Z1500,Z1500⟩,⟨(R u44 Z2441 44),Z7011,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3246,Z7774,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z759 80),Z4654,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1648 80),(R (R Z6418 u21 21) u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2651,Z7146,Z2651,Z2651⟩,Z3441⟩,⟨⟨(R u91 Z982 91),(R Z5148 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),Z6734,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2861 56),(R (R Z7492 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),(R Z5342 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u72 Z2052 72),(R (R Z6809 u21 21) u85 85),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 Z2929 57),Z7534,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4268,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1379 91),Z5636,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),Z6930,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7691 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z621,Z4512,Z621,Z621⟩,⟨Z1526,Z6078,Z1526,Z1526⟩,⟨(R u121 Z2529 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3274,Z7808,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z822 80),Z4732,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1811,(R Z6556 u98 98),Z1811,Z1811⟩,⟨(R Z2699 u120 120),(R Z7310 u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z4088,Z35,Z35⟩,⟨Z1141,Z5382,Z1141,Z1141⟩,⟨(R u74 Z2162 74),(R Z6844 u98 98),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2947 57),Z7564,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z386 72),Z4312,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1396 27),(R Z5754 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,(R (R Z6965 u21 21) u85 85),Z2388,Z2388⟩,⟨Z3192,(R Z7738 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z701 80),(R Z4560 u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1547,Z6156,Z1547,Z1547⟩,⟨Z2571,(R (R (R Z7097 u21 21) u85 85) u98 98),Z2571,Z2571⟩,⟨Z3300,Z7839,Z3300,Z3300⟩⟩,⟨⟨Z914,Z5058,Z914,Z914⟩,⟨(R u37 Z1879 37),Z6605,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2766 56),(R Z7357 u98 98),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1203 24),(R Z5444 u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2226 44),Z6870,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2979 121),(R (R (R Z7593 u21 21) u85 85) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4360,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1430 91),Z5872,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2428,(R Z6997 u98 98),Z2428,Z2428⟩,⟨Z3208,(R Z7761 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z724,Z4612,Z724,Z724⟩,⟨(R u91 Z1590 91),Z6370,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R Z7132 u98 98),Z2623,Z2623⟩,Z3359⟩,⟨⟨Z934,Z5116,Z934,Z934⟩,⟨(R u101 Z1901 101),Z6715,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2813 56),Z7383,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4188,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5491,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6892,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3096,(R (R Z7611 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z544 91),Z4444,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1504,Z6014,Z1504,Z1504⟩,⟨(R u44 Z2452 44),Z7015,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3257,Z7784,Z3257,Z3257⟩⟩,⟨⟨Z770,Z4666,Z770,Z770⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6441 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2660 56),Z7150,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3491⟩,⟨⟨(R u24 Z1001 24),Z5165,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1970 37),Z6742,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2865 56),(R (R Z7497 u21 21) u85 85),(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1107 24),Z5361,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u121 Z2093 121),(R (R Z6814 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z7540,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z298,(R Z4276 u36 36),Z298,Z298⟩,⟨(R u91 Z1383 91),(R Z5670 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,(R Z6949 u98 98),Z2367,Z2367⟩,⟨Z3155,(R Z7696 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z666,Z4526,Z666,Z666⟩,⟨Z1533,Z6094,Z1533,Z1533⟩,⟨Z2553,Z7066,Z2553,Z2553⟩,⟨(R u56 Z3278 56),Z7812,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u65 Z866 65),Z4957,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1815,(R Z6564 u98 98),Z1815,Z1815⟩,⟨(R u37 Z2708 37),Z7318,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4098,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5394,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),Z6848,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2951 57),(R (R Z7579 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4320,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1401 27),(R Z5772 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,(R (R Z6969 u21 21) u85 85),Z2403,Z2403⟩,⟨Z3196,(R Z7743 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z706,(R Z4572 u36 36),Z706,Z706⟩,⟨Z1551,Z6160,Z1551,Z1551⟩,⟨Z2582,(R (R Z7102 u21 21) u85 85),Z2582,Z2582⟩,⟨Z3309,Z7843,Z3309,Z3309⟩⟩,⟨⟨Z921,Z5081,Z921,Z921⟩,⟨(R (R u37 Z1888 37) u38 38),Z6611,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2796,(R Z7361 u98 98),Z2796,Z2796⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5461,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2233 44),Z6874,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2998,(R (R Z7597 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z501 74),(R Z4384 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1470,Z5974,Z1470,Z1470⟩,⟨Z2432,Z7001,Z2432,Z2432⟩,⟨Z3219,(R Z7765 u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z749 u16 16),Z4624,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1597 91),Z6394,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,(R Z7136 u98 98),Z2632,Z2632⟩,Z3376⟩,⟨⟨(R u27 Z954 27),Z5127,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1933 101),Z6722,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2849,Z7388,Z2849,Z2849⟩,Z3778⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4224,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1329,Z5519,Z1329,Z1329⟩,⟨(R u101 Z2316 101),Z6898,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3102 u108 108),(R (R Z7621 u21 21) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),Z4460,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1508,Z6026,Z1508,Z1508⟩,⟨Z2469,Z7025,Z2469,Z2469⟩,⟨Z3262,Z7788,Z3262,Z3262⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4682,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6494 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2676,Z7160,Z2676,Z2676⟩,Z3564⟩,⟨⟨(R u24 Z1006 24),Z5190,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1974 37),(R (R Z6766 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7513,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1111 24),(R Z5373 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2109 121),(R Z6829 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),Z7545,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4286,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1388 91),Z5723,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z6954,Z2374,Z2374⟩,⟨Z3174,Z7719,Z3174,Z3174⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨Z1539,Z6100,Z1539,Z1539⟩,⟨Z2560,Z7086,Z2560,Z2560⟩,⟨(R u56 Z3282 56),Z7816,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z896,(R Z5014 u36 36),Z896,Z896⟩,⟨Z1863,Z6572,Z1863,Z1863⟩,⟨(R u101 Z2732 101),(R (R Z7326 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4110,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u24 Z1158 24),Z5403,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2211,Z6853,Z2211,Z2211⟩,⟨(R u57 Z2955 57),(R (R Z7584 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4332 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1422 91),Z5789,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,Z6986,Z2411,Z2411⟩,⟨Z3200,(R Z7747 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4588 u36 36),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u27 Z1560 27),Z6262,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u98 98),(R (R Z7106 u21 21) u85 85),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R Z3315 u120 120),Z7847,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z926,Z5090,Z926,Z926⟩,⟨(R u101 Z1892 101),Z6626,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2800 u120 120),Z7367,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5467 u36 36),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 Z2242 44),Z6879,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7602 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4412,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1495 u85 85),(R Z5992 u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2436 44),Z7006,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3239,Z7770,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z754 80),Z4644,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1629 u16 16),(R (R Z6406 u21 21) u85 85),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2644,Z7141,Z2644,Z2644⟩,Z3384⟩,⟨⟨(R u91 Z973 91),Z5139,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1941 101),Z6727,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2855 u120 120),Z7396,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4244,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u74 Z1345 74),Z5587,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2325,(R (R Z6919 u21 21) u85 85),Z2325,Z2325⟩,⟨(R u57 Z3110 57),(R (R Z7625 u21 21) u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z565,(R Z4476 u36 36),Z565,Z565⟩,⟨Z1512,Z6046,Z1512,Z1512⟩,⟨(R u80 Z2476 80),Z7029,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u56 Z3266 56),Z7794,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4690,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1765,(R Z6534 u98 98),Z1765,Z1765⟩,⟨Z2683,Z7164,Z2683,Z2683⟩,Z3575⟩,⟨⟨Z1025,Z5214,Z1025,Z1025⟩,⟨(R u101 Z1995 101),(R (R Z6793 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z7523 u98 98),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1036 u88 88),Z5320,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z2000 101),Z6805,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2880 56),(R Z7530 u98 98),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z247,Z4258,Z247,Z247⟩,⟨(R u27 Z1368 27),Z5602,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2348,Z6927,Z2348,Z2348⟩,⟨(R u121 Z3137 121),(R (R Z7631 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4496,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1517,Z6066,Z1517,Z1517⟩,⟨(R u57 Z2493 57),Z7034,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3271,Z7805,Z3271,Z3271⟩⟩,⟨⟨(R u80 Z819 80),Z4722,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1791,(R Z6550 u98 98),Z1791,Z1791⟩,⟨(R Z2694 u120 120),Z7169,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4082 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,(R Z5379 u36 36),Z1138,Z1138⟩,⟨(R u44 Z2129 44),(R Z6840 u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2944 121),Z7558,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4302,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1393 91),Z5750,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,(R (R (R Z6961 u21 21) u85 85) u98 98),Z2380,Z2380⟩,⟨Z3186,(R Z7735 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4552,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1544,Z6150,Z1544,Z1544⟩,⟨Z2565,Z7093,Z2565,Z2565⟩,⟨Z3294,Z7836,Z3294,Z3294⟩⟩,⟨⟨Z910,Z5029,Z910,Z910⟩,⟨(R Z1869 u108 108),Z6588,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2755 56),(R Z7353 u98 98),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5433 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),Z6860,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7589 u21 21) u85 85) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4348,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1427 91),Z5850,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,(R Z6993 u98 98),Z2420,Z2420⟩,⟨Z3205,(R Z7758 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u74 Z715 74),Z4600,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1584 91),(R Z6362 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2615,(R Z7128 u98 98),Z2615,Z2615⟩,Z3351⟩,⟨⟨Z931,Z5101,Z931,Z931⟩,⟨(R u101 Z1897 101),Z6702,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2805 u120 120),Z7374,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4180,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5478,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z6888 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3074,(R (R Z7608 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z518 27),(R Z4432 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1501,Z6000,Z1501,Z1501⟩,⟨(R u44 Z2446 44),Z7012,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3247,Z7775,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z760 80),Z4656,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1651 80),(R (R Z6420 u21 21) u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u56 Z2652 56),Z7147,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3443⟩,⟨⟨Z985,(R Z5150 u36 36),Z985,Z985⟩,⟨(R u37 Z1961 37),(R (R Z6735 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2862 56),(R (R Z7493 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),Z5350,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u72 Z2055 72),(R (R Z6810 u21 21) u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2930 121),Z7536,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4270,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1380 91),Z5656,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),Z6931,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),(R Z7693 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z640,(R Z4516 u36 36),Z640,Z640⟩,⟨Z1528,Z6082,Z1528,Z1528⟩,⟨Z2537,Z7060,Z2537,Z2537⟩,⟨(R u56 Z3275 56),Z7809,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4906,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1812,(R Z6558 u98 98),Z1812,Z1812⟩,⟨Z2700,Z7311,Z2700,Z2700⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5383,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6845 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),Z7565,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4314,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1397 27),(R Z5761 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,(R (R Z6966 u21 21) u85 85),Z2389,Z2389⟩,⟨Z3193,(R Z7739 u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u74 Z702 74),(R Z4564 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1548,Z6157,Z1548,Z1548⟩,⟨Z2574,(R (R Z7098 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3302,Z7840,Z3302,Z3302⟩⟩,⟨⟨Z916,Z5074,Z916,Z916⟩,⟨(R u37 Z1880 37),Z6606,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2768 56),(R Z7358 u98 98),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5452,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2227 44),Z6871,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7594 u21 21) u85 85) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4364,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1446,Z5953,Z1446,Z1446⟩,⟨Z2429,(R Z6998 u98 98),Z2429,Z2429⟩,⟨Z3209,(R Z7762 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z738,Z4614,Z738,Z738⟩,⟨(R u91 Z1591 91),Z6372,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2626,(R Z7133 u98 98),Z2626,Z2626⟩,Z3372⟩,⟨⟨Z935,(R Z5117 u36 36),Z935,Z935⟩,⟨(R u101 Z1902 101),Z6717,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2815 56),Z7384,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4192,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5493,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6893,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3099 u108 108),(R (R Z7618 u21 21) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),Z4446,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1505,Z6016,Z1505,Z1505⟩,⟨Z2463,Z7022,Z2463,Z2463⟩,⟨Z3258,Z7785,Z3258,Z3258⟩⟩,⟨⟨Z776,Z4668,Z776,Z776⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6442 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2662,Z7151,Z2662,Z2662⟩,Z3495⟩,⟨⟨(R u24 Z1002 24),Z5175,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1971 37),Z6744,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u24 Z2866 24) 56),(R (R Z7498 u21 21) u85 85),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1108 24),(R Z5363 u36 36),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2096 121),(R (R Z6815 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),Z7541,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z300,Z4278,Z300,Z300⟩,⟨(R u91 Z1384 91),Z5691,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,Z6950,Z2368,Z2368⟩,⟨Z3158,Z7699,Z3158,Z3158⟩⟩,⟨⟨Z668,Z4528,Z668,Z668⟩,⟨Z1535,Z6095,Z1535,Z1535⟩,⟨Z2554,Z7067,Z2554,Z2554⟩,⟨(R u56 Z3279 56),Z7813,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u65 Z872 65),Z4959,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1817,(R Z6566 u98 98),Z1817,Z1817⟩,⟨(R u37 Z2712 37),(R (R (R Z7322 u21 21) u85 85) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1146 u85 85),Z5397,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2179 44),Z6850,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2952 57),(R (R Z7580 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4324,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1403 27),(R Z5774 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,(R (R Z6970 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3197,(R Z7744 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z707,(R Z4578 u36 36),Z707,Z707⟩,⟨Z1552,Z6166,Z1552,Z1552⟩,⟨Z2585,(R (R Z7103 u21 21) u85 85),Z2585,Z2585⟩,⟨(R Z3311 u120 120),Z7844,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z922,Z5082,Z922,Z922⟩,⟨(R u101 Z1889 101),Z6614,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,Z7362,Z2797,Z2797⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1212 24),Z5462,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2235 44),Z6875,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7599 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4394,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1476,(R (R Z5978 u21 21) u85 85),Z1476,Z1476⟩,⟨Z2433,Z7003,Z2433,Z2433⟩,⟨Z3233,(R Z7766 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u80 Z751 80),Z4628,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1598 91),Z6396,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,Z7137,Z2639,Z2639⟩,Z3378⟩,⟨⟨(R u91 Z964 91),(R Z5128 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1934 101),Z6723,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2850,Z7389,Z2850,Z2850⟩,Z3780⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4228,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1330 u10 10),Z5530,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),Z6899,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3103 u108 108),(R (R Z7622 u21 21) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),Z4464,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1509,Z6028,Z1509,Z1509⟩,⟨(R u80 Z2470 80),Z7026,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3263,Z7789,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z810 80),Z4684,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6496 u98 98),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2677,Z7161,Z2677,Z2677⟩,Z3566⟩,⟨⟨(R u24 Z1008 24),Z5194,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1985 101),(R Z6769 u98 98),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7516,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R Z5374 u36 36),Z1112,Z1112⟩,⟨Z2112,Z6830,Z2112,Z2112⟩,⟨(R u121 Z2940 121),Z7552,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z332 72),Z4288,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1389 91),Z5724,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z6956,Z2376,Z2376⟩,⟨Z3176,Z7721,Z3176,Z3176⟩⟩,⟨⟨Z679,Z4542,Z679,Z679⟩,⟨Z1540,(R Z6130 u98 98),Z1540,Z1540⟩,⟨Z2561,Z7087,Z2561,Z2561⟩,⟨Z3283,Z7817,Z3283,Z3283⟩⟩,⟨⟨Z898,(R Z5018 u36 36),Z898,Z898⟩,⟨(R (R Z1865 u98 98) u108 108),Z6578,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z7328 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4112,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5405,Z1193,Z1193⟩,⟨Z2214,Z6855,Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R (R Z7585 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4336,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1423 91),Z5793,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z6988,Z2414,Z2414⟩,⟨Z3201,(R Z7754 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z711 80),Z4592,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1565 27),Z6290,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2592 u98 98),(R Z7118 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R Z3316 u120 120),Z7848,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z927,Z5091,Z927,Z927⟩,⟨(R u101 Z1893 101),Z6662,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2801 u120 120),Z7368,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5468 u36 36),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6880,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7603 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4416,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1496,Z5994,Z1496,Z1496⟩,⟨Z2437,Z7007,Z2437,Z2437⟩,⟨Z3240,Z7771,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z755 80),Z4648,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1635 80),(R (R (R Z6410 u21 21) u85 85) u98 98),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2646,Z7142,Z2646,Z2646⟩,Z3385⟩,⟨⟨(R u91 Z977 91),Z5141,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1957 u98 98),Z6728,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R Z2856 u120 120),Z7397,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4246,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u74 Z1347 74),(R Z5588 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2329,(R Z6922 u98 98),Z2329,Z2329⟩,⟨(R u57 Z3112 57),(R (R Z7627 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4486,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1513,(R (R Z6050 u21 21) u85 85),Z1513,Z1513⟩,⟨(R u80 Z2477 80),Z7030,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3267,Z7795,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z815 80),Z4692,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1786 u36 36),(R Z6536 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2687,Z7165,Z2687,Z2687⟩,Z3577⟩,⟨⟨Z1029,Z5215,Z1029,Z1029⟩,⟨(R u101 Z1996 101),(R Z6796 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2876 56),(R Z7525 u98 98),(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35256 ok35256)
