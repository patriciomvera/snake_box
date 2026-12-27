import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s23910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 8781505959783715618958) (lf 135804450734160) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101255833) (lf 1859763)) (node (node (lf 46732801187861) (lf 1144021519279570988) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 140748495257636) (lf 3825541145) (lf 3825541145)) (lf 1144037465621479638) (lf 141304224768221)) (node (node (lf 17044242358287) (lf 1117015865977405536) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788228421268019740704) (lf 8781695092272004923406) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9003074085041039229124) (lf 3260675)) (node (node (lf 6912598055) (lf 9150593969139103825978) (lf 6912598055) (lf 6912598055)) (node (lf 7315497029) (lf 990882084149657636) (lf 7315497029) (lf 7315497029)) (lf 8389501029) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 1035935126880305176) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106114751766697) (lf 127552879132686) (lf 106114751766697) (lf 106114751766697)) (lf 1117015867253227672) (lf 16712114357)) (node (node (lf 2080579607) (lf 900827139937992756) (lf 2080579607) (lf 2080579607)) (node (lf 12752216242) (lf 130855037943876) (lf 12752216242) (lf 12752216242)) (lf 12986944728738600452128) (lf 115457138711701987074490430)) (node (node (lf 2214846489) (lf 6641584557038233780252) (lf 2214846489) (lf 2214846489)) (node (lf 581699) (lf 999880487445594132) (lf 581699) (lf 581699)) (lf 131407143297191) (lf 3408153)) (node (node (lf 128105521160357) (lf 1466394) (lf 128105521160357) (lf 128105521160357)) (node (lf 663625) (lf 1071953475720052784) (lf 663625) (lf 663625)) (lf 69826438291503) (lf 3490135))) (node (node (node (lf 11208351879) (lf 878300893987373086) (lf 11208351879) (lf 11208351879)) (node (lf 101716973625493) (lf 10737680410) (lf 101716973625493) (lf 101716973625493)) (lf 1126021967399051474) (lf 13872528070710259515496)) (node (node (lf 1261038684137005078) (lf 1116999922454822970) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8389140533) (lf 127558113624156) (lf 8389140533) (lf 8389140533)) (lf 15772475619) (lf 70927023841377)) (node (node (lf 123708011454617) (lf 9371954882630858309662) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217821735768226848834) (lf 108857020432410) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 66527500738601) (lf 3375401)) (node (node (lf 7315267629) (lf 1466448) (lf 7315267629) (lf 7315267629)) (node (lf 14295916741) (lf 1153030364848586822) (lf 14295916741) (lf 14295916741)) (lf 8657952849) (lf 3457381))) (node (node (node (lf 11678113926) (lf 900827139132686376) (lf 11678113926) (lf 11678113926)) (node (lf 1564851) (lf 10738073632) (lf 1564851) (lf 1564851)) (lf 1135030266232520916) (lf 17114833147)) (node (node (lf 51129505521691) (lf 1117002671837872200) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341871) (lf 8117234003248553295886) (lf 8523341871) (lf 8523341871)) (lf 130307766132963) (lf 141304359002361)) (node (node (lf 88255274378863047984037892) (lf 7084387488397454164012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127556839325892) (lf 990879885126402080) (lf 127556839325892) (lf 127556839325892)) (lf 1117020816129425576) (lf 3473719)) (node (node (lf 61026184060943) (lf 98416223453204) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104422856248672278) (lf 8781713156148537688168) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 13577380158383141290032) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 3288719401) (lf 130853897093200) (lf 3288719401) (lf 3288719401)) (lf 15101239497) (lf 8389599349)) (node (node (lf 83418980840616371454885892) (lf 900827139535339566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622761) (lf 120958090969136) (lf 12416622761) (lf 12416622761)) (lf 1843297) (lf 141304224653533)) (node (node (lf 105014166282383) (lf 1117018065000661092) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288670369) (lf 999880487445151764) (lf 106115288670369) (lf 106115288670369)) (lf 9003074083391570215076) (lf 3514795)) (node (node (lf 15503581351) (lf 9371954901322555981888) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 7305793455477668479024) (lf 7449747535) (lf 7449747535)) (lf 139104127639781) (lf 3195211))) (node (node (node (lf 4630814725) (lf 878288799225069596) (lf 4630814725) (lf 4630814725)) (node (lf 105564995944616) (lf 87970862596116) (lf 105564995944616) (lf 105564995944616)) (lf 1794139) (lf 16443547861)) (node (node (lf 10671562903) (lf 1026927929504596020) (lf 10671562903) (lf 10671562903)) (node (lf 137451705688242) (lf 122059079008326) (lf 137451705688242) (lf 137451705688242)) (lf 123710025212065) (lf 141304358887647)) (node (node (lf 6509830175) (lf 7895963154052764991516) (lf 6509830175) (lf 6509830175)) (node (lf 1859779) (lf 1153002877057892372) (lf 1859779) (lf 1859779)) (lf 9076870067985174806694) (lf 3522841)) (node (node (lf 1044931881915957412) (lf 11006271524) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14698586323) (lf 8781695110963702595632) (lf 14698586323) (lf 14698586323)) (lf 139654017663206) (lf 3277149))) (node (node (node (lf 891803995751956615) (lf 954870333990141982) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1098979476296319124) (lf 13288128538) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 68725987057749) (lf 13872528070710259417144)) (node (node (lf 10805780629) (lf 954870336271843392) (lf 10805780629) (lf 10805780629)) (node (lf 11658630516849915559964) (lf 127558247841886) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 1876069) (lf 8658083937)) (node (node (lf 303139) (lf 6862972514117985091624) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 130849266335770) (lf 963880284776317062) (lf 963880284776317062)) (lf 66527500509225) (lf 3522857)) (node (node (lf 3288703013) (lf 16577691740) (lf 3288703013) (lf 3288703013)) (node (lf 14832804037) (lf 999920069864292432) (lf 14832804037) (lf 14832804037)) (lf 7315726385) (lf 3457383))) (node (node (node (lf 5436088335) (lf 1026927928699289640) (lf 5436088335) (lf 5436088335)) (node (lf 1564823) (lf 129753110380576) (lf 1564823) (lf 1564823)) (lf 1135030266232471708) (lf 17114816747)) (node (node (lf 2214830101) (lf 1008922877850550356) (lf 2214830101) (lf 2214830101)) (node (lf 12953575583) (lf 720654011073822734) (lf 12953575583) (lf 12953575583)) (lf 130307497681061) (lf 141304358772929)) (node (node (lf 125906229469349) (lf 8265006130714777223212) (lf 125906229469349) (lf 125906229469349)) (node (lf 745539) (lf 1071944679627030560) (lf 745539) (lf 745539)) (lf 1925227) (lf 3277117)) (node (node (lf 91277957943850287122137102) (lf 98417028759584) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14430134471) (lf 111830139851395718072385586) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 878297595049787416) (lf 1204357) (lf 1204357)) (node (lf 401453) (lf 87970459942926) (lf 401453) (lf 401453)) (lf 14295834777) (lf 8389566565)) (node (node (lf 117108525703317) (lf 1026927929101942830) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 130853695766576) (lf 12953526425) (lf 12953526425)) (lf 70925010329681) (lf 1153060609606910172)) (node (node (lf 122608365592719) (lf 1135033563021803622) (lf 122608365592719) (lf 122608365592719)) (node (lf 869299194036617376) (lf 738671708118220820) (lf 869299194036617376) (lf 869299194036617376)) (lf 108203214782563847118798886) (lf 3211535)) (node (node (lf 89464347826477860678582308) (lf 9150620998433449492552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5302181903) (lf 8707746005082144538672) (lf 5302181903) (lf 5302181903)) (lf 138554371817644) (lf 3342667))) (node (node (node (lf 13221666949) (lf 954870333855924252) (lf 13221666949) (lf 13221666949)) (node (lf 1482931) (lf 108861583835156) (lf 1482931) (lf 1482931)) (lf 6376087579) (lf 1040503)) (node (node (lf 14429642899) (lf 1144021519816441908) (lf 14429642899) (lf 14429642899)) (node (lf 8389140539) (lf 140750776959046) (lf 8389140539) (lf 8389140539)) (lf 17248821469) (lf 9445881521099734106334)) (node (node (lf 6510092321) (lf 8412553052910864777244) (lf 6510092321) (lf 6510092321)) (node (lf 97926681079912863791333380) (lf 90165322481690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 57731273498665) (lf 3277083)) (node (node (lf 7181131823) (lf 11811577904) (lf 7181131823) (lf 7181131823)) (node (lf 14698569875) (lf 999906875724660804) (lf 14698569875) (lf 14698569875)) (lf 1144045712696983726) (lf 3318163))) (node (node (node (lf 1409156) (lf 1116999920575774750) (lf 1409156) (lf 1409156)) (node (lf 516135) (lf 15570108442) (lf 516135) (lf 516135)) (lf 105181121531399715726917660) (lf 141303956185273)) (node (node (lf 32437673631771) (lf 1035935129564659776) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 129757942218856) (lf 1564735) (lf 1564735)) (lf 59930430971941) (lf 70926889590881)) (node (node (lf 15235063971) (lf 9150485872852442087464) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8117360113933724549152) (lf 44535120453701) (lf 44535120453701)) (lf 136904835915977) (lf 3260715)) (node (node (lf 11879686309) (lf 16577822828) (lf 11879686309) (lf 11879686309)) (node (lf 14295802005) (lf 1062971565098647632) (lf 14295802005) (lf 14295802005)) (lf 8657903697) (lf 3260781))) (node (node (node (lf 1812111379) (lf 1144021519011135528) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361316282518) (lf 107763145932836) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825498701855) (lf 16846119099)) (node (node (lf 10805813397) (lf 1135023667417153620) (lf 10805813397) (lf 10805813397)) (node (lf 17114325179) (lf 7231916388498450808846) (lf 17114325179) (lf 17114325179)) (lf 130307766132901) (lf 141303956119745)) (node (node (lf 8412490009117514285188) (lf 9371954890327439704108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 9445723845626832846880) (lf 1794243) (lf 1794243)) (lf 909419) (lf 3375425)) (node (node (lf 131404458762415) (lf 882803945067020336) (lf 131404458762415) (lf 131404458762415)) (lf 122609976631495) (lf 2007251) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 900827138058944536) (lf 1335431) (lf 1335431)) (node (lf 532529) (lf 108861181181966) (lf 532529) (lf 532529)) (lf 16711950489) (lf 7852564533)) (node (node (lf 7822230220957885309074) (lf 1144021519413788718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 120959433146436) (lf 16711622809) (lf 16711622809)) (lf 53332555735073) (lf 70927023726687)) (node (node (lf 999903581619609742) (lf 1144052856904466556) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9445602264933327044768) (lf 8781442893991406600212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131407277777095) (lf 3277077)) (node (node (lf 128104447402149) (lf 12013649934) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465225) (lf 990888681219424304) (lf 5436465225) (lf 5436465225)) (lf 8523735147) (lf 3359063))) (node (node (node (lf 2617368583) (lf 1135014318951071772) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 127553281785876) (lf 1482805) (lf 1482805)) (lf 14832853203) (lf 2089207)) (node (node (lf 1253401) (lf 963877535123947578) (lf 1253401) (lf 1253401)) (node (lf 3959791645) (lf 15838576720) (lf 3959791645) (lf 3959791645)) (lf 1153045214564941984) (lf 9408965512754617893054)) (node (node (lf 123708011454623) (lf 9371720695450234617886) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026930679425286276) (lf 1044931877552914458) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66527500754985) (lf 3227941)) (node (node (lf 1342130966965354530) (lf 13154803780) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 51132995510293) (lf 8781695121958818873412) (lf 51132995510293) (lf 51132995510293)) (lf 7449976881) (lf 3539297))) (node (node (node (lf 5301854223) (lf 878297596123529256) (lf 5301854223) (lf 5301854223)) (node (lf 1564857) (lf 90170691190816) (lf 1564857) (lf 1564857)) (lf 139103322218709) (lf 2056315)) (node (node (lf 10404369013426366930962) (lf 954873085252239432) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523358271) (lf 140753327095916) (lf 8523358271) (lf 8523358271)) (lf 64328208785445) (lf 8658034785)) (node (node (lf 55528357437477) (lf 7379508371979579588652) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 882793493264105504) (lf 13490512069) (lf 13490512069)) (lf 136904835899561) (lf 3522863)) (node (node (lf 129754184655012) (lf 98415820800014) (lf 129754184655012) (lf 129754184655012)) (node (lf 134704470204565) (lf 1071984262045827152) (lf 134704470204565) (lf 134704470204565)) (lf 13577380159482921549904) (lf 3441009))) (node (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 122056797306916) (lf 8120639541) (lf 8120639541)) (lf 140202833862815) (lf 8658067565)) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8781532962685419290638) (lf 1581121) (lf 1581121)) (lf 134706081079493) (lf 1157564759124213952)) (node (node (lf 1368103) (lf 9297996781644673400884) (lf 1368103) (lf 1368103)) (node (lf 5436448837) (lf 792723699739787300) (lf 5436448837) (lf 5436448837)) (lf 16040943843) (lf 3178821)) (node (node (lf 855780697969049742) (lf 1112518863486812228) (lf 855780697969049742) (lf 855780697969049742)) (lf 16711868629) (lf 2056419) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 127555362160720) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16711868617) (lf 1728691)) (node (node (lf 83417800140907063963435012) (lf 878300895061114926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639529) (lf 107763951239216) (lf 8120639529) (lf 8120639529)) (lf 1008928926708973726) (lf 139105067180253)) (node (node (lf 52228882915343) (lf 1135030264486920288) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115691323553) (lf 8781713106670514438158) (lf 106115691323553) (lf 106115691323553)) (lf 9003074085041039229092) (lf 3293443)) (node (node (lf 11745435815) (lf 9298167921729048674362) (lf 11745435815) (lf 11745435815)) (node (lf 7315628109) (lf 999889283538616356) (lf 7315628109) (lf 7315628109)) (lf 7315693613) (lf 3211591))) (node (node (node (lf 1089541) (lf 1116999920173121560) (lf 1089541) (lf 1089541)) (node (lf 97318457409704) (lf 129751902421006) (lf 97318457409704) (lf 97318457409704)) (lf 1117010369560772760) (lf 16980549861)) (node (node (lf 1677910023) (lf 954870335466537012) (lf 1677910023) (lf 1677910023)) (node (lf 137451705688242) (lf 140750642741316) (lf 137451705688242) (lf 137451705688242)) (lf 12987084341976450596896) (lf 141304358985967)) (node (node (lf 35736342749209) (lf 6862945485923151052828) (lf 35736342749209) (lf 35736342749209)) (node (lf 1614019) (lf 1044916484390387732) (lf 1614019) (lf 1614019)) (lf 9076870068535266394310) (lf 3424537)) (node (node (lf 128105521225897) (lf 2023450) (lf 128105521225897) (lf 128105521225897)) (node (lf 794705) (lf 8707854091473201627184) (lf 794705) (lf 794705)) (lf 140203773485287) (lf 3539287))) (node (node (node (lf 13355835527) (lf 878304192522305566) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 11006148634) (lf 134702591025301) (lf 134702591025301)) (lf 1810525) (lf 113643749955258445950943288)) (node (node (lf 1261038684137005076) (lf 1135014320964337722) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8389140525) (lf 129757136912476) (lf 8389140525) (lf 8389140525)) (lf 15504007331) (lf 8658083961)) (node (node (lf 1008894837821505688) (lf 9372080983420424912926) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98530627489893313900199942) (lf 120952453726234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121032777) (lf 3408169)) (node (node (lf 368677) (lf 974928) (lf 368677) (lf 368677)) (node (lf 14295916693) (lf 8707863110767084290118) (lf 14295916693) (lf 14295916693)) (lf 8657952817) (lf 3359079))) (node (node (node (lf 11678236815) (lf 954870334661230632) (lf 11678236815) (lf 11678236815)) (node (lf 1466535) (lf 120957017227296) (lf 1466535) (lf 1466535)) (lf 1008927827197329564) (lf 16980599019)) (node (node (lf 1946378261) (lf 1135017070347386952) (lf 1946378261) (lf 1946378261)) (node (lf 8523341855) (lf 792711602964217870) (lf 8523341855) (lf 8523341855)) (lf 128108474425541) (lf 141304359002337)) (node (node (lf 88255274414894044026257412) (lf 7379535393577343860780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745549) (lf 999887084515360800) (lf 745549) (lf 745549)) (lf 1049465172316979368) (lf 3522871)) (node (node (lf 7449468967) (lf 108863664209946) (lf 7449468967) (lf 7449468967)) (lf 12618104419007622332438) (lf 1007733) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 878287699444989976) (lf 548899) (lf 548899)) (node (lf 4362477615) (lf 135805658841168) (lf 4362477615) (lf 4362477615)) (lf 16711950549) (lf 8121131109)) (node (node (lf 83418980840616371656237060) (lf 954870335063883822) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622745) (lf 122057602613296) (lf 12416622745) (lf 12416622745)) (lf 53332690051153) (lf 139104664527069)) (node (node (lf 122606352326799) (lf 1135032463510175844) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197695665) (lf 720657309608706068) (lf 141300197695665) (lf 141300197695665)) (lf 9003074085041038983332) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 9298276011418640646208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 882802289357127728) (lf 5436465167) (lf 5436465167)) (lf 139104127590573) (lf 3244363))) (node (node (node (lf 1220741) (lf 878294296783290396) (lf 1220741) (lf 1220741)) (node (lf 434227) (lf 90169885884436) (lf 434227) (lf 434227)) (lf 6376104027) (lf 16443547829)) (node (node (lf 10268893319) (lf 1035935128759353396) (lf 10268893319) (lf 10268893319)) (node (lf 4362559541) (lf 127556637229126) (lf 4362559541) (lf 4362559541)) (lf 17248821471) (lf 141304358887615)) (node (node (lf 4362346525) (lf 6862999529118679597084) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 882793492458504218) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3162395)) (node (node (lf 1044936279962468516) (lf 12013830180) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295916691) (lf 8781713125362212110384) (lf 14295916691) (lf 14295916691)) (lf 131407344877742) (lf 3293533))) (node (node (node (lf 11611119749) (lf 1008913529518686238) (lf 11611119749) (lf 11611119749)) (node (lf 1098977826827436180) (lf 655386) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 68725718556701) (lf 17249018101)) (node (node (lf 12416393365) (lf 963877535526600768) (lf 12416393365) (lf 12416393365)) (node (lf 11658900736126495326236) (lf 129757271130206) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 59930162520133) (lf 8658083905)) (node (node (lf 319523) (lf 7379535391378320605224) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 738678305187987488) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 136904835916005) (lf 3162411)) (node (node (lf 59926672416805) (lf 14899634270) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 1062970465587003472) (lf 16443482325) (lf 16443482325)) (lf 8657936465) (lf 3539303))) (node (node (node (lf 5436219407) (lf 1035935127954047016) (lf 5436219407) (lf 5436219407)) (node (lf 2023615) (lf 130852622024736) (lf 2023615) (lf 2023615)) (lf 1826911) (lf 17114816731)) (node (node (lf 51129505521685) (lf 1026937276360065108) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114341567) (lf 8560009904213916385294) (lf 17114341567) (lf 17114341567)) (lf 125909316706469) (lf 141304224751841)) (node (node (lf 125906229502117) (lf 9298023798844391161900) (lf 125906229502117) (lf 125906229502117)) (node (lf 876611) (lf 1153009474127659040) (lf 876611) (lf 876611)) (lf 7449976939) (lf 3309885)) (node (node (lf 97318524477583) (lf 882803944261713956) (lf 97318524477583) (lf 97318524477583)) (lf 14967038151) (lf 2023669) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 878300893584719896) (lf 1335429) (lf 1335429)) (node (lf 4362477609) (lf 90169483231246) (lf 4362477609) (lf 4362477609)) (lf 16711852185) (lf 8389566549)) (node (node (lf 117110136348821) (lf 1035935128356700206) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 140749300564016) (lf 16711688377) (lf 16711688377)) (lf 53332689952801) (lf 1139548161054703836)) (node (node (lf 855771900802154638) (lf 1144040762276560998) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1153027620231119024) (lf 7231916391796985692180) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 108203214782563847118569510) (lf 3260687)) (node (node (lf 10920940896786848227366) (lf 9372063005305799114848) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449862223) (lf 8781532981377116962864) (lf 7449862223) (lf 7449862223)) (lf 1135037413930598572) (lf 3391829))) (node (node (node (lf 13221798021) (lf 1008913529384468508) (lf 13221798021) (lf 13221798021)) (node (lf 1532083) (lf 9932767252) (lf 1532083) (lf 1532083)) (lf 6107586587) (lf 974951)) (node (node (lf 10671546503) (lf 878307492936286266) (lf 10671546503) (lf 10671546503)) (node (lf 3959857197) (lf 14764703824) (lf 3959857197) (lf 3959857197)) (lf 15101304993) (lf 9445881521099734106302)) (node (node (lf 106113677910173) (lf 8412616103305648078876) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115943859833552900) (lf 882802288551657498) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8121032807) (lf 3293467)) (node (node (lf 1342104577880981538) (lf 12013928496) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8043744303020015894674) (lf 1044942872669454404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7449976937) (lf 3440993))) (node (node (node (lf 1409180) (lf 1135014319085289502) (lf 1409180) (lf 1409180)) (node (lf 319511) (lf 15838576666) (lf 319511) (lf 319511)) (lf 105181121517887267174711324) (lf 17249018041)) (node (node (lf 10404224882845128286226) (lf 1116999922857476160) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592315) (lf 130857453863016) (lf 4362592315) (lf 4362592315)) (lf 57731139018789) (lf 70926889590849)) (node (node (lf 1017911383462019235) (lf 9150620980841263448104) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 57729259987013) (lf 8191147090228696973344) (lf 57729259987013) (lf 57729259987013)) (lf 136904835915945) (lf 3309867)) (node (node (lf 130304007577765) (lf 15973376110) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443416725) (lf 1071978764487606352) (lf 16443416725) (lf 16443416725)) (lf 8657903665) (lf 3309933))) (node (node (node (lf 10134659219) (lf 878297596391964716) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 108862657576996) (lf 4362543157) (lf 4362543157)) (lf 69825364418591) (lf 9372081034554964132026)) (node (node (lf 14832378013) (lf 1144030866671910996) (lf 14832378013) (lf 14832378013)) (node (lf 12819226783) (lf 792711605111881742) (lf 12819226783) (lf 12819226783)) (lf 134705812644037) (lf 1157564759124410592)) (node (node (lf 8412526037914533249156) (lf 7084387492795500675124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 9445732852826087604256) (lf 1925315) (lf 1925315)) (lf 16040960235) (lf 3440961)) (node (node (lf 131403519221903) (lf 1112496871911751728) (lf 131403519221903) (lf 131403519221903)) (lf 9076798001593970114710) (lf 2007219) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 97318524526761) (lf 9530114062) (lf 97318524526761) (lf 97318524526761)) (lf 16711753881) (lf 7852433461)) (node (node (lf 7822230218758660702340) (lf 837768491234181172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405299277976) (lf 122058944790596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 70925010313249) (lf 115457138711704186634747998)) (node (node (lf 8191210140627843072142) (lf 6198808653873847435288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027619828400288) (lf 882786896194338836) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 131407277777063) (lf 3293461)) (node (node (lf 128104984289447) (lf 9932529684) (lf 128104984289447) (lf 128104984289447)) (node (lf 663631) (lf 999895880608383024) (lf 663631) (lf 663631)) (lf 8523735143) (lf 3408215))) (node (node (node (lf 4764852231) (lf 1144021518205829148) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 129752305074196) (lf 31339638464533) (lf 31339638464533)) (lf 16846135515) (lf 2023655)) (node (node (lf 1261025489527685140) (lf 1008913531397734458) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8389091373) (lf 15972810832) (lf 8389091373) (lf 8389091373)) (lf 6913040483) (lf 2105473)) (node (node (lf 106113677893785) (lf 7084387480700872769566) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276495052932) (lf 1071953475719790618) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8121032805) (lf 3260709)) (node (node (lf 1417261) (lf 13289021510) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 8781713136357328388164) (lf 64327135043605) (lf 64327135043605)) (lf 8657952873) (lf 3375461))) (node (node (node (lf 5301985295) (lf 878300894658461736) (lf 5301985295) (lf 5301985295)) (node (lf 1515687) (lf 96767761055776) (lf 1515687) (lf 1515687)) (lf 123709890928797) (lf 8523849851)) (node (node (lf 1286173) (lf 1008916280780783688) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 140753461313646) (lf 4228341807) (lf 4228341807)) (lf 107598678076773038304280644) (lf 8658034753)) (node (node (lf 29139809902597) (lf 8264952087519248678956) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147973) (lf 8117450185926272122912) (lf 128106595147973) (lf 128106595147973)) (lf 128108474212521) (lf 3391797)) (node (node (lf 1433647) (lf 999897533097164814) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1071986461069115472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13577380159482921549872) (lf 3457393))) (node (node (node (lf 29139004497941) (lf 1026927928967725100) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543145) (lf 127554355527716) (lf 4362543145) (lf 4362543145)) (lf 140202699612375) (lf 8658067549)) (node (node (lf 18144022454287) (lf 1144031966183538774) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362477601) (lf 8191246159524894654478) (lf 4362477601) (lf 4362477601)) (lf 134706081079461) (lf 1157564758855778496)) (node (node (lf 3154452519) (lf 7896071253637961613364) (lf 3154452519) (lf 3154452519)) (node (lf 6241787981) (lf 8117360116132747804708) (lf 6241787981) (lf 6241787981)) (lf 16846282987) (lf 3227973)) (node (node (lf 1071961176731410598) (lf 1112519962998456388) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14430150809) (lf 2056403) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3473791) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 129754385449040) (lf 1450033) (lf 1450033)) (lf 14430052505) (lf 9224480056518695862450)) (node (node (lf 83418980732527781374738436) (lf 878304193596047406) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639513) (lf 108863462883376) (lf 8120639513) (lf 8120639513)) (lf 1144037465621479582) (lf 141304224719085)) (node (node (lf 88521357582479) (lf 1144037463741677664) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744817) (lf 792714901499101204) (lf 141300197744817) (lf 141300197744817)) (lf 8707908163813707907236) (lf 3318163)) (node (node (lf 15503532199) (lf 9150593972437638709312) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 1062939679261327396) (lf 5436465223) (lf 5436465223)) (lf 8389500973) (lf 3227975))) (node (node (node (lf 2483200005) (lf 1135014318682636312) (lf 2483200005) (lf 2483200005)) (node (lf 105564995961004) (lf 130851414065166) (lf 105564995961004) (lf 105564995961004)) (lf 1117015867253129368) (lf 16980549845)) (node (node (lf 5838675991) (lf 963877534721294388) (lf 5838675991) (lf 5838675991)) (node (lf 137451705688242) (lf 13288210502) (lf 137451705688242) (lf 137451705688242)) (lf 15101321437) (lf 141304358985951)) (node (node (lf 53328528793625) (lf 7084306414808068325404) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630403) (lf 1062930883168305172) (lf 1630403) (lf 1630403)) (lf 9076870068535266394278) (lf 3473689)) (node (node (lf 828759099802173604) (lf 12013797408) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839167571) (lf 8781641067768174051376) (lf 5839167571) (lf 5839167571)) (lf 131407411994799) (lf 3178845))) (node (node (node (lf 13355901063) (lf 878307491057238046) (lf 13355901063) (lf 13355901063)) (node (lf 828761849185206420) (lf 11811553306) (lf 828761849185206420) (lf 828761849185206420)) (lf 53332555817045) (lf 13872528070710259515448)) (node (node (lf 10268893333) (lf 1144021520219095098) (lf 10268893333) (lf 10268893333)) (node (lf 8389042221) (lf 130856648556636) (lf 8389042221) (lf 8389042221)) (lf 15772442787) (lf 70927023808609)) (node (node (lf 1008911880453079192) (lf 6641602578033813061672) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 122052099571738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121032745) (lf 3424553)) (node (node (lf 7315234853) (lf 2023504) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785989) (lf 8781713137456840015942) (lf 121510330785989) (lf 121510330785989)) (lf 7449747505) (lf 3408231))) (node (node (node (lf 95668115988614) (lf 963877533915988008) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466519) (lf 122056528871456) (lf 1466519) (lf 1466519)) (lf 1135030266232520860) (lf 16980599003)) (node (node (lf 51129237069845) (lf 1144024269602144328) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953575611) (lf 78070694494222) (lf 12953575611) (lf 12953575611)) (lf 128108474425509) (lf 141304359002305)) (node (node (lf 99517413531813) (lf 8264979109117012951084) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 1044923081460154400) (lf 745551) (lf 745551)) (lf 1117020816129196200) (lf 3178813)) (node (node (lf 7449600047) (lf 12013142042) (lf 7449600047) (lf 7449600047)) (lf 12618104422856248573974) (lf 1007715) (lf 3506547)))) (node (node (node (node (lf 9518817198302440767492) (lf 878288798956634136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4362477615) (lf 81373390077966) (lf 4362477615) (lf 4362477615)) (lf 15101239449) (lf 8121131093)) (node (node (lf 117108525670547) (lf 963877534318641198) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 127555160834096) (lf 16711622837) (lf 16711622837)) (lf 70925010329693) (lf 1153060609606975724)) (node (node (lf 122608365609119) (lf 1144039662764933220) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197695649) (lf 8781370836397368541204) (lf 141300197695649) (lf 141300197695649)) (lf 1892455) (lf 3383707)) (node (node (lf 1384489) (lf 9372062987713613070400) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 8117450194722365145136) (lf 6375989319) (lf 6375989319)) (lf 138554371817700) (lf 3260747))) (node (node (node (lf 1351813) (lf 878297595318222876) (lf 1351813) (lf 1351813)) (node (lf 483379) (lf 96766955749396) (lf 483379) (lf 483379)) (lf 6241869907) (lf 16443416757)) (node (node (lf 14429659287) (lf 1116999922052169780) (lf 14429659287) (lf 14429659287)) (node (lf 4362559533) (lf 129755660517446) (lf 4362559533) (lf 4362559533)) (lf 15101321377) (lf 141304358756543)) (node (node (lf 4362346521) (lf 7379535384781250838556) (lf 4362346521) (lf 4362346521)) (node (lf 55531042054213) (lf 87966299193370) (lf 55531042054213) (lf 55531042054213)) (lf 7047274597) (lf 3195163)) (node (node (lf 1044936280432255140) (lf 11006828580) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14698602707) (lf 8781541999571487998020) (lf 14698602707) (lf 14698602707)) (lf 139654017663150) (lf 3342685))) (node (node (node (lf 11544002692) (lf 1026927928028200990) (lf 11544002692) (lf 11544002692)) (node (lf 466983) (lf 14764703770) (lf 466983) (lf 466983)) (lf 105181121531399715726983244) (lf 16712114361)) (node (node (lf 12416458905) (lf 1008913531800387648) (lf 12416458905) (lf 12416458905)) (node (lf 11658900732827557789724) (lf 130856782774366) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 55531981545509) (lf 70927023611969)) (node (node (lf 811043) (lf 8265006128515753967656) (lf 811043) (lf 811043)) (node (lf 1035945575395639430) (lf 7231916398394055458848) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 128108608659657) (lf 3195179)) (node (node (lf 7315267629) (lf 15570722920) (lf 7315267629) (lf 7315267629)) (node (lf 14832803989) (lf 1071977664975962192) (lf 14832803989) (lf 14832803989)) (lf 8657936433) (lf 3178861))) (node (node (node (lf 5436219425) (lf 1116999921246863400) (lf 5436219425) (lf 5436219425)) (node (lf 2023591) (lf 140748226822176) (lf 2023591) (lf 2023591)) (lf 69825498701911) (lf 17114816699)) (node (node (lf 6241394717) (lf 1035944475614822484) (lf 6241394717) (lf 6241394717)) (node (lf 12819325103) (lf 6493992582353198022670) (lf 12819325103) (lf 12819325103)) (lf 134706081112293) (lf 141304224751809)) (node (node (lf 6641602578041397330052) (lf 8265042159511796252716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 8191345248612301635616) (lf 876635) (lf 876635)) (lf 893035) (lf 3326269)) (node (node (lf 131403519221927) (lf 891811143516471332) (lf 131403519221927) (lf 131403519221927)) (lf 14967038103) (lf 2056437) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 878304192119652376) (lf 1597573) (lf 1597573)) (node (lf 4362477609) (lf 96766553096206) (lf 4362477609) (lf 4362477609)) (lf 16711950537) (lf 8389566517)) (node (node (lf 6641530511650192507012) (lf 1116999921649516590) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416524441) (lf 108864805060676) (lf 12416524441) (lf 12416524441)) (lf 70925010329633) (lf 1153060609204256988)) (node (node (lf 999887088878010510) (lf 1135043458626453624) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1153027620231119008) (lf 792714903646765076) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 131407277777123) (lf 3178773)) (node (node (lf 10920940896786848227364) (lf 9372081019704308629600) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6375989263) (lf 891809488611885104) (lf 6375989263) (lf 6375989263)) (lf 138554371768492) (lf 3490133))) (node (node (node (lf 1105927) (lf 1035935127148740636) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 120956211920916) (lf 1466531) (lf 1466531)) (lf 8255135771) (lf 974935)) (node (node (lf 14429708439) (lf 900827140340645946) (lf 14429708439) (lf 14429708439)) (node (lf 3959857181) (lf 14898937936) (lf 3959857181) (lf 3959857181)) (lf 141302345474209) (lf 9445881521099733975230)) (node (node (lf 123705863954589) (lf 6862945487022662680606) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377215173) (lf 96762392346650) (lf 125908377215173) (lf 125908377215173)) (lf 7047274569) (lf 3326235)) (node (node (lf 1342130966160048162) (lf 11812134960) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1744981) (lf 1062957271447371844) (lf 1744981) (lf 1744981)) (lf 8657952877) (lf 3490145))) (node (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123072213014) (lf 15972810778) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 105181121531399715324264476) (lf 16712016057)) (node (node (lf 10404368998033204142098) (lf 1135014321366990912) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 140753058660456) (lf 4362592303) (lf 4362592303)) (lf 64328745918533) (lf 8658067553)) (node (node (lf 1351717) (lf 6862999537914772619308) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 8560081971703559094304) (lf 57729796874311) (lf 57729796874311)) (lf 128108608430249) (lf 3326251)) (node (node (lf 15906250925) (lf 16577839214) (lf 15906250925) (lf 15906250925)) (node (lf 134705007206597) (lf 1153043558988234832) (lf 134705007206597) (lf 134705007206597)) (lf 7047094321) (lf 3342701))) (node (node (node (lf 14161191059) (lf 878300894926897196) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 11006509092) (lf 3825639465) (lf 3825639465)) (lf 105785658228184424664121374) (lf 2072701)) (node (node (lf 14832345237) (lf 1008923977362178134) (lf 14832345237) (lf 14832345237)) (node (lf 17114325167) (lf 8560081961807954444302) (lf 17114325167) (lf 17114325167)) (lf 134705812644005) (lf 1157564759124410560)) (node (node (lf 8412526040113556504708) (lf 7822257255745224917044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 8781713116566119088160) (lf 1925339) (lf 1925339)) (lf 15906726115) (lf 3522881)) (node (node (lf 131403384938639) (lf 107764152664132) (lf 131403384938639) (lf 131403384938639)) (lf 15101255893) (lf 2056439) (lf 3539321)))) (node (node (node (node (lf 1597587) (lf 963877532842246168) (lf 1597587) (lf 1597587)) (node (lf 106114751783085) (lf 120955809267726) (lf 106114751783085) (lf 106114751783085)) (lf 1117015867253227720) (lf 16980582645)) (node (node (lf 7822230220957885309060) (lf 878304193998700596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516155) (lf 127556503011396) (lf 516155) (lf 516155)) (lf 70925010214945) (lf 115457138711704186634747966)) (node (node (lf 999903581552427150) (lf 9150395792063801491480) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1597507) (lf 891794095449096212) (lf 1597507) (lf 1597507)) (lf 128108608413863) (lf 3326229)) (node (node (lf 101716705222821) (lf 12013699092) (lf 101716705222821) (lf 101716705222821)) (node (lf 663629) (lf 1044931877553176624) (lf 663629) (lf 663629)) (lf 7449927727) (lf 3424599))) (node (node (node (lf 4764917767) (lf 878294296917508126) (lf 4764917767) (lf 4764917767)) (node (lf 3557072917) (lf 130851816718356) (lf 3557072917) (lf 3557072917)) (lf 14967070931) (lf 2023639)) (node (node (lf 10330428900450345598996) (lf 1026927929907249210) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389091357) (lf 17180917840) (lf 8389091357) (lf 8389091357)) (lf 15504023779) (lf 70927023841401)) (node (node (lf 123705863938201) (lf 9371783745845017919518) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 107757508788250) (lf 1630279) (lf 1630279)) (lf 7047258185) (lf 3309861)) (node (node (lf 3288703013) (lf 16577511494) (lf 3288703013) (lf 3288703013)) (node (lf 12544308438262509879316) (lf 1062958370958999622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7449944145) (lf 3391845))) (node (node (node (lf 9961593105864873598982) (lf 878304193193394216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515671) (lf 107762877497376) (lf 1515671) (lf 1515671)) (lf 139103322218653) (lf 8523833451)) (node (node (lf 18143888236565) (lf 1026930679290298440) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341791) (lf 666610811921399822) (lf 4228341791) (lf 4228341791)) (lf 107598678076773038304280612) (lf 70926620958785)) (node (node (lf 55528894308389) (lf 9150395803058917769260) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 8707745996286051516448) (lf 15638012103) (lf 15638012103)) (lf 136904835670185) (lf 3359031)) (node (node (lf 3288719375) (lf 1071955127135223822) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 1153051255569743952) (lf 1761367) (lf 1761367)) (lf 13577299093589848621104) (lf 3482023))) (node (node (node (lf 46731190542357) (lf 1116999921515298860) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 129753378816036) (lf 4362543129) (lf 4362543129)) (lf 122610245099679) (lf 8389501021)) (node (node (lf 52229017165851) (lf 1026943873429831776) (lf 52229017165851) (lf 52229017165851)) (node (lf 8657575985) (lf 990869989521752078) (lf 8657575985) (lf 8657575985)) (lf 130307497435301) (lf 1157563659344150720)) (node (node (lf 2751782919) (lf 9298023803242437673012) (lf 2751782919) (lf 2751782919)) (node (lf 7315529805) (lf 8781442902787499622436) (lf 7315529805) (lf 7315529805)) (lf 1126030764565946594) (lf 3260741)) (node (node (lf 1071953480082833550) (lf 990900781685899334) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 15101255881) (lf 2056371) (lf 3359103))))) (node (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 3288719401) (lf 135805524607056) (lf 3288719401) (lf 3288719401)) (lf 16711868569) (lf 2007157)) (node (node (lf 83418980840616371656237074) (lf 878307492130979886) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953526453) (lf 11811815472) (lf 12953526453) (lf 12953526453)) (lf 1144037465621446814) (lf 141304224719069)) (node (node (lf 122606352326807) (lf 1035953271707844708) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744801) (lf 81369229377556) (lf 141300197744801) (lf 141300197744801)) (lf 9003056068993060733092) (lf 3326211)) (node (node (lf 15503515811) (lf 9298167925027583557696) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1071946878650286116) (lf 6376005711) (lf 6376005711)) (lf 110016824868412175078228012) (lf 3162443))) (node (node (node (lf 4630683653) (lf 1144021517937393688) (lf 4630683653) (lf 4630683653)) (node (lf 105564995961000) (lf 9932324884) (lf 105564995961000) (lf 105564995961000)) (lf 1117015867118911640) (lf 16980549813)) (node (node (lf 5838725143) (lf 1008913530995081268) (lf 5838725143) (lf 5838725143)) (node (lf 16778748082) (lf 120959567364166) (lf 16778748082) (lf 16778748082)) (lf 141302345490653) (lf 141304358985919)) (node (node (lf 4362346527) (lf 7822176177757792567324) (lf 4362346527) (lf 4362346527)) (node (lf 1728707) (lf 1071938082557263892) (lf 1728707) (lf 1728707)) (lf 9076843046387410583718) (lf 3490073)) (node (node (lf 8560118009301034123428) (lf 16577200160) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430150867) (lf 8707908134668730171440) (lf 14430150867) (lf 14430150867)) (lf 140203773452463) (lf 3244381))) (node (node (node (lf 13356032135) (lf 900827138461597726) (lf 13356032135) (lf 13356032135)) (node (lf 1098979476296319140) (lf 13153894426) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 53332555767885) (lf 13872496543863466164280)) (node (node (lf 10805780631) (lf 900827140743299136) (lf 10805780631) (lf 10805780631)) (node (lf 8389042205) (lf 140752253354076) (lf 8389042205) (lf 8389042205)) (lf 8634112179769926238370) (lf 70927023808577)) (node (node (lf 1008911880453062808) (lf 6862963506918730334248) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035945575462789314) (lf 129749620490266) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7047028777) (lf 3457321)) (node (node (lf 892973) (lf 14765416540) (lf 892973) (lf 892973)) (node (lf 117112149942421) (lf 9445795924111591833670) (lf 117112149942421) (lf 117112149942421)) (lf 7315726417) (lf 3424615))) (node (node (node (lf 3288604687) (lf 1008913530189774888) (lf 3288604687) (lf 3288604687)) (node (lf 1564839) (lf 127554087092256) (lf 1564839) (lf 1564839)) (lf 1135028616763703452) (lf 16980598971)) (node (node (lf 6241361947) (lf 963886881576763476) (lf 6241361947) (lf 6241361947)) (node (lf 12953575599) (lf 990869989521309710) (lf 12953575599) (lf 12953575599)) (lf 130307497681093) (lf 141304358969537)) (node (node (lf 125905692598437) (lf 9297996777246626889772) (lf 125905692598437) (lf 125905692598437)) (node (lf 876623) (lf 1062937480238071840) (lf 876623) (lf 876623)) (lf 1117020815994978472) (lf 3244349)) (node (node (lf 7449468943) (lf 135805658841114) (lf 7449468943) (lf 7449468943)) (lf 14967038163) (lf 1007667) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 878294296514854936) (lf 1106053) (lf 1106053)) (node (lf 401455) (lf 9529671694) (lf 401455) (lf 401455)) (lf 16711852233) (lf 8121131061)) (node (node (lf 99516339658901) (lf 1008913530592428078) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526441) (lf 129754184122416) (lf 12953526441) (lf 12953526441)) (lf 53332690051105) (lf 1153060609606975708)) (node (node (lf 122606218043535) (lf 1117019164512288870) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197630113) (lf 6493992585651732906004) (lf 141300197630113) (lf 141300197630113)) (lf 61029942616135) (lf 3162383)) (node (node (lf 57727649128485) (lf 9372081002112122585152) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 8560172052492199690288) (lf 7449731143) (lf 7449731143)) (lf 130307833233580) (lf 3293515))) (node (node (node (lf 1613957) (lf 878307490923020316) (lf 1613957) (lf 1613957)) (node (lf 417811) (lf 107762072190996) (lf 417811) (lf 417811)) (lf 6241869851) (lf 991351)) (node (node (lf 10671546515) (lf 1135014320561684532) (lf 10671546515) (lf 10671546515)) (node (lf 4362559517) (lf 130855172161606) (lf 4362559517) (lf 4362559517)) (lf 141302345490593) (lf 140204578824415)) (node (node (lf 6509830169) (lf 8264979100320919928860) (lf 6509830169) (lf 6509830169)) (node (lf 97926090784102505085681668) (lf 792723697592205338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500755045) (lf 3244315)) (node (node (lf 3959808045) (lf 16577232932) (lf 3959808045) (lf 3959808045)) (node (lf 14430134419) (lf 990899676335702084) (lf 14430134419) (lf 14430134419)) (lf 139654017630382) (lf 3211615))) (node (node (node (lf 1278084) (lf 1035935127282958366) (lf 1278084) (lf 1278084)) (node (lf 466967) (lf 14898937882) (lf 466967) (lf 466967)) (lf 105180088500219139439820828) (lf 17249018089)) (node (node (lf 828750302635278484) (lf 1026927930309902400) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11658900736126092673052) (lf 140752387571806) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 59930430971973) (lf 8658067577)) (node (node (lf 11208532131) (lf 8486403086197690269736) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 792721500716531744) (lf 1646665) (lf 1646665)) (lf 128108608659625) (lf 3244331)) (node (node (lf 7315234853) (lf 15839158380) (lf 7315234853) (lf 7315234853)) (node (lf 16443416773) (lf 1153042459476590672) (lf 16443416773) (lf 16443416773)) (lf 7315529777) (lf 3244397))) (node (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 2023575) (lf 96768029491236) (lf 2023575) (lf 2023575)) (lf 53332690001951) (lf 16846250171)) (node (node (lf 6241361941) (lf 1117009268907638868) (lf 6241361941) (lf 6241361941)) (node (lf 12819325087) (lf 738668409583337486) (lf 12819325087) (lf 12819325087)) (lf 130307766132933) (lf 141304224555201)) (node (node (lf 8412526040113757855906) (lf 9298113870836938735660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12175328519692063703106) (lf 8781641058972081029152) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 7449960547) (lf 3350935)) (node (node (lf 105015240155279) (lf 98417297195044) (lf 105015240155279) (lf 105015240155279)) (lf 14430036119) (lf 2007267) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 878307490654584856) (lf 1204359) (lf 1204359)) (node (lf 401449) (lf 107761669537806) (lf 401449) (lf 401449)) (lf 15101141145) (lf 7852564565)) (node (node (lf 7822122132367603810436) (lf 1135014320159031342) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622825) (lf 13153992772) (lf 16711622825) (lf 16711622825)) (lf 70925010313297) (lf 2089087)) (node (node (lf 999903581619609750) (lf 1144050657881211000) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1153027620231053472) (lf 8117360107336654782484) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 128108608643271) (lf 3227925)) (node (node (lf 97318121824421) (lf 9372081032898448162936) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731087) (lf 8560181059691454447664) (lf 7449731087) (lf 7449731087)) (lf 1957999) (lf 3539285))) (node (node (node (lf 1543626759) (lf 1116999920441557020) (lf 1543626759) (lf 1543626759)) (node (lf 1466515) (lf 122055723565076) (lf 1466515) (lf 1466515)) (lf 14967087323) (lf 2040055)) (node (node (lf 7895918115861830975622) (lf 954870335869190202) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389091381) (lf 15570108496) (lf 8389091381) (lf 8389091381)) (lf 17248821409) (lf 9445881518900173848766)) (node (node (lf 106113677910169) (lf 6862963501421172195358) (lf 106113677910169) (lf 106113677910169)) (node (lf 954873085387358340) (lf 990888681219162138) (lf 954873085387358340) (lf 954873085387358340)) (lf 7047274537) (lf 3178789)) (node (node (lf 1342130966965370924) (lf 16577331248) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 46734814781461) (lf 1071964470836330564) (lf 46734814781461) (lf 46734814781461)) (lf 7449976913) (lf 3514795))) (node (node (node (lf 3154370575) (lf 878296496611885096) (lf 3154370575) (lf 3154370575)) (node (lf 1515699) (lf 17180917786) (lf 1515699) (lf 1515699)) (lf 121510733455517) (lf 9445854497302812360888)) (node (node (lf 10404369013426501156891) (lf 1144021520621748288) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592287) (lf 130857722298476) (lf 4362592287) (lf 4362592287)) (lf 59930162274341) (lf 8658067521)) (node (node (lf 29140078370853) (lf 7084360466799689891884) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 8781442900588476366880) (lf 57729796874309) (lf 57729796874309)) (lf 136904835899593) (lf 3440943)) (node (node (lf 15906218149) (lf 891811142040076302) (lf 15906218149) (lf 15906218149)) (node (lf 121510330671253) (lf 1062977062656868432) (lf 121510330671253) (lf 121510330671253)) (lf 8657707057) (lf 3285391))) (node (node (node (lf 945853788350218387) (lf 878307491996762156) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825639449) (lf 120957285662756) (lf 3825639449) (lf 3825639449)) (lf 140202833862871) (lf 70926889492573)) (node (node (lf 120957017759892) (lf 1117010368419266646) (lf 120957017759892) (lf 120957017759892)) (node (lf 17114325151) (lf 8781442890692871716878) (lf 17114325151) (lf 17114325151)) (lf 128108474179749) (lf 9482770506747171569856)) (node (node (lf 8412526040113757855876) (lf 8412553066105004310580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15705260226) (lf 7231916400593078714404) (lf 15705260226) (lf 15705260226)) (lf 16846266603) (lf 3547567)) (node (node (lf 131404458745999) (lf 1112516664463523908) (lf 131404458745999) (lf 131404458745999)) (lf 14430150857) (lf 2023651) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 1008913529116033048) (lf 1597603) (lf 1597603)) (node (lf 106114751783081) (lf 122055320911886) (lf 106114751783081) (lf 106114751783081)) (lf 1008923978503880856) (lf 16712114405)) (node (node (lf 1237015) (lf 878307492533633076) (lf 1237015) (lf 1237015)) (node (lf 483355) (lf 129755526299716) (lf 483355) (lf 483355)) (lf 12987084341976450695248) (lf 115457138711704186634616894)) (node (node (lf 1318945) (lf 9371657643955939688476) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 990873288056635412) (lf 565315) (lf 565315)) (lf 131407143526599) (lf 3375385)) (node (node (lf 128104984289445) (lf 9933086740) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223433) (lf 1062946276331094064) (lf 6510223433) (lf 6510223433)) (lf 8523735087) (lf 3473751))) (node (node (node (lf 10134610055) (lf 878297595452440606) (lf 10134610055) (lf 10134610055)) (node (lf 93091568007182266614972436) (lf 140747421515796) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16846151899) (lf 2039929)) (node (node (lf 1261038683667218452) (lf 1035935129162006586) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362510381) (lf 122060555403356) (lf 4362510381) (lf 4362510381)) (lf 15772459235) (lf 8658083965)) (node (node (lf 123708011454621) (lf 8265006123018195828766) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 990899676335603738) (lf 56630687899719) (lf 56630687899719)) (lf 7047258153) (lf 3326245)) (node (node (lf 401453) (lf 655411) (lf 401453) (lf 401453)) (node (lf 14832804051) (lf 1071965570347958342) (lf 14832804051) (lf 14832804051)) (lf 7449944113) (lf 3424613))) (node (node (node (lf 10604372102) (lf 878307491728326696) (lf 10604372102) (lf 10604372102)) (node (lf 2023609) (lf 108862389141536) (lf 2023609) (lf 2023609)) (lf 139103053717661) (lf 8523833403)) (node (node (lf 2214830107) (lf 1035937878545055816) (lf 2214830107) (lf 2214830107)) (node (lf 8523341883) (lf 666610815545278478) (lf 8523341883) (lf 8523341883)) (lf 107598678058756990325784612) (lf 8657838145)) (node (node (lf 88253503491431971867082756) (lf 9297969755648862617644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 891800692518862880) (lf 15638012101) (lf 15638012101)) (lf 1117020816129425608) (lf 3424567)) (node (node (lf 7449485359) (lf 891811142442729492) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 9445732885811436437596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 13577380159482652917808) (lf 3539313))) (node (node (node (lf 46732801155093) (lf 1135014320024813612) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705081) (lf 130852890460196) (lf 8120705081) (lf 8120705081)) (lf 140202699579551) (lf 141304224768237)) (node (node (lf 52229017165839) (lf 1035951072684589152) (lf 52229017165839) (lf 52229017165839)) (node (lf 8657575969) (lf 1044913185855504398) (lf 8657575969) (lf 8657575969)) (lf 134705543946405) (lf 3227907)) (node (node (lf 6912548903) (lf 9298023806540972556346) (lf 6912548903) (lf 6912548903)) (node (lf 6241755205) (lf 882795692287361060) (lf 6241755205) (lf 6241755205)) (lf 1941613) (lf 3293509)) (node (node (lf 1071961176731410574) (lf 120958292295760) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16711950551) (lf 1859795) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p23910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3c55d4bc18736129c1028bbf196206fc67180f90cea32f45e04cd18df2334437d4d059796340e2e68bce99f333e4596472d8ff21cb2680cb670cfa2d8267fccff01ce03b45964cff96c2037c5a1474b8e96292a67ec28f062133ae2b38565097a14a25e3c2fb187a33aa5e2cb670b9a2daa1e6c63d01b6118c1d383cd19b232ec4f44bc196be2d0417d8cf8977b2f045de85d7178d2f062e685cf17812efe5df8bbd07122f125dfc5b90b9e2efa19bc323066d2b9e0b381a895c30c9c1bb4add95c2039c0778adc95c32b840718ae68faf233446b86c511a51ea63d487d70ef933ee33586b485df338406742a584660bbc1524cf9853e33aa151c233054533de33e8ac49947042c2578ca2999703c406481429947017c01f80410d521bdc243863d193d2f763a589e4940f018c0fb805f007e01046518a05140e2f2c138867b19960c345ee4ca380be00fc02086790cfa28044ff8bcf193e1bde03181f700be00fc02084af0d52328c243843f0ded332e03181f700be00fc0208a05140e2f7413884af19951f1e3f787c699eb32c455e4cf3874e181265cc4a5197133762558cdc8fc31f842f44ceb86ca33aa678c01902e133be06c8007037133b614f8b2c99d70b2c06b8bf70ec933a61c28ab899cf0e1433c8abc99cb0e3455a4cbb81be03a45834c81871e0e145b48cb101f22cb465d8b0b01c63202671c6a90df21bcc1498311022207dc24283750b593386134831099bf0c8c23083d5078a336a38bc7e70e2d1cae39587f70ef11e763f7879c99bb193c3794c8b886e322a66dc37719b315ec2bc86049947042c6514cc5998a32ca66bc7510e62035a66acc9f04e2194437e4cbf81e632fa651c4af1945334e37c84850df61994668c61d0d25333e1948604999b0a7c1654ccb819a0512664c29106211d2e14f8cb305961d2c3fb8764998f12342284cc58ea61ec414f873301ad32ce1b38cb29987327c0a24cc1981a1f32640c365190132fe0278053005a076265ecb5f01be2d023b4c7d70ed132ee21b80f5094e32e61e684628def18f40a28407019a1bdc13885f30d2532de654800f00bd32d6605845099670a7c0db4cb1886e1aa42538484995f18943464cad81da1142655c323005e13dc19c4ca981e6013a653c63d0c721202652c5190b551cc63eb873099471aa42424ca18fa61eaa64fc307061a09c264ec237046a008264dc51906b60d2a64cc6530df9325e01883d7066d3256082810904e1324e0bf8be28fa71ec43e94c9186ea120a35ac6390d69323e32d86310d7e167c34e4c8d8462023c1458248854308cc1504c8b895211923c8c79106dd0a8617782a098c70bac18947fd98c61ff2644c7710fff1ffc3fe4c878c6e0a5c32b4c858862040c06a4c83827e0c5a640c07101a931fe17981f898fb06142934c7985ce31e222cc62508b131ee2708604988718dc14b8c4298f3060c10f81f898ef18dc2ac865698eb18dc6214c7387d6120a638c3bf0c090256064809498df0bd42d54c6d84ce06923ccc62f0c1a2fcc3238c630f3131ae175831497df0bc45f74c698c72198435847938ff61e4a633cc55017d3196312868e98c71ffc3f44c53850618bc6294c6198a2064a3a3c7dd0e8d2fbe1198bee98bf1dcc3f6c7ef0fd93176311868e98b7015c508475780ae1d5a62cc627189d315e0608c558e121fca125c231049531361198c4c98a7064c3238c518e8e1f743f84c4f84620a1c12447758eb61faa08cc2f70225045608a826902311c2e38587748e471fbc3914c4d85ca0a8222cc4590d1d312e03c80bc8f931f743e44c498c6e187c3ae825b0cad311e31b8621051a195a38fc1ff0e3d1c863ad87208ebb12f4293475b8ff61d6a386c70d0eba09523a2c7ef0e891f0e3ff87c28553199c1544c458e461fbc3b94c438c3a195a620c3a1152e30fe5528353156d1f6e3ee87da8e4b0a040c980c10e8e1f743924c3d853e292a61dc6610c0930e60818a40986f0d444dd4c358c4630c2619ca87150a0d445414c318cc21a3a393c0b704e11c263848726985f29d41a88a708e3308cc31c866d0c09091e118824683ff1ffc3cc41fd8cc21aca0c5c1fd04ce07fa0a7c14f03151a563eb8718848b08c412246918d2a17b43484c2d8466199c1534c2b8c461a4c614c5f90a05309e11982a08a17189434945058c76061c2618524863714142f7850a862f0c6c12c8316984b03cc611c02f009d308637482eb0d69307e0788c1a983b024460dc02b009d3066185830504e1305e1f58348982b075c01680508f9f1f3c3bdc7e70ef50f9631a83e4982700ac07a804e8ebf00bc19c475783d209543ab87ef0ebd0d2e192834a982300bc0284c0f851e0a540a241ad83a201420d4c1a904b606b2606c7f70e95302e3eb87a898130c7c1c084d700520cc2603c6230c091c163828752980b15cc1bb4c0380520c7c198816318031dfc39ec7b10e792ffe21e860497fb0bcc1384bfb8ae6163a3a6c7f90e992fd65fa874c97f300a40c784d302c11e063fb878097e30bdc3308bf08e1f1fdc3874bf78fee1caa5fac7f90e211ce63f387388f6b1edc3da4bf3874a0f825f8c63908f21b8c35a4bef8cda0a925f6c6390b4e2fae0c48528815b0fcc056842697d314b425d84dc97cf068c0cd827097cb01141a64be389761442320c62f0c812476139827d1239) (q (ReplayFast.packedGroup 6 0xf461e88d6c9aff0dfc1dc8d250f5233e26bec2790c8535ee21b83eb1af60ddc260834c9af70fac6ba8525069935e61c0832e9aef0d743f045a3886e0fac252834d0b4612026bac32506ba305a6b0c0711ac119b633682f10d6534960138d249ae7075402844f989ce13e43024d7198160dba6b7c3c91adb0d6419b400d8e6200326b5c02f035935a62528460992f2fdc64b4d6787261c02596c05f165a01826b2c10f022209c2596c2f3165933e62478cf887670fc41d94d63866e0ce427183c09ac303f421880d49abf12c4230479b8ae206d23cac03f008209c22f4c433086a0ef43ca85e88f270e941f083bd0f261e6a6aec70d0e82064a3d1c7630f45356e1928c049ab3011c1384d5780e202126aac3e70765354e0c181fa9aa313bc3af4d4f8a3a07ea6a6c7050e05352e28c85629a93075c016804c9a8f07540294d458cce0a926a1c4b508c935062bb8d3f8aea181269ec62b049534ee33a844c98fb15c40a48c7c9a731bdc302857706ed34de2b88700994b15c43c3458986460dda04ec5731949026604e80110131119e0668146866b139c27c83350dee119c2c483769a6b1f940f981f50212041464a8be70612089a699c58d15c31a2c34186f715c21812698c2ed055134961bf8d249a5f0d4c6934d2d82922fe2695c6850c0934a6344858c9a4f134c1984d2587720cba691c1d51821348632784b70df9347e33a858c9a3b00cc27e833a9a371bf437d8d198cc21ae268bc2f10cda1ae263dc4ed18f5345625e85249a271b843474d1180be00fc1384d0f87a20cea686c67508a5342e0dd8c109a0f1cc41b74d058992163a680c4310f221cd406a43c187820f3c3024cf98856113a395c72b19c533b601681d1009933a626b81490b0e33040da43ab875601da673c3590ebd3396354848099c701c407280d499ab135c0388381063e15b40a4836f0f221e24398873f0ef603540b18081066502ce05780b300412fd602e8bf50369334e0798052998b18a41ed472b8e56303a65ec149036932ce28c834699631de42178700994718a42814ca187d60d1a383c56d02921c1c3c84c93992606d264bc7a5089d324e3aa87908fcf0d741a5415182a21f9a647c4b7084931f60f381b498ef10bc06b4c49878e1812610c30f044d303e1dc833297e71aa437c47fb97ee10bc3fd80d497c72fdc21780d90ff7002438047f9885e1fde03880d887af00c41eb833a8fdf07cc03047e789ca145426347e583e6018a3f1c04300c91f8628c834a8fbb010c64d47c18086017a3dfc19f045102b631e80ac8f7b18cc64947b78c662f8a289c6330a2514463198510865f0c7c1974333863e0cca198c31f06610f7e31a83de87c318d41f047778c6a2fca322c62f0c89192631786488c8718bc32146478c5e191a1f1c63507c51a7e318869e8d4318c4350469b8c621a6a34ec6310d390d061908340868b0c841a2423f845608fa1a1c32106850aa611982a88eb31ddc3ac47498eee1d22394c7770e511e2e3f7878a8edf1fbc3df47078ede1c1a3b6c76f0ed91d563b787548e7f1dbc39f47358ede1cd238ec76f0e391e1e3fc87868f431edc3d047958f6e1e523d8c7dd0f811e3e3fd87e08f1b1fec3de476b8f621daa37fc7e70dfd1e163f387848e031fdc38045e98fca17a23c5c7e30bd10dbe3c6836e8f131e2c1b747878f120dba3b0c78f06dd1c063c3836e84ab1d8412a400d8e020032383c70700191c0e381800c8dff1bfc0064beb85c2323a5f2c63b18f907f631c81fc97bb0a5c63b4bc78a9631223aec63b0eb92f1631c8c20869b0c941a64347864a0d1a5e1c32517c91ac631c86b0923b09fc48e42a784660a9a35cc6390d711ace31c86b287670c9c1d946578c6e195a35bc6390d6d01de11b8076849308c412445278c76149a5e0c63b17d514a631d85288a4718ec29145258c7614921a4c3250691131e19484c686770c8c19d433986460ce20a9c23502a50fce31e83f2977b0c8c5de4bbf8646325a3afc3230ebd2ef601983d509fe0cea37bc43b0ded2cb60f582709413138c2798604940f07cc2d549e58c461a323a9c67d08a11d2e1b28cc482ef06840ec416f834209c2009c177002605ba0fac04103ea01821e6c6230d250a6614c83cd19ca0a641e68aa48def10e430243cd870a0e1c2e78bc285330a645de8385157a173455c4299879a042c02f803f0082018c0ed839b0e960a6437b81bf1946281c17c89e513fe039c5ee4299895e2efc1c78a0917b6282c64f85c917b2334c2578c9f028a1ab4352827119aa303c14c86930bde188c5f585608e97042c6588bc0879b0f345de8385178a1d2c06f80e901da2c1c6098d048e970f345de8385037e2f1417d874b079a2ef46738ce8879b0f341cd8cff073606fc1e68bc701f22cb417d874b06ca328414f80d70e661ec43a9820f196532865a1867d168d2cb66808b2c8e97083c3a54c819942161a596c36519f22cb41068cc4978f2f1c1e682050956017c007801700c607dc3548ce3090a10fc0278cd10a1603dc1888291050e026a5e3c39b178332f45df43cd840a10dc253839b1a0e1aa467184810d0e2f0406d83cd009e00541bb4bc1894e341c1028ce30cea32c407c839b037e2f046408cf9178e292a640c367041a0bec6768c81036e342638287329a0f2f041cd8cbc8ec709543bb8762997b) (ReplayFast.packedGroup 6 0x10c1a6496587462592752c1ef02120192751c42f0856293a750c389070a2aba74fc48b092e2b3a74ec385070e2aa274dca6d092e298a74cca6b0b8229b274bc35114bd043e23c847f084101ce01f810f07da01cc06280b696e7122c24b8b729b2f05246cb479b82921e6a74aca331496358455a4e93870e3a46218870086a70d3c55b83531bd22a926b3c42b0ae2359a747c42f08562d12746c43101fa035a5efc493093a2f7a745c10b00c53a2602080609d0f005400f816c9d0b0b941544e838c56091a740c5ed0bf2141a688cc951a2139fe31e80b504e136ae31d8daa9cb3156c1144e4f8c46141a596c0a91659365e0148d9697c7039c5f14d6386be358a395c0270e5533a60e28ce89c8306fc7204dc984ee3722117c027045d38ae2178e2a929f1b3c72c40098016002229ac535129d373e1438dce9a5f00a46974c0f804e303a704c2e91c111ede29687b69c4f0b7c7274dd38c1e389a6c4c3811b11355613c8dd28ff310f46aa47bd81ca1fe2298c5310f7939f6017833682a315e40a84bdd8c3e2f7273dc571037139e61738200982f0c9460b4c6f98de16a2117c22f04560ee40444d69886e35a26bfc0eb1afd39de17981fa9ceb03dc6114e738e721d3a738c3eb06ba32ca737c0431aed39b621584509cd7010c6ba4ccf864e333a6b0c0dd1ac1164e0eb85929aaf03746ab4e69808638626cac1db1b29343e190842b071a1c02018c0311a1d365e6cb83309ccf00bc1e48336883f0fac20f4e09826e38226ccc29f0ae23662732c46f01851ede0c0859d0f6d398e30585411cc30a0c3214e5f850615143244e5d8b2e1a72726c2df1c99396e05280c0823b02d408e40bd814a02f272cc6090a8a190a72bc2871cab189c1234e178c1e385a729c59f0d96197c6ed47078cb61a7a2f3c1810bcd0bb617685ac836f009438340d9981a2fdc0db81b306da001c06c4e5184fa20243858300988b311405d4e4f8cbe1a7a726c65f08e21a7a725c28d049139261468621048d391e3168093189d1d063ff87409c8b052460147898ef61e22721c2930dce318a177c29102760bba720c42f053e38ac6848dd69c7f010c0104e3d87de14841384e3b885e0a7c71580071c3d37a61928de886d70bf41b54dd78ae2375a65bc10b196d38e6145824496bb01b45ae4e3787d612025f1c29f0ae22f8a091c0d302460b2271ac1f31b9933c60078cf09c670064282834a9c6312f4291436b8cf60b2a004c36900120dac715829f1c5f1ccc716c705037138ae14f80e701b138a6144824489f7010c3f044e989f613a43024e2784f208fa712cab90ec701a451142dd845a0b743b14e238ae636fc67d83769c4315b40e3829f06de1d84398870501b2001c5fe475381da123c21583830ea5387e5fb8c0d01ae06cc2bac0f90ae9387664a81449c37042c3e04e19864a0d6460b4dc784ee371a061c0a70eed02ee061824f0175385e13c8644991f193c6474d59808a3562240c43709013856017833a9c27064462886469c230ba408b825d0629383e2a08c529c1b0c941bb4e0b80860d22704c291062925b63c687ea8eeb1dd411f496b81f6034a4b3c0711909254e306864492a311e417b86b6929f254c4a88533129d258628c85ab03f2257e02187e692af0e8c1d0896c92ab25544b5895f0556259a4aac95512c20adc4ab495585620b044aa49cd939a0d5c4dc4e078702133c1ab83309c0b063c51c4e0389c21bda700c51f069937fe37b8687079611a26feca170c6301ac54145e78ffe18c41708ddb0bce1c326fdc3cb0ded37e623687769bef00ec1c8805c9beb147c5e14df3804e37726bec60f1af926463f687d892a7151429b89908a6b14d42a1854712a537c61ba8def8c7618e42d44ded808a0d2a6f5c011001e02da6f4c043182d379e14a81aa9bcb1fe404482b708a5378e33e845299c710bc671405b8f52114a02cc05b00b21d2a6f0c76d0f59377e39a87ac865f0cbc3d4844e9bbb0de41974bfd8ada06e25e2c60b0c8115262a48c528ccb198423b8bc48bfb030425187290f7117d62fe85f503122ff2331c6630cca0dda1e8c03107a1376e170869c8a5f14bc3db4dd983ee04240314dd783be06da6eac0f308c5374e30786469ba30b941514dcf827e0c526e6c04300c1372e32d869c991b189c6464dc98142371e03f80bc9b8b193c25b84209b8715cc2c84dc18cc21ad2663c42b198d36fe21b83769b7b1aa42d74dbb85ee1ae20d6c02d03593246648848105ee1aca6dcc10b028936de21b84829b6b0dd42c74db3805603d40264daf805e07542778dae9b6303cc6a34daf809a0cec22f8594819b033406382709b5b07d40f987e500c200fc60c822717ce155417b85ae889b0dbc605844c9b5718dc2b04d3f8b2a163c3318d3e9b5300d46d24da789de2fea6d2c10b00bd368e34484b508ca36861ba858c8aeb076c03143d58aee15d41ea83c50c09367e18782288e0f01c421787068e7f1cfc3ea416182920582680c0711a01367608587e499b70c9466d4c018052134c5fc8c010661366e2b985ac9b0718ac6c14d999a0e03626cbcc0102c136560c68222994b0e3c6524d93965a3646087805e9b1f12f43024d8d887e10f427c4d8b887e0dda6c4c02909ae0cca6c3c56d0e0136161f78348997310dc07a8cb89b0705ac1234d818ada1e1a6b6c6a90b51))) (q (ReplayFast.packedGroup 6 0x1bea4d8c48f1cd91d2e14f80d88bd310bc2f4472b8c9e12dc37d4677877210ac6f1438d871a3a422d3c5b90b922f621f6c3ed1bd5125e311850882df0a1c1384109821205bc54342cb885e1caa0b7c5a702de04244d841cd8086125a0b7c10914962a1c08482cb02de003c02f81cd197e0b2a0b7c2cb19521d2c0848ab903ea37644ff805f00c600fc0ed838114ea27144e08ab30ada33a4066816f0cee2af24ffc2cb195204240e6474b82120b2c55c838103ea376418f802d195207343e0805f053200fc5f089fe839b2ae41c0831f01f2042c0e68ab5156610c40738e2105323ac43a54a0187263a424ffcb99140227fc066816f1a05169e0848ab88287169c2b041098596050c1ab835102122a345428a8f1cde1f4a3f3c1771bbe338a084c5cf19860d447578aad00861f046e687e70212353a661c3510b9e3abc7378aac92d334943d48176848303e43e04177885e0ee4072844e82df12dc6614143859605dc0a187d3151d050e5478cbf151237640fa89b713663444522842f04ba26cc4db80cd06f20c7c2b6814315163a4c3bc85c70b9630246928a8d152629bc516816f0caa327c120829a8287042c70d84ad02862a1406d83851c4105de0bb85cf12d1125e6e68e7703121f9a0bbc1770b9e2ab4737898282ef173c0bb44878c7a18e42434177892e260c0bb89698b8a2b5a4a6c1df0ae20524649417793a2273c6ec81f51a22097465f8ac30916084410c82170bae2b6425b8c9f12d205dc4a649838baa2b4224bc38506f20c7c565810b196e12b46d28ac3092e2b5c6c8804114a610bc4c180c91476349469b8778930727444e78145193e170456c4497996e2b0c256810b13a2273c6ec81f5019a36440a28c9f15b21a446138a53092e19ec14f89829a1f134c0de8d96987f19f4073845083fb1b940fe49c3885e38824dac2e7062510ce31b842486670b9c0fd42cb866610cc16547cf87020cc43e785868f0f0bf45b544fb8a9a0d321eec56b071e1c021a1c56b071e1e1a165ca87157213ec165877f15722a1c61f82cb0ef22ae4543834307020c7c2e48ab71cde270a1a1c2cb0efe1c143bc8ab9150e29843c08bf707020c7c2b681c10b921c0455b8e6f154a292c2178ab31b6e0f7414f8343000a2ff2165ca8715720b2c27dc4fb15760e4c1c78ab5154a39ac4df44fb9572172455b8e6f05310b2e55c8a6109f60b2c4d8c5b9157513ee27d8ab507020c7c7148a4a89f7009c5198cb91566292c1c0831f09f50b2e55c83810662133c55b8a61063e39bc1658ab51d822ae2165cab907020cc42678ab71cde0b2a1e1c2eb0d6d01d61e1807490033784167443386663b3476a84330fa716dc548469b81ce38ea219ced51d9a10cc0218d770b8e2a32219cecd14b63b541bc8a85086629bc604877917ee1a6c54588010fa62a22400c56d1a1d1f4e6098a2d1ac2291234dcc090efe1f4c26b83790b8e172c5468a9319ba19d42b681c50b0d15d60a484cb847a300a219ca5b150a0e141bc831f08662a2c7148a4488670de418f8433151213ec5224433805a0de418f8c1300a2013c51681bb01b6291475b8071053e10cc21a84cb0ef22fdc06c857501a5132e01384a508d626c44da859706f237cc703833107762a34265878f10021fac1d185cb15261a6c32086a90c9e264a337c66f054d3b567668a8e9da703f421884749da314841a647f981be0a7c746407580ea1fe22d1c3250b4533961f38ce49d9f1a1c2304ecd80da3b320e5c4d703961dfa766c5cf14d13b2e02183eb06993b2628c834c8b47168c6df45318f1e1f142984ec788623882762c56b1a013b0e17483109d7f10c46cc4c5198a2190a74bc41708221182714c4311d6d33d60b28e28997b02a41384be1885e26060738e208fc7171c2db8ba889f710bc75b44d58b8a17545f041f7822207dc3f143339d2e0ccc3be8c0b0ef21dfc27d84d5150d072e0e5856d1301135655c87d309aa30fe0e08705157630f46eb44d597ee32f461f8ab9038215b45308a4b09aa2acc65c8a3301ba01c414f80d30b9a03e467a44d5870210bc26a80e10b0e0cb42294db7997212946db8a3301f20374038829f01a532f655c8381063e270e5528ab5071a15b47488a4a937f172455b49818e0a1cf40b08209197911a62348a6686a701b44d2433386a613ec74b83328f1715b40b0873f8e7e161a3b6c7170ecd0cce55c8ec3150e0ccc53044d58cea19dc66e8abc86672ae41c082cb863e292c1658ab3085e3afa165ca4b138626fc23583810a560c7c22184a5197210dc519802701ba073417d856d1d7e0a7c21a84330b9a2af432784d506660ed4230867505961db42c344d589aa132c3c5878f0f661fac24f8bc5130a31344c0476d8eda1f52761c381150e0c7c5308ab51d83292c2188ebf85323ada75ec7a50ea53a5e27d83511d2d33763548cdc82df06640b74e979d2e3aee0368a84829f146c0a74eb98862341c6b04eb781be388275ac0eb077233e2759c4b108c913ee1a9834f00860d2c28e84fb1cef1f0473b8dcc9d63076c6e6435386a637ee61f835706a22aaa1a9c34f00860d243e08dcd016a0bcc1a983571d6211a60368a8c86a70d4c08b446588ca37ec2344eb194c20d5c5334eaf95720d5c5684ead83de018c17482249d57067412080129b2300fc6c84ea986ea1642753c63b0c7a) (q (ReplayFast.packedGroup 6 0x15cc6df495986be32aa4abc4ef06b60ce23dfc4ef0b190d4e2c5850882eb0d4c0ba45ef805e075c2f7417582ea266403489a4894f1ce40af4175936605d44d289cf182a35cc0ea89ab001e00ac02987ef133a036c4e981c31b2a26820bac57f1366129c4d5816d8c0217cc11a823103a200b46b5816d0a0205d2253c7bf1372135c30085f30afe055428489a5038a15b41198231094e271c60989379342267414f823d12ed129e4dc84d700520df433e84a70f9e272c4e68e6b186d1efe4d28753008626ec19083850f7e271c75b89a08f7f010c4dd8321006a07140a48c13134226743cdc29f004a01c43c0cd4d17f91d4e191802f193905b60e8802d02d917be11a823109fa05d22f4c23d038625622dec29f126d15d61af8d5082db067c0b64525805635ca26ccd3f0d161652266c4ed1a71130654d83571591129e3a9867d039e320222ac0ed08a9124e1ad8caa885b130429243e18c5618121b1cbcf091e2f521a0cc191a35000e0018341005635cc76f8a608683000c1c78321182600ac6b983631846304406d81bb068216dc561837b07c10d8e001802b1ae60d8c770802b1ae6304c1c783210b6e2a7c56189d1139e0de42b880ed07c206ec0e18a7d14a60a7c0f28acb0b8236443df8ad887c300ac6b9857118262b0c529842f053e1e446cc8755000e39ea1b1c003005635cc609838f06420d065598ab91d6e292a11dc4ed1c0508be07c8c7683cb10c46838e8c80072f8c0d680031dca29a40ea8c1114ba0d441bc8a59145200940a48597047a070c60184c90f36165474c877f0d1234945314003835a2f8c0018ee503ca08ec11783411846304406d81bb03aa124a1a0ca9f03aa014c06d8eb1148d08ee11d85bd147108ee1a885bd06f208ec02980db1d62294211dc1bb03aa2b44269857483cb16f453d400386c63b9400181e4845f28ec6918a2e83cb03dc77340039dca0d8c00184cd1475000e5f1835106f20d8c0d68027094e17a407584990772000c19741e3801e0142001c0eb1a4a1df434a822f085a0db43bc87810efe1c146bf83b902921364013838f03c616740f283450682000c01e8635011208ec1f045e986c63b942668ac289b3070c0da44cd83aa03dc02944a786f229dc24c896914850efe01281491d250d8e0d68be306c60d4476d85b71dce133425384311dc632441a8834f153e070c0ea84a512ad0d8e0d68be3077e0d8c1bc837d1dce13362668a2f1b5e28ea266c5ef01b638bc25343bf835a2f8c1df8a2b099a324451744cd838615c44cd899f071e0c840148a27053e3abc3a787050ef61d841988ddd09b213342f44ee79846014c0ea8a9e8bdf29c46d78a7c894f291c6d78a52877f3b940d683bf00a606ec0ea8a7d01d2124e6ca8a52877f3b940d68be3067a165c2e085ef077e124c2e080db047a0e8c7588a5314ae293c0ea81c3094e256a249c5c109263ba411e81c31dcd3ba61c783211d7216646b04ee794a6295c0ea84b112b50efe1c78321135626bc5218a7d150215c475c81d50d1229e402885951ad2005427084ed077e34e2772c5b717c53b8e6488a9a9db732445384be3946629840d68be29daf052476d4be394ea2f8c76b8c2299230f241af8e7c97c72f8c53a47bf833e1efa1f3c4a507ce32423dfc7bf044607ac60c4ee18b6e16f45684edf8b6e29a276ec6890b29358607e8d61086211d22f7c24b0c5617ba76cc297035517be724824b048a0a242b085ef04b614a25f1cbe31db13b6e038829f0dfe1d3c7574ed583863b5276cca61157207540298051005628cc76bc0db14963ac60e18d95847a01c414f8eaf02471d3c3a887170e621da40918eb08f37052439e870502be36543cd4be397c629d276ac29f1d5d2f8e54b84d707023b5460981cf0ad60e3c559867d0b0e1f345f18a4a9dab2a5c53a8a33038a052426b8029047a058c39b8c0d187a39ea0dbc383036d3b36141819088ab19f422a4ec18c4e092a75bc42f07063ada3d1cd090fed08ee11d87a28afb12fc2be85ed0a0514f629e854702c13ac601280e9047a020a757c1491cf53a7e21880e31c5f0a7c0a48571038638bc3fb4e93847a058a748c60918a537b60e38dec9d1701c46cc45f78bee141a73bc32906e61644727858e88eb1cb43d78474828f0c3c25a814697bf12645ef449b89362f22736c0d301ae001c0cec36d0371065e0ce819704e138f612d8259040538ee30e868e883f0d7420f43679d3e2afc2488ac686cb0d941b38cee998f19ec663441f895a107a714c0fd15c9384e0c485609c0f0bac2d64df38c7618dc2b2416d846208d40b6414f807e0ba40a74b2d965a017a0b7cbe70445053e6d58173046205ba020c041029d37b614f8bfd000e034a6f5cabd06a22ac26f1c5c714f536e6220837683df1a6455d410b9d1607bc256810b090e36940208db89bc30a0c7094db9819a34441848db89b6f135c3e74d4b8a3235dc6598d4b0aca0fa427a865519b231bc6ac4483821a120a658ccb11a49365e31c85ae9a9f135c2678a7a9a970d746a54d378c6e18e437d46f98dfa1be432986ab1ab20d2471e834a9a07356460b46518b8e28820f8c5190ca237b40f88be699d30aa45f786f88fc3330c31185668ca314643f085651bda011c328827103e307c435585ae9987159c2b284bd0a1131c61e58c7093ff193c2b346ad8d5a) (ReplayFast.packedGroup 6 0x82476649b38c16383a4d5c08f1c712686174811a900f0ee418f844f0f4a1e9c380877b0ad23414607404d83aa013223dc3ad08f611023d0c28f03060692390c43f0d4a12120fdc9bb03f514864dd811688af011c290834a829f059c2af406388b6115c22f8cde808307cc020819f0fde018c113800f0032053a0cbc061007e088c75681968e3f315470b47078526195a2fec2f3197911ce30d87211b8d0e7e097839f0bf90b8e23982e31dc61c1c3d088068d6318847254593814a0e9403f83e30e3e02fa27ec6b118d216421eacd4909fa34741ea845f0b2526762818095137125e618789d28fa315c41c78790812b02544f646018ad60e5c3c84013833e004a04ac095138105b60e38936812b26cc0b689ab09ae26cc0ba816d0a0618042f9857f0a1202543e849378292135c2b68381181236dc601877f056e3aba3e8c233046224da281c9b3036f06dc4e04369853e25e20dbc6010be605d4006857f133a30440178753184a05b460f804f037600d406d89a113ae339c264850306b639f41da89c7036e0e1c1c5838913b639c44ee41b7801a0df433e856d0b0e1f44605845306d206da4ebc00d06fa275c4fe89e30716326a4d0c175182206ec0b6800d0736277a4cec02f02da0c8c64e803502ea0e14190800d1952307c0dbc99d1342271c0db89aa931f262c4cb898e93db00344e049df805e1d4c60f8c25046a00d44f189df13fa27b400481b69df31d243fa8e6099671dcc3f68648993700244e14b53982225640ec43a79936003c1ad8cb30af60cdc19c83a714112d462d586b2891f2d4c2478b509def19cc6674ef599860c6a779c3230b2214225adc17f03252d560ac8a7a967f167c6ed4b378a8a398257acaf5009d2bfe0848aea95eb023c07b4aeb95ea2bac033806b16c92bae57f806d15d5123e247848b169d2bd65aa8af500d22e72595cd830b212c5e58b8b5b01be2cfa58bc0ed01ce2caa56ecef3162e2b7459b806b163d2cde56e80e300d62d0a58bcb1701c62cda779cef115ba01ac582c0ef01ce2c12778c0ef01ce2c1a777ca1d00d62aca776ca4b00d6283a282c05f03f1130e261850506ba14a2775c34d0ac20d82774c2e9022d3b460238ed08f2711243c94ee7835a38e26f0c17b1bc13b960018a5e9dc711cc0614ee18c6e18e43794e8983d63a2276fc057074604a45744edb899214ec436853f12113b0e25586f29d7b3af45c985b717153af62e785b9176d3ade016804e992f0dec2178c850916325a75ac02d19513ac66378dc08ecf05946a644a78c1614ec32142c982920a7c4e682c9040e129c3b346b18cd21ac2757c56d1c59359e18f837f1acd08060c182008903129421b83eb182e31cc2408119808a0462749c45d0d213a3653b8ac1031e2a22684c29f0ff205246848bfc87b30f6470a4c298bda30a22fcc5ff0bf21102660c56d0292161c66081b8817b0a1405e4cb5870230246db877d06da32d26dbc0291b6d36e62f685f90a11131600f81530bfe17e42628db89cf718346294d8f9b1e190a73bc55317c939564028e3f8b2e2f02717c59f100b1a742ef87db10091eb60c384c302a5120e13382590349107e4d287ac81930fac06484ad00ea0d746ba841f194210941e985170caa18146ac843f090538ae2b9858887bb10ac1ee8ebc9b1700bc6838d8a9c071fdc6ef81769bbb0f2c6b44d8b8646362c6b14daf9a1206ca6c8c7c70fb1363e4c885de9aa305ec10381929a9b0a2472a4bc58a762f1268ac54b1a29346617a8d189a87153468a497382ca3922162c2c5057625ca15fc2ad05860afc4bc47e786fe1f9a233c4b708cd06661918e7680830664020438d86420e320bbc37f02ed169e2e785a689ab173c26a47e38b9e1f8a69cc1331d852dce24c8b72994b0c8465242cb86fe0b2a4c2c4a91a7105b660a816c8c37186c4c2494f8506253a607c37f181d27a60ba89e8940b0034502433586460cd266ac02719a934ee35185a89a7310dc6ea4d1b83ea37646884467861a119a1eec32107b9343e0ec8c10899b13842664957805e255a683c57b1ac533ee0788cec82df1fbc01f81f31d5a05ba677c5ff0a0532ae0eb858e986f063c1bf8d0e984316a46378cfa932f1b6c4cb498b8d861b2c35f898a932f1b5c4cb45a586fe3ad2216c5a5031210b25f9c6891a852f8e70a858d076a34ea5eac1f318410f0625e83c093a712bc5f94375887a10fc1ba86a91b86163c2d486851b1d273e2558c82939b0a7c06c87650591272e0c384c30a4d25360de894c80f701ec6e949938a8a35f24c2c27700fe08fa298c633097614c21d5c3ab13962614365899293971b2436f898c87571b6c36c86c3131102ae05480ab00bd02be1fc840f06910236057808d075526ee03082f300bd0ebe3448dc281630ebc0588076934b1cd43aa8cee933f0bac4cdc2e50ce525d61da80889257010c1a54603801e1fba006c6030be605d40068095139e24ac1ed8c15137208cc118899d1356271c11e83b913420a7c4ba492b82ea3054119823101e626ac4ce89a1047a0a7c071892a812b00ac0788094801b05d40068c1f133900364e781750ea617bc6128c11006a26ac0dd8149004a271c4d0829f001908de03881490dfe1cbc715400d80e2002400687bc812b08c411b809493330d7428c856492ef063c6874235846a08dc1928e3e92d3)))) (q (q (ReplayFast.packedGroup 6 0x13c61068c631a7e3cc4164837306460c9c42f858b1e7621dc78f86390cc2163c2788c7b13d606f44f8458b98c6217c69f82c906460c942c58f1f11ae15742a986c9118e315446888cd0b360ffc5d6833f1195162e631820d10be1d9c44f858b119e186403281990afe0ca419183250c722fb433088d10976136c3c687eb1aaa234c30e8f49199d08366318d3f0592083457c8f1c95e30c8c19282fd1711083663182c915e2217a032cc630592019442f820d15e31b5c437420d85923cc4631806510be2bc431b885906461874365820d10e227c479e4af190be1b6c43646d38c6e0dcc194866715c238ea032cc631a7e3cc4164832300ca31b457c86d3186a2bc257cc3730ab21632578caf903ce077c57840659e623d2c0328483055101967a582c91e6234fc63180651a9a3cc416483231e9e3d1417e8b770dbe0c8c00a804f183e04d46cd8b129e9f0c8c44388b3041e0a7c5994f4d8432221a032c01b00ca0dcc1918f4f05fa3d345998553053e16ac45f88850b3a2be27a7c01b00ca0c8c4438845041e015c5784f4d86460bf4599829f0db623027a5c01503ae01427a2c2fd05fe2d32636c3730b56153c2c64c6398c60a3c69f8f3118da0c4a79dc3730ab2163a636ccab1e620a3c6364d9b847a229a631cc6310e23d14798832300363cec17382e91b362164032859f15f13d2600689f498c73d147988c629e8b3d1479882c904b20a4c43683170d861b644388867095a37027a2cf31059221bc36786bf10da390c4384d3f83320c8c54e4c35803601824fbcc41118d195e17a8d528b770ca419288d117ca217a0cccd3f0a563cc4164837306520c8c19289f70ba616ec4f88b930332195c12d82930c9a149c66785a911a2198436b891083330c8c79882c90ba627c429589f71a7e0ca41928f451e3a3c7c61a8f4717ca3b6c0cc88ce9e8f243c29d89069e8b14ac79883230592174c2dd8b931e8234fc19483251e76096c14785271e2f3c5c4874f4186e60ca41928eac9e773cc41894d3f859234fc7a08f190a1a3cc41b985d30a663cec4698c6f1e870a3c18949f786e637bc4fb4f418a56195c7a182930a6e217a69fc52b05923d0431b8c471e6a195c7a1864d1a7e14b429b86d710d2162c4374f418a5a066617c8f3105923d040cc4f43852e195a0ccc52b06460c9c78e89090ba63c7c2c589f113e606627a0c6db05913cfe31c8f3d8cc2333a369c6d3110d3cee19183251726143c5c44f398c3e141a4fdc36110c127de19189f70b7627ea79bc3730b22087478e4d3f86520c8c1938e870a0e34fa32bc37318ea195c30f858c9e6b095c2f986569e6723842a28860986b0dcc1948ae118693cc60ea8f2f802a01424cfc37306e20a4c4cf83149e5b006c10e80609e573c9c48086cf12053ca641c86cf106d3c9e36a86d912293c9645386cd1161220644086c310f93c7e78f86cb0db6245a791c6c311313c8636586d712313c7e46b86c311a53c7678e88d50d9e234a78ec6db0dae245278dc6db120113a627486cf0dae20dc09f88d289d320e448a813f0db623520ccc1990cc213a26f2c72d0e9a37b26abc28f1bc904960bb8d57024a338a0e9c52b06520c8c78d886b0a7e151448381d3121d3c6e19483230a6614dc296886d03a621a278cc5330a6e21b278bc54510d5074e30f81d29e2b06142944f138c4e05ca164c2c915793c4600a8d73062d3c06459882f1e020ad43b3889e9e1f18b41254f0d913e0adc459493790d2151448442c9802a0b245498d7305922a4c1918015064a01440d681bb15462a046f5893715b116c631d826b04da18e40fc85b099570dcc2788caa85930b240368a6c9e0b0a0c0ca42c986462a8c1648c1f147d0b2603c8f0d002a3c12105c29f02920b24109820b02be036606c87369e1b0c8c1928deb15453c2e23583f29e13235445782ab11853c1e30686409e0b32a451f8a57158e3c0e071837f004e271a780c82f11660af446a478b838a1e2a77fc5cb0b822eaa77ec5d115253bee64d875d0b51016e1bf805b181d3b8e00783e906911c1e3768706940700345014af99726077457c4ead84ce149c6374e4b93c60ce2622c27d188a0c020e9c50703a614022fec31f06f21e4214ac2950bf938be330861d0dc21a32170c2e1041e38ba632c45f18c938e613c84a698a3199c34946d3912e1b4c44a419598a20652633c28518ce38e2718c54d1c6138e630686469c570a0430585410c8d383e09780c09bcb0b9c10f83189b470e8c54347978f2e1ca405d47a1843e1e823c9c46f0f253646094805715d136360528dc69a93162c1e6450b88be142a69dc20b05aa0c0268ec28f04420c4a664c13b199134161478221062133f6143831098bf0b9c10e8310849b0934128830118be398a673c165048d337e13f830118be129a65ec59d0f6e36442ef4c5798ae191a3cac79500c932be31d818904e1326e2d481890b59272e4e585270652008262ac5730b5105860148160886718f42194bf393da3012240cde9090117f60c185fc93fb2fcc11d8da289ef18f431d8346878b00cc5de84f702a20cec37b83c519b216224f6c4390999278e6c68e2a93bf0dcc194832709ea153469d860493bb19fc3428cce93b7105446349d7890633f24e9c6270491271e038842f077234943bc877d17ee1a546058de49373198c657420982f6) (q (ReplayFast.packedGroup 6 0x55c76687490fea0954743862b1b9e1c6441c82b9118509561b983291de6181c323415782aa055a0d8c897012e24640d8866d11860b6c116821511aa0bac35b886f02f60b24141862f0c7e3cac4a884770a8a214c47c80a70ce609520b8c86f040a242c0b8889702f626ca0b8c86f1216150431f820506520c940b886bb1cc61fc43ed87d102f205fc488852917da165c37a85db043a160c43f47d1921621bc31f854102e21aec73187f10e8e0a0c102819282e3242c4378329003e00541928215012e235448c821d17da158443f817116a90f9e21c83e688b703bc22d46bf85d61afa369c4890da517be2eb8efe8413151410443d586421f42162c5ef07a90b0e16182c489871b2c4cb4187830e130a3e4c6ef1d251c1e30e870683fb0bac0fe47bb812a27c203ec67500f91be669b86f88f3f070c76b479781ba36523c6c37f19611b5e6f98d4a8d370e4c75f467797ee1a6a319c5a31af517ee0e28cd487cf17ec1f3432f86fe0cba22dc3830ced11566f98cea86870e0c22a431586420d0a0d8c07d10de085446a859706e60c8c19281b10afe16442c6821d112e16ac5e389150506151418a83a111c615341b04315840a17743ec87451aa106c622d807d0c66225c11186d7037601f4437817b040a085446a809712320bac03284db035a04fc6e78bef062a22bc46182930362245455c8a750c1e15246db46d780fa006c3f7845b042a235416485cb09b604fc7128a688dab04e4429463380fa085446a80150aa5116e03e821511aa00542a98205059201f44818f2706e616ac28d8325178e163422d88968a370ca41928e7688b701f41d18325178e242c10a88d50526019404a809712320bac31c886f02f614fc22d85510a36238c138832d013e23c42098825025e1c9222dc065003e00546238bd702e6353a1dec10903f1056603f88ec80fb01f436782c880fb0b241de8159012e116c175807d062a2fbc14388c1056e22b2289c01b05222cb222dc6cf122d0ef61de840b02b20a4c31b807d012e01944cf831504c20bac667861f0897105443d43bd82b20a4c03e8097059231ac49b419982f605fc4494159842a0b2436b8159042a0ef444f89db042a0ffc465840b1192019419688cf17ba066442f841904ea164c40b43bd877a05621f1c323064e024c22d87ba877b085403282c9064a311c29586d5119a102c1ff8419082a23244658817118e0cb41d280a5119e2f745e3819910be23441f1828102fe1e7c3e487470a26170c0c9413d865a232203ec21505921e3436b82150f1a18cc1ff88cb00fa03c420588c9027a205c1d28613023e0b24358889f00fe19ec1de407d8f1a0854319840b1192184c1ff88cb023e20bc2258419105e23241d2881700fa0ef63cb83bc8f1b18cc04b878d04c20bac17286bf118a188415b88b08f1b1e34319829306251e36164801509b603cc6b9878c926f1b54482478d8cf619e4561463385921b3c31946d182ca0692319c21511a60b243198097122e20dc5f782bd118118ce09f8f2a812f0b2404b86328d7f0dcc1b8826b05ca3bda339c7471aa118ce36186bf1229025e34b82c90c661b44205878d012e24dc4578065064a0ffc20a841911f2238c412832d04ee242c5e386731221025e2058231012d24de35f82c88f1b1afc47846d18d7e1b244814673867e164a04bc63706e60dc400a801d08321884667867305ca373c04b4633842a0b2435f88d4842b0b2410a86971e41085617c82c91e3a1e3448c82c906520c9c192893717ba187c5e3886f0e322444368827b042a05fc46186330a6e0ffc20c822d05a623e441280a51ab924de3c680650592242c368841511c60cb420588f090f72394486832d11e51f5e19688fc8f7718b41ed4081914e020447446d38dba1b4a36bc6d511991b4636b86d0812f025c35846c78d8e1f5a36ec6df0d962412366c6df1e351b1e36689050d8e2402366c6dd0d9a245a3c6c6d705911b4e36488d682b33c74164415786520c8c0ab8159115e242c23cc62b0a11046e054847902351b1619483230d891b4636f89028d8b187c28446c1824e316a35ec01f002a188c7894065859201942e58323152d162e1b982e71c0d0196032858a8c33230436788c28b170c8c54f4553843a0142278c58110f5136e00a804e841b0c5c1648015009e32a464186910419103e76d8936841b083420789050d7a240a207c6c50da22462106c915122e1b0448040c385260dcc1b88e4313360c4a032c0c3042e01920ccc8d505920c9478e8bc70daa2344466833f07fe232a061cf3106462a0a032cf310afe0b241918d3f041a13c403286370c3a136c061840b07f2103c7a48ccf0da6198479281990dbe219a0ccc5530331030e26d8af10186218c2ae855311b223b436f833f11d20ffc47344db8c3a18dc1188ccf0cc2136c365887089b725cc79d40c38c6e187419180c30aa6136c667866118aa0c8c17e8b8b0b822e4a26dc2fd13e106661558af1116a22fc19f88b881870c8c00a801d10b61b7c4338419101e026c03f82fd16250196278820d00ca34fc0cc857f05920dcc19483250b161e345f682f50b1e15842af8dc10ece1b6c2358909121e22b436f84bb0c32240426d8bf108ee1eec42888f703fe102406188ee8f1b318c78f82c88b17318c1648f1f041a34fc2bf8323064e18e43308f4918f5) (ReplayFast.packedGroup 6 0xac432786f517de22f446088bf0b3a32f466f806916050b6e03e888705820ac4441888512e614fa0b8c373017e16345688373064a0ca40478be502e2086c2d5801b00c2088405f82db1216241c46788910b3a2c0402b884d05420b7615888bc85b70c94194808f17ca0c8c2c08911112e16745dc81ad1a9d05c605f83730b1a2b44060c0c109e221fa060c5850b06242a05fc08f06e60ca41918325017e1aec10a807d012e235448c8221043e0bac2c880c117ca14042d585ed0d6503061b98323033e153c6dc8b50817f023c1948323002a02fc0b8819f0ab2153c2ad8d7300a2142430380c103130e8455c417186e605c42c88ad082e3023c191801502ce05c2060c8e111be0814110821b118e222413f859d0c8626442ed40bf859202fc00a808f0436014205fc57f011e0ca419180150182067c284862b00a2088405f8897110e0b044414157861e3482060c323035a0c6a05fc01b00c215fc047837306520c8c0b38221063614246dc86c50dea348437e854f0ab618ac25884ab0b56345c6dd80bf11aa1b0442940bf85c60e8433e82dd00ae2bf205bc5971b95023e102801502ae01f40c4852b018211dc18783050c9e02fc379808f09b606b46b980511e5a08745f78247016e0c2c4118815102218bc141894f045a0b6c0bd87e90e1a027c089430b819e314c4808253874605660978a60819f0a04129817b111e22540978c56816f08747968205133a193c187852b019e02dc0bc8158848f0ca419186070c221824284890882b30fdc62980a110a1033e40f88111dbe203205bc21d1e5a193c3798639060a0c3c185852b040a0dc419180150036007460c809f019e02dc0ac846101ee01e404d82470c0e0fdc0bd88111116319c44a43f798a62404411885102521c920acc64f07ee27fc3148ef4819f193c379863906520c9c1928e7f022a108466e86a50a5218143148560811f005402781570312030423b807d0c9e02fc379808f061e005407b81ad1ae60562047c2050646267431c8513017e01f43278305061e0c2c2958015018a023c60c81ad1ae601445f7811302f2087406789ff1dea0b8c30385491202225442883a11b21033e1a780ce82b3193c1b883231abe3a5c1e58ef513fd033e00a804f019e01e4048811305c6101416e84010c260562200c8e91dbe222a171c8b5056e22820acc2dd02b223d476f888c85bb210c15b884082b3029c0ac87931201056605386350506253c3cc87f508de0b7445d40bf840a0c8c4ce807d0c9e0c3c2958329002a0c9437484ab017e105c200840d13fe37cc2b285530a2614a435b8179035a35cc77a860700fa1aec748867311ee23bc1718850817f01f4374864f061608143e8855300fa193c2958329064a02fc48b8e9102f205fc2948912817f0a0403e84b10c9e14ac05f81588aa70dcc00a85530b590566194832502b214a45e08179112a064c3a08bea82b301f435d890f0c8e166c3ec8cf70bb502fe32d828100fa193c29586bb06520c94304894f032a3a443f487f302aa05e4128825302fe1ffc384869d017e165c03c84550a520914204815911551f4600a8823104e253c3f487ff17d6154c408474590222f044104719843a223a35bc0a9134119ce62989168cdb05542bf85088a830b04158889c814b0294392447788ee06240ab807d064a0ca411386f517da159437e80c10a560c941948bed040a105c2048bef0a82234c46888c902fe39ea2a0c27b0c8e1dcc2a0825105a63a4446046478fda1d144a7819302fe243a2a0c27b00fa1aec180812d0562205223bc15700fa193c0c440c182ae01f40c48f3108ee03042a086fc8183055c03e81891e6211dc113864f10be14ac03e86bb06520c9443686f50c1209fc5f686430aca1fcc1fe8709082e219440780a5025a03022a0c64f00f911de03e852b0d7600542a086f10dd221b4438860900a211dc10e880f10b20a145f587fd0c85150643383a30c8e06b42a0464790ae161455c454180fa0e8c182830f06161aec00a821d10b2013c2a0885b056e21741518bef0cb20b84438454187463a0c4d58869101e16040978b668a7f2fbc37a447780fa1aec00a81ad009e01444d5821d10b621646be87fd17d50ae62c08bda84ab216c160885e831306240e9c323064a31044fd418982ae01f435d820506e60ca4191832503a6055412a857f0312163428382230c0e31041b088e1050639843f887470fb6176c2cb852316b6237a12ac1d302aa055c0c4832302aa0c6c1928c4106c223742c08ad083a706b453d81898a7e0dcc191818904aa0c6c0e9859084ab14dc483422386520c8c79c418982ae01f41b983290646005419285270a4606242d682270dce103c0b8cd730635055e0d681711216055c48a886f0446057472488ae844706b40ab89150446105448183a314e9088e0d68323064a238c6178a72836316442804171835a055c48a861f06520c8c00a801d064a141c2ab854b1c92238c48888af07422a9453a833f047a23e4519840707f2026a0abc86f040a0a0c0b881570d7606c444b817b044e088c2a2830b1b0622bc63089928363055c43782830c7e081419483250a8a3cbc10e86f517da24440bf8c6110de151435d82830c91055e0b8886f050618fc1028329064e0c941648215012e235448c82eb036208745f68f2b1e6e21fc488854502fe))) (q (q (ReplayFast.packedGroup 6 0x2fb448882f5011e0c8c3dd8373057237bc0c185a1017e355c1478d1103f1168619187bb0b2e0ca419386bb0d461814303864b122a14cc3208b8f173a1fc41d187db1206176c25b857f15fd100619483250c1104e60c1801b003a02fc6ab828f028204e4393433382123af45c842b9811e034419483251782244415c859b0cae246215cc0d10306023c15c82190666235218cc165115d0ae60478a9081a3023c1b980d10b5a19cc04b86bb080206c415c88971222242c48c820f0b3e14b465e8ba90742157447142b986e610040d8858d01a216b4339808f0572152418c89131132196c4864319811e0dcc06885ad0ce610040d8858d0572152418c859f175616045d083a10fc6157446e4319912622442cd85a085730dcc2c680970b5a006c030808f0de216ac18c888f112622442cd83a3057116ae1b985ad120a1acc44c440181a2025c1b985ad0ce6006c030808f0dea1bcc2d5858d0d4a10044898899121a083c32dc59d0b41100635d801b00c210044498891096e166c2c08b031756019c5ba44018cb61004483820f0b3e16862c08baa8803100440187c70b42083c3db8af71212015c299884d05c204e40348b568d4b025c35d83730b5a225c488890b1232083c2cd852d197a2bdc03480570daa2d5a2d5c37301a216b4339801b00c2023c37986a5112e24442d589148d4b034437986bb06e616b4339801b00c2023c352826105a21afc17282e90c561adc37389130b56245a373c6730dce213c107859f0e83015c57b46e78b42083c2d58b3b053e230235bc899112a224c441859b1b961aae29987fd1af91a9614784b7062116ae107859d0a662ea457b855b00ae2e841d08069108e04e45ab41b18ab206c2068c0d105d602fc35582f105ee006c030808f0a9216ac4438897056222122d5c6730b56015c57b859d1222234415888be8b57214c42282b11085046e59a8ba115e62e6c08186b7107d034631c808f06e60ca419280d100fa1aec08d86e90dce1a942cb85ab0d460614293852b0aaa153c63686c10e82083c44a88910b022f144c885d88e8301f435d832906460c9c3dd85df173e18143ec85810c0e1fb432089088d830e841d188da8d4b034403e811b0dd21a9435c8d170bda1d0436083a3111d1d063398319110a1b14147821110e60adc67388828d4b034403e811b0dd21a94360888f07460a3c04786c5042221cc1888c1f19ea374444182b711091b160478a868d8319cc18c46b783ce077c5794319803601840478015041e1acc47f859d17422bdc034805716ae0c6442546b3841e0e8c5d081e715e519ce19483251e29046e2a4811b011e296c543801b00c2191e0348a148c270614304c5550a4d15261078f4c8a1f083c446411b81a201f425b808f00360184068807d02360dcc19286fd0a3616ac542807d0dfa146c10d808f06e615240d8858d0bde143c2e38baa8bdf1f8c5d34549864600542ae8dfd00a2307c1a88cf50a7f228416088c6823701f41b98325172a2bcc08d86fd0a3616ac5d081e71126143c5ce855915f222442c08b9e823712dc03e40d180360184047889701a202fc08d8549017e225c1078373096e1bf428d85ab0a7e24422a4c3a3096e240a08dc8d5041e023c360885314b604b409888250236240a068c897041e006c030808f051e0344374890307462bcc02b88530622005418cc133009d03461478897041e006c030808f06e60b2418c80d1122a146c5ee85ab122216342f7853f8b3a2e82068c2c9112e083c31f8f2b027213a44298c4d00ae230c0688ae28a2709e43ba8e1689e30c9c19280b507e5136e30a8609115911de00a8cc9009d10062d08dda87ef0fdc096812f11990fde40b8131103d0c2e00d82e905ce26ec42a8d91113107ee0fd818a85c701844dd8d52848f2e2c26b8b9e842b042454141899216233c16088a8817f085403e88d4812f01f404b8918811f023c1948325017e14ac5f28189048e14ac16e82230a6605c447042dd864a37ea123c189064a0ca404780bf0a562f940d88dfb0a56088c296817111b9088e0b888de83630dcc19483230446187c0b381b084370e8c47f4189864a0ca404780bf0a562f941b9832302e2310446f85330a5a238446e81890c3e086c0d8418991be0dcc19185ab061622220b8c323064a0d8205fc08f040a02fc0b8819f03360624060822104360b7412383730646160446a889707ee16ac1858910848f019435d83730b1a242c46788910802165c2d5851b0aaa091c48482e311b910061948323064a14a4483830b8b3a2a8216ec08f017e0624060821b044205c40cd819f040a0b741b9890b11aa225c26b83f70b5624442ce8a7e85bb02fc0c480c102e2023c110858100fa233c32786f517de0b720c4c08f02e2066c1b980bf0b1a0814191801500a2088410d830b03122a7a185c3730b1a242c46a889707ee16ac185891087ef085435d8329064a146c2948555122a165c471860b05c709fc16dc3a11b1d06261b980bf0b1a0054028808f04360884027817100fa0b6c2d585ad0a3615545f786fd03120b04158889d116a22f41f1832d116d06260c488c685b7023c00a80510442086c1b980bf0b1a0b6c0b8819b06520c9429482e311a20c2e2ce8ad685c70c94194808f02e2066c294801500a2088410d8373017e163416d807d0d76006c030820505aa) (ReplayFast.packedGroup 6 0x34e43588e130a0901ee03d8217018201ec29a8097056e034404783730036217429782e500f9025e10b885a80fb2fbc150805f0a0a326c0c5407b80f6055412383190a56030c060808f00fa21bc42d886d09b61b3c13c86430fe21fcc3ed8709012e0b1c15b823d105621741728cc9101e02dc09082a1107902de1948323017a219405b85e10afe14246dc8629054a218c6e4883c816f0e841d1886107fa219a04bc0c104aa01f60618097122a22b403e82c111a501f606180970632091c2a088e10a9a243c047837300fa245c2d4859b152101f60618097122a01f4374890107461b1204bc541048e0c6429580c3011e0ca41928283012e0b240a084db1cc21fa43f887ff0e8e09440c9817b02fe09d405b86e9019e2a1c5f6821a816f05e41238319018603040478373016e15342d481fb033109d619483250dea11542a68bed111109462a0814104ea0ae4128840888ab234416088aa84a30c6429582830186091c2a080970282136c73087f10e8e064c15c82750fd21ffc16480c10dd2105c05bc25102f20c9447280b708a9102620b853e85730c6429580c3048e150404b814109b639843f88747050620642a68b5b104109d618c808f0186091c2a0809705921bf437982eb04ea368c40f4275811e11da0a0c319048e150404b82830a5622bc47189930a9a1fc4488874716b5025e29586bb00fa22bc471860f0a9a24440bf8c5280f7091c18c852b01860304047809710de22bc48a854111c61534488817f1d9a1d0c3a4875b0fea35f435d8f1d1e560c5c0a084e900f6209204bc3190a56030c060807d09b61aec23c807d0d76025c18c852b01860304047827510da35f416382b704aa1fc43f5882b10ba1f6c3ad82e50bc2374c66483a10746203c430886700fe102443142758186136c04b82470632150415c827500fa1aec29588e10a9a243c0bf81910e921f7c2ed82b70b3623045f78916857301f435d852b1e09025e06080c3063214ac04b82b90a83023c293c323064a30ca15aca8506a22a1a04bc097056a136c163847990b63c1445642b590de22bc48a860f1e09025e35d8679012e0ad445742b98186023c15c82c908f23ca215cc3190a56030c06086bb0a4e156c00a80c3009e150415c455b90c2238c47084db1e09150604789b7048e0c8c3dd83190036277c2a68a910a82062c0fd805f04b634e22a0c3190a56030c060808f0036018450a81e710b2225c44a81991d21149e0478a6e8633030418c85268a6b030410b886e8a5f085c10788588a5b085c4154527811e2a3429380c30a8614b2293c0c1018621b42a385268a5b0304293c1711e650ad615a8bef0c31095612a886e8a033c6478b44df8182023c0b8853515190ae637a8bef05723c2223cc2c9017e320c79543bd86520c8c1de40c386520c8c123861f01860ef62838c150a01030e04782470c3e18dc194832706460ef406144018d822a1a1dec0c1011e034472180970c9e0c6610b81d281871eec302864f018602fa144c58110dd091e060801f002a05cc1b9858d063106c655c816580d6288a09cc373002a006c00e83251936272c2d440d1842e086442f40c1811e03440c1813902ca03040d8824705ce3cbc0b38581003622a415b88bd05421412123c0c102ca04e412385850779091e0d881650272059c12341fb803607ea0d8c1650afe0c62060c16501a2060c04782890da203020c4c329064611e2060c373065203040b4862b1de50596047813906e605942c681b10312137c068807d0dea0bd42c884bb064e354c351840089bf08c411982b887c30ca4193823107c1100663d8ae6877b21dc160887482cb059418cc08f03b23cba15cc5411e1906260b287a101a105960b281671e5d059609c807d077a12ec15c83730b1a05540688183011e100479781650312146c14b8c6f063207e20c4c07d06520c9437a8bed029e062225dc6370c721bd2200c323031604245dd8bb50b8a0cca1dec3730b1a03440c1808f06460a3c1de8e79021227e418c43bd851e0dcc2c680d10306023c6f78c7906332814191801b00be042464a8b9116ba2ed215cc0d1011e0ae41738476857304e403e82b90c9e006c1b9858d140a034415c8637052a017c0c1808f03f23d040c542b986e61634502813900fa03440c1808f00361bd431c82f5052a14120c4c1890c2201f435d82b911a2234c44f8be912da38e215cc91d05720b0445642b98c2201f435d864305821fc445587b117d1091e06081650b0206220a7cf470a5a14cc4844139829e0c9419480d1048e2fb4488813904322354173821110fe060c047837306460ae448a853306c21e842ad815502ca163448588af1aaa12ec30587f10f620ef426f42b986460c942ae8360829f0c9419480d1048e2fb409c821911aa084443f808f11c6390c19183251882053c3d0424781a204e410c88d505ce0dcc15c8183011e0ca419183250b52149c200854f11c616341d08a9703060ef209cc2b901a2060c0478373027216a420082468273023c09c824791c60e845434139864a0ca40688bed1222023c19187bb06e60ae46f785970b4214ac2ad855d0b1a242c48a860b02721aec29788d50dd2240c1d18b9f048e363c0608b7904f20c62297c27f094e1fa43e1852f04a2337c0968127104a0a54429413985ea0b2479583fd02711686192832901a2)) (q (ReplayFast.packedGroup 6 0x1fc43a38283031a0ed419483250c46189c47e8561114e057430d823f0412207c040888f10660b9c5e085531991043e36186d91209033e3068545031a1b940fe8f3f0592188c31386bd0db223f4453815d14f6050c06740c5814a025c10b899d031a0ed403d801b12020e8c06286e505d607f46e08f3f0c46189c35e840f121222b40ae8a7b16f2050c3f7889515de015c4288e09021d031605289010746025c10b899d031a01ec1948327122e1b2416481370c7604e429580c502d6301c2b3413986520c9409c8522818b025c10b8323133a029448089170d920b2403d818d074604dc31d89dd076a0ca400a8327003a14ac2a6890902d6181434386270d7a22b40ae8b79170a2e045bf830f060a160c1dc8b4b10fa2c440948f2d01362144062811282d70ca419286590cce0b84460889505be395209bc9170646267403d8373065216a4280890f0b362e845058bd913ba158431181ad0a11029604b8217133a01ec376861d0e0e0b2479f852b026e05ac36483a3122605fc0b888e50806106c47d8827025e02920b8c3730b52025c10b80150a4e2aec2da8d73157105ae1b98217133a187479f86ed0e0e04dc2d4863706520c9c30286670cb2241447f88bb0b3608b40b585570d822aea0b5c8ff0e0e06342b188fd0806185c29883a511e904de03282c9076a0c945e3855110f61b243eb88da812f005404b86bb026e05ac0b8858b1e8505ae35d816b031218fc03d81fd002a01441068d1d03ae120a0c4c63f00f607f4110821f11023a1479181af0d8623120b5c01502e219cc03d81fd051e005400d89b506260c5c03082e902d6310c2418ca919561a420b5c90f122e2254428859b041e1d0209bc097026e21c40b5886705d61aec03d86d910da0a4c30e8f3f133a0814189416b80f604dc4388bf1107a199443280a705d6025c35d8dc108d605ac0e9852b082e1054407886d050a1e620b5c07b026e21c417580970d763704330806510c20cb42528c5d10d104de04b86bb00ca01ec19286c910ce1b0c436870707fe1054432886107420cb45528869067e152c435409780f60b2437286ef0dda05ac295813710e2219c43683a31e0e1fcc3da8097023e128c05fc0bf08e220f204bc07b05921bbc0b5813710ce14ac1d186e510e20dcc04b85a910d6166c55d409785921bbc43386ed10da3c1c3f887db07461b944388329064a025c10285df0b2e167c5e08858812f0b24377886707461b944388329064a025c5e088590a5e167c5d0409785921bbc43386ed10da3c1c3f887db07461b941da8373002a00742cb858b0b5a177c108885718be33f41488097101e026c097807f161504de03d82c90dde1bb43728373051e06240c581850ce615542c585ad0622006c0fc805f1b4a04dc278842483170b240c4828f00f61bbc37686e5076a0dcc1b880150b52062c08f830703260804027805108ee34e43b38485043606940ec826d04c6277210dc3b50a560c9c192815502ce10841f9809f043622b4239882284373c1c3f487c3043622a445587b71105086e13c84731022209c410859f0bcd064e00d805f1b4a04dc2788dc4831701ec16486e506e616a40c481930315069e4ee81d88327006c171418b80f60b2437283730b52062414786ef0dda0ed41b88015064e0c9402780511a72317c682876713ae1214134815502ce30541f9842105de01e408d88fd1202229c305851282370c94193807b0dca0dc4377848504d20fcc1d1811b0616143c0d8846d0b722f4a0c4c01502e30884028416b80f60b2437786ed0dca00540b5830f060a05c4682805082e30c9419481390a4621c4433850110d6166c1d18bd882d701ec16486ed0dca05ac18681d3064a0ca409c8523059205c40a7818903162e742d38bd6831713542f7418980f615fc0c48a0313b906261368c15034d05c60b8807a82d70c94194807b0dca04e429186ed02d6053c0b8c623077905ae00d8aeb13760c4414781d281870a0c0bf85391df2064a05fc46b08da13c443240b786460c941b089f6811f01b452e407d821206c203dc07d017e02dc047807b0dfa193c0b8840080f701f405f80b700f6023c0b586f5051a193c0618139150e1f8c547416b816e023c03e80bf096e062403c807b095612c40b584bb06e6006c5f7818b151e163406183e104ba096c12c86a3022e07ec02f811b0333191c52d418b817e1aec544867d11aa2094461812d05a631120c4c07d017e12ac25884b7016e023c19185411506296c5448a8b1afe28b20b5c07d017e02dc03d808f002a05ac25b84b115e905ae05f837106460c9437e864f0836104c62086c111b6357c47188d908922e620a0c16b03110306464812b106102f640d812d119101f603e807b050e02dc11880c1011e0ca4192831104ce1afc2c5862b0c4214a42b084de80fb3cbc03d82871b06030403d807d050e02dc0478015009e307c09f82450d62092405e8155081e181c6d180cf92023784447407d802a013c03e805081870dcc595858c80fb023c03d828705ce0c4409f89b5016e0ca41928c1f0d621bcc03e8bed09bd02f61b9858d016e0304047886910ce0a241d18b9e816f01ec060808f06e6006c0688535050e085c108852f10ae0b9c6c1858d10d2309c144885d057a14b469c805f036101f603d82871b06023c17383110182005400d804f183e) (ReplayFast.packedGroup 6 0x204048889f00f6005402880b711ae04dc46982790cc2352446788cd0afe0e8c06782c90a76129c0bc87f104c21f6c35c85970bb104de330861d1a2502de04080910d2e04dc16486fb0102193c05b413180f61a4435d80810d26187470b88d2817f197c16f86971c9a1a7c05f8844823730b403d40918122229c08d82ab1175046e08d82c9032601ec040866702b6334208dc07b002a0c8c35d8691014235cc0b840918dbe04c403d82c9032602443308693023609cc0ad82ab00f60054028804f0592064c33086930c0e352428586e10262086446088b7117a0e8c4a9853b19be1fcc6c782d50f6a165c44284a308d634620adc08105e233a208dc07b02b60b5c16988411a8a2272048c07b012206342f686590cce030c0d2891d035e08243f487ff02360aac458869f1c9a11ac236884109e2229208dc8c50d3e11ac238846d0236210a0d2c20100f602440c6866701861964098808106e608340d2820501a2146c0c185a903f5069613980c302620ca4192830105561dc446287ff034a1a72106c81303160864728420180f602440c686670186196409882011026220c0c5827d191234ea100c2730556080464488c5167e2212104c6451c2e1924305852b077a22a2100cd3b11060aac442418d8592064c0c641fd830607ea0d7c8ad03230aac46040918592064c0488190832700541918d7302e205e2048c07b002a013c04882c90262020419483250cb2199c06186fb032609cc1558219118a0c043b887ff167e1a7444281a58b2e166c5e088be832704c445188b10432062440188090f3a1c2c180824f1bf2101c4524191859206360408cd0831722c40c4c329064a2cfc34e88830b2e166c5e088aa82ff0c9c19286b91b7609a442283f31cca232a050c08100f604dc05080ce82f3020403d8d3713b905c610c87ba82b701ec311861d0c4e22a4456821919bd056614f8b348287183445140c385b20b4c46240938126030a052c2d90fd21fd43ff870b0d3e0c0410980a48277020409d80cf8d9a033c466413b8d76020403d861d186204de36986dd119904be2cb859b1782234208dc4f1117102fe23584f1017d043e31f86d901023c6c46640cf8db2234a062c6370c721b1a05fc8cb08da235a052c0bf10e1028630e8f3e81030054027807b0142033c05280cf018a028403d808111d2117c7888690819f033c062807b01021aec37286ef0dda0c1448288e91202391c4538e170fd21ffc08782a91175043e32f82b3167e1c6443c40cf818a028403d80810cea0c8c18b86bb0dca1bbc376890511d224047238625018602444538079103e385c30787e90fe6144c3ff8709017604844258d451a7222ec12f828f0cbe0b7c15988670d3a05740ad859904ae277410b8a8f0a4e1f3c54140918122043a062c0a100f60054028814300f2304c0628e47183a189409b8e850236033c097411b80f604ec36482c901420054028801b051e08846828c5f1a7209ac13089bb0b16277408d413b80f602840a18c13018a189409b8c1d025d04de3728c30825f094c41340cf80f61b2416486ed0d920e8c09b88030fb204ec06787f30e1204bc42e80bf1c4d04be1d186c906520c9410b85450bbe165c2cd859f02b204bc3a24159969e02ec10e88108277056441141378fda1c8c0678823025e02ea067ce171cbe216a062c01500a2028403d8081018a033c35d86ed11de0e8c09d82e9026e341440188630fda397a09dc69709120dc409d414389120284040807b06e2316408788a3018a1a5c06786bb0dda23bc1d18e170fd21ffc09b813b90921214094847116c504de6a288b71c4e11ac23684f111cd0316050807b010223cc37282c91e221b6471788ee814301ec0408015027e04ec0998c1f1952043c474881b018a3164451827710920284474837106461a5c2428471019e1aec1cf83a317622f245a28f031641043e31280c2819f1b2416440c5810201ec06282311c8e189c79f88f2818b01ec099813b023e020406286bb0dca1bb445880cf0e3e245a062c07b0102031445188b10cc23192062c2c9026604ec08f807b01020e8c36c80c50e52033c3308c651036212405082771c1d033e4798855104e189406180a104ee312a062c133027e047c040807b06e21ee4062848511e6245c42a83f911f611bc55a40c58cc20bac6e08c6508d623bc250861d08861a3a061c323064e117c1ed4081802a0204027807b0dde04fc052cf110f91025e19483270a02103c31d81390c4630ea040c097042e01ec4ce80a5018a1514141860d019e043c0ca807b012e085c191899d014a031406780810272043c306832902aa395c72782170186241c0ae88aa8103025c062860d00f6085c191899d014a033c0878b370fe21f6c2a2832901020e8c2f0857f026e055424b80a500f6025c0628545042e2674067810f0c1a02041d1818d0506363c2cb8329064a1584294817918a504de10b85450c1a3c12040c097018a183403d82170646267405280cf021e2cdc3f887db0e8e1fa43ff82830a8a06341948905010204dc0a1817111fe05fc2cd81910cda176a0b8c329064e0c9431d8e3117821814360888f0cb20b820a1c3730b2e16a42ef854d0d8104de1948327064a36ac2b086050cb2199c59f88bb111e0b7c72e8bc08103025c062860d00f6085c4ce80a5019e043c59b87eb0eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3e5870b0eb20c0403481e8812700f403d86e30dd6245c00f859b0122086435d8329064e08c431380931182199c302809f84d60a8a049c2d90cbe1a74404870b015209ec4368767055a21f200fc091007a01ec37186eb0d760ca4192801f122e243c10c82d9027214ac04f86590cce05ac46083a105562384456855510da09ec04980a986020abc0968837191a208a04fc03d00f61bac00f890f0c760ca4193809f115a08c43138604813f00f403d86eb003e243c31d809106520c9c15588c104661814698801f007a01ec37586231212024410c890f0dc6245c04083730b5a2254339859f0d7a089c436815d16f9024e3b887ff1ca61a7471f8894803f024401e807b0dc61aec04980ad013e02a405e80c1003e22c442d82d9018a22a47318cdf0fd2049c3ff88410316351432f889c818b024401e807b0dc622c416c863b0d760ca41918327064a188c2a688a1133a0e844ee8605154a2a5c55c84b7096212ac32c838114c22acc55a83dd1009007e31d80c1017a024413f807b0d760ca419183270c1e0aac00f8623133a277430285090cce05540ca885c803f0304054801500a202f404886bb0556183c13f807b003e34c442e88bd02ba065200fc01f002a05cc31d807b01020c8c11387bb034d030605480bd007a01ec37183730ce615542a785970b5a024413f86bb00f634c405f88a91142182c16d40bf84fe183c1558d8f074222d205ec219012102a60488219007a01ec37180910c76189c19483270462181433380c304fe1aec05287e90fea1ffc38583010c76189c19483270462181433380c30cb20c94095812d024e02a46468827167e1a7471f88108153196441d880b10522cfc14580a90bea20b205dc3e3081a202a05bc08100f6030464680bc814b0244050c27f0141027e049809104fe00f403d86e30d76244c10c82d9013e22ac0528cb3060102b6049809104fe00f403d86e30d7604e4489821905b2027c45580a10fea1c2c18080a5825604b441a8c8d1041028635d8648813f09fc6be87f505561c2c45f83011a8a049c4274093807a01ec371852b0a8604e41114091807a01ec375808111a6024429585330a8a16ea048c0810d7601ec01e86e311ae024437588d3013e0ca419380a10c0a199c459809310061fb400a8d7d113e3c1c46483e3009d0286040803d00f61b8c46b86eb11a61aec3118627119e227c71c87e90f861ffc04988b3014223443db8d31110d028635d8081007a01ec37588d30c4e227c31188cf1c721fac3ad86251192024437188d7013e2774191813901421af442f87e102ba186c20b8816814301ec01e86e301021aec46b86eb11a6189c44f8623119e38e43f487ff012622cc1b986731a6216b204fc2310466227c45982790c1e024c40187ed166e190c29585330b75024e32f82df06520c9459f869d025e221a048c081007a01ec37188d706e618ec6f788d10b36275201ec07b007a027c16486810d0e024c0408091119a0ca41918015064e34dc1d1860513ea025410281091952276403389e8813f1aec0328093014228142e680948127024401e808100f60dcc19486890d060b24032810f018a234c5708f35046602540688bdd0aba3cec46788c71e02319409e409181220bf44ce80a0812300f403d8329064e0b24343868101260244302409384322672048c0811a6e0b2201ec08100f600540278051007a08c43138c8d01261d9c79f83f702760b2404f819318a2030c048882711e621c413e8213060231143b980790fda1ac44a989168123027c01e823100f6189c79f801500a2013c09d82c9032631440618141191a02041fb87670122207c43388bb11fa084c056824d1365024603d801500a2013c01e862702760b2404f81930d2619641188f3f18a2030c0a08c8d01020fdc3b38093016e09f404880a5116e23ac4318e2b015902de40a880f042609ec18087710ffe3934713880d08d611b4278881c812301ec00a8051009e00f4313813b0592027c0c986930cb208c479f8c510186323404083f70ece09f40528953016e084c0568c450122230205bc13b059201ec01e801500a21d9c436864f03a502b613e8327064a084c1808c450ee61dc403c87230ffe274c3588e5b1c4e097478588f6813f04ec03d803d0462189c79f8015009e323404083f700a21d9c04988cd0236205c464885f11ae22cc14080bf10061fb439189530176234c048c0790d6100f603d801501020c8c04880b711ae18e409b809f007a35cc06782c913ba1aa413187bb03f6152201ec09f08d60204048807b002a014402780b711ae04dc46986611a9218e444f88cd0d22142c34986bb0d5223242f98e170fd21fc43f983a30f8607fc3ed87b50946127c1fb8129088e1114422847f11960e943bb83df007a04c420e88cf11a614ec2f088450646006c1a780ad071e0c543c183450a1a1edc44382951dd504c604080d1052a1522056c5df176e081403381091435027e040809100f6005402780b711ae04dc4698661113e0c9c192815b0d22142c35d88c90262385c05683f30fe6101404f870907ee371c40b41318102024400a805100f6013c05b88d70cc23524467813711a6056c348853b119a0e8c34985f30a16232435d8639113e232c09887e90fe21fcc0ff87db0e1205fc7328597108a177c0688549052a0fdc6c6881682b7) (q (ReplayFast.packedGroup 6 0x544dc40b3802a02ca0bac015180905ce00a896882e30054266416b802a388a0b4c0151939059e00a866282bb00546df415b802a18ca0a7c01506ed008600a802082832dcc5b8412d838631f2043ca5f010e04f40a0802f1ad635cc60881bb00760c8452c8a69029204b45318c1314521e6c520412d86fa0c841c5812c8283021c0a0813c818715b40e180c282871d3c0ce87f6828300ec1908a5d06f20d440a181ad14b205040b68a68828306b452c8c13145229740ea8a41047a009c0e181490f3e0504601414394c60c841c5814314d20de4096414386a2075460a8d7314b200ac5148d250efe1cf438281c3077e31f40a0c4c917f629aa043c087142104ee33e81cf027504f6043812e82770e8c65a4139934a17f2097ca1100d6296a068ceb31bfe1a046388462800f10bc00480071925021e068808714be1fbc190800f006a35cc534812f14c6304c0d680511452290452c81bb053e01c40a480250f0104be06880870fde003c6b98a6914be0df41c28321025b2f8452040d1825e308c06d80d102ea296c4d38a5f06420e14096813700c629045348d0f1c2a0df45de84eb0b9a388437b8a6d086216242588a6519ca3362096c01514c60dec52f8385064204bc0688c1114b606ec520842f0cee2f843d28a69180a04b42ea8a66825b15cc531837b09de04b45f14137802a301421c843b09f20292098ccd7036504be00a80d102ea296c4d38a5f14ba0de40848351182a15cc6028a59085206f44bb8a67013e298c0968c1514b200a40608a40825b298c4d3817509163a6c0488a64825719c415341298856122c228411b80122f82087c025047a082a068ca5b0b8a29aa067c23d018b038c10540c38e7e0efa000c717000101fe0cf8229002601fc62c896e813f00542b98c0512d2027c4f685150b1a34a47588c548183039c33b87790f4a0cc422884c91a3d02fe2b8842f053e26941ea40bd8c76365a05dc1e30fdd02de0e183be815b07546d340a99aca1e52053c1d103e6065a052c3c91c2902865df80f5066a0f5a04fc0150ae62fcc6994093802a00bc68381f301260dda04bc5f10881024e0178d630cd616b2048c43d0d52024428a8c548123337433f8d2a8117109c03d8424810f3b945354081830a153c3ae407f8c5a313a03dc62919e500060458001010d019612e8ce080af2e940738b3a807b1d8c534401f956a0d44554401d955a0d4455c401b94be0d44530401580360054295801f00ca0b24040807b06520c942e98f1f012a3cfc04b862317ca053a00dc0150a56007c032803d00f6187420a8f35190e3cfc16e81d3027214dc46f4015803e019401e8081002a006c467801d0816232419689da803b0204048801b113e08ac00a88cf003e0194164803d00f60dcc78f88d30cc22fc4317827901262114464832d118e0ff446580a70f3211ac6aa8c690d6a1fa416882f51e8231bc38688870aaa05ec42f401b802a024400f8065059200f403d86db0432025400e866117e23cfc049861d11de22b44848851065a08ac13982d711c20ff447b8635014e006c02b890f00fe2254698819080ff06042ce875680af0ca419286128037007c16486db00f600f40488015003a2fc40328219012a3cfc30e8851121222b400d805f01020ca419286bd10da057453d856117da2254113805715d9007600f82c90d96019401e80811e3e102c22540158122007c03282c9007a020403d837306520c9c1928623013e025479f8f1f0c6e102c20c8bc70c0a16a433380150d9622c415588c4802b005400e809b11ae227c464881711a201fc2cd8a3c813f01ec311808106520c8c0688219042221dc0b383528127007c01e845900f5024603d862704623cfc00f8065059200f404083251e3e102c1ff841501221b2c43d88fb11ca2f1c1d08913067e2a92048c03d003e102c0328081064a232446588c707420cb455288cf067e2f1c468401f80f600f4375801f013e189c05480bd04620244049827f06e61b8c28685a90d760ca418e8327014a0b640508301025604b405d80b70c1a190c3f487ff0b361a743508d8f0cb2197c32e839b073a18140f289e68153143419483230a563c640a781690a0d02863b987ed0122028404940a5813e0244049827f007a01ec37186bb043202a405287f50e160c04095812d1076323441340a58126007c29980a4815301ec048803d0dc60b540618d311131027e049801f012200f403d86e30d76027c458853304320aac46280ad05ae02a2056cd7d0fea1c2c15588c504fe0c0409380a99a8a215204fc07b007a027c04080d1040a0dcc371801f0a1a16a40fe8548813f024416c8093003e1aec04f80a90d56024c04882d904fe007c35d859b0a661a746be85e50fd21fd43e1870b0a220c040c0812d024e024404986bb003e14cc01e807b015a02fc20b8814815b3514698883e81530244049827f003e00f403d86e30d76227429980a90316178c32187f50e160c040938d45108102a613f880310121fb438586430602183409688a3081a204a04fc09105b2024c00f803d0d76197c155818904fe200c40487ed0e160aac180812d0a66204c321840d0285024e048803d00f61bac04988ad0322024401e807b0dd6024c45682730dc6245c16c801f0b36086428686bb06520c9c11986671a6222540c0809f0c0a188c0a78909197a) (ReplayFast.packedGroup 6 0x7b6014837902ea10a42b98499038603045224075803e05d4214833d010e01b400d89b70afe00341c28573184604dc544849901ee00c403a8a451df62a2c34b87f901fa11d2087c0bb015b305400f801b015a043c0bdc25f1435043e00d801f015a0cf42b98d7303aa00ac017858f1b8631041b08623049628cc2f48a74815b0cf42b9808700da01a40cc8a13144235cc0ea802b005e163c5068a1709920de4697877f0e7a02da00fcc15021e02b400f8dd900360cf40d48c4106c2309c0bd824f187a252a0bdc17b183e06f453d8a43145629c414f80e31e060de449680f3040106f60e4814902fe0de46008a39018a29420bfca2f018a291a0bdcc1f0afe05ec5878b77165e038c781829f042e03cc496417b983e070c0a48a8306f22a342698c03047a28b2087cc1f015a30440dd810f04dd04a617e817e821f007c056801b0afe003461180db184a00bc2b98589064204a408785d514f5043e0bd810f0baa29420bdc5d5147104a60fa8a2d14de26dc52280a11a3600d412e8da500ed02461bc809104122882048c37900d62a3453780911459007e0568c1f064205ec094803b14ea28cc0508eed003d05ee0568c1f04260c8401d806b148a29bc0508a2c815b307c00d833d1a460d84102899d03aa36c45fd8dc31d0202b4311868f0a0e0c3c6cf85ff044a33140f681ab1bce097414b813d07e6108a09ec57306ea053a056c5eb0bed0246269823d0386391200fcb79162a028459a401b982a006c6b981d517f6132401580ad0176007c04881fb1426285c506814903860de42654091803602ec048409f9e062832048c01f1435006e048801f067a15cc2bf801b001a04f403689b7142a29bc0ba809f08522a241bd849901da29140e186770f4a114433a87bf15060ad401480c080372a1c048801f143605d421481bf067a15cc4e08a6114ea292c13580df02920a7c5598e1f0e6e1d943bc817b0cea36843df84c909da138454b8161030a00a41bf8331040e36bc00d4091983e007c19e85730afe084c6f78273001a027c2ba8091145a29145448a83056a3c0a048c5731bde15fc006809f0aea02440de8a77148630bc7818a70837b00942b98def0afe003404f822102ea10a40628a47149a0d4407783b91a4a0cbc3be848b1816082c52740c5839208f401280c4812315cc6f7857f001a027c0ba8575044210a45138a35145628bc0de829f01ce19dc1a880290eca03041b5848b147e024451b4273950e06fc137ca3314ea00941394247875a110211fc0e5021f06f40874213942a062612380cf14260094506412995de2b7c11f80250251033e7768a13019e2832094caef15e62b940678ade824f01b4043401f982a00ec190833d0ae615fc00f800d00d2021c0938c1f03aa35cc0568d471b622fec6e180230442036c26484ed0cea06240948a2f14e20284523412986a20cc40948a4f146e271c55f41298efa302c3bc8bf7025229344b38a34814300940a4829f038602840388212824f007c09385750c6108de0128236824f01ac19e8069010e307c01d83210ae60d441bc8a2d14de291401380e30142271c2188a8902ba2a2a00fc03b072215fc2cb801f03aa35cc0298bfb1b8600ac06d84ed0cea092c5198a7509920814295823d03860efc39b873b0bba1c3c3b487df059a0b3c385829d05f2089411481db0ab201744ae81270db609fc180401f803e097e543806714c1007e01d83210ae6307c13b820503aa35cc0568d471b6226745fd8dc30046036c311826f031229d401d83211466007c747825e803f2d0c00f8bc884ef09dc2ba8a9684ef29d460f8a33004e2a1c0e4827284eb3bbc5cc4273847a2a1c0628a4a84df2ebc5bf8b1b046e2cf200fc4310141006e19e801f003609b63fc8a4a84d705d421d82a7138a27045258137013e0a7c0d4824f188209a61b0894a84cf03fc61c4261876e0eec3c7418583d2061212fc3b91b862fec33a84c900b501d601885731bde3bec357807509f1095e740825284ab110426283b10041094e2fc84410be2141a128c58d012f059c04b868e849f093c55b41a7834e1e1c5a7424f950e063c53a424d956e09265438a9704922aca03bc4c500420ec403b4249986e29d2123c1c9142508fe0df8af2846710bc52842318aee31c2116c42f187d041e063810707d9068e257822a8337066c0d180a884570c14356422383e602f469a422186f60de454c421f8a2a15e4263421d81e629146a38a528437038c7104219838629fa0bdc2fb037e05ea10bcba3182a2dea109c70306da38b2108c025014103d624c80868143038c0388149053e1bfc39787f6809b03d4015804d136e0284541420f8d123b844fe420d9e062912105c57302ea37bc21481e9087a31ec686858c841328544bb8a1284032a244bb8a76831307a40c4868f0a2a35b20ffca1702da284a0fec16d14fd02fe07380be83f70d4450b41e9887e15ec0a741e58e5a1d3473641e38ae634a20e9c5731bde027a0d7c1df1399069e17d82ff1525044e137826b0226121a0d2c0250f3d06763458ddc832f15b40e3867d005e39f419c83b5099232041a141958cfa32b20c9cdf1194d0646504818d9c2a0f64624418b9446000c56b418982ce061205dc1d5017506166f78bff029d06060768801136105fe0e4823d0cf60b3a0bdc0df199905e61ab8d26802b))) (q (q (ReplayFast.packedGroup 6 0xdfc4034125804e0492098c1c30f2d047618f878c821f0d7436b40d9838a3302065c1c51a1102c60438b5e815b18e43358605075a0ea4211401f803e02b4058849b16c503061338e2915d102ee22b84f70139007e00f836316d502c624a848d16c102b624e8b7309222db2032c065157902766ac8d8504e1006e60a801a812f02c4010409197de0bb4613406580ca2b5203bc2f705e616b2025c04b12aa0b0c4be82b312fd01961ab8aa280c3262c4c784c30d9e2632025c2f9057e255200fcbdf0281006e00f801b154a15cc03080650096146462a8c6f012205aa025c01f00c2019412781a902e6356c5258ab5150e012c50d8103025630f449a81dd129231fc179811d1da1012e00f8a7500c2019454381c91496093c0d481731ab604ac61e89470096248c06f80e314c2307c519404b81e6010c02581f500be07b405980b51bea054a032c205133a01da030c06100ca0272048c26312c1019603085190ae631bc6f78205133a0112030c01f00c22acc53a8d5b00ca06a41278a870392292c073826f143604ac61e892301e2097a032cd23003e018450d8ab7156629d454b84d300ca093c54381c9149630f407381dd01b20582032c01f1382356c0ea8bfb012e095a030c0bb00c2007c53a814901762a1c0e48ab715662a5c1248bf909a60d3c6f487370e7a2ad45fb877f181e28cc60f826d14c101861e880430ea6007c12781a900ca386c0c280f719fe0182032c043005e356c1ac813080c3069c18b8924803f007c030857f001a074a030c061003629cc030801f003601940d48aab150a063c030801b137a007c2bf800d02ea04dc524812b18820a7c134406582e636c405d81d51b8604545548a491432040c0604061803e05cc2bf800d0ae6356c21c806100ca37bc0b881e280c3018453d857f001a007c03b85d514dd018600f8061012201ac60981888123007c2bf800d00ee018454680ad06ae304c04840ad8afe003403b8a8300c700bc6b740618afe003403b8d5b0852010c75380ad182601840ed80cb00c6043c1ab817e821f304c0de4063887210ec03140cb948a28b414f81490386038c3d181b2815b29445468c13018a28e2031c02f09f2308c031833a80ef356c0b9857303aa370c6f783af15c2147c610401f8036007c539857f001a01dc04b809d003e29ec2bf800d00ee025c0c280ac80ef356c00f857f001a26bc03b85190196019203bcd5b003e01dc509806b14de348c0ea825717f501de00f8a7714f2122c2bf800d008602ec537806d00be296407c8077183e290c0178a2b0fce29c2065cc55013a07545fd8dc303e21b9472c409d813a356c021821680e70ed41ac8e7c80cb15cc28c8c20803f15fc006801b00ca01cc00f8097143201ac542401f803e2a9c50c8aa906f601ac034842b09162a1404381d51a46351c60f8a9501b6201c51840c19492070c61685bc812f15cc0a781e903aa37bc06040738176019400d8aa7150a01b40438c1f146208fc52440658afe00342b9820700ca01cc04e812f183e16c410481991bf901ce6ad8065087a07a4103857f001a010c75381f7042e07d43e0847d1c1638043028e69069e06a42bf800d021e01cc04b4099953a29447818a3880e70f4c03982710c9a090c06584210536273c04c409d9ab615cc04e8519042e31bc02381f8819f2c14544406580ca081c6ad8201019e0d641e88e7d076a2b7403a806b031101d65448a2d148a285403a8a8a840314641ae8c55068e19ac12340cf80ca081c6fe812f183e00a4048813d00d607240674199812204f41ab806b144104be0cc806d025d043e1108a9915820d5c10040658afe0034032802f00ee08ea032c24d1cde081c0328e8d012e04f40c78e05047e294204bc1bd1506083451640659cde356c12b857304a239bc6ad82571d4e010c2bf800d021e36d402582530086356c73782571b42059c22083ad021e0ea4771834f049a1a141258db50096008c10381a9003607b423480ab00ca025c48d892504fa082a04bc221040e2c5c10085d501da025a105c927123624842c9892880ef3a9c0218d5b183e346c0fa825d00ed04f654183571519030609e8212812f356c021821704ae3a9c214857f001a15cc105858d1b6a012c0b38097037611041d68e0b069e0304129c4671a3503065448a41169a123c1bd80c0849b307c015823b808607d43e081ed098a02ca10bc51918aa0d34335847a8427163c62e8ea8830b15cc3548c550a3e0614342858d0c3e3b0a105c0431ab615cc12b810f04a1081e6ad857f001a15cc0ea8def0b1e3aa431181670d1e04f40288c11001e110412983ad1d9105ae2b98def029e05ac11d81e2808b35dc0228206841338641ac800f1c95081e6ac8be70caa26620f6c52100bd04c61a4845707de01da087c5731c1a095c2c6867f04aa11041d68ed080b70ee402d40ad8baa3bf203ac071192d007e1c3838b15f5006e60a801b067a01d4087801f04d60cf4620824c803f043c03a833d04d601d460881bb1846036c0568175085229d40a4801f00c2017c0ed80f9149630f4098401f80ea15cc19e801b003e02b4087824f14c227144e08c23035200fc52580f7187a00c427389e31d5a045c55a8c2701fa24d203ac0ad003e006c19e808700da043c5378a8d06aa01d454183791a5e1de45fb81ed151205cc52287f91515) (ReplayFast.packedGroup 6 0x2f43f287ef1cea00fc08b8ee905ee01dc11385af0af615e4040818c800300043a7416983ea2f5476c86fc82cf0c8405040c182ce142c6158e14811703040b9404586b213dc28c83a718de011203ac3590ebe39f427b808b0c52328c03a816186b239f43af8ca103d20f02056c0ad07120dec52380bb153e30540048a7082770d3c0878e0a801310bc2b88ed503861c140048760821f010c1f783eb03d903de0ea8d7300a600ac07b40ad815a2a8450b801b07162a7c05d8a4681a301a452e40cf86ba13da060c29f083d02ee0e3811a815b2a8400d8a9f1c6a2a54190838502d6291a023c35d1aea0fac02384ad0c9e323c11580cc811b02340104097869238cc04b408f82ea3362003c57103be001c720407d853e380a03dc0711c8101861bf80be80af2bcc0818b34806701f4547805700c2023c019805f9922171c2344033811e02b4030805700fa2a4c02f8033025d017e1be83871846036c0438a891d7610ac19085c7151a0d7c73e83b519f2361c3d2403380be0d64019807a80c301f410a807d00ae04bc5c5810902f5015e03e8a93015a018402b802f0301015e5438057017501d62fc8cda80af00bc1ac8e7d0ebe0f3c02b83b507a2110c067807481772a1c245842b06fa308c33e80db08a21e942e38d0f12b22e5c59c856d07190186056807d1526018405d8cbf171902ee0608a87133a02ec0c0802d021d02ee25b834f136e04f454480f301a205a424185b708ce02ec5484061815a01f454980c100c22a1a04ec7c108ce3252030c48b00c237f43e08b3301f2039c0b087ab0f4a1c145fb8dec80c3267409d844315260d3c4db813d0fa6018432784b7013a146422b855f193e36e41e686f8818303040bc802d030332a45444179950e30cc1c3813b17120c840b58b328277056460f8a2c81832a1c619899d0182043c4f98b8d01e637f42338d1b0665043e0b68a6e81830e1c0608b77039e046c59940c1986629bc09d80e71489023e543807d821e030403e808f01822a5c087c109021e06c2068c64f06ba0342087c5cf021d05a61ae864f0aca1f846f985171d650546044876d0599043e084817b00fb32fc03e40d181a2139428b855e80930994131804902d101f6060810f153e01f4087c5cf01822a5c08482750212286c056838102120c7c0c0409d8a3205441ae80610c9e043c0bc84570abe068427a809c83030e54215856d038236040ee87111926001402e81031dd9056622d87a91a49031e2b6844c81832d4c06389830181049e6128126826f2ac452b832102d504565538a4d06423b1a063c5cf018100ce1ac803306720cdc27f805681832ae45a989be80af3a9c11a8056815f2e0411e8b1e811717c467740578086382c49580af07ea0fec25e80570115017e017823500bd027625b84f70c0a027464f86a70df502b65458acb0b9e2ad203dc75f1cfa24ac25e8ca280c30d7406383ef191d017e1ad8e7d0ebe010c1a585171c1601ec1fd84f30a3a1f7468a805782ce0fd43798669015a053a00fc01b00be007c02b8bd30b862e6a02bc05f003606ca00fc01f00be006c03081d51b662b3460a8a4f146e04c453c401f80be015c35d801b003e018455a852503aa2a6c5668abf018203840758b0881830e247518137146d018602b8a6500bf017c0ca818100c2125400d80c10376075c08a86990726170c59a815901be03f476981e50f5d04565d08b49170e03146098b268183125400d8db315761a641c985c3166a358458a40618302065424a805f00ae1aec00d82ff03aa36cc55d86990726030400181ad1ae6003c0308b1d1ac22d02060c1d51b66006c65d80c1022a061427e8939123e11742c889430cde0aec49e4185818204540c283c3127d06160608115128106060ca849500be015c35d801b09720bfc0c08317030a19ec4c38c6903de26220c2cbcd0b862e620c0c1e3032a017c02b86bb0972125400d81d503022f3434c818f035a070c5c0418183aa1aec00d84fd063e12541bf842b01da19ec66387a503021a641c989950e0215a40c2858e830319ec17f801b035a35cc5c3802b03862c9c11e818083c7017c54b419580ae017c530418f89fa25c202fc5d700bd01866e687c103da07ac708825d016a2f0c1148e0b0aaa06aa02fc19500ae006c2e08a9109221aec00d81e303aa36cc27e8d7300a6003c0c7845d0b2a017c708822917ba01820c7c1d5035a170451e8a7f043208f40c741e380361aec2e081db1d3106660ed8a6a832b015c00d85c1032a2a442e08387092206641d08ac51ae635fc0158a3c83332dbc0ea8d7300a600ac06d81991619076e0348a24831f1aec27e818f12b5015e02b8ab50036015c0d9c5c11599015e02b85c30366076c6d88a8683b7076c0d9805715660dfc60f8ef1198e359c3d241db952e06ce2e0805780ae006c0d981d3983e06f652a80c5147906ce60a8a7e80af006c55d801b00ae36c4548405780362a841bc81bd174a307c59d805703662c620dec38709222b1460f8d4703aa10ac51e80db026d06ce14f87bd1bbe331a0d3c0710d3506662158136832b1704550418f848a392414383aa83130e5c0a4857103ce070c649418582ce31720bcc3e9068d05d62558ce4812319bc04841738706065208dc383023505ae1c18be082c30e0c116415386f205e203dc63d00f5050621e83b2826f)) (q (ReplayFast.packedGroup 6 0x8a409f8964809b00244ce8017010202f4022c10b008a01341ab83510b6e01f452a8a511ce2292203ec3990175013633e832b183e01341c580bb144e071c0b6856d004e0ee452185c70f9e074404c84c900fd013604f8a0e808b042c1bc831f1446294c1c5842f01ce01341ab804500fa3a2c51d404d94a6039c7818a3b01e20a7c2568ccb0542013203ecad7003a39c45684045803a032456840098102005c4ce8009182a307c00d8045158a2afc5268a351d3e29da022cd73001e0cac6a38c1501b6307c0ea801b06f23a8c0228367019a295403e8a3c819b0e2400f8104808b0c3c6cf82250306011471e820303560bd43954045896e0c3c69b8ea5019a011470e4009810235cc0078da50046351c06d8c15183e006c08f8017063e26740048ac5149a287451a8a7700e208f40f380a10292070c3a58039006e1c5439b87790106057c0a98724801335cc0078c1500360de4081834f06a2305c7508aaf1492002453941039ae6003c6d28c15183e075400d81070206043c52a8f031479043e1bc83890b82041652b80091501040e256830f1b3e34dc1128e3d030609c40d5864f034502060408a44819f040c2fd4081819e005c0408109025d02060678a5b0102304c516801b182a2a440988a6e819f020400b837906560c7c0798c131d6e32a45168a6f001e008c07180cf02122a3c50a838b020a0d3c15a813d182e35dc5458a9102063b12082c0170102304c51680f31d6e29bc6548023019e042450a8a8f01c601c44ce85b718122a443bc801517ee321454540cf847a038c038808100362a4474f8ed515161d3c4c2871712e902065228a89085e005c0408109142a0e2c5478379063e2602040c01b15220e24544801706f2020452240c9819e0322059c43701660572068c6891dba12c42c88ea91dc2118425f82308117155411440119ae600440ea80531b9a05740688ea7011613642ca845f028103462168eca816712940ce83e7194e3502047c29f038e0d9200cc4a5086e31cc2d18119003100560798c8b130a1894254843702ba329c047801480eb15b403a405f80861f0408781ed06920d340c380b2809b0e8c497404584b6097425b86530681005e00b804515122a0c612804d182a017c547404d808a2a0c0268a910036343a026c04514de005c5448a83184a296c4ce80d1151e01345168131148903460228a830afe343a04ec2c702c5018e25980f30f82041402189bb1b9a257c1ae851d0a2e32bc04e80cd08ca195400a8426808b005c0228a9900c606b46098a71145e03445508e350fde2a5401a8167148d03460d68a7101a22a6c6098a2f1d3e291a068c1c3182628bc11e8149196e057452e856901d2291c14f8071024606e2031c045142e005c54c806300362a7c0688ca9183e334c0d68023145e06ec5388a47029208f414f807101c62ff43a787510e2e1cc40448c85076a261454d4063808a285c00b8a99154203446d885b7153d011600b804500c6309404381110036324408a832100d2304c6b581330fde00d409a8a531476028453e4135864204d46f185c70142294209ac5c7147104ce328803c822b006c55585c71559044661280871922029408880551ad6348c2be815d022a000c0c58a7f14aa032c566411594e62ab452480cb155104466128087182635ac08840938cea19e40ab8a5680c72674031801b1586024c2e38ac081272a9c08a8a1d1392024a08acd6b14ee0c84034803b14c6307c52680a11469018e553838506422b146b58c231a4629dc06d8ac306fa018c50e8003183e293408a8a35157e36a405040639ad629dc19080690076298c60f8a4d034a28d2022c99d002e018c022411180d2076c5098a0d0262283a022c111008a2b0400d85c71585046e5318069143904465628d23017b16dc56140ad870e2b32054c6031951026e3118c290d19022e021817107e213ec7054019894a38da00bc0171506022c00d8a8f148a00645428385182206ec08d4019803226dc4ce81608033006c00c8a8e8117005c548838906f6291404085b7151d020660a800914dd01d6070842f038e022a01fc0ed01ce290200cc5cb0065005e221899d015a01d40bc8c11005e348c0dd8191070a04cc001818503e61f943f781f5002e006473a803f02d604440f48135017a02a40cd822705220a1c04d808109c6087a09ac38500621d746de818f02f500fe221846b007d04ce0c88385064200bc0278d231ad6110c60f81730fca1fbc1118133026a00d40608169031a04dc2e8807682e70e146918d6b02e616dc0c041919a460dec4de8aad0322021c07a81970b6e171c2e58aaf155636b455841919a462ab460881bb1492046c0858e9c831f171c03b417b95a2174456c417982f2006c0bd8385031e283c05d8a22831f05e400d817b064235ac01d8069010e307c0c6838506f619f405d8a271486030c26484d10ebe0d7c03b418d94a629f411b8a3a82f72864524838b003602ec55641799ad6348c0b98ea10b6e05ea03bc0bb14a101d6056807700e905ce1bd8ad7071205ca03ac99d02f20634022801b088630440e88074831b28941c581859a46060656b817b817629520bccd231ad60e241bd85b702e7294c0048a7c82d72b2c08d8a4e811b122c565407786b201da040c3c7032101de4958043005e35ac73e804f0f5a02343e0403f83e6) (ReplayFast.packedGroup 6 0x1ae0038a7480d3001c5a5404f800e2e02026c0071621011e0038b86808b001c4f74037800e286a012c007184a2a5a011c4d30011005e21880ce80230f2c7674009825a39cc05b40078012005c2e78006801b10f40ba40078012005c0038983000e002454f8959000e008c004801700da021c54f8c1f1476294c0388127158610bc1bd8c2301b600bc4e8800d14fa009411e80371cfa0ed4044871b0e2a1c5c3b58bf70f4e04a4671844f15b203e424480110e42358a01bc00700120d7c54f40078046002400b801b1d4200dc0368087182a307c0268047009e011400381bd14fd001e1bd8c110376002400b8069000e290a034c3210b7e08cc4a6404f8012005c026804700362a842df8a9c809b008c004801700da021c60f8c15024e05fc5384047806e15d460a801b0012005c5508a99044229c40e480bf148d00de0118009002e006c2e28aae8047002400b802302ca008c0048017040a00dc0238c25025d012e0df8006806f008c00480171dde006c00480170096002400b8205006d012e0358a24806f04bc0358c1f006d011e0048017040a37f2011c0230012005c54f80470926260a023c02300122a7c01e80168047011c00d802f12ae008a023c009002e006c2e28aa0807b0814687402386b20f440218096801300f40118009040a04242e78a22808b293453b80c5146900f603580088047008c00d800900da305453581d314fd00de506807b141d008e2e280088023023456140098102005c4ce80090046004404380690656304c0d6803d006e28645098a0d03f604c4022801b033100f618f81ad182600f42cb801b0fde1f94007803501f2013c02880db0376011c5218a73135226b45158a7d00e20a7c2b68de5070a0d44013878101a6171c09c8783029a052c3978435068a1dec2888d7904c21f12023c31f008e0e840b6404794a6028451d403d835a304c043803d00ee012c0268aaf15ae0d44023407794fe000c539404d86560754609803d010e012c06880b3003e2b6a025c00302622922008c99d002e02040048023035a304c195807700d2004400d8e35008a00dc1a784810099004603481ad18260de418f801114fe290c5098a2b071215c40218dcd1d7207ac0ad8a78802301a46098011006e06640988a0c802306b460987c105420044025813b008d012e5298a3b02622b5a008cdcd03d6010c3e081ad18260754008805303da097405580b5048a382c5e18d431dba3844025808b0d06319422e8c75084101de00b831f14822964514829f0292070c05080e300e208f403b872f028501de01487170e721dec041815f02a6028c0be872480eb04b4739806389ae02da026ca23143e032c509404583fe288a01eca3d000628c201ccd670f4a1692011c0090102005c195899d00462724526829f023603dc56181c7017a2b1471a87e5154e0a841a8816d14ee07440b7836112c5008e00480230102005c1bc831f133a03dc01c8037007a011424c8074807300e471a808701ea01344d18a53149219f42b681c706a236dc0538a42809b1f9407c87ef006a38d41bc831f085e01d414f8aad003a035c1c2872f0e621e141b783450ad21434503403986f20c7c01c8091093201542178075053e2b5c0c583890ae22ab41b787c10e6208ba022ca11148229a41c589c2807329a45358a41071202ea01bca4100d2283a011c03f14c6037c526400980120204654802319a606ec60980f319da36c4022801706f200dc1ab8039009a018c5218a2714a2135c04980c280c70e1c1bc831f08620a7c7108d8701c61cdc51584d70292027406c404d802e0d5c0408ca9001e304c0798ced1b62087400e8ad11aee013201cc37906562b2c03b84c10cea19e40ab8ace806f267400b8081001201140318ca90046334c0dd8c1301e633b46d8811f00fa00dc03f8a52806f0e1c00b8379063e10c401b816d043628aa01bc01706f20c7c53e8a3b14460a7c0a4821101c601c411e87f7007200dc60187330e5e134c39e871702be1c94041407d959605b453c40639952003c60980f319da36c43f7807d06ae0d4404c809f134629440318a48813f32a400787ef182603cc6768db10b6e013204cc9d515a6018c557407d80fa024652985b714a901f6023804d959629f451d8e9f15ad01160048081002e0de44ce80450afe32a40798015182606b4645800f0cea011c1a78351182e29cc0268a30808f16dc0fe4045801202046d88cd3195203cc4c2821d182606b40dd802319160ed451d8a7d0cea038c038823d053e0542004c0090102005c4ce8045008d01de51b8a79009b135c061404786f20c7c0238abf149a2b0c1c38431053e071c2b68e210f22036c3aa8ced0372052453b404786f20c7c75180470cfa013460f8077144e293c1dc83870916031a03bc32b06ae01dc2db807d044602640e3809081330e1c05d407789820e1c03b4091943e0e2c0b5407d815a0602026c07d009a3c0c05d8387146d01f667d807d00ff05b4521407d8b6e33ec0fe80f10656039c03e81ff1c6a088c1b08d4f063624ca03ec38b017501365138159149d011e7518acb14a6122c073829f1c06307c51d40458102002400b899d008a2724561804d06ae0d445538ac1008e39c456385b515890136004899d002e02040228ac3149a0134562829f038e05b453b81d119da171c560819f0122)))) (q (q (ReplayFast.packedGroup 6 0xcc099804d000203bc03b81a7014d004e00e8ea303110016221803b002a001473a80de800b00cc0028015001e15ac1c18079148201c4072842f000e0e5c18f80270772180438080ff0e3a1de40348089181e074411c84c9099e004c049401580f2001401d80330886005404e842f00e203ec06a8735001e056418f8e750205008e2558022800b00ec066808100ae00ec0a180330ae2079c1cb87330e621c14389805d020a001401c81b51a16040a03cc03b019901ce215837f063e15ac039403b806600ec1cb8162807700ac6b98007800e307c0a8400782a200cc02a803b02c216e402a803b02c219f4019856b07060e5c061801d01de001c05b40739ae2116a003c42b0132001c68087fb063e0c843d2811b011601cc229403b80663054035803b0186007405b80659d3e026202dc31f06fe253201dc01d020a305403580cd0066015474f8eec8047193c115400f826a0006006805b017a305400e81511ae6003c01580cd0002040c035808d1aea008c04b4001810200ec2b881e7072e040c03583b90292070c000812117e9016e6918151003b027c03f809d183e03342178033072e023c04f809501ca3c0c1a7806506120c0c187801d09ee340a00ec3b906fe0c7c6f5867b08a6016c3d284c90e0215a42b5801d03aa163a032c08f095a0ee40138f0301ca01c403c842f00660e5c1bf831f023e11ac03281450172021438a86950e2e1c745fb87010efa1e9c0ac87bd19c615a4607817708a60404264867505620adc33d81370f661e74057858d003902be235833d07d60f94773897a80cb023c04f8095095a0ee40138f03069e0394038842f00660e5c1bf832b063e047c23580f9021a1f9c67182cb0e5e1cc45fb87350e2e0dbc3d28159010a02242b784530172185411e86750cf610cc09b87b30ede13742958c4100ca3264681409f813e307c066409f801a02f404f809d011e0c7c781834f182e00d42dc8135182a0284035409f811e003404f80cd017a0e5c1bf831f013a10bc03880e51b31027e00684ad011e023405e81e106fe02742178ca50e2237dc07c8cca811f040c00680bd00b204d40af80838aea16fc04b4059801a02f41cb816e80932d4c04b4033801a02f200fc01f010612dc187864f02ae089200bc0d1017e0242001c0bd0006023200ac0eb01c1003600d8135001a005c0198015005e01547388049027e362a00bc017001b006c0068015011e032c6128c111ad6308c0578c1f02ce06ec06d80c112f2044404f80590139032e00a81b7001a023c25681931b15023e065801b011d032e0068c25002900360a88015001a110c73a83d102ca0e44046400d802a081428180870036032c00a84a5086e0f246b48ca702ba38540f4857913ca188c006860481c3038405640cb802a006c05dc081026a05446b580ca8067053c03f4017803601540b0801b0065005600a8c1f002d023e0828087013a05ac09a40178206006c00b4067811e02ea00bc017026a005403380811972021c04e80e1085e025c26783810cfa04ae04e814d0ada071c4d287d50b0d037633e80d9853e0362033c015197239c409a80870256023200bc01b002e0c7c0408135020a021c1c08395013a03842158e20802f304c00ac01b020604d400b808d0282019c04080dd002a021c095c39102dd037606e812a80cf0374033807e81bb005c06e400b8016027206ec08d0076033418f809d0142028e0d6806a803301c406e896a802f05c4066806b020604d400c8e71020a02741ca8016803304d4081806b09ae009c18f83810636025c00c8087181e1dfc39e81c50a7a05b200cc56d003203cc04e80af053e038c498401980aa020404e8019020a0e5475c405780ae028a0b8c1ad00fe04d40958e71029f172404b412b826a00ce019807e8247019c09140af8cde04ac0a7409f815e0da404f405980b202ea019c5cd0065044633c867d0221039e6a780e709a201f20b7c0bb013905ae1ca80ba8017307c066829f0862071c1ca807101c63214710873300163aba065c10500d6032c04e41698292013202bc0fb00ad059e69e824b0c5a38520b2c02b1ae6058e04e80bb026905860d8812282bf040c691807e81ff0e0407f415b896a083a008c4b1002104961dc812482b30e0c30040ff863e0e5c2b580fe82af1bec68c86fc81ff1e246c440a384ce043a02bc0ff01450006074823d000204b2003c00700ad02be00380ae82a7001c1274151800e097a0a6c0071879052e0038ef08287001c74a4141800e270209fc007138904f60038b688277001c4f04139800e2c8a09bc007094504d60038ab88267001c5c2412f800e2f42094c00716cd049e0038b248247001c5cf411b800e2e2a08cc007174104560038bca8223001c5e7410f800e2d8a082c0071569040e0038a9681eb001c5da40f1800e2ec2073c0071765037e0038b5881af001c58d40d3800e2c82068c007164d033e0038b1e819b001c51940c9800e2ca2063c0071615030e0038b14817b001c55d40b7800e2e6a05ac007169d02ce0038b60815b001c58340ab800e2d1a053c0071661028e0038b44813f001c5a1409d800e292a04cc0071669025e0038ab68127001c5b24091800e2c72046c0071549022e0038b94810f001c5594083800e2af2040c00714c101fe0038a8680fb001c5bf4077800e2e0a036c00716f1) (q (ReplayFast.packedGroup 5 0x25c267837f0cfa05b42a3878a801f000409a8037020604241bf8cfb00d6037404e400d813a000400d80bd010e0014081800d020a003c008808d071e00dc0a0810b00fe0dfc18f842f182a253403540118002386c01b400f800200dc0068105003602f4043800502060204007801100fe01ec04e40118036000c6f4834f1a4a1de43be8bf70d2a302c092809c801f00340828087000a040c1bf80cd01ee000400d80bd0ae200dc03f802b013a00fc217829f1c8206fc4d283d500de02341f580431bd20d340c38020801b0014043800d019a006c05e83930856040c1bf831f0ae20dbc3988c1f01021fe404e400d982a00140818087003602f41c9842b06fe0c7c035800d001e253403f400f8002006c05e839308d6040c01b81d50006007c2b8809d18820472006c001003602f41c9837f063e00dc006807f03aa1f0402980f901b615c4680809c801b006c05e83930856016a002c00d00fe001409a801b010602f2006c0051a4604d2005c08300fd001604380051846036c1c18105085619f40058453076a3854264812a8017308c06d87ab0f4a1c145fb800980ce0272003c5b900fd00160008141006e001473480070216000a003c005017a01fc04180490b7e02f2002c001006e39a4043801b026a0e0c09f81411b16025c002807f1b3a35ac0f98e751d1201ac04e80310eba13446de811101b1001600080371cd2006c09a8087053205ba000c033002a001c00080051515001e00380050002007464880f10066003c60981ad01a601d403b4007800a00cc0008007001d001603f81ad001e0014005800900d6135c0814009801201aa005c01d19220074007857f005e0f2419d809b1ad100160d6806b000a002c004c01d19720024066400b803a003c26480a501cd00260048032800b00742528055001618e40028112801726740058081035a007465c80cd0066004c035400b8c9e008c00e8c91086e0044252800f0afe32a40168107001a2f9c66140018002021c609800a801b03cc0a384111ba9002e007802507020c7c00580cd072a003405e80810ad63ae404e4025801611ac081800f0afe02ea005c01d001e002c1c08024803b000404340158b72003e0078001026a021c00a807f1826006606680c5013900566d88081001a02f40ea8db3019a004e0968751013a05343988018801f01ac016805100d63054007812903a2048a007c06b182a000475a8114800f16cc5644005861e1caa000c033000a0004047831f06fe004a000c059000a001c60f8001001e35ac60a80f4801f04cc691807c80030dfc18f80590066000460a8127001e052c05581a7025d00061bf831f00b2) (ReplayFast.packedGroup 4 0x31da003c007003602f2003cd2300150016002806b000e06b403f40078002001c08182050212001460a806a800f050409f800500d6001c00183c5012e006c09a80090b9201fa004c0050145001e002806b035a000c002806b027e0b1405e8007026900160018c130006055408f800500fe0bec0048ec1048a092c1438f0f013a097412c85ed1ad20a8c08b810501fa053449d4009800a01fc17d81c9019a08f40748003013a002400d81af0179002600081550212040c64881a902a607644a240058006033408f8005000208f404e814d00121f943f782a1006a226c0504009813a04c405e4005800203340aa8ec1048a3c3c04e825d04b235a408281171d3e1f9405e4001800200da001c00d026a00140818087001203340018c0f0efe1de43828bf7013a03940334003800200dc0028103001a04240438009019a04d40a084c9099e135c04b806b008202f4001810b020a0e4c0394003800202f401b8081000600e47358104801300340028087002200040068135006e00140818109027e0504043802b0012132426b806b19f6067c02081d11d56000c6788d9300bd002609a8103038e19f42b6837f001e161c04087cd01da2fdc60680088023000409a8103012e133c01b810906fe00440358ced01b619f404e842f0255004609a81030052))) (q (q (ReplayFast.packedGroup 3 0xdfc02580bf072602c4735810e80133054004400b800a0202004c0050102002400d80070002002c03e8045008e029c18f80e300e20034027837f1c821a6c036810b00ed0036053829f01c6006c0238001196e334c6d88077037601b421887a31bad002e004801b0002000c65b8db1003202dc03281188013001400d8007018e035c0688169015a013476a81c30e9e1d4439c87310012030c5fc8139001602440068061019d00360e1801b01a202b476a87510e620024061813b01e6056c2e180c88017070c00d80d1015a3b543a88731001207340004009815a0a7c000800701ae006c6a38db101b6033c1bf80170482) (ReplayFast.packedGroup 2 0x1ac00780070269003e000800f0006001c1028e670212040a007c00f020600a41a781cb18110046612800a801f001c0aa803c801b000465b8002801300240158d73183e001405a4007800e00040048c1f0206006c60a8c1b1826036c00281bf027a290403481df001a1d2c04987371a59003609e81bf0166)) (q (ReplayFast.packedGroup 1 0x304c0d6800102060e0418f80bd019a01ac005856b00c6003439b810514020272000c001000e000c002807f01520202003c00700063adc079800a800f) (ReplayFast.packedGroup 0 0x1000e002409a400180060044003807f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23910 : (runProg 6 (evenMask 217) (s23910,get4 s23910 0) p23910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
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
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h70 h77 h85 h94 h102 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s23910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1199,(R Z6608 u104 104),Z1199,Z1199⟩,(R u108 Z2256 108),(R u121 Z2943 121)⟩,⟨⟨Z478,Z4368,Z478,Z478⟩,⟨(R u27 Z1402 27),(R (R Z6805 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2429 u103 103),Z3187⟩,⟨⟨Z735,Z4664,Z735,Z735⟩,⟨Z1631,Z7168,Z1631,Z1631⟩,Z2588,Z3323⟩,⟨⟨(R u27 Z954 27),Z5690,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1911 37),(R Z7540 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u56 Z2764 56),Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4104,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1238,(R (R Z6744 u4 4) u68 68),Z1238,Z1238⟩,(R u108 Z2272 108),(R u121 Z2976 121)⟩,⟨⟨(R u27 Z518 27),Z4432,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R Z6846 u4 4) u68 68),(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,(R Z2457 u44 44),Z3236⟩,⟨⟨(R u8 Z782 8),Z5075,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7267 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2639,Z3433⟩,⟨⟨Z1030,(R (R (R Z5966 u4 4) u68 68) u77 77),Z1030,Z1030⟩,⟨(R u56 (R u8 Z2030 8) 56),(R Z7665 u104 104),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,Z2824,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4204,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1347,(R (R (R Z6764 u4 4) u68 68) u77 77),Z1347,Z1347⟩,(R Z2325 u77 77),(R Z3073 u44 44)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4504,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u30 Z1513 30),(R (R Z6870 u4 4) u68 68),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u121 Z2525 121),Z3267⟩,⟨⟨Z822,Z5297,Z822,Z822⟩,⟨Z1786,(R (R Z7362 u77 77) u104 104),Z1786,Z1786⟩,Z2662,Z3508⟩,⟨⟨(R u21 Z1099 21),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z2145 108),(R Z7775 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u56 Z2867 56),Z3780⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4276,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1383 91),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2376 u102 102),(R u121 Z3132 121)⟩,⟨⟨Z675,Z4580,Z675,Z675⟩,⟨(R u27 Z1571 27),Z7047,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2568,Z3291⟩,⟨⟨Z906,Z5443,Z906,Z906⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7462 u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R Z2695 u120 120),Z3577⟩,⟨⟨Z1158,(R Z6202 u104 104),Z1158,Z1158⟩,⟨(R Z2193 u44 44),Z7849,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u56 Z2885 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u56 Z1208 56),(R Z6622 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u108 Z2260 108),(R u57 Z2947 57)⟩,⟨⟨Z484,Z4384,Z484,Z484⟩,⟨(R u91 Z1422 91),(R (R Z6823 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2435,Z3198⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨Z1649,(R Z7183 u77 77),Z1649,Z1649⟩,Z2592,Z3337⟩,⟨⟨(R u91 Z980 91),Z5737,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),Z7643,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2784,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6749 u4 4) u68 68),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2276,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z544 91),Z4448,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z6851 u4 4) u68 68),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,Z2465,Z3245⟩,⟨⟨(R u8 Z786 8),Z5080,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7271 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2646,Z3439⟩,⟨⟨(R Z1038 u68 68),(R (R Z5973 u4 4) u68 68),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u121 Z2096 121),Z7683,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z2853 u103 103) u120 120),Z3746⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4220,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1356 u94 94),(R (R (R Z6770 u4 4) u68 68) u77 77),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2341,(R Z3077 u44 44)⟩,⟨⟨(R u108 Z604 108),Z4520,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1521 30),(R (R Z6874 u4 4) u68 68),(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2541,(R u56 Z3272 56)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5328,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1813 u103 103),(R (R Z7375 u77 77) u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2667,Z3515⟩,⟨⟨(R u30 Z1106 30),(R (R Z6008 u4 4) u68 68),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u108 Z2154 108),(R Z7803 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u56 Z2872 56),Z3789⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4292,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1388 91),(R (R Z6790 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2381 u102 102),(R u121 Z3142 121)⟩,⟨⟨(R u30 Z683 30),Z4596,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1585 91),(R Z7074 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2574,Z3300⟩,⟨⟨Z924,Z5457,Z924,Z924⟩,⟨(R u37 Z1882 37),(R Z7466 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2700,Z3602⟩,⟨⟨Z1173,(R Z6318 u104 104),Z1173,Z1173⟩,(R u108 Z2198 108),(R u57 Z2929 57),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z6733 u4 4) u68 68),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,(R u108 Z2264 108),(R u57 Z2951 57)⟩,⟨⟨Z498,Z4400,Z498,Z498⟩,⟨(R u91 Z1426 91),(R (R Z6827 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2443,(R Z3208 u94 94)⟩,⟨⟨Z770,Z4704,Z770,Z770⟩,⟨(R Z1653 u94 94),(R Z7207 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2616,Z3384⟩,⟨⟨Z1011,Z5780,Z1011,Z1011⟩,⟨(R u37 Z1971 37),Z7649,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z2803 u102 102) u120 120),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6755 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u37 Z2291 37),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z554 91),Z4468,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1504 30),(R (R Z6855 u4 4) u68 68),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u108 Z2473 108),Z3258⟩,⟨⟨(R u8 Z797 8),Z5132,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1735,(R (R Z7312 u77 77) u104 104),Z1735,Z1735⟩,Z2651,Z3446⟩,⟨⟨(R u21 Z1057 21),(R (R Z5981 u4 4) u68 68),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u121 Z2109 121),(R Z7743 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2858 u103 103),Z3756⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z4244,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1371 27),(R (R (R Z6775 u4 4) u68 68) u77 77),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2353,Z3096⟩,⟨⟨Z621,Z4536,Z621,Z621⟩,⟨Z1553,(R (R Z6878 u4 4) u68 68),Z1553,Z1553⟩,Z2554,Z3276⟩,⟨⟨(R u65 Z866 65),Z5379,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1819,Z7428,Z1819,Z1819⟩,Z2681,Z3522⟩,⟨⟨(R u70 Z1133 70),(R (R Z6020 u4 4) u68 68),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u108 Z2158 108),(R Z7809 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u56 Z2876 56),Z3814⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4312,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1393 91),(R (R Z6796 u4 4) u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2392,(R u121 Z3150 121)⟩,⟨⟨(R u70 Z708 70),Z4616,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1592 91),Z7108,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2580,Z3309⟩,⟨⟨Z932,Z5493,Z932,Z932⟩,⟨(R u101 Z1898 101),Z7478,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u37 (R u21 Z2716 21) 37),Z3614⟩,⟨⟨Z1183,Z6454,Z1183,Z1183⟩,Z2207,(R u121 Z2933 121),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z6739 u4 4) u68 68),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,(R u108 Z2268 108),(R u57 Z2955 57)⟩,⟨⟨Z508,Z4420,Z508,Z508⟩,⟨(R u91 Z1430 91),(R (R Z6842 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2450,Z3219⟩,⟨⟨(R Z774 u77 77),Z4732,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1657,Z7236,Z1657,Z1657⟩,Z2626,Z3417⟩,⟨⟨Z1019,(R (R Z5958 u4 4) u68 68),Z1019,Z1019⟩,⟨(R u56 Z2017 56),(R Z7661 u104 104),(R u56 Z2017 56),(R u56 Z2017 56)⟩,(R u56 Z2808 56),Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4184,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R (R Z6760 u4 4) u68 68),Z1307,Z1307⟩,(R u101 Z2307 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z565,Z4484,Z565,Z565⟩,⟨(R u30 Z1508 30),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R Z2485 u104 104),Z3263⟩,⟨⟨Z813,Z5221,Z813,Z813⟩,⟨(R Z1761 u102 102),(R Z7339 u77 77),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2656,Z3491⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5990 u4 4) u68 68),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2135,Z7764,Z2135,Z2135⟩,(R u56 Z2863 56),Z3764⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4260,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u91 Z1379 91),(R (R Z6779 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2367,Z3105⟩,⟨⟨(R Z643 u5 5),Z4556,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1560 27),(R (R Z6882 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2561,(R u56 Z3281 56)⟩,⟨⟨Z896,Z5433,Z896,Z896⟩,⟨(R u108 Z1846 108),(R Z7445 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2688,Z3543⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R Z6138 u104 104),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2163,(R Z7813 u104 104),Z2163,Z2163⟩,(R u56 Z2880 56),Z3828⟩⟩,⟨⟨⟨Z459,Z4344,Z459,Z459⟩,⟨(R u27 Z1398 27),(R (R Z6801 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2418,(R u30 Z3173 30)⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨Z1606,Z7135,Z1606,Z1606⟩,Z2584,(R Z3314 u120 120)⟩,⟨⟨Z936,Z5596,Z936,Z936⟩,⟨(R u37 Z1906 37),(R Z7504 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u101 Z2738 101),Z3632⟩,⟨⟨(R Z1195 u85 85),Z6560,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2252 108),(R u121 Z2939 121),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1200 u85 85),(R Z6614 u104 104),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 Z2257 108),(R u121 Z2944 121)⟩,⟨⟨Z480,Z4372,Z480,Z480⟩,⟨(R u27 Z1403 27),(R (R Z6819 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2430 u103 103),Z3192⟩,⟨⟨Z739,Z4668,Z739,Z739⟩,⟨Z1640,Z7170,Z1640,Z1640⟩,Z2589,Z3325⟩,⟨⟨(R u91 Z967 91),Z5691,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1913 37),(R Z7541 u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u56 Z2766 56),Z3644⟩⟩,⟨⟨⟨Z35,Z4112,Z35,Z35⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6745 u4 4) u68 68),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u108 Z2273 108),(R u121 Z2977 121)⟩,⟨⟨(R u27 Z520 27),Z4436,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6847 u4 4) u68 68),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R Z2460 u44 44),Z3239⟩,⟨⟨Z783,Z5076,Z783,Z783⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7268 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2641,Z3434⟩,⟨⟨Z1033,(R (R (R Z5968 u4 4) u68 68) u77 77),Z1033,Z1033⟩,⟨(R u56 (R u8 Z2031 8) 56),Z7675,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,Z2843,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4208,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1349,(R (R (R Z6765 u4 4) u68 68) u77 77),Z1349,Z1349⟩,Z2329,Z3074⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4508,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u30 Z1515 30),(R (R Z6871 u4 4) u68 68),(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R u121 Z2529 121),(R u56 Z3269 56)⟩,⟨⟨(R Z825 u72 72),Z5312,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1787,(R (R Z7371 u77 77) u104 104),Z1787,Z1787⟩,(R u56 Z2664 56),Z3509⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u108 Z2147 108),Z7788,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u56 Z2868 56),Z3784⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4280,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1384 91),(R (R Z6787 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2377 u102 102),(R u121 Z3136 121)⟩,⟨⟨(R u30 Z677 30),Z4584,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1572 27),(R Z7056 u77 77),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2570,Z3293⟩,⟨⟨Z908,Z5444,Z908,Z908⟩,⟨(R u37 Z1875 37),(R Z7463 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R Z2696 u120 120),Z3579⟩,⟨⟨(R u21 Z1161 21),(R Z6258 u77 77),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R Z2194 u44 44),(R u57 Z2915 57),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4052,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u8 Z1209 8),(R Z6624 u104 104),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u108 Z2261 108),(R u57 Z2948 57)⟩,⟨⟨Z485,Z4388,Z485,Z485⟩,⟨(R u91 Z1423 91),(R (R Z6824 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2437,Z3201⟩,⟨⟨Z759,Z4688,Z759,Z759⟩,⟨Z1650,(R Z7194 u104 104),Z1650,Z1650⟩,Z2593,Z3339⟩,⟨⟨Z985,Z5750,Z985,Z985⟩,⟨(R u37 Z1962 37),(R Z7644 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2797,Z3665⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4128,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6750 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u37 Z2278 37),(R u121 Z2981 121)⟩,⟨⟨(R u91 Z546 91),Z4452,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1501 30),(R (R Z6852 u4 4) u68 68),(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u108 Z2467 108),Z3246⟩,⟨⟨(R u8 Z791 8),Z5115,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1712,(R Z7297 u77 77),Z1712,Z1712⟩,Z2647,Z3441⟩,⟨⟨(R Z1039 u68 68),(R (R Z5974 u4 4) u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u121 Z2100 121),Z7685,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z2855 u103 103) u120 120),Z3747⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4228,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1358 u94 94),(R (R (R (R Z6771 u4 4) u68 68) u77 77) u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2348,(R u108 Z3090 108)⟩,⟨⟨(R u108 Z607 108),Z4524,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 Z1524 30),(R (R Z6875 u4 4) u68 68),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2547,(R u56 Z3273 56)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5353,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1814 u103 103),(R Z7403 u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2675,Z3517⟩,⟨⟨Z1108,(R (R Z6010 u4 4) u68 68),Z1108,Z1108⟩,⟨(R u108 Z2155 108),(R Z7805 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u56 Z2873 56),Z3792⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4296,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1389 91),(R (R Z6791 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2382,(R u121 Z3143 121)⟩,⟨⟨Z684,Z4600,Z684,Z684⟩,⟨(R u91 Z1586 91),Z7078,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2577,Z3302⟩,⟨⟨Z927,Z5462,Z927,Z927⟩,⟨(R u37 Z1883 37),(R Z7467 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u37 Z2703 37),Z3603⟩,⟨⟨Z1180,Z6362,Z1180,Z1180⟩,(R u108 Z2201 108),(R u121 Z2930 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1218 8),(R (R Z6734 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u108 Z2265 108),(R u57 Z2952 57)⟩,⟨⟨Z504,Z4404,Z504,Z504⟩,⟨(R u91 Z1427 91),(R (R Z6828 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2444,(R Z3209 u94 94)⟩,⟨⟨(R Z771 u77 77),Z4708,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1654 u94 94),Z7228,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2619,Z3386⟩,⟨⟨(R Z1014 u4 4),Z5851,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1972 37),Z7650,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2804 u102 102),Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u37 Z2294 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z555 91),Z4472,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1505 30),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R u108 Z2474 108),Z3259⟩,⟨⟨Z806,Z5151,Z806,Z806⟩,⟨Z1737,(R Z7333 u77 77),Z1737,Z1737⟩,(R u56 Z2652 56),Z3447⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z5982 u4 4) u68 68),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2112,(R Z7744 u104 104),Z2112,Z2112⟩,(R u56 Z2860 56),Z3760⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z4248,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1374 27),(R (R (R Z6776 u4 4) u68 68) u77 77),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2354,(R u108 Z3097 108)⟩,⟨⟨(R Z639 u5 5),Z4544,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1554 27),(R (R Z6879 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2557,Z3277⟩,⟨⟨(R Z878 u85 85),Z5409,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1821,Z7429,Z1821,Z1821⟩,Z2682,Z3524⟩,⟨⟨Z1134,(R (R Z6022 u4 4) u68 68),Z1134,Z1134⟩,⟨(R u108 Z2159 108),(R Z7810 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u56 Z2877 56),Z3816⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4316,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1395 27),(R (R Z6797 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2401,Z3155⟩,⟨⟨(R u70 Z712 70),Z4620,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1596 91),(R Z7110 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2581,(R Z3311 u120 120)⟩,⟨⟨Z933,Z5587,Z933,Z933⟩,⟨(R u101 Z1899 101),Z7482,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u101 Z2729 101),Z3616⟩,⟨⟨Z1184,Z6456,Z1184,Z1184⟩,Z2222,(R u121 Z2934 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1228,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1228,Z1228⟩,(R u108 Z2269 108),(R u57 Z2956 57)⟩,⟨⟨Z509,Z4423,Z509,Z509⟩,⟨Z1446,(R (R Z6843 u4 4) u68 68),Z1446,Z1446⟩,Z2451,Z3232⟩,⟨⟨Z775,Z4905,Z775,Z775⟩,⟨(R Z1658 u94 94),(R Z7249 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2627,Z3418⟩,⟨⟨Z1022,(R (R Z5961 u4 4) u68 68),Z1022,Z1022⟩,⟨(R u56 (R u8 Z2021 8) 56),(R Z7662 u104 104),(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,(R u56 Z2811 56),Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4188,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,(R (R Z6761 u4 4) u68 68),Z1321,Z1321⟩,(R u101 Z2310 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4488,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u30 Z1509 30),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u57 Z2490 57),Z3264⟩,⟨⟨Z815,Z5247,Z815,Z815⟩,⟨(R Z1763 u102 102),(R Z7341 u77 77),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u56 Z2658 56),Z3493⟩,⟨⟨Z1095,(R (R Z5994 u4 4) u68 68),Z1095,Z1095⟩,⟨Z2137,Z7766,Z2137,Z2137⟩,(R u56 Z2864 56),Z3775⟩⟩,⟨⟨⟨(R u8 Z310 8),Z4264,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u91 Z1380 91),(R (R Z6781 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2368,(R u57 Z3106 57)⟩,⟨⟨Z671,Z4564,Z671,Z671⟩,⟨(R u27 Z1564 27),(R (R Z6883 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2562,(R u56 Z3282 56)⟩,⟨⟨Z897,Z5436,Z897,Z897⟩,⟨Z1847,Z7447,Z1847,Z1847⟩,Z2689,Z3564⟩,⟨⟨Z1148,Z6150,Z1148,Z1148⟩,⟨Z2168,(R Z7815 u104 104),Z2168,Z2168⟩,(R u56 Z2881 56),Z3829⟩⟩,⟨⟨⟨Z471,Z4348,Z471,Z471⟩,⟨(R u27 Z1399 27),(R (R Z6802 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2420,(R u30 Z3174 30)⟩,⟨⟨Z726,Z4648,Z726,Z726⟩,⟨(R u30 Z1620 30),Z7140,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2585,(R Z3315 u120 120)⟩,⟨⟨(R u27 Z941 27),Z5600,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1907 37),Z7506,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u101 Z2740 101),Z3635⟩,⟨⟨(R Z1196 u85 85),Z6564,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2253 108),(R u121 Z2940 121),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3884,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1201,(R Z6618 u104 104),Z1201,Z1201⟩,(R u108 Z2258 108),(R u121 Z2945 121)⟩,⟨⟨Z481,Z4376,Z481,Z481⟩,⟨(R u27 Z1404 27),(R (R Z6820 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2432 u103 103),Z3195⟩,⟨⟨Z755,Z4672,Z755,Z755⟩,⟨Z1641,(R Z7176 u77 77),Z1641,Z1641⟩,Z2590,Z3326⟩,⟨⟨(R u91 Z971 91),Z5735,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R Z7543 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2768 56),Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6746 u4 4) u68 68),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u108 Z2274 108),(R u121 Z2978 121)⟩,⟨⟨(R u27 Z522 27),Z4440,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R (R Z6848 u4 4) u68 68) u104 104),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,(R u108 Z2462 108),Z3240⟩,⟨⟨Z784,Z5077,Z784,Z784⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7269 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2642,Z3436⟩,⟨⟨(R Z1036 u68 68),(R (R Z5970 u4 4) u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u57 Z2067 57),Z7676,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2845,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4212,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1354 u94 94),(R (R (R Z6767 u4 4) u68 68) u77 77),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2330,(R Z3075 u44 44)⟩,⟨⟨(R u108 Z595 108),Z4512,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1518 30),(R (R Z6872 u4 4) u68 68),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u121 Z2532 121),Z3270⟩,⟨⟨(R Z828 u72 72),Z5314,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1788,(R (R Z7372 u77 77) u104 104),Z1788,Z1788⟩,(R u56 Z2665 56),Z3510⟩,⟨⟨(R u21 Z1102 21),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2148,Z7794,Z2148,Z2148⟩,(R u56 Z2869 56),Z3786⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z4284,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1385 91),(R (R Z6788 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2379 u102 102),(R u121 Z3137 121)⟩,⟨⟨Z678,Z4588,Z678,Z678⟩,⟨(R u91 Z1580 91),(R (R Z7060 u77 77) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2571,Z3294⟩,⟨⟨Z920,Z5447,Z920,Z920⟩,⟨(R u37 Z1879 37),(R Z7464 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2698 u120 120),Z3598⟩,⟨⟨(R u21 Z1163 21),(R (R Z6262 u77 77) u104 104),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R Z2195 u44 44),(R u57 Z2923 57),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u56 Z1210 56),(R (R Z6731 u4 4) u68 68),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u108 Z2262 108),(R u57 Z2949 57)⟩,⟨⟨Z492,Z4392,Z492,Z492⟩,⟨(R u91 Z1424 91),(R (R Z6825 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2438,(R Z3206 u94 94)⟩,⟨⟨Z760,Z4692,Z760,Z760⟩,⟨Z1651,Z7200,Z1651,Z1651⟩,Z2594,Z3341⟩,⟨⟨Z989,Z5751,Z989,Z989⟩,⟨(R u37 Z1969 37),Z7646,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2800 u102 102) u120 120),Z3666⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4136,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6752 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2281 37),(R u121 Z2982 121)⟩,⟨⟨(R u91 Z548 91),Z4460,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1502 30),(R (R Z6853 u4 4) u68 68),(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R u108 Z2468 108),Z3247⟩,⟨⟨(R u8 Z794 8),Z5128,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1726,(R (R Z7299 u77 77) u104 104),Z1726,Z1726⟩,(R u56 Z2648 56),Z3443⟩,⟨⟨(R Z1041 u68 68),(R (R Z5975 u4 4) u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u121 Z2102 121),Z7739,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2856 u103 103) u120 120),Z3749⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z4232,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u27 Z1364 27),(R (R (R Z6773 u4 4) u68 68) u77 77),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2350,(R u108 Z3094 108)⟩,⟨⟨(R u108 Z610 108),Z4528,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1525 30),(R (R Z6876 u4 4) u68 68),(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2551,Z3274⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5366,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1817 u103 103),Z7424,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2676,Z3519⟩,⟨⟨(R u30 Z1110 30),(R (R Z6014 u4 4) u68 68),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 Z2156 108),(R Z7806 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u56 Z2874 56),Z3810⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4304,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1391 91),(R (R Z6792 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2388,(R u121 Z3144 121)⟩,⟨⟨(R u30 Z687 30),Z4604,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1590 91),Z7083,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2578,Z3303⟩,⟨⟨Z930,Z5466,Z930,Z930⟩,⟨(R u37 Z1885 37),Z7474,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u37 (R u21 Z2710 21) 37),Z3604⟩,⟨⟨Z1181,Z6366,Z1181,Z1181⟩,(R u108 Z2203 108),(R u121 Z2931 121),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4076,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 Z1219 56),(R (R Z6736 u4 4) u68 68),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u108 Z2266 108),(R u57 Z2953 57)⟩,⟨⟨Z506,Z4412,Z506,Z506⟩,⟨(R u91 Z1428 91),(R (R Z6839 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2445,(R Z3210 u94 94)⟩,⟨⟨(R Z772 u77 77),Z4724,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1655 u94 94),(R Z7230 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2621,Z3412⟩,⟨⟨(R Z1015 u4 4),Z5852,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1973 37),(R Z7652 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z2805 u102 102) u120 120),Z3713⟩⟩,⟨⟨⟨Z88,Z4172,Z88,Z88⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6758 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u37 Z2296 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z557 91),Z4476,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1506 30),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2477,Z3260⟩,⟨⟨Z807,Z5196,Z807,Z807⟩,⟨Z1752,(R (R Z7335 u77 77) u104 104),Z1752,Z1752⟩,(R u56 Z2653 56),Z3449⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z5983 u4 4) u68 68),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2117,(R Z7745 u104 104),Z2117,Z2117⟩,(R u56 Z2861 56),Z3762⟩⟩,⟨⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R u27 Z1377 27),(R (R (R Z6777 u4 4) u68 68) u77 77),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2355,(R u108 Z3098 108)⟩,⟨⟨(R Z640 u5 5),Z4548,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),(R (R Z6880 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2558,(R u56 Z3278 56)⟩,⟨⟨Z883,Z5431,Z883,Z883⟩,⟨Z1824,Z7430,Z1824,Z1824⟩,Z2683,Z3525⟩,⟨⟨(R u70 Z1137 70),(R (R Z6024 u4 4) u68 68),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2160,(R Z7811 u104 104),Z2160,Z2160⟩,(R u56 Z2878 56),Z3817⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4320,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1396 27),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2406,Z3158⟩,⟨⟨(R u70 Z715 70),Z4624,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1597 91),Z7114,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2582,(R Z3312 u120 120)⟩,⟨⟨Z934,Z5589,Z934,Z934⟩,⟨(R u101 Z1901 101),Z7486,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u101 Z2732 101),Z3619⟩,⟨⟨Z1193,(R Z6538 u104 104),Z1193,Z1193⟩,(R u108 Z2250 108),(R u121 Z2935 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1229,(R (R Z6742 u4 4) u68 68),Z1229,Z1229⟩,(R u108 Z2270 108),(R u121 Z2973 121)⟩,⟨⟨Z511,Z4424,Z511,Z511⟩,⟨(R u30 (R u21 Z1449 21) 30),(R (R Z6844 u4 4) u68 68),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,Z2455,Z3233⟩,⟨⟨(R Z776 u77 77),Z4988,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1659,(R Z7257 u104 104),Z1659,Z1659⟩,Z2630,Z3420⟩,⟨⟨Z1026,(R (R Z5962 u4 4) u68 68),Z1026,Z1026⟩,⟨(R u56 (R u8 Z2027 8) 56),(R Z7663 u104 104),(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,(R u56 Z2813 56),Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4192,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u30 Z1324 30),(R (R Z6762 u4 4) u68 68),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u101 Z2313 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z588 u44 44),Z4492,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1510 30),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u121 Z2516 121),Z3265⟩,⟨⟨Z816,Z5257,Z816,Z816⟩,⟨Z1765,(R (R Z7354 u77 77) u104 104),Z1765,Z1765⟩,(R u56 Z2659 56),Z3495⟩,⟨⟨(R u21 Z1096 21),(R (R Z5996 u4 4) u68 68),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2140 u44 44),(R Z7773 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u56 Z2865 56),Z3776⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4268,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1381 91),(R (R Z6783 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2371,(R u57 Z3116 57)⟩,⟨⟨Z672,Z4568,Z672,Z672⟩,⟨(R u27 Z1565 27),(R Z7037 u77 77),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2563,Z3283⟩,⟨⟨Z898,Z5440,Z898,Z898⟩,⟨(R u108 Z1852 108),Z7450,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2693,Z3572⟩,⟨⟨(R u21 Z1151 21),Z6162,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2170,(R Z7816 u104 104),Z2170,Z2170⟩,(R u56 Z2882 56),Z3830⟩⟩,⟨⟨⟨Z472,Z4360,Z472,Z472⟩,⟨(R u27 Z1400 27),(R (R Z6803 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2421,(R u30 Z3178 30)⟩,⟨⟨Z728,Z4652,Z728,Z728⟩,⟨(R u30 Z1621 30),(R Z7146 u104 104),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2586,(R Z3316 u120 120)⟩,⟨⟨(R u27 Z944 27),Z5606,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 Z1908 37),Z7510,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R Z2748 u85 85),Z3637⟩,⟨⟨(R Z1197 u85 85),Z6578,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2254 108),(R u121 Z2941 121),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u8 Z1207 8),(R Z6620 u104 104),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u108 Z2259 108),Z2946⟩,⟨⟨Z482,Z4380,Z482,Z482⟩,⟨(R u91 Z1421 91),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2433 u103 103),Z3196⟩,⟨⟨Z757,Z4676,Z757,Z757⟩,⟨Z1642,(R (R Z7180 u77 77) u104 104),Z1642,Z1642⟩,Z2591,Z3327⟩,⟨⟨(R u91 Z977 91),Z5736,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),(R Z7544 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2778,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z6748 u4 4) u68 68) u77 77),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u108 Z2275 108),(R u121 Z2979 121)⟩,⟨⟨(R u27 Z531 27),Z4444,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R Z6850 u4 4) u68 68),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,Z2464,Z3241⟩,⟨⟨(R u8 Z785 8),Z5079,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7270 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2644,Z3437⟩,⟨⟨Z1037,(R (R Z5972 u4 4) u68 68),Z1037,Z1037⟩,⟨(R u121 Z2093 121),Z7682,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2850,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4216,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1355 u94 94),(R (R (R Z6769 u4 4) u68 68) u77 77),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2340,(R Z3076 u44 44)⟩,⟨⟨(R u108 Z598 108),Z4516,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u30 Z1519 30),(R (R Z6873 u4 4) u68 68),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2537,Z3271⟩,⟨⟨(R Z829 u72 72),Z5315,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1812 u103 103),(R (R Z7374 u77 77) u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2666 56),Z3512⟩,⟨⟨(R u30 (R u21 Z1104 21) 30),(R (R Z6006 u4 4) u68 68),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2152,Z7795,Z2152,Z2152⟩,(R u56 Z2871 56),Z3787⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4288,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1387 91),(R (R Z6789 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2380 u102 102),(R u121 Z3138 121)⟩,⟨⟨(R u30 Z681 30),Z4592,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1584 91),(R Z7062 u77 77),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2573,Z3297⟩,⟨⟨Z922,Z5452,Z922,Z922⟩,⟨(R u37 Z1880 37),(R Z7465 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2699 u120 120),Z3601⟩,⟨⟨(R u21 Z1164 21),(R Z6288 u77 77),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2197 108),(R u57 Z2925 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R (R Z6732 u4 4) u68 68) u77 77),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,(R u108 Z2263 108),(R u57 Z2950 57)⟩,⟨⟨Z497,Z4396,Z497,Z497⟩,⟨(R u91 Z1425 91),(R (R Z6826 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2439,(R Z3207 u94 94)⟩,⟨⟨Z768,Z4700,Z768,Z768⟩,⟨Z1652,Z7203,Z1652,Z1652⟩,Z2600,Z3382⟩,⟨⟨Z1002,Z5752,Z1002,Z1002⟩,⟨(R u37 Z1970 37),Z7648,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2802 u102 102) u120 120),Z3668⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4148,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6754 u4 4) u68 68),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u37 Z2285 37),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z550 91),Z4464,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1503 30),(R (R Z6854 u4 4) u68 68),(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2471,Z3251⟩,⟨⟨(R u8 Z795 8),Z5131,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1734,(R Z7308 u77 77),Z1734,Z1734⟩,Z2649,Z3445⟩,⟨⟨(R u21 Z1044 21),(R (R Z5976 u4 4) u68 68),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2106 121),(R Z7742 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2857 u103 103) u120 120),Z3752⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z4236,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1365 27),(R (R (R Z6774 u4 4) u68 68) u77 77),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2351,(R u108 Z3095 108)⟩,⟨⟨(R Z612 u68 68),Z4532,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u30 Z1526 30),(R (R Z6877 u4 4) u68 68),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2553,(R u56 Z3275 56)⟩,⟨⟨(R u65 Z859 65),Z5377,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1818,(R Z7426 u104 104),Z1818,Z1818⟩,Z2677,Z3521⟩,⟨⟨(R u30 Z1113 30),(R (R Z6018 u4 4) u68 68),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u108 Z2157 108),(R Z7807 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u56 Z2875 56),Z3813⟩⟩,⟨⟨⟨Z406,Z4308,Z406,Z406⟩,⟨(R u91 Z1392 91),(R (R Z6794 u4 4) u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2389,(R u121 Z3149 121)⟩,⟨⟨(R u30 Z690 30),Z4612,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1591 91),(R Z7087 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2579,Z3306⟩,⟨⟨Z931,Z5479,Z931,Z931⟩,⟨(R u37 (R Z1888 u5 5) 37),Z7477,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R u37 Z2712 37),Z3613⟩,⟨⟨Z1182,(R Z6370 u104 104),Z1182,Z1182⟩,(R u108 Z2205 108),(R u121 Z2932 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R Z6738 u4 4) u68 68),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,(R u108 Z2267 108),(R u57 Z2954 57)⟩,⟨⟨Z507,Z4416,Z507,Z507⟩,⟨(R u91 Z1429 91),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2449,Z3211⟩,⟨⟨(R Z773 u77 77),Z4728,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1656 u94 94),Z7232,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2623,Z3415⟩,⟨⟨Z1016,Z5872,Z1016,Z1016⟩,⟨(R u37 Z1974 37),Z7656,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2806,Z3715⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4180,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6759 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2304 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z560,Z4480,Z560,Z560⟩,⟨(R u30 Z1507 30),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u108 Z2480 108),Z3262⟩,⟨⟨Z809,Z5210,Z809,Z809⟩,⟨(R Z1760 u102 102),(R Z7337 u77 77),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u56 Z2654 56),Z3488⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5984 u4 4) u68 68),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2126,(R Z7746 u104 104),Z2126,Z2126⟩,(R u56 Z2862 56),Z3763⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4256,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1378 91),(R (R (R Z6778 u4 4) u68 68) u77 77),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2362,Z3100⟩,⟨⟨(R Z642 u5 5),Z4552,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1559 27),(R (R Z6881 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2560,(R u56 Z3279 56)⟩,⟨⟨Z894,Z5432,Z894,Z894⟩,⟨Z1830,Z7432,Z1830,Z1830⟩,Z2687,Z3539⟩,⟨⟨(R u70 Z1140 70),Z6134,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2161,(R Z7812 u104 104),Z2161,Z2161⟩,(R u56 Z2879 56),Z3823⟩⟩,⟨⟨⟨(R Z455 u77 77),Z4328,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u27 Z1397 27),(R (R Z6800 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2414,Z3172⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4640,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u91 Z1598 91),Z7116,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2583,Z3313⟩,⟨⟨Z935,Z5592,Z935,Z935⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z7502,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R u101 Z2734 101),Z3620⟩,⟨⟨Z1194,Z6556,Z1194,Z1194⟩,(R u108 Z2251 108),(R u121 Z2936 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1232,(R (R Z6743 u4 4) u68 68),Z1232,Z1232⟩,(R u108 Z2271 108),(R u121 Z2974 121)⟩,⟨⟨Z512,Z4428,Z512,Z512⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R Z6845 u4 4) u68 68),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,(R Z2456 u44 44),Z3234⟩,⟨⟨Z777,Z5072,Z777,Z777⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7266 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2632,Z3432⟩,⟨⟨Z1028,(R (R Z5963 u4 4) u68 68),Z1028,Z1028⟩,⟨(R u8 Z2029 8),(R Z7664 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u56 Z2815 56),Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4200,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1331,(R (R Z6763 u4 4) u68 68),Z1331,Z1331⟩,(R u101 Z2316 101),Z3052⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4496,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u30 Z1511 30),(R (R Z6869 u4 4) u68 68),(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R u121 Z2519 121),(R u56 Z3266 56)⟩,⟨⟨Z819,Z5261,Z819,Z819⟩,⟨Z1773,(R Z7356 u77 77),Z1773,Z1773⟩,(R u56 Z2660 56),Z3496⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u108 Z2144 108),(R Z7774 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u56 Z2866 56),Z3778⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4272,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1382 91),(R (R Z6784 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2374,(R u57 Z3118 57)⟩,⟨⟨(R u30 Z674 30),Z4572,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1566 27),(R Z7045 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2565,(R u56 Z3284 56)⟩,⟨⟨Z904,Z5441,Z904,Z904⟩,⟨(R u108 Z1858 108),(R Z7453 u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2694 u120 120),Z3575⟩,⟨⟨(R u21 Z1152 21),Z6198,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2191 u44 44),Z7836,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u56 Z2884 56),Z3832⟩⟩,⟨⟨⟨Z475,Z4364,Z475,Z475⟩,⟨(R u27 Z1401 27),(R (R Z6804 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2427,Z3186⟩,⟨⟨Z733,Z4656,Z733,Z733⟩,⟨(R u30 Z1622 30),(R Z7148 u104 104),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2587,Z3321⟩,⟨⟨(R u27 Z945 27),Z5661,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1910 37),(R Z7523 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2753,Z3639⟩,⟨⟨(R Z1198 u85 85),(R Z6606 u104 104),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2255 108),(R u121 Z2942 121),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23910 ok23910)
