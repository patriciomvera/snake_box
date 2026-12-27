import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s44434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023824991) (lf 8781650085962545086532) (lf 57349)) (node (lf 8265006124671624741008) (lf 878304192119652376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362592303) (lf 1035951069798907928) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 16577331248) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 6198790635083801870468) (lf 3227913) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1351139265865973805) (lf 1116999921515298860) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 581699) (lf 1080956280149180446) (lf 581699) (lf 581699)) (node (lf 16175112393) (lf 1153029265336860723) (lf 16175112393) (lf 16175112393))) (node (node (lf 14429708439) (lf 3195197) (lf 14429708439) (lf 14429708439)) (node (lf 7084346957107568115856) (lf 1026938375871692886) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7449731143) (lf 9297996777246626889772) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 140747824168986) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 17044242358287) (lf 3309933) (lf 17044242358287) (lf 17044242358287)) (node (lf 11585104751533025091634) (lf 131952939237420) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376104027) (lf 1117015865776078912) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 882783597659455502) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335431) (lf 9445881521099734106302) (lf 8781713150650979549278) (lf 1335431)) (node (lf 10773348927599102148612) (lf 963877533110681628) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 12819226783) (lf 9150341751067296202780) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652128) (lf 2023504) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 783713206245908614) (lf 3277083) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 91277957943850287122137102) (lf 123158390014004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8412634141899923931268) (lf 1117015863494377502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 122054918258696) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715631349897) (lf 3211591) (lf 101715631349897) (lf 101715631349897)) (node (lf 7852204085) (lf 139653010710654) (lf 7852204085) (lf 7852204085)) (node (lf 22549241934) (lf 1135039059036438572) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363565) (lf 122057602613296) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 105014166282383) (lf 3473785) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 109964048859200) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 139654084493438) (lf 14698569883) (lf 14698569883)) (node (lf 8523833451) (lf 8117414153830718210074) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4764803079) (lf 141304359002305) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1135014319085289502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862534705) (lf 9150395794262824747036) (lf 70922862534705) (lf 70922862534705)) (node (lf 15369789637) (lf 16577839214) (lf 15369789637) (lf 15369789637))) (node (node (lf 10109185075051814371347) (lf 3326245) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 131403384938639) (lf 109964048228416) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512069) (lf 9297969753449839362088) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478821) (lf 8117360100739585015816) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 981871590655615122) (lf 3162451) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564839) (lf 783709907710230552) (lf 1564839) (lf 1564839)) (node (lf 7852433477) (lf 1008911881727377460) (lf 7852433477) (lf 7852433477)) (node (lf 2056439) (lf 129755526299716) (lf 2056439) (lf 2056439))) (node (node (lf 18144022470681) (lf 3211649) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570745373) (lf 125359359131748) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218709) (lf 1135033564967960678) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889558109) (lf 8781532972581023940640) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1122313) (lf 141303419248833) (lf 1122313) (lf 1122313)) (node (lf 12550791341) (lf 1116985074618007563) (lf 12550791341) (lf 12550791341)) (node (lf 141300197728441) (lf 9150548916650155622428) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 1112496871911751728) (lf 16040911015) (lf 16040911015))) (node (node (lf 954848893111255172) (lf 3424565) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106114751783081) (lf 15034024003) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794255) (lf 131956429094952) (lf 1794255) (lf 1794255)) (node (lf 139104127393965) (lf 9530114062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (node (lf 8120639529) (lf 109961767157790) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 1080980471284400186) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 130856648556636) (lf 8389566549) (lf 8389566549))) (node (node (lf 123705863954577) (lf 13422952515) (lf 123705863954577) (lf 123705863954577)) (node (lf 139101174472885) (lf 1008900884731887640) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 135798813491208) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 990888681219424304) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 548869) (lf 115457138711704186634616894) (lf 1071965570347958342) (lf 548869)) (node (lf 15235080355) (lf 1026927927625547800) (lf 15235080355) (lf 15235080355)) (node (lf 4228341791) (lf 1135039057694261272) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 16577429564) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7379454317793767399558) (lf 3162383) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812916909) (lf 109964250431534) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728707) (lf 1008905283181117470) (lf 1728707) (lf 1728707)) (node (lf 15369576617) (lf 135805658841168) (lf 15369576617) (lf 15369576617))) (node (node (lf 2214797335) (lf 3375425) (lf 2214797335) (lf 2214797335)) (node (lf 8855301943827497287824) (lf 1135024766928781398) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 7449731087) (lf 1080969475228434476) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735759) (lf 108862389141536) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 52231030431771) (lf 3309935) (lf 52231030431771) (lf 52231030431771)) (node (lf 105016045559963) (lf 954858788178526254) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087635) (lf 1135039060378615872) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 9445615749340171108366) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597603) (lf 2105473) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 1116999920441557020) (lf 3154452519) (lf 3154452519)) (node (lf 1581121) (lf 900814493943431196) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 16577691740) (lf 15504023779) (lf 15504023779))) (node (node (lf 927837191354310790) (lf 3522845) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879702671) (lf 1135014320561684532) (lf 11879702671) (lf 11879702671)) (node (lf 12027736550504854511682) (lf 1144046257351671838) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255299691) (lf 5682236760618164142088) (lf 8255299691) (lf 8255299691))) (node (node (lf 50029859676187) (lf 3162443) (lf 50029859676187) (lf 50029859676187)) (node (lf 1098981675520925874) (lf 1135032463510175844) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 102157552558725185994768402) (lf 8412553062806469427246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419363505) (lf 107764756545596) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 105014032031887) (lf 3375485) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 1116998270368809024) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398294557) (lf 131956429455444) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114833147) (lf 8781532969282489057306) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4764917767) (lf 141304358904033) (lf 4764917767) (lf 4764917767)) (node (lf 3288670217) (lf 878300894658461736) (lf 3288670217) (lf 3288670217)) (node (lf 96718788228421268288241696) (lf 1080966175619760156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 17181892736) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403111059) (lf 3408175) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 123158390112320) (lf 26941189365801) (lf 26941189365801)) (node (lf 110514207752328) (lf 9150422822457658785832) (lf 110514207752328) (lf 110514207752328)) (node (lf 1639378441399517228) (lf 990866690986868744) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1286173) (lf 3227993) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 774704907478728732) (lf 2023591) (lf 2023591)) (node (lf 134705007206597) (lf 1144024268595511348) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 120959567364166) (lf 2056403) (lf 2056403))) (node (node (lf 10625612834976808796184) (lf 15033982987) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187765) (lf 139653010292862) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218653) (lf 1135043460572610680) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329235005) (lf 1062937480238071840) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9740061028098481635332) (lf 9482770506746634698944) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772016803) (lf 1144021519011135528) (lf 15772016803) (lf 15772016803)) (node (lf 106115288670369) (lf 1117015863360159772) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1112496872717058108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 954862087519273092) (lf 3408183) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 132504104607919) (lf 16107765771) (lf 132504104607919) (lf 132504104607919)) (node (lf 1925339) (lf 1080989266169593896) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 130851414065166) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 121508719763613) (lf 3457381) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622761) (lf 1116979578671136798) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553853078) (lf 1117015865373425722) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 140752387571806) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863938201) (lf 15033565195) (lf 123705863938201) (lf 123705863938201)) (node (lf 103915996946589) (lf 9297969744653746339864) (lf 103915996946589) (lf 103915996946589)) (node (lf 12913288357382309134366) (lf 9530433550) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 141304224522429) (lf 8781650074967428808752) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 548871) (lf 141304358985919) (lf 8707863110767084290118) (lf 548871)) (node (lf 6778429475) (lf 1144021517937393688) (lf 6778429475) (lf 6778429475)) (node (lf 8523341855) (lf 9150296715071022415900) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490653) (lf 16577495108) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1171471) (lf 3293455) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 1035935128356700206) (lf 61026184060967) (lf 61026184060967)) (node (lf 1459212463387459588) (lf 1008911880250982430) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16711753897) (lf 84671522357256) (lf 16711753897) (lf 16711753897))) (node (node (lf 3825410057) (lf 3547567) (lf 3825410057) (lf 3825410057)) (node (lf 483379) (lf 16107962379) (lf 483379) (lf 483379)) (node (lf 16040845519) (lf 1144024268058640428) (lf 16040845519) (lf 16040845519)) (node (lf 140203773255855) (lf 129753110380576) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 86441664369572614550798358) (lf 3391859) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 1116988374764159022) (lf 12819325083) (lf 12819325083)) (node (lf 8255135771) (lf 123159665246294) (lf 8255135771) (lf 8255135771)) (node (lf 13872528070710259515448) (lf 9445624756539425865742) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 565253) (lf 70926889590849) (lf 565253) (lf 565253)) (node (lf 11745435815) (lf 878307491057238046) (lf 11745435815) (lf 11745435815)) (node (lf 70922862583857) (lf 9297933718055750565916) (lf 70922862583857) (lf 70922862583857)) (node (lf 1876069) (lf 16577708126) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773257) (lf 3178785) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015240155279) (lf 963877535123947578) (lf 105015240155279) (lf 105015240155279)) (node (lf 127008023060679) (lf 900814494748737576) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 8117261021547782684680) (lf 16846266603) (lf 16846266603))) (node (node (lf 85232590957989897477251082) (lf 3293515) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515699) (lf 1135033563021803622) (lf 1515699) (lf 1515699)) (node (lf 14430134419) (lf 1035951071275302958) (lf 14430134419) (lf 14430134419)) (node (lf 17248952497) (lf 122058407919676) (lf 17248952497) (lf 17248952497))) (node (node (lf 122608365592719) (lf 3539325) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977629) (lf 15034024080) (lf 35738221977629) (lf 35738221977629)) (node (lf 1567320846287716380) (lf 1144046260975550548) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17114816747) (lf 792721500716531744) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208302727) (lf 141304224751841) (lf 11208302727) (lf 11208302727)) (node (lf 11879653543) (lf 878307491728326696) (lf 11879653543) (lf 11879653543)) (node (lf 106115691421873) (lf 1080969474154692636) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365639) (lf 882793492458659872) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14295670931) (lf 3178801) (lf 14295670931) (lf 14295670931)) (node (lf 11215908654132681343016) (lf 131954280783936) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 745539) (lf 9298023796645367906344) (lf 745539) (lf 745539)) (node (lf 139104127639781) (lf 8781713103371979554824) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 51131384602653) (lf 3244381) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543157) (lf 864776900026302492) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269653364932) (lf 1135030263480287284) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1728691) (lf 140750776959046) (lf 1728691) (lf 1728691))) (node (node (lf 1297071879269613592) (lf 107212988088350) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 103916399665325) (lf 139654084034686) (lf 103916399665325) (lf 103916399665325)) (node (lf 8265136760400524181660) (lf 1144050660901109880) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852565098911132447113276) (lf 9445795903220870905888) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 92919001325703) (lf 3195139) (lf 92919001325703) (lf 92919001325703)) (node (lf 128655344124076) (lf 878307491996762156) (lf 128655344124076) (lf 128655344124076)) (node (lf 7121298999747529801888) (lf 9371972895929856196636) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023721) (lf 1112510067393658948) (lf 15504023721) (lf 15504023721))) (node (node (lf 2080563207) (lf 3522871) (lf 2080563207) (lf 2080563207)) (node (lf 132503030833321) (lf 138551888470140) (lf 132503030833321) (lf 132503030833321)) (node (lf 15906611405) (lf 9372080988917983051816) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324327) (lf 103364428267546) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 18144022454295) (lf 3424615) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953526425) (lf 123156577779752) (lf 12953526425) (lf 12953526425)) (node (lf 8120885273) (lf 1135039059975962682) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 6936669404126758780942) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677861009) (lf 16107307019) (lf 106113677861009) (lf 106113677861009)) (node (lf 7084401006900703232156) (lf 1008911879848329240) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025162911) (lf 16577151002) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104127525053) (lf 8707755018878469062716) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204357) (lf 140204578824415) (lf 1062971565098647632) (lf 1204357)) (node (lf 6778429485) (lf 878304192388087836) (lf 6778429485) (lf 6778429485)) (node (lf 17114341567) (lf 7084306414808068325404) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 16577511494) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 81605370723245044522893318) (lf 3490073) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026049777679) (lf 1135014320159031342) (lf 61026049777679) (lf 61026049777679)) (node (lf 125908377215173) (lf 1080980469405351966) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117019166727536808) (lf 107761266884616) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 88520954929289) (lf 3260741) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532083) (lf 138553498501131) (lf 1532083) (lf 1532083)) (node (lf 22549241934) (lf 131956429127724) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762365821102) (lf 107763951239216) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 105014166282395) (lf 3375481) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 864793392700719162) (lf 1548349) (lf 1548349)) (node (lf 14832853147) (lf 138553499123836) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 8707863079980758712334) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 1729453183732744256) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 131951998779403) (lf 15503515811) (lf 15503515811)) (node (lf 35738221944865) (lf 7084360458003596869660) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315693637) (lf 16577822828) (lf 7315693637) (lf 7315693637))) (node (node (lf 792721505079378056) (lf 3326241) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16040452263) (lf 131954483085370) (lf 16040452263) (lf 16040452263)) (node (lf 7896134315035445444742) (lf 7084360464600666636328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958123) (lf 7305631303900850290696) (lf 1958123) (lf 1958123))) (node (node (lf 120407194837147) (lf 3244369) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023609) (lf 1135043458626453624) (lf 2023609) (lf 2023609)) (node (lf 5704933445) (lf 1008908583192444980) (lf 5704933445) (lf 5704933445)) (node (lf 2056437) (lf 108864805060676) (lf 2056437) (lf 2056437))) (node (node (lf 8191210140627843104910) (lf 3441023) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311901) (lf 123159530569812) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 9150621006130030886998) (lf 123709890977949) (lf 123709890977949)) (node (lf 9372081034554964132026) (lf 882793493264105504) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13355835527) (lf 141304224555201) (lf 13355835527) (lf 13355835527)) (node (lf 11879653513) (lf 123158389915688) (lf 11879653513) (lf 11879653513)) (node (lf 141300197744817) (lf 1135017067730141212) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911075) (lf 1112497970349654048) (lf 16040911075) (lf 16040911075))) (node (node (lf 14295441541) (lf 3309873) (lf 14295441541) (lf 14295441541)) (node (lf 1369129474381414440) (lf 1144021520621748288) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1679555) (lf 1117002670025932840) (lf 1679555) (lf 1679555)) (node (lf 139104396091565) (lf 96766553096206) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805813403) (lf 3162463) (lf 10805813403) (lf 10805813403)) (node (lf 4362543145) (lf 1116978479159509020) (lf 4362543145) (lf 4362543145)) (node (lf 5839052823) (lf 1080969476167958586) (lf 5839052823) (lf 5839052823)) (node (lf 8121131109) (lf 15972810832) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357598865) (lf 107214464483380) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100906021037) (lf 1008892088638734360) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976408625308) (lf 9127780360) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180253) (lf 8117450194722365145136) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094042157) (lf 1035935128222482476) (lf 4094042157) (lf 4094042157)) (node (lf 9445602264933327044768) (lf 9298275991627431346204) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16711999689) (lf 1062957276212330564) (lf 16711999689) (lf 16711999689))) (node (node (lf 14429659287) (lf 3440955) (lf 14429659287) (lf 14429659287)) (node (lf 106114751733905) (lf 1117009268907638868) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376005711) (lf 1080962878158569516) (lf 6376005711) (lf 6376005711)) (node (lf 69826438094895) (lf 120956614574106) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 18144022421519) (lf 3178861) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622809) (lf 837764098355052588) (lf 16711622809) (lf 16711622809)) (node (lf 1549304248285167640) (lf 1144024269400817728) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16443547829) (lf 720654011073822734) (lf 16443547829) (lf 16443547829))) (node (node (lf 7084274890716363292816) (lf 138551552508028) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9298010295745849426076) (lf 1008922874964770840) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245099679) (lf 16577200160) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513899808129212) (lf 990899676335702084) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 90117) (lf 70927023726687) (lf 9445804930211334963268) (lf 90117)) (node (lf 8265006124671490523280) (lf 878307490654584856) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592287) (lf 131956428963864) (lf 4362592287) (lf 4362592287)) (node (lf 140202699514015) (lf 12616958003) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 7379382255801213173892) (lf 3260681) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685025453) (lf 1135014320024813612) (lf 12685025453) (lf 12685025453)) (node (lf 680003) (lf 1080958479172468766) (lf 680003) (lf 680003)) (node (lf 16175112361) (lf 1112519963132674118) (lf 16175112361) (lf 16175112361))) (node (node (lf 14429642887) (lf 3277117) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320616) (lf 131955757334539) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5302181903) (lf 900825490133614636) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735787) (lf 96767761055776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 52228882915351) (lf 3342701) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550665754) (lf 1135001673762045996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869907) (lf 1135030264285593664) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 8117450176030667472910) (lf 974951) (lf 974951)))) (node (node (node (lf 1597575) (lf 9445881521099733975230) (lf 9445795937305731367006) (lf 1597575)) (node (lf 10773348927599370584068) (lf 123158389817372) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 17114325167) (lf 6641602571436743295004) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 14764703795) (lf 6913040483) (lf 6913040483))) (node (node (lf 927828394321764486) (lf 3375389) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142328850567594819598) (lf 1026927929504596020) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8412670170696942895236) (lf 1135030262003892254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 129751499767816) (lf 7315742819) (lf 7315742819))) (node (node (lf 828750302635278472) (lf 3227975) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363716799950966136882) (lf 1035953271707844708) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2752593) (lf 1144046258291195948) (lf 2752593) (lf 2752593)) (node (lf 132507192107185) (lf 129754184122416) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 122606352326799) (lf 3539321) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 123158188392512) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 1008923978502946900) (lf 16846119067) (lf 16846119067)) (node (lf 8523833435) (lf 8781496940485470027802) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1543626759) (lf 141304358969585) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 1144021518340046878) (lf 1384489) (lf 1384489)) (node (lf 70922862469153) (lf 7084387479601361141788) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497681093) (lf 17180917811) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1237139) (lf 3375401) (lf 1237139) (lf 1237139)) (node (lf 131404458745999) (lf 109964250579008) (lf 131404458745999) (lf 131404458745999)) (node (lf 110514274869385) (lf 7084387486198430908456) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 7231970428395444469768) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 981886983952629915) (lf 3227987) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564823) (lf 109961364504600) (lf 1564823) (lf 1564823)) (node (lf 121510330785989) (lf 1080969475765305396) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 130855037943876) (lf 2023651) (lf 2023651))) (node (node (lf 35736342749213) (lf 3309953) (lf 35736342749213) (lf 35736342749213)) (node (lf 95507501207548606221221916) (lf 16107962512) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123709890928797) (lf 136355549806712) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492573) (lf 8117459193125526880288) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9740061028098481635332) (lf 9482770506747171700960) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772016813) (lf 1116985074618228776) (lf 15772016813) (lf 15772016813)) (node (lf 106115557105825) (lf 1026943870812586012) (lf 106115557105825) (lf 106115557105825)) (node (lf 15503777959) (lf 98418102501424) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087519273106) (lf 3506485) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 97318524493969) (lf 15034024131) (lf 97318524493969) (lf 97318524493969)) (node (lf 1925327) (lf 1117015864165466152) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167116) (lf 120955809267726) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 121508719730843) (lf 3342687) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639513) (lf 954849992085504030) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568553951430) (lf 1008923976758116410) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566517) (lf 140752253354076) (lf 8389566517) (lf 8389566517))) (node (node (lf 123708011454623) (lf 13423370384) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557073053) (lf 1080958478769815576) (lf 106115557073053) (lf 106115557073053)) (node (lf 12913288357382577635406) (lf 1071955126732570632) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 141304224719037) (lf 1071953475720052784) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 90119) (lf 115457101795695841518534718) (lf 1153030364848586822) (lf 90119)) (node (lf 1859747) (lf 131954482806808) (lf 1859747) (lf 1859747)) (node (lf 8523341883) (lf 1008893188418813980) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 13153894451) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 7379454317793767399556) (lf 3211535) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129754989985965) (lf 123156979802158) (lf 129754989985965) (lf 129754989985965)) (node (lf 1859779) (lf 1008908581716049950) (lf 1859779) (lf 1859779)) (node (lf 16712081609) (lf 140749501890640) (lf 16712081609) (lf 16712081609))) (node (node (lf 1677910025) (lf 3408193) (lf 1677910025) (lf 1677910025)) (node (lf 8855301943827363070096) (lf 1144031966183538774) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14966972615) (lf 9298023798844391161900) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 10738073632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882882575) (lf 3342703) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107355) (lf 963865987433283630) (lf 12685107355) (lf 12685107355)) (node (lf 8255168603) (lf 1144046259633373248) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 8191246159524894654478) (lf 2023655) (lf 2023655)))) (node (node (node (lf 873787397950718084) (lf 70927023841401) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912548903) (lf 1135014318951071772) (lf 6912548903) (lf 6912548903)) (node (lf 35738356260913) (lf 1008900885000323100) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369789603) (lf 14898937907) (lf 15369789603) (lf 15369789603))) (node (node (lf 88520417992841) (lf 3359007) (lf 88520417992841) (lf 88520417992841)) (node (lf 16040468655) (lf 1144021519816441908) (lf 16040468655) (lf 16040468655)) (node (lf 12027664488512300269574) (lf 6641602578033813061672) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13355992209000642732130) (lf 5903597689503081414664) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 50029859659795) (lf 3195211) (lf 50029859659795) (lf 50029859659795)) (node (lf 516153) (lf 1144039662764933220) (lf 516153) (lf 516153)) (node (lf 14430150867) (lf 8486340039101441851438) (lf 14430150867) (lf 14430150867)) (node (lf 17248952557) (lf 108864268189756) (lf 17248952557) (lf 17248952557))) (node (node (lf 122606218076303) (lf 3391869) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 1135012668878323776) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 1117015867118256212) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 891797393983979546) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4765048839) (lf 141304358904001) (lf 4765048839) (lf 4765048839)) (node (lf 3825541129) (lf 878304193193394216) (lf 3825541129) (lf 3825541129)) (node (lf 96718788228421268288176160) (lf 9150422815860589019164) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 134706081079493) (lf 1112477078420455438) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14161240211) (lf 3440943) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 1026927930309902400) (lf 35737416622125) (lf 35737416622125)) (node (lf 745551) (lf 9371783751342576058408) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 1062924286098538504) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 33537319477275) (lf 3277145) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023575) (lf 783712106733486108) (lf 2023575) (lf 2023575)) (node (lf 14832804037) (lf 1035951071677956148) (lf 14832804037) (lf 14832804037)) (node (lf 2056371) (lf 122059079008326) (lf 2056371) (lf 2056371))) (node (node (lf 1297054836638056472) (lf 16107724811) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 106115557187757) (lf 131956697333860) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053717709) (lf 1144050659827368056) (lf 139103053717709) (lf 139103053717709)) (node (lf 68726792364093) (lf 1071944679627030560) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1188972293469052934) (lf 9482770504547611443392) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15772115119) (lf 878297596391964716) (lf 15772115119) (lf 15772115119)) (node (lf 141300197695665) (lf 1135030261869674524) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175128805) (lf 1112497972765573188) (lf 16175128805) (lf 16175128805))) (node (node (lf 1237015) (lf 3424567) (lf 1237015) (lf 1237015)) (node (lf 132503030849681) (lf 16107765827) (lf 132503030849681) (lf 132503030849681)) (node (lf 1053962173398220994) (lf 1135039058768003112) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298226494919463764140) (lf 140747018862606) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (node (lf 12416622745) (lf 1134993977180651550) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1135030263882940474) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 130857722298476) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677893777) (lf 15033983120) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100905971885) (lf 900822190256504856) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862875) (lf 16577052686) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527069) (lf 8117450201319434911804) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 548883) (lf 141304358887647) (lf 8781650087062056714310) (lf 548883)) (node (lf 3557138473) (lf 878288799225069596) (lf 3557138473) (lf 3557138473)) (node (lf 12953575611) (lf 9371657643955939688476) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 13288128563) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9961593097067773902854) (lf 3326223) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34637904994319) (lf 131953072824366) (lf 34637904994319) (lf 34637904994319)) (node (lf 1459221259480481796) (lf 1080969474288910366) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664420122824) (lf 87970057289736) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10330428900450345598984) (lf 3178821) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417827) (lf 16107962435) (lf 417827) (lf 417827)) (node (lf 14966972559) (lf 1008922876306948140) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017742) (lf 130852622024736) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86441664369572614550765582) (lf 3424627) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845889723) (lf 837768496401563700) (lf 16845889723) (lf 16845889723)) (node (lf 14967087323) (lf 131955758268502) (lf 14967087323) (lf 14967087323)) (node (lf 17249018101) (lf 1062927584633421838) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1122437) (lf 1729453183866994808) (lf 1122437) (lf 1122437)) (node (lf 11342766215) (lf 109964250300446) (lf 11342766215) (lf 11342766215)) (node (lf 70922862583841) (lf 9371720694350722990108) (lf 70922862583841) (lf 70922862583841)) (node (lf 7315693667) (lf 15838576691) (lf 7315693667) (lf 7315693667))) (node (node (lf 87970662170760) (lf 3211553) (lf 87970662170760) (lf 87970662170760)) (node (lf 131404458762415) (lf 123158390063162) (lf 131404458762415) (lf 131404458762415)) (node (lf 118210990497927) (lf 6862972514117985091624) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941739) (lf 8191047997842755108872) (lf 1941739) (lf 1941739))) (node (node (lf 85232590957988797898440714) (lf 3342667) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564857) (lf 136355549569144) (lf 1564857) (lf 1564857)) (node (lf 8043744303020015894674) (lf 1135030263077634094) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837104) (lf 129754989428796) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7010483411371519295630) (lf 3359103) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 16107765904) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492372788973043740) (lf 131956429471830) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816731) (lf 8707655924293503942688) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13355786375) (lf 141304224751809) (lf 13355786375) (lf 13355786375)) (node (lf 11342766217) (lf 109964250382376) (lf 11342766217) (lf 11342766217)) (node (lf 106115691421857) (lf 123158725361692) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 882803943993278496) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12147990681) (lf 3211569) (lf 12147990681) (lf 12147990681)) (node (lf 1369121227842879528) (lf 131954483134528) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 876635) (lf 9371810772940340330536) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 9445795890026731372552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10478164998020239958042) (lf 3277149) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3825639465) (lf 109961632940060) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 1080989266974900276) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 14764703824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357631641) (lf 107213659177000) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399665309) (lf 1135043455203901560) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344028) (lf 1144052859924365436) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768237) (lf 7231970450385677025328) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 110511187370119) (lf 3326211) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344107682) (lf 109964250415148) (lf 128655344107682) (lf 128655344107682)) (node (lf 9445602264933595545776) (lf 1117024659453181980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16712081639) (lf 999906875724562483) (lf 16712081639) (lf 16712081639))) (node (node (lf 5838725143) (lf 3309881) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766673) (lf 139651400097918) (lf 106114751766673) (lf 106114751766673)) (node (lf 129757137707204) (lf 1008901985585709100) (lf 129757137707204) (lf 129757137707204)) (node (lf 61030076833839) (lf 107762474844186) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18144022454287) (lf 3457383) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711688377) (lf 131952670801960) (lf 16711688377) (lf 16711688377)) (node (lf 8120868889) (lf 9298276008120105762874) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 7231817309306648477710) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863905425) (lf 16107307075) (lf 123705863905425) (lf 123705863905425)) (node (lf 9298023808194401697964) (lf 123158725328920) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862863) (lf 10737836064) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513900345131228) (lf 891820483728162884) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335429) (lf 140204578693311) (lf 1071978764487606352) (lf 1335429)) (node (lf 10773132750418941853700) (lf 878307490923020316) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 12819325103) (lf 1008898685977034780) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095008) (lf 655411) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 87420906365063) (lf 3162395) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585039) (lf 878304193998700596) (lf 61027123585039) (lf 61027123585039)) (node (lf 125908377247941) (lf 1008923974879068190) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664419893416) (lf 108860778528776) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10805780617) (lf 3293509) (lf 10805780617) (lf 10805780617)) (node (lf 1466531) (lf 138553498501187) (lf 1466531) (lf 1466531)) (node (lf 22549241934) (lf 1117015864433901612) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762097385646) (lf 108863462883376) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122606352326811) (lf 3408249) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 109963646206010) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070931) (lf 139653010751614) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 8781650056275731136526) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1006706695) (lf 141304359002361) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 131951999082526) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 900818891990007836) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852564549) (lf 15972810803) (lf 7852564549) (lf 7852564549))) (node (node (lf 96767761850504) (lf 3195173) (lf 96767761850504) (lf 96767761850504)) (node (lf 12819226767) (lf 1116999922454822970) (lf 12819226767) (lf 12819226767)) (node (lf 8486430125394151096454) (lf 900818892795314216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925347) (lf 8117288043145546956808) (lf 1925347) (lf 1925347))) (node (node (lf 102815008776339) (lf 3260753) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564851) (lf 1144050657881211000) (lf 1564851) (lf 1564851)) (node (lf 51132995625029) (lf 1080966177230372916) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007267) (lf 13153992772) (lf 2007267) (lf 2007267))) (node (node (lf 8191210140627843072142) (lf 3473791) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33538661785629) (lf 131955623592020) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733455517) (lf 1117024663345496150) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 8117450185926272122912) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 141303956250849) (lf 13355901063) (lf 13355901063)) (node (lf 12416524425) (lf 1026927928699289640) (lf 12416524425) (lf 12416524425)) (node (lf 141300197744801) (lf 1144024266984898588) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007367) (lf 87966299349024) (lf 15504007367) (lf 15504007367))) (node (node (lf 14295670937) (lf 3326257) (lf 14295670937) (lf 14295670937)) (node (lf 106114751783085) (lf 116561655914580) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794253) (lf 1008922876038512680) (lf 1794253) (lf 1794253)) (node (lf 132507057627309) (lf 103363622961166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 103914654638235) (lf 3211615) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543129) (lf 1134992877669023772) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038389123694614) (lf 9298023806540972556346) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 17180917840) (lf 8121131093) (lf 8121131093))) (node (node (lf 106113677910169) (lf 107214867136570) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021021) (lf 1080949682676662296) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 16577003528) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 8707746005082144538672) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315267629) (lf 131952938418187) (lf 7315267629) (lf 7315267629)) (node (lf 9445602263833815416992) (lf 6862945487022662680606) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16711999657) (lf 1112518863486812228) (lf 16711999657) (lf 16711999657))) (node (node (lf 10671546515) (lf 3473723) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607913) (lf 1135023667417153620) (lf 132504104607913) (lf 132504104607913)) (node (lf 7449747535) (lf 9297969755648862617644) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182222) (lf 122056126218266) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 34636831121423) (lf 3195245) (lf 34636831121423) (lf 34636831121423)) (node (lf 9150449853405299277976) (lf 864785696119324716) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 189124053745688) (lf 1008923977160769600) (lf 189124053745688) (lf 189124053745688)) (node (lf 16443416757) (lf 8117360104038119899150) (lf 16443416757) (lf 16443416757))) (node (node (lf 8264866511433774596240) (lf 139651064135806) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9298023808193998979228) (lf 1008923974476415000) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699612319) (lf 11811577904) (lf 140202699612319) (lf 140202699612319)) (node (lf 9335178535360133824700) (lf 999906875724660804) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 155653) (lf 69826438225983) (lf 999907975236288582) (lf 155653)) (node (lf 1335331) (lf 109964250251288) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 1117015863091724312) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 12617932860) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7379454313395251101828) (lf 3293449) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906250925) (lf 1144021519279570988) (lf 15906250925) (lf 15906250925)) (node (lf 1614019) (lf 1008901984646184990) (lf 1614019) (lf 1614019)) (node (lf 16711983305) (lf 129754385449040) (lf 16711983305) (lf 16711983305))) (node (node (lf 7895918115861830975622) (lf 3326269) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 131955758227542) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7449862223) (lf 7896071249239915102252) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 103364830920736) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 34636696870927) (lf 3162479) (lf 34636696870927) (lf 34636696870927)) (node (lf 11585104751532957909018) (lf 1144008873016803372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8255152219) (lf 1144037463540351040) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 8191237152325639897102) (lf 974935) (lf 974935)))) (node (node (node (lf 1335443) (lf 9445881518900173848766) (lf 1335443) (lf 1335443)) (node (lf 10773348927599370633220) (lf 1026927927893983260) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 17114325151) (lf 6862963500321660567580) (lf 17114325151) (lf 17114325151)) (node (lf 7181475939) (lf 14765416540) (lf 7181475939) (lf 7181475939))) (node (node (lf 927837190414786694) (lf 3440925) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702695) (lf 131954483036212) (lf 11879702695) (lf 11879702695)) (node (lf 8412670172895966150788) (lf 1144037461258649630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255283307) (lf 130851011411976) (lf 8255283307) (lf 8255283307))) (node (node (lf 1269787) (lf 3260743) (lf 1269787) (lf 1269787)) (node (lf 12685090997) (lf 131956697751652) (lf 12685090997) (lf 12685090997)) (node (lf 5839167571) (lf 1008905284254859310) (lf 5839167571) (lf 5839167571)) (node (lf 17248952559) (lf 130853695766576) (lf 17248952559) (lf 17248952559))) (node (node (lf 122608365609119) (lf 3187075) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504349) (lf 1026926277821235264) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675162) (lf 1080981572540874836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 8117450182627737239578) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2617368583) (lf 141304358969569) (lf 2617368583) (lf 2617368583)) (node (lf 2751782921) (lf 878296496611885096) (lf 2751782921) (lf 2751782921)) (node (lf 96716463925156082222497824) (lf 1008908581581832220) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 17181335680) (lf 16443613413) (lf 16443613413))) (node (node (lf 1269907) (lf 3424553) (lf 1269907) (lf 1269907)) (node (lf 8781505959783715618958) (lf 954870336271843392) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13490512009) (lf 1008908582387138600) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399517284) (lf 8117414143935113560072) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 981886983818403986) (lf 3490135) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023615) (lf 123155504037912) (lf 2023615) (lf 2023615)) (node (lf 14832804051) (lf 9298023803242437673012) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 140750642741316) (lf 2023635) (lf 2023635))) (node (node (lf 35736342749209) (lf 107213926793227) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 136354475409528) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218701) (lf 138554573062268) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492541) (lf 990879885126402080) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1188963496369373188) (lf 9482770506747171700928) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550774947) (lf 1116999921246863400) (lf 12550774947) (lf 12550774947)) (node (lf 141300197728433) (lf 1035951070067343388) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143526599) (lf 1071955129416925232) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 954862087250788484) (lf 3522869) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 132503030849705) (lf 125357748936804) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794243) (lf 1135030262674980904) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167084) (lf 122055320911886) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (node (lf 94300641436780481642561560) (lf 123155906691102) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1108007568553951382) (lf 1035951072080609338) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564565) (lf 129757271130206) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521223381137) (lf 116561319952468) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472877) (lf 6862999526919656341528) (lf 139101174472877) (lf 139101174472877)) (node (lf 12913148743045081579550) (lf 9529876494) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141304224653533) (lf 8191345257408394657840) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155655) (lf 141304358985967) (lf 8707854103567829532742) (lf 155655)) (node (lf 3020234787) (lf 1116999920173121560) (lf 3020234787) (lf 3020234787)) (node (lf 4228243487) (lf 8412426952121298173980) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 13154803780) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 122891) (lf 3244303) (lf 122891) (lf 122891)) (node (lf 1433647) (lf 123158389964846) (lf 1433647) (lf 1433647)) (node (lf 1613893) (lf 8486340030305348829214) (lf 1613893) (lf 1613893)) (node (lf 16712081577) (lf 1062970470351863900) (lf 16712081577) (lf 16712081577))) (node (node (lf 2214797321) (lf 3440961) (lf 2214797321) (lf 2214797321)) (node (lf 1466419) (lf 125359359549540) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 123158725492780) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 120957017227296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52231030431759) (lf 3482023) (lf 52231030431759) (lf 52231030431759)) (node (lf 16845873339) (lf 123156980432942) (lf 16845873339) (lf 16845873339)) (node (lf 6376087579) (lf 123159531028564) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 8707754993589701623822) (lf 2023639) (lf 2023639)))) (node (node (node (lf 73733) (lf 70927023841345) (lf 73733) (lf 73733)) (node (lf 6912598055) (lf 1144021518205829148) (lf 6912598055) (lf 6912598055)) (node (lf 35738356260897) (lf 1080958479038251036) (lf 35738356260897) (lf 35738356260897)) (node (lf 15504007331) (lf 14899634270) (lf 15504007331) (lf 15504007331))) (node (node (lf 97316511015049) (lf 3440927) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524477583) (lf 878307492936286266) (lf 97318524477583) (lf 97318524477583)) (node (lf 12027736546106338197510) (lf 6862963506918730334248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 8190993954647226564616) (lf 16040960235) (lf 16040960235))) (node (node (lf 50031738740763) (lf 3244363) (lf 50031738740763) (lf 50031738740763)) (node (lf 417831) (lf 131956831969382) (lf 417831) (lf 417831)) (node (lf 14698586323) (lf 9150422825756193669166) (lf 14698586323) (lf 14698586323)) (node (lf 16175177905) (lf 12617121852) (lf 16175177905) (lf 16175177905))) (node (node (lf 122608365592731) (lf 3416479) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860061) (lf 1144019868133081152) (lf 68723570860061) (lf 68723570860061)) (node (lf 1567320846287716436) (lf 1117024663211278420) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599003) (lf 999883785980477466) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9597689991) (lf 141304358772929) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606218145800) (lf 864783491727163403) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96718788228421268019740704) (lf 900825489059872796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099008066820260036) (lf 1112497969141694478) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 12147957907) (lf 3457327) (lf 12147957907) (lf 12147957907)) (node (lf 35737416622121) (lf 1035935129564659776) (lf 35737416622121) (lf 35737416622121)) (node (lf 876623) (lf 1008911880922071080) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 1071931485487497224) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 51129505521691) (lf 3178845) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 810733704497758236) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443482325) (lf 131956429193268) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 129755660517446) (lf 1859795) (lf 1859795))) (node (node (lf 1297071879269629980) (lf 107212585435160) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115557187741) (lf 136355549151352) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717661) (lf 1144052858850623612) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419772) (lf 1153009474127659040) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1188972293469052932) (lf 9482761497348356702400) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 102266259734690) (lf 878300894926897196) (lf 102266259734690) (lf 102266259734690)) (node (lf 141300197695649) (lf 1144037461124431900) (lf 141300197695649) (lf 141300197695649)) (node (lf 16711999717) (lf 107764152664132) (lf 16711999717) (lf 16711999717))) (node (node (lf 2080579607) (lf 3473719) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 16107765955) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832738501) (lf 9298275998224501112872) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007367613317292) (lf 87971265249306) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 990895282853224602) (lf 3359079) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711622837) (lf 1144001176435408926) (lf 16711622837) (lf 16711622837)) (node (lf 8120885333) (lf 9150611983537613340730) (lf 8120885333) (lf 8120885333)) (node (lf 16712114389) (lf 140753327095916) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863938193) (lf 125357412974692) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100905971869) (lf 1008908581313396760) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025162959) (lf 10335182874) (lf 123710025162959) (lf 123710025162959)) (node (lf 139104664527037) (lf 8781532987974186729532) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358887615) (lf 8781713137456840015942) (lf 77978150488493595035746308)) (node (lf 6778363945) (lf 878294296783290396) (lf 6778363945) (lf 6778363945)) (node (lf 12953575599) (lf 6641584557038233780252) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 13289021510) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9961593105863866925062) (lf 3391763) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61027123601455) (lf 131954482987054) (lf 61027123601455) (lf 61027123601455)) (node (lf 11953940565910645915652) (lf 123158725378078) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664420122792) (lf 96766150443016) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10805780631) (lf 3195205) (lf 10805780631) (lf 10805780631)) (node (lf 417811) (lf 16107962563) (lf 417811) (lf 417811)) (node (lf 16040714383) (lf 1008923975818592300) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017710) (lf 140748226822176) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88521357615255) (lf 3539315) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 864790094165835828) (lf 16845856923) (lf 16845856923)) (node (lf 14832853203) (lf 16107962568) (lf 14832853203) (lf 14832853203)) (node (lf 17249018041) (lf 8707854072781503954958) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 13221568645) (lf 1729453183866994752) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 963877533244899358) (lf 15503532199) (lf 15503532199)) (node (lf 35738222010417) (lf 1080959578549895196) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778806341) (lf 15839158380) (lf 6778806341) (lf 6778806341))) (node (node (lf 96766755192968) (lf 3244321) (lf 96766755192968) (lf 96766755192968)) (node (lf 131403519221903) (lf 1026927929907249210) (lf 131403519221903) (lf 131403519221903)) (node (lf 127008023044231) (lf 1008901985317273640) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943843) (lf 6936696422425988169736) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590957989897410068490) (lf 3178833) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515687) (lf 138554572824700) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 1080989266572247086) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 130854501072956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8191075032088930599054) (lf 3383707) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221912093) (lf 136352864796792) (lf 35738221912093) (lf 35738221912093)) (node (lf 1567320846287667228) (lf 1117015867252473942) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 17114816699) (lf 7231970441589584003104) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10134610055) (lf 141304224686305) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 954870334661230632) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197744829) (lf 1026930676673052700) (lf 141300197744829) (lf 141300197744829)) (node (lf 13208400242012121219110) (lf 882793495881351200) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14295474329) (lf 3244337) (lf 14295474329) (lf 14295474329)) (node (lf 1369129474381430828) (lf 1116999922857476160) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12175328519692063621130) (lf 123158725460008) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091621) (lf 84671925010446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1279072875734867994) (lf 3293533) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 3825639449) (lf 123155772473372) (lf 3825639449) (lf 3825639449)) (node (lf 5839151175) (lf 9298276004821570879540) (lf 5839151175) (lf 5839151175)) (node (lf 2007157) (lf 14898937936) (lf 2007157) (lf 2007157))) (node (node (lf 88521357631633) (lf 107213927612460) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100906021045) (lf 1144050654458658936) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811278492) (lf 9127223304) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768221) (lf 7305793455477668479024) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344124066) (lf 123158389948460) (lf 128655344124066) (lf 128655344124066)) (node (lf 9445602264933595545760) (lf 1135039057962696732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175128777) (lf 999906881429028932) (lf 16175128777) (lf 16175128777))) (node (node (lf 10671562903) (lf 3359035) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607917) (lf 123159530987604) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695823) (lf 6862999537914772619308) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 108861986488346) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 34636831121435) (lf 3539303) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416524441) (lf 783720902826508332) (lf 12416524441) (lf 12416524441)) (node (lf 189124053745748) (lf 123158725656640) (lf 189124053745748) (lf 189124053745748)) (node (lf 16980549813) (lf 693632413309550606) (lf 16980549813) (lf 16980549813))) (node (node (lf 123708011454617) (lf 16107724944) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697948) (lf 131954818351128) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025097375) (lf 12013797408) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345131196) (lf 8707755023276515573828) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597573) (lf 140203773386943) (lf 1153052355081388112) (lf 1597573)) (node (lf 10773348927599370633250) (lf 109964250284060) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12819325087) (lf 8412471988117571960860) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 1466448) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 96217938927759) (lf 3195163) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142112670088899641358) (lf 878307492533633076) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8412670172896167502018) (lf 1035951070201561118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117024664285675688) (lf 9127460872) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 12416458905) (lf 3342661) (lf 12416458905) (lf 12416458905)) (node (lf 1466515) (lf 138553499082876) (lf 1466515) (lf 1466515)) (node (lf 22549241934) (lf 1135030262943416364) (lf 22549241934) (lf 22549241934)) (node (lf 9372022478413690945710) (lf 11811815472) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521357582479) (lf 3424633) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 123157785739322) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846151899) (lf 136355549610104) (lf 16846151899) (lf 16846151899)) (node (lf 8389615707) (lf 8117360110635189665818) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1543577607) (lf 141304359002353) (lf 1543577607) (lf 1543577607)) (node (lf 15503581351) (lf 131954482855966) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567457) (lf 1008905283046899740) (lf 70922862567457) (lf 70922862567457)) (node (lf 13134604257418382426180) (lf 15973376110) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1135014320964337722) (lf 16040583343) (lf 16040583343)) (node (lf 8486466154191170060422) (lf 1008905283852206120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056427) (lf 8191075019440519381000) (lf 2056427) (lf 2056427))) (node (node (lf 120409073901723) (lf 3293521) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466535) (lf 1144052856904466556) (lf 1466535) (lf 1466535)) (node (lf 6241820741) (lf 9150422829054728552500) (lf 6241820741) (lf 6241820741)) (node (lf 2007251) (lf 120959433146436) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140077751713934) (lf 3539327) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810925) (lf 123159664787542) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766813) (lf 1135032465456332900) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889607277) (lf 8191237162221244547104) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 13356032135) (lf 141303956250817) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802173576) (lf 1035935127954047016) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115557171377) (lf 8412670146501176623132) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007335) (lf 87968916832288) (lf 15504007335) (lf 15504007335))) (node (node (lf 14295670941) (lf 3375413) (lf 14295670941) (lf 14295670941)) (node (lf 97318524526737) (lf 117661167542358) (lf 97318524526737) (lf 97318524526737)) (node (lf 1925325) (lf 1080980470076440616) (lf 1925325) (lf 1925325)) (node (lf 139104127590605) (lf 107761669537806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 121506840682651) (lf 3244383) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120705081) (lf 774706006990356510) (lf 8120705081) (lf 8120705081)) (node (lf 122609976631495) (lf 123158725607482) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 122060555403356) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863954585) (lf 107215269789760) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557138605) (lf 1008893188150378520) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364451415) (lf 846775145363636232) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067049149) (lf 8781532981377116962864) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 110512261177481) (lf 3178761) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477755949) (lf 131952938606636) (lf 59927477755949) (lf 59927477755949)) (node (lf 1597507) (lf 900812295054360606) (lf 1597507) (lf 1597507)) (node (lf 15503794345) (lf 1071964475467087940) (lf 15503794345) (lf 15503794345))) (node (node (lf 14429642899) (lf 3506491) (lf 14429642899) (lf 14429642899)) (node (lf 132503030800529) (lf 123159664312331) (lf 132503030800529) (lf 132503030800529)) (node (lf 5436465167) (lf 7084387488397454164012) (lf 5436465167) (lf 5436465167)) (node (lf 13503516619794991923246) (lf 129752707727386) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 52229017165839) (lf 3244397) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 109962706681900) (lf 1531963) (lf 1531963)) (node (lf 189124053729304) (lf 1026943873228505152) (lf 189124053729304) (lf 189124053729304)) (node (lf 9298276040562678857908) (lf 7231970431693979353102) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8265006124671624773784) (lf 878287699444989976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1564735) (lf 1080981568514342936) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 12013928496) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445872510601273245884) (lf 1071964470836330564) (lf 9445872510601273245884) (lf 9445872510601273245884)))))) (node (node (node (node (node (lf 286725) (lf 115457138711704186634747966) (lf 1062958370958999622) (lf 286725)) (node (lf 1368227) (lf 123158389784600) (lf 1368227) (lf 1368227)) (node (lf 4228341807) (lf 1135030261601239064) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 12617441340) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7379454317793297612932) (lf 3326217) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906349229) (lf 878307492130979886) (lf 15906349229) (lf 15906349229)) (node (lf 1630403) (lf 1080959578684112926) (lf 1630403) (lf 1630403)) (node (lf 16711983273) (lf 135805524607056) (lf 16711983273) (lf 16711983273))) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 1117010368419266646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6375989263) (lf 1008911881190506540) (lf 6375989263) (lf 6375989263)) (node (lf 132507192058031) (lf 107762877497376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52228882915343) (lf 3285391) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819341499) (lf 864786795630952494) (lf 12819341499) (lf 12819341499)) (node (lf 6241869851) (lf 1117024661869101120) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 8781532962685419290638) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 131954482839580) (lf 1368103) (lf 1368103)) (node (lf 9371810785588751483038) (lf 7084324429206577840156) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7181492323) (lf 14764925020) (lf 7181492323) (lf 7181492323))) (node (node (lf 927837191354318991) (lf 3490077) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819243183) (lf 1116999922052169780) (lf 12819243183) (lf 12819243183)) (node (lf 1630279) (lf 1135039058096914462) (lf 1630279) (lf 1630279)) (node (lf 7449960547) (lf 140746616209416) (lf 7449960547) (lf 7449960547))) (node (node (lf 32437673631771) (lf 3342663) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443220149) (lf 1117018065000661092) (lf 16443220149) (lf 16443220149)) (node (lf 6107619411) (lf 1008908582789791790) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 140749300564016) (lf 16175194289) (lf 16175194289))) (node (node (lf 87421577519247) (lf 3219847) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 131954281414720) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 1026943874570682452) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 8191237158922709663770) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4764852231) (lf 141304358969537) (lf 4764852231) (lf 4764852231)) (node (lf 3825606697) (lf 878297596123529256) (lf 3825606697) (lf 3825606697)) (node (lf 96718788228421268288241712) (lf 8412553052910864777244) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 17180917879) (lf 15906676933) (lf 15906676933))) (node (node (lf 1728659) (lf 3457325) (lf 1728659) (lf 1728659)) (node (lf 1450033) (lf 963877535526600768) (lf 1450033) (lf 1450033)) (node (lf 13490495625) (lf 8486340035802906968104) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 891787498379329544) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 981886983952621714) (lf 3211609) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1368215) (lf 711654512695427100) (lf 1368215) (lf 1368215)) (node (lf 14295916741) (lf 131954818580532) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 13288210502) (lf 2056419) (lf 2056419))) (node (node (lf 35736342732825) (lf 13423370251) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 138553498665084) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709890863261) (lf 139654084690046) (lf 123709890863261) (lf 123709890863261)) (node (lf 70926889361469) (lf 999887084515360800) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1188972292462395396) (lf 9482770506747171569856) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12550791331) (lf 1135014319756378152) (lf 12550791331) (lf 12550791331)) (node (lf 141300197728417) (lf 131956428996636) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143297191) (lf 882808893070671932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954862087519223940) (lf 3359031) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106114751783057) (lf 126457260564582) (lf 106114751783057) (lf 106114751783057)) (node (lf 1925315) (lf 1144037461929738280) (lf 1925315) (lf 1925315)) (node (lf 8855504637150434525356) (lf 129751902421006) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832378013) (lf 3375461) (lf 14832378013) (lf 14832378013)) (node (lf 12953526453) (lf 131951999713310) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 131956429242426) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564533) (lf 130856782774366) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677893785) (lf 117660831580246) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472861) (lf 1008905282778464280) (lf 139101174472861) (lf 139101174472861)) (node (lf 12913288357382577569822) (lf 12013649934) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304224653501) (lf 8781641067768174051376) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 286727) (lf 141304358985951) (lf 8781641079862801956934) (lf 286727)) (node (lf 6778331171) (lf 1135014318682636312) (lf 6778331171) (lf 6778331171)) (node (lf 8523341871) (lf 1080950782456741916) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 13154312260) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 221195) (lf 3260687) (lf 221195) (lf 221195)) (node (lf 26941189316623) (lf 1026927929101942830) (lf 26941189316623) (lf 26941189316623)) (node (lf 1459221260487139394) (lf 9150422816960100646942) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16174882985) (lf 78074452492296) (lf 16174882985) (lf 16174882985))) (node (node (lf 3825475609) (lf 3522881) (lf 3825475609) (lf 3825475609)) (node (lf 434227) (lf 126458871177318) (lf 434227) (lf 434227)) (node (lf 13893165199) (lf 131954818514988) (lf 13893165199) (lf 13893165199)) (node (lf 140203773452463) (lf 122056528871456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86440483642843358226989070) (lf 3359091) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 138001394393243) (lf 131953073455150) (lf 138001394393243) (lf 138001394393243)) (node (lf 6107586587) (lf 131955624050772) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 8781541969884674048014) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630585349) (lf 70927023808577) (lf 4630585349) (lf 4630585349)) (node (lf 11342766243) (lf 878294296917508126) (lf 11342766243) (lf 11342766243)) (node (lf 35738356162593) (lf 9150359765465805717532) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 14899142750) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 97317584773263) (lf 3490079) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221927) (lf 109964250529850) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211393167559) (lf 7084324435803647606824) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726115) (lf 6936669400828223897608) (lf 15906726115) (lf 15906726115))) (node (node (lf 85232590831888008332066826) (lf 3260747) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123072213014) (lf 1117019164512288870) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698602707) (lf 123158725509166) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347121) (lf 120958896275516) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 122606218043535) (lf 3473789) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977645) (lf 117661167124566) (lf 35738221977645) (lf 35738221977645)) (node (lf 1567303803656110108) (lf 1135039061720793172) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980598971) (lf 7231916398394055458848) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134560903) (lf 141304224751857) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 864783491928686632) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228420168508112928) (lf 1008911880116764700) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1892455) (lf 1112511164086730778) (lf 1892455) (lf 1892455))) (node (node (lf 14295441555) (lf 3522863) (lf 14295441555) (lf 14295441555)) (node (lf 35737416605737) (lf 131954280759307) (lf 35737416605737) (lf 35737416605737)) (node (lf 647179) (lf 9150449844055423057960) (lf 647179) (lf 647179)) (node (lf 139104396091627) (lf 8781650052977196253192) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 51131384569883) (lf 3195229) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515577) (lf 837755302262030364) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 1117015864970772532) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 130855172161606) (lf 1859763) (lf 1859763))) (node (node (lf 1297071879269629976) (lf 107212853870620) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 139101174472891) (lf 138554572406908) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344076) (lf 1135043461646352504) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658288700) (lf 8781641058972081029152) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 84122371432583) (lf 3162371) (lf 84122371432583) (lf 84122371432583)) (node (lf 128654538801314) (lf 864785690951942188) (lf 128654538801314) (lf 128654538801314)) (node (lf 141300197630113) (lf 9150611967044938924060) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023753) (lf 135802840023108) (lf 15504023753) (lf 15504023753))) (node (node (lf 5838675991) (lf 3506487) (lf 5838675991) (lf 5838675991)) (node (lf 97318390276241) (lf 136352865214584) (lf 97318390276241) (lf 97318390276241)) (node (lf 15906480325) (lf 9372062974519473537064) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 96767358402586) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 864783497096069160) (lf 12953526441) (lf 12953526441)) (node (lf 5839167513) (lf 9150620990736868098106) (lf 5839167513) (lf 5839167513)) (node (lf 16712114357) (lf 140753461313646) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454621) (lf 126456924602470) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905906333) (lf 9150422813661565763608) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202833862871) (lf 12013748250) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 9445615774628938547260) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1106053) (lf 141304358756543) (lf 1062970465587003472) (lf 1106053)) (node (lf 6778429481) (lf 878300893853155356) (lf 6778429481) (lf 6778429481)) (node (lf 12953575583) (lf 6862945485923151052828) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474209) (lf 13288529990) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9961593105864873598986) (lf 3522835) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 1116999921649516590) (lf 61026184060943) (lf 61026184060943)) (node (lf 117111747322053) (lf 131954818400286) (lf 117111747322053) (lf 117111747322053)) (node (lf 1080990369708572840) (lf 103363220307976) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10268893321) (lf 3227973) (lf 10268893321) (lf 10268893321)) (node (lf 1482931) (lf 136354475827320) (lf 1482931) (lf 1482931)) (node (lf 1071978770998018190) (lf 1080981569856520236) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 103365904662576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521357615247) (lf 3252619) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 131953476108340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846135515) (lf 136354475868280) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 8781641049076476379150) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1613957) (lf 1729453183866961984) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 123158389833758) (lf 11745419427) (lf 11745419427)) (node (lf 35738222010401) (lf 6862999529118679597084) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852630117) (lf 15838666860) (lf 7852630117) (lf 7852630117))) (node (node (lf 96767761850510) (lf 3277089) (lf 96767761850510) (lf 96767761850510)) (node (lf 11745419407) (lf 1035935129162006586) (lf 11745419407) (lf 11745419407)) (node (lf 8486466157489772093634) (lf 6862999535715749363752) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846282987) (lf 7231844327605877866504) (lf 16846282987) (lf 16846282987))) (node (node (lf 102815008792731) (lf 3211601) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 139654084452478) (lf 1515671) (lf 1515671)) (node (lf 6241820755) (lf 7084387492795500675124) (lf 6241820755) (lf 6241820755)) (node (lf 2023669) (lf 140750105870396) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 139651399680126) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890978005) (lf 1080989269256601686) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 7305793446681575456800) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208351879) (lf 141304224686273) (lf 11208351879) (lf 11208351879)) (node (lf 12416589993) (lf 963877533915988008) (lf 12416589993) (lf 12416589993)) (node (lf 106115691323553) (lf 131954818383900) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400238163494748198) (lf 1112496870838009888) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 12147957893) (lf 3260721) (lf 12147957893) (lf 12147957893)) (node (lf 1369129474381430824) (lf 1135014321366990912) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1695949) (lf 1026930677478359080) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 87970459942926) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1279072875734892573) (lf 3342685) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8120639541) (lf 131951865495580) (lf 8120639541) (lf 8120639541)) (node (lf 6376054855) (lf 1008911882130030650) (lf 6376054855) (lf 6376054855)) (node (lf 8389599349) (lf 15838576720) (lf 8389599349) (lf 8389599349))) (node (node (lf 123705863954589) (lf 107214061830190) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399599773) (lf 1144052853481914492) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298154428528259072156) (lf 12013600776) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768189) (lf 882802289357127728) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 1026927928967725100) (lf 1417261) (lf 1417261)) (node (lf 9445602264933595480224) (lf 1144046257217454108) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175128745) (lf 1112511166905303108) (lf 16175128745) (lf 16175128745))) (node (node (lf 10268893319) (lf 3391803) (lf 10268893319) (lf 10268893319)) (node (lf 132503030833297) (lf 131955624009812) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465223) (lf 7084360466799689891884) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 10335420442) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52229017165851) (lf 3441003) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 810742500590780460) (lf 16711622825) (lf 16711622825)) (node (lf 189121772027928) (lf 131954818678848) (lf 189121772027928) (lf 189121772027928)) (node (lf 16443547861) (lf 7231844330904412749838) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454609) (lf 136352529252472) (lf 123708011454609) (lf 123708011454609)) (node (lf 9298023808194401632412) (lf 1135017067461705752) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202833862815) (lf 10738393120) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 8781541999571487998020) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106334) (lf 8781713149551467921500) (lf 1204359)) (node (lf 10773348923201055637508) (lf 954870333855924252) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 17114325179) (lf 1080956280014962716) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668512) (lf 974928) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 113810124972175) (lf 3244315) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567662002214) (lf 109964250480692) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7822338331541218279556) (lf 131956429013022) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 120955406614536) (lf 1925227) (lf 1925227))) (node (node (lf 12416393353) (lf 3162439) (lf 12416393353) (lf 12416393353)) (node (lf 1482805) (lf 139653010145347) (lf 1482805) (lf 1482805)) (node (lf 22549241934) (lf 1144037462198173740) (lf 22549241934) (lf 22549241934)) (node (lf 16175194349) (lf 120958090969136) (lf 16175194349) (lf 16175194349))) (node (node (lf 122606352326807) (lf 3449251) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026781) (lf 131953878761530) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070875) (lf 138554572865660) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 7231970438291049119770) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617319431) (lf 141304359002337) (lf 2617319431) (lf 2617319431)) (node (lf 15503515783) (lf 1116999920575774750) (lf 15503515783) (lf 15503515783)) (node (lf 35737953509409) (lf 1080962877084827676) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676963) (lf 15972884590) (lf 15906676963) (lf 15906676963))) (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (node (lf 16040452239) (lf 1144021520219095098) (lf 16040452239) (lf 16040452239)) (node (lf 8486466157489704943750) (lf 9150395800859894513704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 8781370829800298774536) (lf 1941613) (lf 1941613))) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466519) (lf 711652313672171544) (lf 1466519) (lf 1466519)) (node (lf 7852499029) (lf 9297996781644673400884) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 122058944790596) (lf 2007219) (lf 2007219))) (node (node (lf 1318945) (lf 3178881) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 131955757809750) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928845) (lf 1117019166458445926) (lf 123709890928845) (lf 123709890928845)) (node (lf 68727732019293) (lf 8707745996286051516448) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 7305658333200028598407) (lf 141303956119745) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468579) (lf 131954482937896) (lf 11745468579) (lf 11745468579)) (node (lf 106115557171361) (lf 1008923974744850460) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911047) (lf 882803945067020336) (lf 16040911047) (lf 16040911047))) (node (node (lf 810733705035399300) (lf 3391797) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132503030849709) (lf 15034023947) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695939) (lf 1035951070872649768) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 108861181181966) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12684861595) (lf 3277151) (lf 12684861595) (lf 12684861595)) (node (lf 3825541145) (lf 864777999537930270) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 131954818629690) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 129757136912476) (lf 8389566565) (lf 8389566565))) (node (node (lf 106113677910161) (lf 13422952459) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557138589) (lf 1008898685708599320) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364451359) (lf 1112497968739041288) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719085) (lf 8117459201921619902512) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 110512261243017) (lf 3211529) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315365933) (lf 131954482970668) (lf 7315365933) (lf 7315365933)) (node (lf 565315) (lf 1008898686111252510) (lf 565315) (lf 565315)) (node (lf 16712081637) (lf 1112519962998456388) (lf 16712081637) (lf 16712081637))) (node (node (lf 10671546503) (lf 3522875) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607889) (lf 123159665205334) (lf 132504104607889) (lf 132504104607889)) (node (lf 6375989319) (lf 1080966176693501996) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 130852219371546) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 52231030448159) (lf 3260781) (lf 52231030448159) (lf 52231030448159)) (node (lf 11584834534455804051482) (lf 123156846215212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 131956429291584) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 7305757407988951777294) (lf 991351) (lf 991351))) (node (node (lf 8265006124671624773776) (lf 878294296514854936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592315) (lf 1026943870544150552) (lf 4362592315) (lf 4362592315)) (node (lf 122609976598687) (lf 11812134960) (lf 122609976598687) (lf 122609976598687)) (node (lf 2089087) (lf 8707854102468317904964) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p44434 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d1c27a84fd09f63e3c7c88f8d202a068c8a54f9189fa43d476f4f8f9e9a13ec27e8613223a136c89a87bb09ea1f1487a8f8f1f22442c40981d5033e181485f85d2a1eb44d43e284fb09b613d40d18f5122163d3a726d1951e8e3d3427e84fb0b2643d489a87bb09ea1f148a88e4d1f1e3e44308913d1026173c8608604a2a313ec89a87bb09ea164c70c8f511e9e184489e88130b9e06bc8a850f5a1ea13f47a350f5a32a43d47a3916322c23d328b1d1631dbd458676f84fb09da45bc16384f5099a3d3c8a5816f035645848c8519785162dea87ad1951e8e3d3427d82c7016e458c05d804d09da45bc87a8f4ea32b3d1c27c8f4aa327404c80485052009404e27d84f9202543d687a816f0356458426691918d8e18e479c50f589ea43d28c7c6390d8d46362ce86b709d5462e0b385d0a313167c0a15187841609d2885c615221546164098718a3071da43fd51818c2642462769090a2ff122c3a9517d8b2645228bdc02501bd45e608681d09203269c480517786e211c28bac11b010545868b08ef4a2e714d42d95163a2e606ac8b18f08a2e70524784912b22c544d689a8f46a2e3261c481516f84fa3d328b6c4fd1dbd45ae01080a4a2a3454430251698e4a203438c5167930e22da8b2c8d305a9458e0a58ef4a2c3133c2658979134a226c09882bf06fa457e35c915d851609c28adc8d322b3269c4a751578492019a8aac72522a71ae438c51518a8a159a8a7c6b904ea00a42755131804244c28a6c14f0b61452e15f80a6a26b3fc489a51498d7213aa8a3c24905b145162c9860aa287029c8a0c0a9227f013405d513d8b26204c308860a9fe309e413d8ff0a27705442d85139818a1ff289bc04d0156028a89ac4cd1e9a1b244bd89a7226724dc2915131878a44be1be912d8d7209d2895c0c52253167c0a0512784924496291912385b2448646c893ca23f1e343c4860ea23b136c26b911b8f1a1e2430251198362108c05451178e4e1c5a88ac0af22270ad40525111834643d2887c38b028522864c388a0a21b1ca438c510b9026182a884c035010d1f8e3eb87e30ea5441e02984c30975441626e84d70e4a197c389510384920b4a880c6c921ff18344aa50fd88b611b41a650fb863a0c6c01550f98242020a87bc65f098212ea87ac2bf015143ce15f80a491b3258446c50f1832e0502877c1a30c0d43b62438235069a12ec25e822f0a1600ac2988564a1d7096c08f8086a1d300dc276854b093d41ae278906aa1cf06740d0834c930308ac812460d92c22602304c60d09c21822872c4e309d2181a871c7090e0613aa870c0fd0ac9428e3c4841f2145208e3c4882287b30f643d787f4911322244d2887ca1bf184c2ea49339266135286ec915126d436e1b680dea1b3106423950af80ce22064cb8880936742bc4d950d7911643564d3897aa0a71e1c82950d386f2414a868c419109611e21c1c311024e0e0a867c3110705433619b83330365432e4da89b2a19316340c3812ea18f0d0c23c50c583de11da861c1eb08ed24564d38914a183040485fc52b0acd42f64918997111942ee4ac89a51269243e4878911136123864cf88e091eb26d447a487591c20e0443a88f8a17318fc3a941b983720c8a472c3110812049c3bf836301da239285bc41708f142d63a487f6a167108c38b507b86de106417d847291cb0644197907b115921e643c88e486470c3c19150b18f121ea440f50af936a2662856c6d90ff142ae486899d933e2672854c7a90fe906e646f899a836b06d41a181b8a14f269c45950a58eea1fda4c7c879121d25ce4c6897290f721ec4c7873491bf26b446f50a38f6a208a473c87b11ce0cba462c90d133e23124b6c9b512d91d2e3a5834c91332424222487790ee2262850c3190f121ed43a94329862e0ca284fc1690fe93f667ed87c31fb14276203909b8f3e0e061888380a1331ea441047fd8b3205023fcc7fd0e721fe260ccc1919720e94661509786ba0d5c65c50958f1a03e42958564a1271dcc3fd504788023746226847b865e411c484447788f60ccc23b4d879b0e373c4168dd0a123059c2a585d0a11f066c846c0c50281422e42684191045422609181a50699421e1b881db0245421623584590699420e4be8917932e245a840c34108e5251e48a89a7128d0a86150907f865e41f6465907b933e23aa25dc48709752fee5fd8343104941e639c87490aa123364c688cca0ef03e40914bfb8f1215943a4881e97f330145fd856d17f141d605180a5010a020c080842106ea08d2839c2ab0e2d41c64c38952a0df11fc31c8031092541b611c82370e2d41ae35984eaa0d31ab4275506784161d4a832c11b01bd418e018847f0926088c830c91b117f258445f505f8b361d4a82ec389033204fa82dc297012941662cf84eaa0af00c482ac2490082019a829c7690f2d02560468094a0a30aa4052504f8042006c826c2590109412e1b88478a09326b44c8491f934a247a823c9b511cd41162c085e6a087011c04a503b884a1ea481d5041934a222281fc119069940f64d2889a917b265c45e503b8f1217dc41f8822846b1e2c11a834ca073107c3da8396a06f1454054503586e207c409150338f121c3c818c23d0cd140be177828aa05b03e42b2502b84ae09441a64db98f061e146dc502987fe1004696502780b612fa812c6230ca9) (q (ReplayFast.packedGroup 6 0x434e3c390d2a1c314c487050998f12426283dc84b20f5422e3c4908aa12f0d8484b44bf890e12fa25bc487096d409e2439026903f1e2440f48278f12209a410c789104114ce2448532893f121424f48258f1220923cbc7870f2d40c63c590308cd31e2c33444bd890e12f225cc487097118be245862e893b121424e44a5890a1292251c4850945128624284a0a05b1e3481645638f1a158a2b5c78d0ad515963c685648ad31e342b451db8a2a476a6dcc77f1b714846057920f80b2143c828495f930e257a906c02504ca0512905c91510fd47462cb91d0a3fb02bc08d91b704aa093c87391fd03f148262ab84d5095624ac4d38920a40f135c27085d0a40b0ab41a6498992c22622901c5970b2a480632086490ea547fe40186fea1df144c2c9861321dd444e28a9112a3fb439c057845705c20d3402a80a0a3f7059c08d8202a3d3046c8f451f988d247c28fbc7af04e507ee046887f11160194049810702de07ea8f8c04f23e147d622b82b3061147ce3278696a3e301441a651e9a3d203828f7c6a10dfd47b619788eb133e232c14f51eb8a22164c3098606a3d3007c04051e78ade0192874c48521d1221e4838886a3cb05743fe408b84b2022604480170115478e35c82ab04dd478626591df8f9616c28eec041223941261978735209223a28edc057058202928ecc7710ff5475e1b880dea3ab14b42d251d3834e0d328e8c5950ea5464e8c984ff0a02406a87fd0ff0d9546b612d834c85470a8c78548f1865e2444478518390d2460c435489d934e227245bd1ad116d461e35d9186a14f0d3402b82b70151253e853894e92a746b44a951cf8d3a1a6c3148668a39b1e4c43651c58b3e06ac8e251cb9e0a3bc40a68f2ea393110c3e18baa9fdf12242754feb9fd61f0c7f75039863240e28e3c953130e24628e2c1412387007c05151c19eba053c77d51bf832e44e28dec7b3104546ee3e586c8a3730aec1a651b7809a46d60198080a25701048954397863210741cb51b1a362052c0a88ef8a3670afc81b51b19e1a46be0a78eec94d7291453882cd14d545ce3e58baaa2cb0c641cb5155857e1ae413745678f1a159a8a3c7530d6a122c275513188720b52895c87f223b04340324e4d8d7a1d4a036ce4d09ee3cb4726850309ee01b47704971851a440a481c99f12e101b60368e4d09fe13dc48181a31ea925ee35c82709207393403691b109fe13dc27a9137120644744bd8e9ca23b3d540a48f53029e44ac77b497b92f63d547ab84f5227a3d6c13c84cd0f8a1b244c1911d11b7241c46d511d84f2451a4bdc43b09ea3d548aa8f531eb6053c88e859f1ded240e72684f71eae39348b2897b236209e427a84cd22e6240a4bdc4f709fe3d5427b91b109ea44f47ab827909ea13348d789038d9225ec4bf89a7130e234c48182d5051a44c405451af89ee1f147ad51659c9a13dc27f8f551c9a46c48b2843b085201b472684f709ea3d6c30a8813223a16748d787fb0ed21c9443551af8e4a21a28b9c4f722e61f2c7ab517389ee3d4a8b2c4ff09ee3d5421d84f722ab13d489e8f5aa1eb14ac3a9507d8e4a1e54432406d9c9a13dc0368f2c9323264439a489b9026455205fc2bf0d7243d2036ce4d09fe13dc7aa8e4d0a0613dc7708e4d09ee3d5c72684f700da3c2c05f8439099a132c13e907d02de06ac0b68f530f961b244bc897b12fe26944d38987113622cc481895322e646ca83ece4d09ee14047ac82c709ea0afc8a148af90c230b2267c965115d02fe0a88f5280db3934036850309ee3b8427b8f5709ee14048d786111e1610e416384f5099a09f405f816f03563d6c3e286c912f6269c4598f8f0547052c77b40bf88ee450c05f8149029644e477b40bf857e407439987c518a217246c4406d9c9a41f428184f7235e3b8427b85931e163d5c21c84f7099a09f4036816f03563d6c3e286c912f225ec4bf89a5134e261c44d88d312060b6416a8e1f1dee052c11485010a06133c26583c5078e0c441a98407025e02fc151406d84fa10e4163850109ee13d426691430c160a3403687c50d9225ec4d3916480db11dc80e870b00d9467624284c721d141f672684f7233a3d5a151c32f20fa0a8a8b0d1610ea54676726850309ee46bc8ce8ee0a35f13fc27b8f54a33b393413e84cd235e1b248d8897b134e234c27b82c709ea467489e87d5036206ac785843905aa3874146839722bd46ce26784cb1dee052c09783c7039202f418f810701c546c628084f71eb146768ce8e4ca35f393428184f71dc21eec27f84f71eaa467628084f7058e13d47ac8725102646728d6c987110546ae086806aa35305dc8d3c10d039546962d791a3a2b224da8d0c1ab2255467e4bd89a7126d4676434886306e611c40d882c30c1613a438c4e4d9c9a3caa8cdc48509da4522036c28b1a1101ae036800100d508060838200a3330d0c23851958a92150c35a51918a9645be242916ea10f03d4843516f806e1292860c78d2181458e48a88b2a2c3122c35d84eaa2a31af435d8752a2970afc8a950df8b26437a89ac93f1173241c45c50bf8d6a13aa80ac78d217d1ad635b86b50ea5393689a8e4d202944760d1910aa02b3d343e58f489f1f10e40e64e4da26a39347c79015232943d613a8021015140563dd85930c26059c2ea4f8f9f1e46527c8d0fd069a1e544364f8f9c9a) (ReplayFast.packedGroup 6 0x4148dc533785820b0c1a653358a8a4b528dcc2b723714cce2b781caa66306bc0d8834ca40b108490245318a62159a828c0ad20a14cbe0b080c502894cb68ee804124a313fc928532b818e4ca62ae8532a64f23fc39a5325866606da991c1770b1a04ba990c05500ae0d328e9c1a923a54c7e287848720d54c7696a84ea9143161c0b988a1025d4c6e08f91f0a633081c1a648c391ce230c12653178e3219ac38e53158c1e181c989c8130c414c468b3888ea61f045c1a6530d80ba0d32985c50702fa024a984c6b3050a1cb4373530789164a9a982c6a10d8d4c0e27887eb0a9a175a980c6ad20b14bfe2a992b50ea54bf626180370a96038407380f525f70dac09152f9821a45a297bc6b920b1270e28689c29113222403352f58cc612f2979c20b0c5d4ade3b792b6a5e313bc3239212811702c404552ef8066020a976c2a504dd4bae2838187012d4ba606f877b01c14b9e3d78396a5cb09dc13652e38346144c89b52e1815614548ed90e7226d4b7e055804d25bb145487952db8c2e175296cc20700554b5e2a9864f097d445628a9114a5ab1ac43578752a5a70314968c0df243a0382967c72f259b1f9437452cb895a0a343278716a4bf224414b925ea59347443a986b109d54b1e3239190a58b0afc13a52c391de256a960c48509de13aa95fc5a3072a051295ec2850dcd4aee01b84a0a42b1ab4286871f24294ae692680639112018a951c50725454ade1b68796a56b031c29952b3895a42f482152b1843603a618f80e381d2006407152af8d660a1413752ad832e02a2955c5a10ea54aa60579193056a476c0d0819d21ce40ac2348308a54f13c43718fef8fd61f648e88fef0ea54a960cb9244a47b065c91e9244a4b700dc92d52a3830e024a938c6b3050a49c2950c6b30dcd4a7e14282590e5a0c12355c9070d55492e01a924a83a702ac02681d30342067494ec24f01014a6e3ef8752a53313c494bc7e50dc54a5601d8066a52721b443592918f52209a947c0a503aa02a2946c41f0f6a209a85cc64521714a2e26b84e30dcd4a264b988e8a50f0a3416952858a561592941c6ad0e461b9a926c509249940fe356871f0dcd04ce2c381328243048481f52818ac2041293fc5810b5d49f648f8912a4f7106c8b252798bca257c492527789de192c3758773094949d63b987f6a4e7247c43e527189de1cb432386e6a20b204c882497d8d8e25f448b8492a497130c029808293231c944c88813249549be4098604a48323cc48b80310c724902936c7b7072d49ae1a680fb01fe00aa934d04101252286450888f0125499e3e186cca4cb10a40fe52638cbe12da82cc51120b1498604a889124bf2364169525d8c62496e29a84a4a4b3014c01552578f861b2292ad0950971455e0169156a4a70dac19452518aae21f448f84aaa49f47c4040524d8076416a925c4e90e2549264a5896ea48f24ac2608017094549160ac908ca4871d242b352418a7a125291fc0b104b20c2291ec4e10552029a91dc50f00b248e614680a8a46f14f424852358b0e04c2919c5470ea548c647f89bca45f1b24916c4d30b6148ae260849ea21705648855229803609ba913c4c7094548963278692a447262437e5221806a014c2618084a43740f42c3921b025d487e44b89b8a43b1dec194521b802623aa8fcc45723f146d608d91b4a32313b48c85219898243a290bc50d242b197c38b51c58076024a08ac115023a0d328dfc6610d29464e05782b50a2a029a8b4c03b00c9452e287805921e544f628780590151442e06280e0a1ef198412050eb808e43262ab84aaa1130a5c821498d830e263483ac00d012540968bd912ca0271a8414b86fe97f7184c2c985110c15270e32f84ba936b0164495424f849e09541a649ad808e12aa4d5c50f00b2028a4d3c4ed242502fe28a80be934b03d4844499f809a41d24cbc4f70a3923960e088e4932b1adc8b44993806643aa4c8c5112215263604790c893031e0c4c049878f122fea4c2c7832049195e3c186568cab1e0c32a449188fe124224ac47f0929123e23f848e892711fc249438586220e121bfc31106fd156e3c2855a8f231dfc3c848098f022022405c7811015201e3c08806826b023c09a4133811e04ca098c08f026112a624084a8895b1204256412f811e04ba04bc08d012d026604680988127023404944ab890212aa4bbc159237d25864b0919292d314548a549658a2647124b0c4f7202524ae28690f69223144489e40c19222030247fc91111fd233e48888ce915324444544907933e24aa44bc99f112d21ce4838872920b241c48248c1920e2302449c907112523be4d388ee802b269c00a48bb934e22ea4a2c9651289229e4b288a692b326344b448c7931a231a4a5c9ad132121c64d68870929326b44d548f7935a23da455c9b511550d964b08364928725844e14941930e252a294c9970a5124c64cb89489247265c4914929934a24a2475c9a511d521be4d2886e925f26944c2492d934a256239ac9950e6924ae4c987348d5725dc3554529928614a2494c9410a51135649784d491e724b426a48ef92561352476c93109a923ae49484d486cb23cc1b2432f91de0cba474c8ed065d225e475832e912b23a419740c1912e0302438c89501810056438801490e721cc00a486f90de0052821c503011a410a909c0350941))) (q (ReplayFast.packedGroup 6 0x324a1181baa5eb017497a530d80b64c321b6c76f06da0ca2a6ec03f11cd536e28084aaa9b3009400d80e49a37346c2b98d12a9af459ca3354d585ce09baa69c417036e0cdc23a54d18c464122a67c0590a1e12e2931c50d24c553361b88474a99703e42b354c986860ccc09154c78972142c30f54c580d6530e44089390a45530601d84fd27ce0192a5fd3c1095952f61798476a9770e745ca54b98aa652de28189aca96b061c8e254b389da1272a58c16b01c552be2e087730fe552b62fb8425104952ae17f80b6a74f159c9d3856481b31dfc1b180ed112d033e06c80cf005534061da83bb075234da612cc2519fa308c1cd8c2699fb30941cf83a519ed33d618b8d01295633ec1d68c22984b309467a83b119f952ae68083a7074a30c2680c319062e340467a83bf1849524618c8317292151b6a368f1aa39b1f848e654a9a952342c67d839b1a0152a6a548cfd074e33daa54c3a1076633d2a53c1670a9600dc07354a5805e528e27c94a1a8f6124aa4fc02f00c9527627c818729374fac04b549989fa0252a4bc2b9057a0d32a4ac16929271fa42e9549182d2119c3f483f4a91f190432c92f2a91b059c2e9548b922612424c6d03d2082141c4c654898c7e4742a43c31b04164742332c665097d508e210841d2259365e3cd94230f9e25244db424d88020b34114824c97e736445f985711b2d52161668229208d520e27e8096a90300cc05a547f808e140c04c547d89f21482a3dd0dd0a394db63ae936ca8f323d44d454778f161e243895475805a4a52a39c4fd0a3951c602d84baa76b0b540368db591b24ed26d5c5571b21368e16a93ad2085357e6af8c57024e325a5fccbf91b4636d42b78daa9b4715cc2b88da2a8df47c4043546d8aae3c82a35c6a109f623aa886c8132219511e0ad9446a8d305bc2a985e8a79f4f3c28f54679276147aa32c16f0c0d518e83a812ea8c30df4098545f8b0213e4477545d8b0e05349ab45d9808e12b22e9c5d309b61762a2dc4e9027a09d2a2cc391072a2082a2bc0ff01ea020aa2ac8030bcd267e01a84c3133d514e3598272a8a3145489b45b3a38e16ca482c90512ad513e08e84690405513608d803308ae118c23492d123e2030c94e544b823e512619280dea53b02c494e544789ba136c1c59445828a510e0128272a88314f42d6543f808212aaa1ec53d2877146c86e8490849b0d641265439818a23161c581448f5b468c28f46ed904a207c19986e58e721e5a226c6e509ba1bb211bc02b21f608dc1a6424d849a231422647ab8f561eb4275543786f2048aa1ac40f100d50ce2628053138550c624284ed09d550be3d4883f0fe550b63a683470abe19a2a15c7a5219d50a62099164a84f1d842d587cea84b016428780a4a8471e6c4034fbf9f761f0c7df5421907a108c3859098a83f1dd43d7916506660ca2a0ec82d2837101422454198e721cf42f785650686208aa0bc705104950562018448a82713e428c90bb0bc5504626689390a39503e27e940d8a3a4f4404a540b8d5a1ba2a04c7a91045501e2c085b0a80b164c28884eaa80713ec28e5401932e4f4482153ffa77e265a9fec425104d4fee29992d4a60f1ab498384eaa6cf4d9c84652a98e4e4aa29fcc59327754fde27486e6a7eb13a42e853f380aa4212934c17324d14fc6308926ea7df151c96a53ed829216c29f5d3d10a3548ce2a79232a7d322048ee53e7a78a146a9f2c599028949be288926ea7c749a443e44d589aa41c42d6508f82b2423a9f0c7870d294f7e323903ea7bb144c0d180a2a7b71f9430b85d509d21b8a9ecc9370a354f5e35886af0a92150c3a953d588de0c2a9e9d26912694f3627e93cd0a354f46449893ea79f23ac49a53cd926a41048e253cb82e6024a460c8c113054f2649a8518a78f265c9e2c887127d4f0e00a887111294f0628c93bf924624e29ded1a30b694eee2898606a7731b1c9dbd19f132d4ed649e851ca767161c47753b18346464a9d7c1c305a94eb682088d0a757121c3158629005612f425d850b21c142fe24390bea753198c1a653a78a1612ea9d2c01f010d4e8e2cf81baa46f00bc91b53a191162454248539f8d5a1c6204fc4e1013e42329cec77906514e6e35c92c4a447488c47653998926246c48e88bf110e087c9cbc00f00cd4e5629e936ea70b09ec9c25393805a4cb29c2c6a1270a4d4a830d061043d4e46017938f8a7a4e369ab91c709214e2e9029389835e028a9adc59d26b54e1e2ce859b26c14e1630688eca70700c431c8494a703011c2818092a6ff248c479537d8a6a4dee0188490a6f305f428380470aae17944b1937791264c2a978c4c725e14dd64098712a17f143485f5373852e025a9b8d20d00554dbe9b78490933f143c02984bb133e12e282dc50920b54dbe8e3927ea6db0d5c3c8536b82de04ba9b4c7b5083e20829b3c41d02894d964a487cca6c7168c2d093618c86192c3a9535f8b0a41229aec89312ad4d6e35e84eaa6b305cc8e253578a7a16ba9aac5050df94d4e31c9304a6a3130c8745345809a02b4902824f26894d3e2ab85e4a69b13c437351438362450a9a5c16f21194d260d381a9049e4d1e1a69345823e46da9a1c1010ad141460269050928f12444a38576a35b094c8d65341815a0aa494f533f8b2641aa99ec50511d54816051920501494cee399869ca673) (q (ReplayFast.packedGroup 6 0x59163c681010699590e3f39408a7c31e2c9f0564182ca04540fc563fa10a0c0ab1ec4f10fe205a486f563b925e24d28ffc50523fd581608b91b6ab9f200c5e8556fab9e24d2a9ac0ad014942ee26690ba8abf03f42af506180624182487c82d121d53e60ac9534a90b0d64a4253ab8e864eaa450c14d11414bf697e90e8a437023c90d4711a1621c42a6fc4ff29f14dde28193769a03537c0da4cfd9a0233f29edc4f127b526462888990a89700bc88e52818c2a55ba875c50321d524a6019944a80b7016c94040c1862a0302438c31510e1120e24189288a53120c294558d850e5812918c4172461544e0199512ab071014ac645d98a061762a47c40b2b05199628686648d771aeca4754958c2e5252a0fc3d5283d50ae205942aa233144c88c559d87c25672979c6bb25e558e607c9014a1c31e34870563789c61ba2b1ad0dd28e52f5e029917497ab2f545d6883117ad55ee278957aac6702c4231830aac63142c243933eac5f16640ae85d4ac5b0664887562b88860b52b14c4150589589e3f89608ac4b4374a0156238d661ba2b10c5810bc9587e37a85e6a8870e2ca21813ea177160437a947d2176179a82ec0c520ba118c0ac943907160a0c274941d04e60fc413881950042006c19282368abf03e42af9532ac3b0aaca81561b89fa50f2b0cc0330236442a859d0b30e25512608a9448aaab0314aaa5617851a540ab0ac5932c27184c2e8513982c244e2b08c4c32425583e42890d2ac1b0104a4f560b89ee53ba9a9c27b26a558262cc81630bad41760ad905cac0f0a0c1c382a704d95816359838704e1580e2ab84ff0bc945d6019917486f30de43cb5601834246b2826c035098e4132affc28d280157f601991e8abf700a413755f98c423652afbd4dd12121122afac4f92be157ce8f384aaabe3146caf7c9372bdb245483755eb8e36179aaf4c53d24fd07ee01d81faabcf033401555e5a0560c2a9a6c6b32699578e01d930aabc34adc34e55df90f626a43e7517f891245faaeec91d110e4772aedc77524a55766017943cabaf00b4aeac2492789574eabe887caba31ae43939072ab9f12042c084ff11d5573638b8715084a1adcae5c5f71045423e2cf908eab9313bc8b755c78b26184c28889acab8b010486455c3923e4322ae0c5af2b7f13e43d654e9815e53a2adec6b304dd56ee01a84c3093d49b609e926ca0c3418424955b984ee09baadbc0c5028d56d62838092ab6714ac2b1533d8b024cf2ad8c04d015a444aad7c631232148c60ed94cc8e37102c3d283812462201a38ac71b09c61c528efd46b129a477aa0ec0c5027d432627f90c88e232094851841907ed1c36386871109d5243e3cd890f283956b63cf87ceab571d9c19151cba362472aad4c7592b4f0d843c855a5820206f2ad1c8f5213556863b18322921f243c3e6559f931e1122acec3672b371dd4194559990a60dcc82955978b921882acac1692b09564e4708322ab231e7c867558f88462092ac6c82d2b171e6c404529d833e069494e55318a1254c2ac4c61303f9561e2eb86310a6a1252ac2c7e90ba9560e3d28808ab03010c0228896aaff105c23a557d8a064b2aabdc7f10dd155e648b88f2aaef121c24494caaaeb27ac01544b3820612cc80a55739076414a86cc373108e4362a2bc42101060214a2b811f04620d32ab8c23d058955be40b81a50c1555b64498962aad70f8c23b53ad812e4eb416a5569a2420b52ab3c43b0f8e20d2ab2c2d306b20b52ab1c279226155868208935132d557e041868f01015576926955ba082556649a9402918b166446247ef8fde1d4a444c8892499443e2cc8163221d555e1a691b9070e09b2aaac38b027d50e60af9438a9bb00f4a6e55538baa174427587ef0fba15148bf555184f253ea92fd25f249952d628394b4a2fb121c8be554f8ea61ad42459404aa9b10e48bc437586ea0972aa5c939110246aaaa4c02d23b94f1602093c5132d551e1249524aa8b1ae438e551180b224f4a88898909a61beaa98d5310129550e0298084aa8313ec3e38519234616c2a9fc4e7005554f615a9424aa7724c449c5539808605e404953e3a7c60192a9bc16f020e07f2a9ac0c5248a16843fe9533a5d2154407055319122262437f552f8a0253baa96c0530975427e2e785d10e7a1d2484f552b84da00940a25529aa060e2c06284e90289549e0168068aa4b13f401d851d278b4f14033552388020a82a90c147004a09b2a8fc00d025d547606481950281546e0a88f8eaa3301644e1551782be4682a8ac16508ce0feaa89c0c3022e0392a88c50f127a24d44c4892d0bce178c0b78553015212fc146864f0e01543e05481e10149543627d84f920014fde26d93f6aa1700d425155098622102447855078456195e3118656aa0b0f943fc51178a2a0ad488b5503871609c24d6c5031359540608694c0a9ff1ab42789405237a13aaa7ec9b910114b2e0239041123e4b2c04a54fb88720b629bbd0eb008e4ddc49354f98082155c93c84aaa9ef161c0a6812ea9eb05448efc58123bd53ce0178490a9e3131c9095465a49226124d6c91f2082011c4d680930aa65192367c4f109d21b3c2eb54ef808212b2a76c7bb0d89471e24891c70b5953ae0808564a98b0434a6254e9834626aaa73c917091d539622e8302a9c71f9c22654e1935617c45d854df804a) (ReplayFast.packedGroup 6 0x6dab9fc523126e5cf648a9236acd7145415f89692cd602a2b9dd1b904dd41de87080e701c20dac83b51ab8a4624e4440824923555ce6005933cae6f09f4a7d57358c9e12eab80c10d2e015cce0a581d0ae1f023cb8757318886200c41a572f8cbe12fab96c27d2e571f2cb94c6a10d915c9e13e87cb245f054491757258ade12a2aa5d1430176552cb92906f122e24e4b9394031e495c9e83789171272265c8a58f1aae4b5044aa55723ab5226864b989a0ae4300bc8ee571f8be2187ab8ed43f0ade5832b8dc08f2cf55c664a5896f1301552e8a180bb1e223a8c79182492e323dacaa59402ae333a8c0178f2304924f148a58f4caa8b00bc9f4c99727d224e28a1d1431c42450cb4c8e392dc23862a30c5150f121e2c15f9544a287450ca308f1cae231604b015461ae22450c837891b0c1a4d4c7ac946128663d1aa30d1432e2241bc48d860d26a63d6428a804d057e40dc0b786b9122624b448f94611eaa13fc2ab84a90bd2193cb8bc7ff0e3951868a1971120de246c30693531eb2013415f903702de24648388913207a38740d781b1035646b4b5f834d28c2134c4be54619dee44bcb8b8f2d22be0a8ca305717925205240b593571ea544be01280bd225d5c56047858d25865ab2b89c005207a53dab88d1431ead5c3e2c3946aae1b2bf4a2f570b8d4225f2b84c55716095c1e2b88b04ae0b59e449a947cae07246c30686cca3bf16048ef57018a7a251ab7fc6392da55bf6064802aadf724d449696acadf318e4592497d806218e413d897cadef110c0e756f5863a0c5c07256ef806250f2b75c51d28f744841695249913a53da8a1d1432dd63d3427b947b2dd6450c7a68f1124925bb47b594032dde3c8c7b59403127a236401884f7009a144c054828d056e0aecab18f33092214d471a943d1ebe05acb7994b106995bce019811701860382b76c04d23654926b7591431e9a3c4471a816f24923daca018935125a5bb47b296f304b6094c8e98efd0b1a580ab79d6eb1e22450c7a692492dda3d947b59403126a247c0188491092618ec31a84f7009a5bcc15b82070482193c2ab84a8ade73daca018935125a247c0b784f71c6638dc71a85392c06155c864858b0b1a17a4024804b12963bf44028895069e474ab76cf231ed6500c49f88b9126a247c0b78031092214d427b8e35009a06bc0d881ab235a3bf4b76943d2d963d7c799816b056e081c120864f095215bc0e784431eda1fa430885d2addb38d47918f6b28065bb41a65249857e1bbc0b796eb0062124c31a91431e9a3c4427b8e331c6e5bcc7b2947d126a247c49696030aae162c92456f3809a05bc71a81af036206ac8d68efd2d7e3d3471a834d1e4613dc28e96ed8062124429a96ed1e6650f47af94b1823e0c94a5856ef9eca24d4496891f09ee155cb7790c8ade30d040db56efad5a000477e943d22723d7a924c4a9095600040258493092226143b2853924911e86a3e8935125a580a355c7a10d555bb649f88b92d955bae8a194112dc23c6ab74c15f02895b9e2ab96acadcb003c86456e381ea0d32898c27d22615b8683796df89ee51eab6ec11701860412b6dc1ab1e1d04ee07d813aadb305dcb6551438a1e0134b6a8f111c6a00c4a1984c51ed612e425d84fb2806154c3318935125a50f47af89932dae3bf4b5691431ec95b5e8e99138a1bb437424956d5abde148a8a1c5612285504683780310c7209ec48b941112f95b4e350897cada304040db56cf8a6a123a9d4c4c513264ea425d523b82de48eab66c1ab221d5b2e0a58f8ead9306c4161913cad33143cb4c56c7902625a28ddc27d2375470e28981ab2386051a897d12f02695b0e2c396c2ad8b204c3928968ad8705342d747fd81ea03243fe56c1858606c481b56bf840e43da9c2c47f27095af622181ccad77006c89656b9929a53d2b5bc08f0b0e146cb5ad46b12695ace28d921b12695ac62cc85d6918300c431c93531182087ab57c60d0d955ab60bb858d0bc94406a7a87cb22015aae2cc8142a2870d348dc9142acf3023cb3c55b78b3e56dab54c63904f61b1ab53d423036d04ee20e813b036d4cbe2cc932ead4b10f40e65535809a54d29c4c05527115a8e3c4878d0346183ab50c46307f55a7e26d84e90dd15a7602b9204ad3702bc02c89ab033a4812b4cc78b0f1a016425f5697832e050ab4ac4f1089a1b3c37556938a561542b48c0af05620684050568f88c611bc79b568d88d2095c185568b823646da95ec6b325795a2612c80ad284a0ac415689ab0a1e121c02680332c0a46dc87d811f268a5914b43c78b097d5a16144957aa59313c4964568382de17a2b40c4f10dc613a42e7563789ae58dab3fc501287d59f63978513056a1ab48c2567b89f259e62c688eaacef161c2c08faca717144c02680ad271559d62c68177026159ce35982a904e159c635982a92a050fe618b831907f159be18e831902894a9627092a4acdb027c054566b82de59a63ff85e6accf144c0d580a305ba02a2b32c6312941598e0b585d6acc31664a1c534b82be4d2a955c5a32555597e026965d815645d293dc27324f609bab2dc1ab2271596627c943cacaf124486ed0dd0a45510e3599442acab009409f555582ca065caaa565389b6594627486eaac9f24dca3e564d8a26068c053564b8a2602a2b24c4d709c61baab23c93928f9)))) (q (q (ReplayFast.packedGroup 6 0x5156284858d030e5152c22c01b01c1610e3f89694b08305f49c0531b8066021498d8088b07f4214a66583d8956012c44a583bb00a60e68cf9402855f0d34157830908321c62c1bc0c525974b64b6b42b38a06144496542af855e0acac1ac46b0605481e0b59206b0674e2c289833706664d12c18c15f211960be3c587870d3560b61469818b057119418550738d7241ca159c2b3069923160b188c4b0530a0cc0b5827a0a61e5c3b685d6b04b05248d05823851a1c62bc7c3172f1d6086155912cb03f204c8a9c2ab22a560768f18021206d606e1e680deb0331cc4c085817a87213a4a815815855244f2c05d80b23c5604e42892b6b0231194181580f88de1cc491f580d82b607e2c05c2b5225a25a414187b5072d60268798934b00f0c6418d82748603090c18058058f8a5ca2c01d7811312600649e9402aebb5d7491b57ff8c725d7abfec82b0bc55fee05797f985525932bf2c2832fc95fde32f926328e21c4c85985650e92208abfac50711d55fce3e19728afe30aac1418302afdf0a0c8f157ed80a612f2bf5c7490fe55fa61ea8272afcf196c97957e5854a0c02bf1cbc703de2eaabf0c6a10d894f8e01d93e2afbf1e2438a57dd8b0216b282ed43909ca4172b5ad6b528055f6e012801b01cd5f6626985acafaf0a0c18051e982ce47a2beac11b01155c0e31c970320dd5f4e31c87c50d995f4632797cf8a225742be6d27d0bb15f2e49b90d52e515f263318694af8f1e1c3c4886aa313066c0ad838b23115f1610180f503fd2f5e0588bd6af870aac91f4bd7898a2f5a4e1c7310a1a197c4e194712f6e40aabe0c91f21d5270e39889c2af7f135c30357bd8a6a50eabddc88d2f73248c8755543898a550a927c121249d270e286865f13861a6ca38805d0f2a0d34bdbc2b3102a1c52bdac69d0d3618a432657b382de07f2bd8c50d0cbe5742baed75d12255ebe02c84b8af5b1f0c2d857ab8f021e0c37d57a98b32058c2ea55f3808257cabd3c1612d61393613a91871c994ac600792b0af4b096c12990e7014246e4bd1d6dd2a27158c39e852b2de6544c0b28328a3cf59fc02091e6af3b1414b56520789ae138428992072f3a175abd0c1a313215e7e0b085d2af3b1fa430f549382d6524ab55c15d2d55452e05d914aae83030cba0579b82ba1664b4b579989fe59e2bcbd1d322795e4ebc9826eaf2b110c0e8579387160a2a2c5c6a90b1623aabc8c7710c995e0627d97808d7b1af4137578f86ce0d32bc6c4f920415e2eb7d947caf13193c2545787864a038aba7c53d2e9d16ce2d9906eae9f16cc91b5143922648da879c5052cf106260c48f1d1eae5d3c0c48f1d1eae450c8378913123e0afcbc390f3284a3d1cb2690c91ea95e1e0559785a0c23a72bc1c513034602a2bc0c6a10df95c1623f9704aeff13eca1e577d8aa605bcb10577bae1e5562bbcd37b126d5dde27c96eeaeeb51f49df90c8aee7467c28c5771824246b4040537b922a4deabb7c4fb1d9d5d663c687890c115b2628784bb1356198c0d09265833a15068d68121011106268a1818924ca13ec27b84f91e4a3c6c2a08f20abdf25dc77752658312146caf78f229b6f50f478f47e183462442355c197221d0b06ba18f60831336dc8a1818909f613dc27c9411005e3dac7a68f6503465b2489e82c12e863d7a160c02f0c26148cb2b893d0a6a250c0b397590581189608a80e0831350440c4454183460afc89e41899b6e00bc8a1847f1c6e38cca1e8f5f0fc23d9428d8937126a24e4b8e8915125a22047a694f30926150429c89771dfa59e42c686250d563dac354894b0492019c035803d007e04442b7889503121792355c58d0a1e01647198e370dde5cbc2a986ab0bc51f86017943d1ebe38d471c8513034643bc30985930c161ffc2908937127a5c7448a898912863d34a79849300b244f42ae85350c62446414681670ba61eec3d482c11ed6426438087e10c9e5d1a160c1670346144c30985930c161ffc71a8e3912220b047b6811524ca20d29f6c7cb27d945363e5914caedb1c947a8576b805e5752bb3d03922bd36de6db94111d455d8ea01963b0dfd44462899110adcb210484c565d832e47926dbd143009a4b8c05596e52ece5a2cb2e8db704b64b84afa97629b6f12343c687370e865a6470c8e310c9a155c31c868f1b6d5da61fd826107e95d9eafa8e2caecb10542395763ae163d9ab72d14325c63d9427c80312dca50f47af56e58062450c9718f6501560134bb18f3304f25d9449b89351176245448f84910a6a059cb45965d0236038c12184c5063e086cb728f4caecb4b8ca3e8f64aec700c49718f651c6a38e4055816928fa24dc48a84910a6a5a2c08d96f304b6094c8d690e708a607e2bb0c00d22395d7e24990830d955d7648f95c4aeb710ec7e657598f76174ababc16f22715d56350850111d54e5e350850111dd4186017906f0c7209ec124891d20c2221c9cb575390c211daba8c55715b9552e2b18adca287552c7ab8f1d22865d3eb858f5891af459c46b574d883220928a1d54b22863a74785802f01765d34aa5906f1ead0f1e48283c6ae9b2474443911d21e7145401c90f2ae9718e4a5155c3808241bcae18912aa9f1f543f0954eae9305dc2c685e6ae8f4bcc3a957458cce12faba1c53d2cad5c7627b8937126a24e448a891f11025c74a795741818a) (q (ReplayFast.packedGroup 6 0x4edcb945663a32218c49dc55ddacc657746f08f071e1a00bcc615663acc637846fa8df91e2262647835663abba378497fd6251e0d37866f092ff306602b4b3198c7a4e23a8ab31c0ad0a02598c74f84810a3224d4b878e91305262f474b5663815a152c8c884ed0c62191c32086491bb6375c75191d10d42146449b90d50d8e1b1413f87bb2cc63a5ac19d2ff306562fe3e3843d1069378697f80ad1d324bfcc5f8de1015a3a7c01898c38a0250f2b67c6312d9d62fe97f80ad317e630c74c80310e5a1404c62d665309d52263229488b187630c0568ea2b1871404c60c0ad2be23a62c5fd2ff1bc14ee635093b8b0530aa4c1458bd84fe5f2ac5bc2a9050659faaa4c02d27d14bfe97f940312722204aa452ffb16e4bfc9388f3ab17705bc91a52ffb16e12047108e1d1e763d5c154802d25fe0a0cc0b8ef7011e59fc7a98587272e44aab3fc03702d643a42a5919109da1a0432086490d12474418185d707c21f7406380e6a5ff00b43508e1f1c3601042808f2d04fe4bfc7a981510f96477443f887d1106456486a891f22ce16c42da86cb2cfe12b48bc85830b0a1d9431985590ca610dc2169048a5ff62dc79d802d090a3874710854b232213b4320864923a24774996887d1eaa247c289935b25fe59fac5cc4e10bad62deaa2848d2bbb3884aee58b5a8be593ac59d83926095f2e3e597cb0a3137860568de12bb962c60d580a8b15f601474b53bb8b3e06ac9dd58ad8f7616d23f7c4f10fdd53b631894ecb157500c8cf97f2ac8f591cae258a98fca1132914c49d0946137491458a7a3a213b430885cf10d2150c4078752b14b1acc96058a38a264cfac50c00b28bd45ae1c5950304da138c8b5589f86fa051ac4ec647093959ce28085572b8a200c492895f0bc5577679d96732bba60cac4dc493313618c41ed844cabbb3d4caee8f0ab137124c24886310a6a1134a0f80e6abbb00c4aee9236ace73cecb3998331eae3874c4cc0310e5a13c4a9a82850d664af4012820b0dd218c432287d90926521c3a989130a8a14cc48f85532cfd60ce0568e9caf4706acadb5671851259c2b90c0c52dd15a262c3814d2f5959ce79d8f0b015a41bc48e88872e423a72ad8c4810b024dfe9bf95c4aa572f44a568b66a5971f0cbf0521f88ca21b2828c2832a0541363e585b48f4316640b1952a83a710dc90f40ada09a02b49658e10815b4b2c02695b103a602b496c8e7c815b074c05695b10f4241444cf8f4ea0a3074c96595b11e85074e0e9804d006643ec26f9050a5b3121401a90faa40f140440182558aae17a20e9c7a130665a247a581d30f425a2496580ad0a0a3c24c4c92d91dea05dc12a8f49029a51f449b8935113a486cb3a86a106fa3d348fec2852ce5095605692cb0f426264a3e968903a61e8496c8ef50b1a3c240bb808f015a4b2c79c9899126e24d444e90510552138c9038f2b029659d4097837d002609c4a3582851e99074ec1980332d12013405696912d1647f4127825503a65e8a3d0c7a1209b02b4026904ca8cf17944af9466a693000486452078a96481a3d0d2d925963bcc79d804d015a626c05280a10a2605bc79f858d0f414b66056804d018a00ccc4d80a50142137c96c80ad2691626e05682ad056209649a3493b927651f2c4ccf3b133e3d1ac1bd21b12994b3e27184d7259d591e491964694db29b410b8a76ac0b1d243fa538b8aae36ca9a2c0f90ad14d0630f8dc6a59756c496580ad009a4d047b582a9014a144c7b395f51eb14b2e96580ad04b25a2a965d34100665a2423f804d015a09648db9605020e047cc1b8e211c3a3d5c7a3934500624e2c350906f09be3d5448985572f32251c77b853d018a4b2c7a9583789f600c4af880ad04b246dc08f81072c0a4d040199689009a38d471c8f111e9a4e2c9028f6509be155c4a385350a7a3d7c9038f33310a60dc77e58858aae05dcb56858d0296256c4ae889d1246621409753898a264e22b12d62520dd5bfe01896feb12f37c46f7834caa6b0aa49575345aa6a0ac47108e1d2689625627d84f91ecd5f5e15497d6b01b065cc0650b58e7a42d29a3d605268d624e3588820af530a24bd4582b81ea06da8b2c7af283e45941ed80deaf531cbcc1547ef8fe25ea23eec7dd0fdd62466278c6b105a31b23a5c28304dd1d063a0874ab11f0ecc618588d8a8a031c070518b89e2462ac45d3a3028962263279072b10f14249f1507582e641d4a7b56958926124431885352d29621600690c8b10708dc11d834cad031f9430b9680aa570e2ca9551f7a3ee49eac40c36d01c930ee1d98c3ab0ff1cb4c32587d860607dc182587b8ed21fdac3cc2850dd158ce12c872d051258cab09c59302ce584ac3bc9071159080e0b28463040561d63e394069eeb05dc7ba430b850a0c2aa71c28929c561ce371987189d2175a7cdc4fb1f3547ce31891f2a3d300cc05891e8af675674bd9586f8f8e16d2c36c6690d2961ae012801b01bd61a628393e2b0cf03140ac80deb0cb18c495e586381ce576c070586187aa039ac2fc4c509716176153958cb0b7167ca1c54d980f65362c2cd1f90615615e443911ca7ef50e406292bf27ee168485c58558fa61d4ac29c63130a31cb4c27c4f1257961361219294b0971fc427886ea8e8b1d142a858498e5a4a2ac23c28d04860c0ac22c6b301c6507c13980253089) (ReplayFast.packedGroup 6 0x1d4038802a96a314545a89036972b4484b154b6fa26a07325a8d13f014d1b8689085228b7b13bc32386e28273381409c84f71bde37d421c831b0d660c6413a828d31a655a428e41399c2a37bc6fa843928a61acc163833b066211c45b781390df202ea09cc50f090e0c6418b955b172a2e644d586e1074a13ac5a885bd027205b25b7d45306760cc4238833d062e02dcaad86df174a1be412e8b6eb1a709dca2958cd89964e32c65c5930bad6326143945386360c64a2958c1954a0e6c55c56b3876232daaadc319062e2e545cc83a71755378e1248de2a5b30a5ca074b6f96de085c5ca4def9bfa5acc6fa8de72ab60c646f7966f265e13f49f58e2509fa024c8e280390002375c96c961b1c1962dec5b98bd926a51caaadc17309fa608471e955b26b24e046eb86f91c29608618d831930410fe60b583f8b16f410481e9074acdf05bc18c831d1bce37bc0be81470b3e38b29d1c33b067e0c6418e813f274659bac4ec02f2c35626618d8319050a514ac14c28d22595aceb598df4af5f00dc015575f89de1304c4e5715889a1eec2d843f98fe20fe2b59cdfd06360c64b8a8e3502e25acab8ac31b2a695ba615a85150d5a1c8c38b56b39c7a0ad489656798c362ec292cc31b063a121c92c55dd8b1a537a37cc48700a61be28e1c59f2385517602692d89a3f014c96c4b5186320c5c5a78b4d07362d42679c5992cdd1be601990fa886703841b580e6839319149644171a76e07240b8843319e602b474d84fb1a3e3d2428d8939110224d48268f2b2a2e1be477a504d89f662f268fc4fb0d42152c8c884ed2cb6164c3188ef50a3a24dc49f90d511721b1498287bb0bae05ac086904d1e5533ceb128f38886705c40e493b7015a3a6c7a5947d126a24e444096251e7210cc68f8f48886751f449c8881126a24dc86a84fb0d42152c8c884ed0c621b143dd97a708663bd237cc58719e516a6c5e8f308867163421996788af757d4750417180b2143c0e480ad02e2130487484bb0c9e1be4c6c857b1d3e3a440a684fb0d424a24b5b98d502de07144d5913d31ae0b9c568457b80b2143c25d864f2f5e154c27d86a1280624f449c893f131224c445c97810df60a3489e816f0be216a4944810d0af6073c6ca882f25af1cc47b15289829a5aca2d4d403127e22e449c8931126a3be408681cb15c215dc56f85a928d51be60e4817100b2143c26084bb0c9e5ebc8748037280624f44c49781051a44f4080861b0aca151c251866b1b2905c60e493b7015a1be40b896251d3105c627d8171280624d449c888131b2589479e8ef30b0e5adc219c941001244720b8c4fb0b4e596cb128e0f1c163bcc086851b126e24f449a8939127e43544c48881126222e4035824325ae05c40a5802d0496091431b8633042a4474b94803d1282163c2c881290e6a577c0e7843311e105c60e581d131aa05d40b883592a0e08ac94452d780b2596c779850f09f61a8498286c504ee413479482a9227a60640b78f45039e20c4416857b25ae1bea826c14b076e074237cc1c90df213ecc6046f98392500c49a893911021be4b128f3f1e7a347e2c08cf392824474001800928d52506005801128d51be6a018939110224d435096251e7e1be4779808f2cf60024c6946f9a806043449f88b9126e435489c816f0396073c37c98331e511be61da83b92e5107269db8f47015a3a7482681c9021a00dc70e850f2d321304c5b97af1ea62504a8b85611dee05342c386f904ee0aa489e816f0362072c81588b330324564bd68f5a8df3161c0a6850f2f5e1a8492482a9050644f40b785f10c02486c67986f91a3d49264bc894d0d8e16bc831c6310a6a128a4a0c1c92d32413470e98b71ea625040a698291ded413679681c9021a13048748f5302a21f2c4a098d91dee161c2d88957128b22e4c654941839213048748f5300b2143c25d864f2f5e154c35086ef1eaa186c28298cd12823d6c77b87312bb925060bb97152d5a004c924895a871f03141c796e883933cec086802f00b2143c37781c91ea648dc29e891b1232251c306894120e2154c2be97af097e1e3c33a855b1e5a18e49658f5b08ca2514a8b945d1ded251630d98c88ab7054482641c99e7604340178e1d1c3e386cb4c93b73132176c0e4863920de246c48c891d0c1a459c4a088872da609dc154913d02de06c40d7806b00ca073c815824b048a00f4c0c8f5b2fc210cc418832f0afa15ec4a285390ab50726b2d8ef71e760434796814b005e1a8431c906f04fe5d7c48c891d22ce221c154913d02de01940e4800f0766418ac4ccf3b08fe1a847aa98991dee43cc489906eb1333cecc4c913902de1a8431c906f04fe2464baf9167039e0ee40e558d380224472aeec48700b200dc28784c10976198cbd790fb31a65772c6cc1ab3029205e43688690f2a205c1a658d793560bac89e58d5a80624f449f88b91312072c91d9780b1a70404c0a58cbb196072ac68c7790ea5633e0e59621125a22c2c66c5810a0a1a8440197ad0df624bc4a658cb82de6052aeec0590a1e5a6484295dd0f2a6326949886b0562109489e58c3842e084c98258999e5a60ce154967f85061e82b31c16f234d57768e9834d056202a29dbcde1015a3a4caee8de10a0212047858df51bf20aa49388f11276e3c14141967f302e3c34b5b8eeca76f09fcb318f0d0f96))) (q (ReplayFast.packedGroup 6 0x87496a87df0c8a113210ec6e70dd2191431f9854800f0894003821ca4fb43ac93e906eb10b13fcc4259659aa20e6c6c159638be24d0a365d15921aa1b2abffc0312ffd56c627f95b0b2c31d3439d8550896b03d42fb81b68207438401584b5020615a2cafc3410666097298ec485270e4c72c5bc4fd316d5586ab09380a2fb142c8be595d8d5a144496058ad8a6a62b2cadc6b9300146a60a691a8b2b313bcadd5957832e44dacaac03726c21282ca9c03725c960aea64982aad731604baa96b8b2a323d42f9594f851a5e02ca6c621176140de31898b29a1726b4274957c99f700940a342c3858640da2d0c5a30b42480267bccfb19ee0f041dd8d4499ef33ec68583bf19ed33ee1da83b9076233eaa3cc79f0f9a51e4867436986d2566a6e8c78306b208ac6e85905862e0da41a6529188464a42227c4092135112e227832b089534de1de83ab1a6d06e63ae81b926d9640e855936c9a7f0e741db83af1a7d361ec818d87320a362aca5c335068e048aca4cf33328f09ec78b594580a6130c01a924b010a425433897ecb2874c2c9e8947cb28314d42d6593f80b25094c8ed783017541560169054b20f00d42618053010d640e3ff9906b03b20bcc8152db89e24b6a6f0c1bf1bc15e6615f981cad7f1204bcc42b985725afaa21c28728852286b4c88a0a02714248095367818a4d9a2f9c40b0be54cae2cd932a933f51744cf54e38e5e538ab6ec04f2db95a2e055968aac3b1ae4b0e56a38a265a8a298c101323903f607e85309d0b37d474257138d7e4ed2aa9c16b2aa54c1e2789306a1db4c3487655118a0a5442a55c1f729554d5e0b9853d0b0e4d5c9c69713129964f62a39200b277065c05789aab25364a428d53eb89ee4fac844510b8b3200dc2a591392122077488559398062586ac9bc04710261444959c7190e260a3432792b2b1fb13f4c7e59358a0e023482088eb00224c2a9d4c05327514d563509354aeab1204baa510d8a2244320d6c1ad072256dac99c441106964c615f81ab2c951eb63d685aea1f3013497080ab21f164be14286b309e24b3292ad6112a16135c92a5075926e41d449a592d89fa57c20e4c63f039164ae4568190aa8f00bcaa3592992722204a3ac24928e9270e26089c2b23f00b4a8053f38a2a647a8edd11323b64fcac93c92b002e4b92c92d0d721115cf6926973d1115648e2218f36b243138c371591fa5ba1ae415f8021004613ac053926d22594dce2849372a8e351c4942591d8be24a12b0ec2832c39646e08d816503f164666ce857117e9645e95b80dea17b42f4a5b5915830e49e2360c16f2489123e360848eb227247ca5b5911879a09cac87c70b08462082c86c02100360212c85c5810a0e02349c259079b0e6414c83590988420b12c82c82f3209641e4158d88b20b20c46e959039056360a3a8c33f0ea21592c80cf39008e3b72c7fcf4104f63c62a7cc03329f161862cc81610ba10e3e2d1838eac136184b0458fd8a364efc87552db8fca4b6ac7dd39d0dc557062c095c0b1f30254ab685e2b1ef4f9c88e58f5805e5402c79c5490ea563c60c480b4a4df1ac427180532b7649bc29584b8b1df02bc9db51818b26460283ac89d208241d29ebd3d7286163b628598eb80a612ec3388084b1d3144c0d591c304c2029ac73c19b23c963960d5860ab03f1444c0f5857a46e00bc01d9857123946568ca9800b1c7146c49b9727a2b24354b9358e18c4211dc5d1564b809a592a916c17327011b2e91686cab0c305ac0629861265d49e6283855724f252daa89d5130ad1637e1918153114e238ac6ec23900555c661b9876b10be1e5a67ec1f5299a11dc20a94c900f60c12621c7830c465c6261cd6370e311d1639b8744986f1d4439f8550984b309467e8c43186e0e7461c4c43875e0e8c62140f781ea03dc05158db977a2f142b68bb8975720ac5d558d5857e4852937d3612c2143062c9926f21822442c00c48509da5012be5d3d10a455a6e0528421014517ce3d283808bd717cc2f584ea9143143cb4d4005807605cc450800527c556d601d95b4aad31db43cb53ffa7fe582aa4dc4130f71419602c850f097537d66fa949b1c1938d601990649beb38d4c4c8df4a27f167c18c831d227d461628891849beb55a46fa8e34adeb00e414697829beb00c4a298df504ee0a346eb8dfd2dea092489082d31c7a5cd646c9800adeb37f4aa38de6aad300ccab44cf382ba33cab37c6ad09e25012ab4d49b02721cfc3a88317063a046c06f96f502ce1542aadc0ad0311529e09c8317063a529a6f7c319063a37baa4dce35293600dc9788091090a0cf418d833f063a00ac972805ea9374e6ca4d8de6a5cb13bc972549b806e5174242831b063a00ac02c8dd71c2a575c6fe539bb13238d2972c6470982128289fc19b028d37d635998069bdf056c09f41399bde0b1c09c8df5031238d4706913f1c7a51746eb92e5051a09ec016824905a64f144688e15125e016428784c12e6a5e02972cdf51bde0b1c09c81891c1a517418d831925ca44fc71e84fb027238d46f782c71bea0624706833d06760cc419f8317063a02eca128e1509024ee431880372322389409196b72f96037cc4b815f1c0944fe6fa912186360c649cd4df59bde0c6c18c8df5051a379c14b912d1c7937d66fa8de709fa526c6f381732cdd04e6c648138974b) (q (ReplayFast.packedGroup 6 0x52463684172852036c1b582af283a5ac48e54f9db3323cca6c6cd8d0b5636626d3cda70b5636f27bdd993178d3b067f28f9d1d823deccbf8fe099b73c5c0a78eee88b7336c2d58ce4855f50a4cd18c6d082e07c422d91bd01b63e8430492b7173a2f145e482af0c1616748528bc7075a665a157c36b0a160abca6551c189ae136c3054fa1829250748df99af205a1cf43a487f7173a2ee45b28bc7024e16ac1d68fa0a37f470479851bd8292036c1b596b098db0dac6364cfd86d61054636d69d2f1d2d660ed82f9882e06da176c41504765e3a03bc2f93336034c03b82ed16a91cde0ed988a855f1cf41944077855e0dac17c99ab019a50a4cce8077062e0ca439b91bd21090abe5ac84d906d60be40fa9429333a01fc26e84d7299a105463682af19f931b617a827098d30eac6154b5981a6036c1b582f928520bb45ac82ff05ea0ba417d873118d20ca439b939d22de048c2648457331e081cbc74c69a4620dac194873d01b656741b680d70236550ca6694cb083209c4c388621237e31a4635882b18d92d661b583290e6e033406b82f928520c5c5ac846f210a048c03991bd854a081ca9f82749c130174286974496b348c41b583290e7a036cace80d701a60bb417c999b16b246f4704959908ae532403f9543299646fc30f98cb0c41566617680d306da56745ac82f9237a3824918836b06521cf439b939d019a035ca66978f03ea46fcabb997104661a528dfd9890c123da28dec36b06521ce439b939d06da0c5c20c99a3104240ac8df4e0998ea20ac63b4b5985f2666c1b680d316b20bb60a4942901b60dac704873124625074be482ed03ea5ac2176c14905da3824a14873124625074be482e901b656648de8270ab33382439894cd0832052417f94292b3248c4a0e97c901ae036c1b5999d0c3e550c2c983292b3a1cf4cd494cb0c1d5f261b594291c125a7417482ed2396115cbc7820704d95a7639b83289c1356641b5939d1c1156660a4942901b60dac18b836904b20ca4cce87370ba6667c8154e099c120db434a4e0985da0be4cd0999b06090bb60a482f901b60dac17682f52d3a07d422b939d1c12174c8c8811b2b324f8426497c92f1d38261b5939d28520be417a969d08ae076c237998b05da046c95b8e09337a053c71499beb37b0daccde98969c130be470499bfaf1e66f634a99950cc61214264598b82925072b4ec14928525a7426d998b019a0512cc5d1cb2d3a137426c84d70292036c1b582af2d63566c2e942af85ea0bb417982f906d60c5ccce99ab0066550caf3939d06520db49f0873b0d2a081c1578668ad3b0bcc0a480db2bb65a748e585d709ca576c17a82ed0292036c1b583170ba6164c9ce93e106da187ccde8694ad3b052406d96b1029250a41b58317019a667ccc5969d2f1d66f6cca90849d734edc75c59bb9e2627ae9db8f0885f30dac19482f905f60ba417a82ff285227acc86826c93d70be439b876f0ef20bfc17d836b0d32048c0fa84572f1e27accca569da83a05140ed969d311566e6138987189ba61c217cc0db06d6494c3ba876f0ef2034c17c85d303ea1a7412c8122b3670a8c79642f9a4a61de43b799b305f21a72cd9d2530ef21dbc39b83173366115ccdbd02b0d3966ce06992530e6e50a41b5831733661164cd8d9b1024566d626b84bab3675334ccf8b52b363093c98d59af97922ef42f08b64b35b1e5cacc885f0ba53ffe3c3878910c53fae7ff8feb1e653ffe3e387c51ffd5a76270969ca7f71ba4b4f93fab117105cc4559ab80e66672cd4c4d709c2669e2eb8620b34b14cc3dc8752b3471e2420c978eb34310543c5823d2f1d622ec4581b2b33f105c22b941d239566760fa8122b33701ec81a59999dfa052c788599790563cdac45d88b027d665611c9996b323139ccc6c02904e950a6209836b06521cdcbc78739040e663ca1480d32b3a4e74cc6847108e6076c84684e509b613a4af3823b04de0a2c39586e2b31f0dac18b8487261a579acc6c41306d60ca439b978f0e72081c15292af28521cf4069959d06da4e7406d831729966664847859f299a048c8f895e7090a1364273998d331e175c137910d04ee0bd4cca85ab33222be2ccad9951e796666bc78207054a034c06680d73332076c84684e509d2579c119826f047e0bd434a599981a60dac18b812323e202b4af381bb09ca4232ccbc23f2bcd66567af96ff1ec1664e2d58bb8b3232c142b68af6b31f2bec584856d167166365108a1f0ada28a2cc5cdf91c52054470459899816317c2f08c6c855b015c15680a0b30f1ebca1459718962159aaf3c0d72bcd08ce1199970b21308c404e9908919323dc4645945932e4efca5b54f9823653e2c76d8ed328966160be858124f1660e2b081ad275166063dd9728b2ff061c9e657418fca187a97ed74125f961a60be9868af73481cbdc895ca567011c28192b2b2fb13f40b9997b81264104c5e597984f6440acbbc17d26e5113e47a844eb2eb428c38a5973855625eacb8c22f005565be9a190e10ac614bc0a355ab874a56aacb6c7b1103d65ae0b59842b19b14f4c66943cb2d3155c2ba421d8e560872cb3c231058941fe83f829ca0d3145483453bda77a146a9fac4210c1546f626e93f48deb1bd438d40fba14610940da81bb237a03ec0a258558eba4db49b2d365133508963598270843b) (ReplayFast.packedGroup 6 0x85422d422f81ae01dc1ef8c710472128c11783e10cba0b2439b81f517711cde78886391e0d0b2603b823907be31c41f0836b062e2ee416481e788ca115442f81e685930dac03b83e107920f7c1ee822f0472035c2518c710cba1cdc0df8317019a0b245a9845133612d4e5a98ef31e823d1478c814d04f61f0c6184b5396a6053431c8efc8e6f38e431c8e108cbb01dc1f083df18e22f240fa82390c5a0dac18b865d188d0b26a0e97210e6e474c27084e5059131c663c8c710c5a00c486e8f5298f308e406b84a30c5a3cf2638c23901ae128c316822f18db3d7c31c8f3c985f07c46174c638176556c05b4c478c4211544308c7083cf079c638465d8ede1e1c03b836b062e1e5c233845502465e3c129931a847301dc1ee83c906d608e43c3876f0f2e115406b865d2f1d2f0611d978e8cbb033411d42398cba08e4ccd862d00ee0f746318b7e8cbb197411c862d045e01dc1f08c6d188e31e403f8bc11ebe1b0c10a8ce498f318b403b836b0246118c78f4bc1b33608e45e08c6d8c5a318e0fa8620988f666c03b83df07c22ee25e4cda718c508ee5e48207047609b232ed99b0c5a08bc03b83dd07be0f8432e81f5188d31766158d1d0b56344a5aad9a316aa5e3a623cb7f1772306a32ec239333618b4117807707ba0f7c1f0865d183618845dc465d8c422dfa11cd99b0c5a08bc03b836b08ce048c03f80730472197260dc27b1ebd19761ee83df08ca0f845dc865c9793081c5e2d53f04e5116e22d8c1a8cbb3d7c78f827b16fd08e603b8455109a218403b8327019a035c1e483e1062e1a549f0978f0cba08e45e2953f334a55dccca4bc589ca00aa316c07707be0f241f0836b062e2f1406d9871188e317427285950b2e164c816908b01ae033419399ad18da218422a8c7100fe66ac34a93e1005618b45e44c718d3a08d43494c6d978a07d462e85930c3d317603b83c92e4201dc1f08bc503ea036c1ef85d709b2311c7d0987107ba0f241b58c6d0c22035c0668c5d223e31c40388c7898e30dac5e281f5188e31b43088c7118bb105c62e81b298e301dc1b58bc518da033406b8611256e0f8406d83df0bae13641ee8fa130e20f2488f8c710d3266ac63cc271082a08da638c07707ba0f24cd0827098db01dc1f08bc503ea036c1ef8c471f4261c430f884d10c2115442f8c690f164f8403f869298d301dc19380cd01ae0f241f0836b062e08249d4934533493176056847898ab1054138420989160c5cbc791f1041200aa623cbc5186b07d497d4bc9a3a266925e2c07707be0f8406d85d296ab5d6461a422f80ee0f741ef822f01b6610a117c22f00ee0f841e483dd2ca65c82117cc6900ee0f7c5e28b5500ee0f841ee822f334631a418b836b2c92594c1e483df18aa31745e4844d05fe2f1c20a8c46978b0c5c03b83e107ba08bccd183c907be315462e8c6907322f125e4c4172c8a18140db4bc5ac92113435f836b0e5a1cac23c83fd082e10545e392b717892f1e05b806f01512f165b28bc7178a2e745e481270eae20aca3c4c69862e01dc1f083c907be0f7411799a318aa317422688610c413176b2981f503e2076c22981210286303461a4c55845e668c03b83e107ba594c1ef83c925f607d40f881db08a6050c606978f186b1e34cd78c351c9d08be03b83e107ba08bc22683c905d20892117c22f06d601dc0f883e107ba11341a08c478e5611e2164c057059130d65b28b9d024e2d52164c34106920b2260ec4d909ce1baa164c237014908be03b836b07c20f7422683410e5611e408d80d700ee0f7411780db18660f84b24836b06821134395847903b6303c1ef984303ce0d241e48317183a121c02e8663097e0334193941d186a1bac96a82370aba2ee45b88b7f171a0b247604c3589ba08dc1384c3389de129260ec07707c20f74226836b06821cac11780d703ce033495b84c90d3208e411f9574981f015c0514c0dac924704b28860a97733dec5aa422f80ee0f74118822f079209b20f3c1f510c211e203bc36b2b3601da0c1c4c9176501de0f3836b00ee060c1a0847103e207d4a148b9c83cf2ee41b5807703060d0423881f503ce11cc41481db03e230342d58761075a22bc4d888a9181d0e0e2048382981f06fc0a9812716c930361b5807703060d0423881f103ea2f1a5dcc36b00ee060c1a0847103ea036c0f88bb8915f0eb4ad641e780ee060c1b5834108e207c40f381f516a9216650e802a875701ec0f880ba870b013405042af90b211da0c1d5db06da668c1d5818300ee0abc08d828b08ee1cac43142af81a60abc81a8b548307034c1578c6d082e33f4cd18077285207d47f284771052217c61a836b01b60ff49ce8c75115e311c6068c7118ba31bc1c28183183a657c03f8c54915f0ff463a875f18e631246078c770306307ccaf807916ad060e3cf831103050eaea148cfd055e034c03b99a3115e30cc1d58fe518d10eae63a83ab189130ce15780d300ee30ac7f28c2c985f01e409148af86da31e46188c33185e20ac4578f3698f30894ca448af915e30aa1c2c75b0ec231e20c1c2290f020d84ad3899911ea432c47383850306562a634cc4518d231aa852c02504e93f960fa97529fc326cca4742af98da105ca148149283a0abc03b81f508ee21644308cfd2852036c1b58149239661c48ae939d25313e8626b98b8855f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8ca7e43df89f61a84bd59041052e404c82d809705aa55943cd84051282177cac094fc837338746fe81b9041204e46fa86bf0e660f7c0b38139041237d435f8733037237f41ef949102721d0c1048df50d7e1ccc6fe81b906320c5c145862b184a215c67a43df82720f7c22d81651c09116e1ef81390e86116c6f14743862e0c7471a445b9bea04e4315845b0f761cdec1c97288c5709246ee445b86320c5c23383f487bf0f7c71e43e1851649ea1efce251bea0cae3509839237506e61ef8e1d1bea1afc0dc832b07320a2c18c8317195a32ac1cd83a707c232ba195ce0502ca04e20dccdf504120cac0dc86a11c790cae18c831708b630641f0832b074e0eb460a432b86320c5c65b83bf182d06e618c862b0372330c4308cc4837318ac6fa88290e6e1d0c5268a6114c60cac20581b9199e212c6774a4d90521eec42b883d109e1b245278a4d19a6333c4bc942b26da59ec7f04a638c561cdc3a18a6321363342531c84b0be6426c6784743905223e44ce936d0e86298642e885b19991d0e667886119c51cde18b8cb910c232f2315c139037e20a418c8317085218ac65b83ff0e6e33043cf838111ee242c2249097197e216c65e473790aa32f2315c139037e37d441483510c560ffc224890d1212267447a90cb26da1cdc3dd883d109e1b245308a6319de25e4a15967b291d1cde84d8ced10b63392315c319195a10a418c8139037e18ac6fa86bf06320c5c1fa828a8c570d44414883d109e332c66499032835116e18c831708b60e7cb59445b86320c5c60a839b182d11561ab81b887c3215c4308ce487bf082439986bf1bea3a2c731833b06620c6418b98c928a611cc79686d9087632e466183a719a108beaad945d1cd90826104822e863713f4930426d89f2519a119c24924c108be8908e1d1bce375c01d97cb06360c64c149498841350cc18d8319225a44841468e1d1c2a50046f341e78c02109408088230e9215aa06bc92b002e130493184dd0d6e127c250852b2401033620680ed11cd01fe325931c80e701c481a807280ef35a40938ca080e701c41b5812300ee114c0ed820907ba0f7c1e480d7019a507411d8b5480e3046c03b807108aa1194104845b03ce1de41ee83c907c201fc039802100a20134cd188630e4a0b14136407f890a122c273864d0e5630e2039c07303ce033406b802b041201dc038845b07ba0f241f0807f10c608eccd1407f8d061a04c864073819a035c06d807700e2082403d949308aa0f7c1f080732f1e08e4714407387ba0f2411d407186d601cc5ac81e701ae036c038877900ee0f741e4868100fe18acc8682ff186211e203fc36b00ee0f2403983dd16b209b203ac7b922fd01ce1b581e7019a035c06d807108b61de403b83dd07c20c5c03a845100e61a6cc17978f0e6e47c4c6e407380ee0f2418b836b07c20f740f3877908b6082403880db01ae033403a807300f60c145e2802916a61e34c6d407588f20d1420b8419082a1cdc1a0834500ea01cc263802b0c561d0a03ac69b0c5201d4326849f09ae13745e387192a86473a03ad6370c5a473c5e3954280e3079c3bc807707ba0f241b5807500f201fc03880db045e127c338825908f210541198743ab1a1932119c20901b6116c3a693a731b508be26e8c5504b211e2104c07707ba0f7c1e483e106d607d406d8209188e2f0406b80cd045e30d403c8071334e137462a84d90056413c23c422f845e079c62380cd01ae0dac5e080db0ef201dc27284db0466127c32687430c565e3c5d2845132bd08be03b83e107be0f740fa80db06d6079c1048c470d06307c1e4822f08f20b841124c47988e07d41048620988f0dac0fa8209188e2d6406d807707ba0f7c1e483e13371311e10481f501b6079c3bc807707ba0f7c1f0836b188e66740398c5d0c42187cc388fa10b2650c4326848b0c56579a62ed69f334e13c43104c4780ee0f7c0fa820907c20f740f3877908b6036c310987121d255ecbda4c39890a1364374864c98635634138864d09ba127a60fd8712af52f2620a82e708f12d6620a82e908f11d6e4cc87908413307c104884d10c220a406d845b00ee0f241f0839918621d6c4cc88f521962d642d58dd3179235c25accdb11ac21e94a15948f070604942ed8b59193130c66e785ab1b591d6e60f820910c201dc06d83e106d61d6c61885ab19ba2f046c74c3190c233ac5e08d9e8eb701dc1f080db10c21d6c41495a68eb71d6c3ab8dae983f01dc1cc83df105221841b583e10792116c4268c4918e631dc63a995113321d5cad38c1f1782315a617c40707012f2603b83e107321e941c1942b291e04942ed8b59194d2f0603f999c841301dc22a83dd0792035c0668209047638a4bc7420980ee2134430845503ea036c0f3877907ba0f7c1f0836b30e21844091957b04121d0c8ce864c841301dc1f083df1f4261c406680d703ce1de41b58317041247446344737aaee1cda22dc077019a035c3c383dd0792116c95b4bb98832208a5a9c41505da08da39bc485091613649fd864c8cbb106442384788c5b1ab461c42c99e4e1f0c79141e781b6079a11ccd8d18a508be22a862083cf08bc638823900ee18b41ef83e106d60c5c1648bc90cba079c5e442c986d608bc03b8c2f18e208e431683dd07be0f8418b82c903ce19760f8862088b711545e042c998ba) (q (ReplayFast.packedGroup 6 0x2fb46b5830f04560efcad08f1711ba033479686e105a903c638187b305fe106442593d320f6430ca5e81f103be438c0fb90d901e2181c384974c8c0f1ea43cc81bf0bb620643034c21804e007406f46078e661b5c3038c2118de085c62046078c0e328403b8c0517d303b46ee4607875a0e946aa40f198020bfc20c884b20f64f4c23983350e061ecc3d887a90f321d2486194bd03e2077c871833703ee3194ba6940b0bb6438c0a181bf0c0e17f428982c518be2f645f48f1717ba3cb40938ddd1f463dc407892d897d30eb41d28be898bf32742b88c5e993b3274472857119353276115822d1969181e30384eb090e159a632c7b30e131c2c38493ed229d300617f8419109611cc19a87030e8e1ecc3d89429218652f40ef90e303ee3004385870927da2c3c2754c0185fe106442590d920f6430ca5e81f703e2077c23990e3066a1c0c3a387b30f6250a46b2974d0bb61ccc36d8b0f09d6144c1628dbf1802327466f8d3127ca3192a14c705282e19a4243850b283713aca05c6db0e654fee018943a8e070bfc4258419218652f40f8990f1042077c87187030832212c9e9986b04e94fb636d915ea7cb08a447250e38f6a428c81c88212252167c01390e30db60a2a9e9c36707ba11ca9dfc763077e637a8b0d35b22c14eae277995491871004114835911854e9e356871f0e25451e2a2854d228d4e6e39598a8a7335dcc933538d85561d2a9a7c1c920d1471e29e91c6a63b155cbfe9968983f1fc4abd8cc3183d4bee0d181fca59f370c6e288311afd4b3630b9584a4634b6c3959230a4ef13b4add85430a92584402984c3006a13842cb84b724b24eac3a9526b89da00d426394f1093e1904324854323a21f742ea5231a9124f6a8fac19d2c0147b614395bca39f410435088eb0022416a8dec6b322bb0a1cabd44b78f1a1e2c25b513f850e1acc83581c93095422e3a992012fcd127627685950b2e480424e854909c213a48e8865b0c5e008425d4dcdaa6e024a6e5cdcb1b9a20c46c2504f8e46502a81ad1d10a861ad4a184fe58fce1cac22646dd866e0ccc0dd46d18da21b742754fe1806e13b42a596088393165427081c89f434e1ccae4f7b89ce00a42098ec1882a09d2745c7db0dd1399634180849cc700bca5043d387a609ca72cc7730aa1393e3e987df22fd1f6e3ed87ed22fd392e26986c49c7b160471ac7c30b5938b601793989c0b081c15b95bc9113092401688888bf317e4a754def8982150ca594de3845a1bdc4c24ddd8812433c0c88dd3899e23f26e7c0af2cba065c00f80a09b6310ec13c82d49b5f056ca214dad900647fc38084d30c9e178c2a997ec9b4f164caca4d8d89fa65ea6b8c4fd2c36146c6b0c00127a5354e3938259016247d42a04d1f82c2166489c93670375347602984c5010d344e14292cf20d533f601a98ec99eb092492f4cf18c924742676c037248a136c2d084a099d747dc3744ce98156267a671c847104133763cf838299a700c4a924cd1831202e2667c16327c9332e72596991cb1330e274930326693306b4d81b68ccf017433384ba997f003cad7821e997b160493f83b90b5932e627b934e996f1cac966488980762222657d525281e1474a608245049624d48208093081a03b48f64cadb09a0c0a655c6ad0e465a12653d12d0e9640e264cd457014531e62c3938c986713bc01b8c33265601fa63bc54701c131d601b86b324ee13bc32384a118661b9c37585470cea1f6cba34c73811a5fd237cc0f5082e421c37c93a898e3070ca0a4c6986e6217cab44c5d89e259bcc4985ea978f2f1c05d4c55884249aa623c4212dc530d63b68378986314ac9d34c19b2da42c4374493b89a65102266c55709a6133449d895f0bc61bc4a3e93bf0951150660c8051009e150260cc083010a094c0904c1789fa13ec7744a6194c2298c7064c158b8615425d2c5c10aa1298e531939b1bf924ce35085091265298e70e8dfd2c4a2e923a7c27f2dfd1cfe6fe989904b230547428e1d182e29840dc874f0e7e0c5c326863914c6354c1098ce8982f29847064c15974a37f25e2d7bb261529866fe805f9c3a017c09c8e152422017c70a8d1f1bae379c9e6816f06620cec19f833d14c2625c02f8e15027213040dc8319176636540f68d5e94c300ec27e8a6122b22f140b78093208224d4a018ba4978b04e46798e25227e38b42c08df506320c746f7813f27da3812530c139227e593c716405f806e017c0568dd7027202bc154964d2c8e38b202fc4a7067a0cfc530805f02722f0626397d4974b608471e4a61890a43ea104c1e3014506e60dc82091bf906e60dc827728a606e413d8e84841362640dc8e850412387409c831904ee0c5c231816507e1082613f8e04837306e49cd8a61037208243988e1d1c8a62aca538e2496ab144c30981a322892986530820896a7143c02c94cf0cea12fa531d6ff1be92986b7f8e0c8413082471e4a4f90562b62526c8d913121e8e16a882d202518ae14b850924c106e60dc8e1c861b1b644158ad6837306e4104833d066237d435f87330d061a3c12e862b105204e43d1965f1bea0c346fe8de71c1a116c9a947a3867a0cec3d1462b867a0cec3158e7d0f475174a7882c509ba601a315ce65282237d222dc4fb0d4225e449797ab1306236c82082972026416c04b82d52aca10144a085df2b02) (ReplayFast.packedGroup 6 0x30f265ac571158d32ce0b791b2992b5c8c4c04c8d994632342438c951dd602ac753802f19663d6c7a895d51e4d32566598f271946139426f8c951eb639147248f6f193a00c4a0884931eda18c438f93072c363d8a64ac50919663c9c64a9089208224d428e8f5a9967328c64684d901623d6c7538c9d005e124c318906f26123db2651c4851e89328627384d905123a2a64ec4872dbe3d42646cf5b090a3d146468ea70046046c0189175003a02043488c952dbe27344fb85730921326e1218107010132562438f50991b121424380611919323e2428487191b13244f14c8b95ae2aa41cd8abc99132b74abb8a04990b121400e8489004e046ca994c7f94362ab41d68ad698f7144c8c6407f89de01fa127c24f2c7d31be029804f0acd31ae19b90c6984f014cc2f489b8a22226a611cc23311e309a632c593090a15242a1916098bf1cf4b024c5d833e4052625c61323f531160b78dae98831acc1c5828719f609ca61ec02904e5301e0ad8c069843009c0a083d7028d301e0cb9442980b0e2c143944498034c447c74bff8b9e03742ea4bef82a261d25f6d0a502892fae1548dce97d30af435c827504de0e1c1454be589ee15dca9d851a97bf13049314bdda1aa45643e197d924ad26764ce8790865b188c4818907065a261217dc36f05f643425ecc82b0f36509a381d0ab0e052c6e0f8917688b7116cb944b198f5e1fea54cca9910622a5a558c04f2df928962cf851331c923cea7388f28a5b14b42a84a0181ea10942fb81b721464cbc30e48e381f203d430748a581da100c4734877ab4626623d3c5c90f4d208e457814d08911e9e42a90ac8ebb1b7c8ec436987d60da23a3c7590f211c0e20084468c0f0d9c1ee847089ab1a1c226444fab22054c45388fc82274c3425f40f1824e377204dd321015101de17f841910964f4c078839907c60f9404d8113047a07dc36d807717b2302c6358c3d0e06113c46e407781e208f422f81f70226026c18882ff0832212c36d83e507c60f2c1cc93d30f1206e407184d517ba32246518a0106aa1c0c3cf8c8511ba237c20388f5219e55a403b8571193614ac30380eb069a159c89e8c9501c614ac2b3805d0d1e65c4a40917b0481181e3bf8895192a08a43478c7e89ab0bfc20c884b0db64f4c07883e301c614d411e81f7037e026c1f283990812049c3038c071aa22c6c58c80ed0e8e229445688f902a6063c0c883830a0e16043d384d48e8f0d5447083232b561d746de867f1b91181e04d812705fe106442586db27a603c411e81f70732337447c88e10e8e2f9cad083570c0e30123a3c8e101361e7c20482ff0832212c9e980f1073208f422f81f7037e0c440768ddd0bb62ee4a0b974d0e721c2c3818d4b1a4a08b406c87971a9d1c0e1aa95a08c0f19fc3468bff042e2f7a2fec12717d108fe50a8a17042e289211ec2ff1096044c07880b70e121c2c5a841138226106442582ff27a603c41e583e30db61c2cb5d90248227106417f884b0db603c41f193d31042308411e409b9096106417f811303be11e419a809b0e160274162409b8136044c0ef841905fe212c23c83370db603c41f183cb047e1ecc2fe974d036e0514301c025225917f608980f1079617dc40c8ab3047908fe41185f70c022fb42b88d628137106417f884b0226077c23c837301e20f2c04d88230bee35a204dc0f10732106417f884b0226077c23c834f06e64f4c1e58d3d07ca35cc3b186db07c60c8c46e896d15760dbc6648335066e1d1c3d987b1285235bc11e86ef103226040dd81b71ada026c0a280bb0d020064043423d8f621ecc17f884b2e9a180ca0d411381e20f941f183cb07320bfc20c884b27a608f42fe86071a7a323c6258d73061e0d540e080ed2b42237447188770226018438187470f661ec45008d2d0dc235bca0b9429066a08fc868978301692806078884b05fe1c2c384c2870e651c0ec8788211a5a1c146b786e18f061c22303c5fd05fe106442580f107964f4c1b990d103ee1b8438187550e721dacc8788210dde322c69c82ff06e643440fb80f107960e643038a0111ba25b44c2822d1a4d28061aa83228c0f0d5418787831a520c8c11686068e07212c1b987968dc30dcc42584190f2e1ce441087051ac917f642580f107960bfc20c86db047a2fbc3458bea847b0bfc20c884b0db603c41e593d3047a643c41087050dc207dc5f6839906c617f438146e18832212c17f86db047a2084c8786e08e0734e43ae830f0efe0c8c46e8703198e31ec6598709845a0332381c75d06462374187877f0e063234695822901991c0e3ae832311ba0c3c3bf8c8b0456033469346e196a202da36dc1f1209508f607883cb05fe106442593d3047a0d5c1b18be4847b03c41e582ff0832212c11e81f70db62804310861f18ba206439946db8ae2188430f85ef10322ac462e8732847b03c41e5823d0bfb1a3c6ae423d8f621ecc3a3877f01e20f2c1cc82ff0832212c9e985fd1aca34e46458bed28520c3c3ae8227047a0c8c6938607819a23722fec0f10796322c3d887b30efe03c41f283cb07320bfc20c884b27a634e46628ab317da35ac187822b2b4215c446e8d63019a349c385974d0e6617f436d84ea81e30bfc20c884b27a609dc21494bd08e641ec86181f703e2077c1a790e30e061ea4600878301e2322c69c8c45198a))) (q (ReplayFast.packedGroup 6 0x12146508f188ecf2b0c3b386851a7921e63b38878873b32841ce84851e311d9e340867f1a510e761ce842906d2090c6508c8d0916121400e8489004610ec22182cf0ece3ed472b88e512ce191485082491d6e26bc69e868506f2021a4d7c01d00461a0436b808707e6034c1fb4967890a394c6df48e588861214729843b1f6a349472f93e50cfe36fa3b3c369059e0e7464687671a4a397c9f2868b15e220b45794767873a10a464684e709b21d9c37188799a7a1a145764767873a0da438f87670cfe30743458c8d087632844728879163923961b4839d0e3e1d9c33f8673191a10c421d82cd0d7e23945468b0f161a643c3af86230f6a18f455995a312cd23961ce83690e3e1d9c33f8c1d0d16323421d8ca110f3090c242801d00462394042887891cb090c242801d004607cc0438879850e21e23b3cc8d088610ec16684290916121c6b29033321e563c69587990f6a176c1158767219e20c48ec85ef13ee2aec51f8b0703da03cc0788a288ecf2ce44fc8abd163a07b40f081f3145629044728a0e8cfb433c58e439d86d2328464684850cfa1d9c18b8775135e39648bf87a90f5e399c1678fd3073a2aec4178abe9ccf397c54086d91665397e417930715093966730843b1cd126be273802907d65fa23b3c9af0ecd395e73084431cad26be35f8485145e38443ed4767994232342428767135e34b62428f28935f19f46508c8d09ce1364245848509be39b421d8e611fde12142448e59003a1224013848701ca039ca6581e9162e2bd42b68afe90f33f4c1248ec28ecf397c21d8e6686d345ec1b4867d8ed21e1c27384d90916121400e848909be009c82992b721a60cc47f7855101c90da64d7917b0cfa1afc27384d90916121424484871a5a509ca10903308461b9c34a940904c20da43b38b150bde2c142b68ba515ed1d9e5938b2f15762a9c311835107361d9c43c5427991a26bc6969427285229943478aeea85320bc534868f15e5509e27384d90dce4c1c5994d2d935e45ec64686d51a5a45ec36f864509ce122c01484892837428413949af935e2944569940b8d1e2b0a9f6c6d915a54f8e1bb9052974b1dcc5d2517b935e32349f1917b1a7a1a3c69453e5967620b459c53e3935e32346b18a5f1ee31a2c529467d935e19f452884e7005209bc13a907b1ee21b6452f4f71991a3dc481c8a5f26431c7ca2c53118f0e139c26c848b09be1ebc7f7987a8cfb139c245802909be601c13a907b0cfa1e1c346868722f64a9c3d7987a8cfb41ec273802904ea09bc4d78c8d0cfa0c3481c94590e3e2b4a186cad515b20c34569467d89ce00a41378c8d0cfa4c1c59d8b33105a1b6459c5307906220bc59e86d9166d19f683d84e7005209d426f903928b21c7c38b867d15d9476664690cf106220b4a568b3aa31b323456b8ad510562b64a568ac8a2f7139c26c868d0d0e1b8a7bdce6d1fa6110c7da4e6d887610f47d74d6d816a35b24d7cca109ce00a44d7836f215626bc736828709ce13643748683183939b64d7836f1942139c0148f7b08e60f3c1f2827294ab02d44fa49af935e297c36c86d5148a296cace8219149128be6fa8e6c942b020426449af994232345338a5f0e3e26bc532882b14d2296420c8821104a52b43cc87b50bb617bc5178a4b14ae03cc50a83710ae227fa50ac41921a211cc0df81ef073203c450a49af9942297c53386bf09ce1364339867f06e629743758a5b0c461d7c31e8959135e42b41b9839907c60f2c50a8a4b0f3e1f442d5956914a9453e2b68ac4a1c707b44fb50cf90622c5a4b5ca0d1062280a43cc63d12d621e419150c78ada2b1a856c4e7005242aebb2902508e542961438472a10302940ef80a8a0f7139c014828704dd409620982749f470cd48404f7194ce20b45344e8b8bde158a6eec1f501bd373e3c487a922fd36fe27384d90fb636f614386ea9ae7139c26f82fb06de2d6438e4d6f9e5209e478c4d6d93f227dc41889dc9ad32bbc578882b15e5359654c8a869ac735545334d2b9a562cc26aec213153d3556528883114c934ae5978831159934a65618aef10622bc2650cc8d0e5a34a469598c9194134ae27384d905121ba43c387891a56354659b8b33105e2b4a695c3cf1a5534a63968c8d09ce139424284df1a520ce41a287870f1251dc73f8b371666200c4178e77162a2b4c88f81e308e9353e17989f49a97085c5524d3d966a2ccc4188ad29a531cb427384d91a5261e2698c9f903da2c72694c2c714c234a2696cb37105e2cca694cd291a57139c014828504e534a639684d909121ebc693d0b92579349659b882d1669328e014801d0046009caba4c8d991a3d8c651853d090e34947a84c8d991a05ac646848b0912392472287dd09b213942eb8535090e3d446518d259eb65de44cb4c2189ca3082662c4e509be55dc3074c9d998a28da51ac563146932362438f511a4e3d6c6468d251e4e00a427b8ca30a3a3bac49a8c9d2082410c14692af20de3db2646cc8d1e29349e6468f5b090a121c7a28f151ea2349c05695451d4d349e6468f151e6e00740138f2708ee10e44ee8ac3017601ec5018ac90c3e1884b2d8f010296286c2e18ac501ca15cc95b8ad49a4b3cdc64682c7087211dc05b89dc99f757b444543db87b609ca66fca9d074e2ab2664c21514a5331e01693e2998b07145644c3d89ce) (q (ReplayFast.packedGroup 6 0xa46988e699cd209ba736c7790c9939a62738029321e1ed41394e6785be395a72fc02309be028c052870b2959396627380291cb134c664681db1a7a082427380291a6227e472cc2f7051602dc39983d72589394e58e8d3d07d2394c72c81ed13f1394e221843d1ca63c5a72cc4851f6a39b4729c2f713f1285e50b8ddd95e21a2c59a4a2b8eda154250fc48b090a1dac3264a1989ce00a41e9836c942f08fc10484e700521fe43b487f30f5e0fbc1394a13890a3d0211fc23f142e284c95b8a28847f0074013831f01be284c51483790ed6289c346823e9427284c0ed8a1b04123234418882f1456288c516942f0ee6287c2b989fd0c42288c0f989ce9427076c50d8c8d09ca122c24284890046137c0138a551bba28a44178a23145a289c2e08789284240ec3d481b9143e02a40a08a130fba45fc81c87751432285c1cd8f9f1efa15cc0b989fd139e07cc7da4ddd9446076c50d8a552c1e27f42e08a1f09ca13642448487304e0cdc2b3856f1441295664684e509b200740138a2b0bae20c45148c35322d27562b78b048db32ccc59b882b1669076e4ea81db0db2082464684850ff23fac59a49d593aa059c36c89f503b6275400e802703e2037c97483670651076e4ea86d91bba139c01499111ca6275423186d9003a008c26f802701be07c408d81db01462952729c4e7005223926eec3dd07c6353e00e802701be07d458a49d589ce00a46a7826f0db2275417389f49a9f275436c8d4e983b00a48f149d5803a009c23b89d52ad60f741e58c1d23ae11e260ec4e700523b024eac4e70052275423c841504dd275623b836706e2139c014801d004e606c13946d993aa007401383690db22d641b88367183a55ac06f4c1d93aa1b645ac836706e208246ee836908ee323460e8a811ca62a0c4158a851caf1c2c3994e53803a009c72c46d993aa08246ee836908ee007401184df004e1b6405280a9082e11e436d83671ca630745408e57150639661f380de9caf32344158a75150a17dc30f4e5389ce00a41e582748db327546ee836908ee3234650956b07ba0f9405b86d885d30bd41744ddd93aa139c014837316b2377417a826e9bbb27541b98b5909ce00a4812847893ab2754345868d1bba0074011808503e2021a6eecddd13aa0dcc17a90ad0796139c01482750d16082439982bf016a278a6eec4e700520ba410489d50d163774014837309ce5d941374ddd88c629cc60ec48531fd275660e84e700520ba460e8209090a63fc4ea81f714e9328627395fa983b307417a82090515307617a81bf041212147a08c8d07ba0f8c1e583e50e6630740fb81e313ee273c4fc89db13b227443e18357024e4efa60ec3cb07ca139c01489670fb71c2c13a46d9803a009c4fb89f9105627ec1e7c0df06e243421cec5f721450da617a84e700520ba6174826e86932c943618b34861b3234273802904de09cc5e4870b079e0dcc4b34209861a3284244839d03721c7c36c836904121f6c20a82c5050e37741a48e5718391f6e83d836884130da436c87db073a06e41868ca1191a122c2448e530796104c60e86452142259c10484790672395e1c690b89ca70da46eec4e7005236fe143827292cf2c5c590882b1639082601184df03ee0822472c3c904e517f651b8a23156617f45034369861a3284273802906d20d9c855436986d219141ce86810dae1b643ed8c8d09ce122c014848912cd0da61ce871f0916121c650830d1f4619a43ed836904861a642738477037200a400e8023004e239413a841308e60cdc19c8371145e5dc486180de945f121424384c891cb0e7438f8ca1061a3e8c1b484770372239424284152eca0b1419b833904923a6400e802301565dc236cc39d061a0da436c86d52b3a26ba3edc39d0372139c0148787145e1b643ed931104e528be1ce830d0cfe1e1c0dc8ca109ce136400e80270dd628bc8bf876d0ede36fcab580e69b7f0e74186868b1b7e07dc5714dbf873a293e34589e2945f0e74186867f09ce13643758ca1050e0dcc27384e521b2526c239439d89ce13641ce86e30c8a1ba41868ca1091236fc5178a4f21720d148524a4f962a377423b832903ea293a517c6bf090a28ba6eec4e709b21ba41e583e307ba2c54272801d004e1ee420c8ddd08f136fe27384d90dd20c34650801d004e0dc41b38a4f07c6037a527cb15003a009c86280de873b0e74186959d06d2256653f862384262a921cec30d1942139c01483e5073a0dcc855439d99420c341f28fa306d2090c36f848b09be121c34a839d0cd24e7c20a93d3154a085c592439d86d2090c36f93e1061a0f9465084e709b2122c00e84df004e10643d493d308e60cc41b88fef24ea0392186c30d050e0e741b48c8d14e22b4c273802904e6188c31ec21515950c36186848519420e746b78a708c47122c244867f0daa191456a8ad72142293a186ce531cae0db472c839d191a2b5c56a8ac90eae0da41b0877f1b7e2b2c1868d3d0d7e098438384230e162ab45668825231a0c4411586230bde28c431e8ac70812256407988e89cb30e746468e571ca60db41868d3d09ce00a413a932120711c1e24584870e0e40c272bc39d27d9394e1ce8369153a395c36f8e529caf0e7454e839d06d236fc729c217159536fe1ce8767191929b60938f9e935f29b410982151545259ea0d8d6891cb) (ReplayFast.packedGroup 6 0x563c17285db058a02440c98dd30701113e6468d3d0916121c3c187851a562c1c38286690bde0d0441243f3991a20c40eb8a3f0742100c47c909a83af32341e9867d085234f421291d90bee505c3858d2b1aca10942fb8c8d10620e7455d91d90e1640a424381e7282e36e458381d714023234418822d07420c44506835b01de1d2a0e1cc8d106210a400e802702920ee42988d3d0cfa0f4c1ed81c301be283497480e10ece071c55d83ff089e28fc21285f7282e0fca227c4850912049c22785a70aa1070e0a48c8d0a6219f41e983db085234f41dc8831090e107c51f81c30fb6100c06d9639154e12d4583830f06a2568455d878501e6237446f87b52146239c455890b321e176c0c98445051e35923edc1c30772052400e802701ce2be43b385ab15760ffc093844e8a63052400e80270a6230d495b80e68a63052400e8027322d0fce69583f30f060524646867d07a60f6c2148d3d077220c424584890b4e15348508abb06220ffc25a80db141a0d6c0e3844f024e28fc8ec85310e162c1c6b280ef045a1d2e44b88f9213912d61dc8149003a009c55380df06a2568446e88f519ba28fc20fc42503ba12d21f9c783191a0f4c33e84291a7a20c424284890aa241e43bd9419321e2a9c5838d65061e0d44ad08401045a237447380f3147e0bc621295ca847f15bc56e41db847e3b040ed423fa56e076a104ca1f1591076e11f814903b6323427384d90052008c1788d3d07e62b5456b882b15b22b241ed8209083e1ed481c90a3073a2084c87874b236635b44ee80b721be3212104c23f0292076c1f98c8d05e22b5c56a8ac910562b641ed8209090a34f47a087c30f7a1f14273802910f228c43ed918c90f32ab40a484e509b2121409383831f3e3e9447e83f50bae229c0a981c101b6280a1f9c23f02923234178867d07a60f6c3c481db1a7a06e424584850912008c43c83f3083e1ed481c90a1073a2084c8783fb050650648d98a991ada285c6b182cd1e31285eb6e91ac87e721e4178823f0292076c1fa83f290f308fc0a48c8d05e219f41e983db03b634f4104876707e60fdc73383d30ece66421f9c23f02923234178867d07a60f6c0ed8d3d090a007401184df07e652b4393870b1ef6543c0ee81e12abe35b21f9c48510f220c455d83f3147d21e62428abd07e629023b3c48b091240e419390a087b713940138145073a05021e9d3e5106220bc59e42f18ece08241ea823f03b6323417883d30ff10bc63ba80270292139c014801d07b62b242e080e105e2494a3bec1f313b90f6e18b87751b9e009c0a4801d143e1704070836b07b51d9e11f814903b6323400e802701ce1dcc3b385c11592287c58a87890f5206e48bf4767847e052400e802701ce1b0e3b98485091215421f9c39f14d90f563ba87af07aa1fd21edc32907a7139c01482f187d609ca11fc3db047e0bc41e9816b06d90f4e178876707b608fc0ed8209191a139c01483d3106220bc1f98d3d1ca639a459e43f3991a17241f686c287a70bc43b383db047e082464683d307e61724361c7752152287a1e9c4e700520f4a1f9cc8d041212140ed8d3d0ece19f411f84e7005227dc0f68a171ef60bac13742f18ece0f6c11f81db041232342458485091221e43188a191bba34f433e8f410b861df41f98b39154e4f9436190a11502285c72f82171ac6139c01482f087e7286443c86311bba08fc1ed8c8d0ece19f42e1877d03b634f4104848b091220c44178aa9167a42845868d3107e50bc61788d5504e92c3610b821914ce2c345414ddd943208fc1ed85c90b9a2a82586c2f105152a8657a8b170ae615b4503957715fd287e590882f162d28661ed823f1432172450f8aa10d1a2962550d3e314bd287e50c823f07b6172455088789433377443c8a191a96287c550c2171541287e10484851e8221e4361823f0d1629cc50b89e294333b0c3468f7090f30f6c11f820910f2122c24285c92f222c3243cc767191a21e45948831164a3adc5934a1783da396243ccc8d03b621e23b3c1db041232342458485142e19343b88766942f0f6c11f81db1596285c56b85c91591285e104848514323d041ed823f03b632343618a71142e2b544158ad91592170c5628a1f14a2085c54e80d30ae6280a50fc3db047e0824273802905e2287c0b483d71cb209d472f8d5588461c2ccb34a1f83b6082481789dc942f076c50c83db047e285c3468a50942f05ac1b6821715390f6e11f8a1709ce076c50f83db15ad287e2428c8d04123fac0ed8d55143e2b2c7e98a51042e08547da4fd38d222b0a6aac485191a08247f587bb03b634f4a0581db191a082424287bb1e8235547df876715953efe36182171f6b29c41f48a9c87a70fa41e94a1983b62b4a50bc23f090a32341048a171fd628641f48ec114321214646820910621eec0ed8d3d1f6a3f6417b89f69f6b323410484851062433c22190e31f7d3b061048a1f1d823e8e5928aa5042e3b0e52f869115d93a2e24484871d153b061048a1f0d1a3adc3458a9f042e294a75bc68b15c928661048eb714321a3450f8a7f164a1b0c5094a198412287c2428f411d82286436189af14b53b061048a1f148a4adc4d74eb7991a20c43dd81db09ce00a469e8e6927c9285e2738a17047e0f6e10487f907de00a41ed4a17942e08fc6468b39105e2cf40ed8d3d09ce)))) (q (q (ReplayFast.packedGroup 6 0x70c0398ad901ba2b1456a8e8b218d03c60e181531592054c0e180f1059601cc56c8e8b158e1df4562856f1405054e078815303de0b2c013801d03ea03820a9c07302a61064590415382a603c41b9847303ba078c07883cb02a601cc273802904ea0a1c3458e5715e5078e07881530cfe01cc273802904e60d4c1098a851556086459541dd82a603c41b9847309ce00a40ee8273079a139c01488e51a9d07760a980f106e611cc1f193d31a9d054e0398369166e115c078837302a61b94671415389ce307416d998d00e60da459b80f109be4da4839867915d903c60f1815303ba0ba403980f11945077617f81f71629054e0f18c8d038634f40a987272319054e0e182e915920774501815300e6070c56c90a30bde32d20eec2e903862b240398ad903c606fc273802903ba07a41ed80d920724e349b441e385d201cc0e181e315b22b241c190a30bde2b1c2b8877d14050e0e0e181e315920e0c0f089dc8707070c0f182e91592054e0df80d903da277206cc1c314622ab43cf8a1b18fe0e0c09388f911fa238445381530b562b1406c8a0301b62a741ab95a081b31024188807303862b646468d3d01da12d406c41e3991a0ba40df807309ca00a400e8023004e0fcc0a480f112ce2c54aba841900ee077c36d8a75146e050450383c107a62acc188879f081233742fe88f90bb60364ba694170e162c3c1168a8c81e30fcc0a481bf09ca009c0f181f703ea05044fa89d113f6273407883d313b503c6076841913ea0c443cf83ad08120e0c07888f90bb60364ba694170e1627bc11689d687e70fcc0f781f7139d0fce014801d0046009c51181eb2ae90f4e109903886a7104c1b383c908e50ba60e18ad507a62c5a109c4e700521ed41e5990f04dd01ce0e18c8d0ffe084c4b386d900e620ac56a82e906a60f4e0fb89f686a7323441583d306a6104c00e802708ee11e41e691d686a732344158aa70f361e0427384e50052009c55d840b07a611dc61e83e3145205141a98a6506de2d6413a435398d60e9c3b18353082a2a5c11483f308f2105c51f844f8706564c47c43f3861e0ccc1b88a0d2b42237406683f311cd10561a983a7061e10543838b59165e0dc41158a0d2b42237447a88e707060fce0778a3f160e17c40db42e98426070c646807310562b543ff86d912ce139c014836705d22d641ce827487a70bfc4fb439d86ce104c1e4847485d30d9c646882b09ce00a40df81e303ea07bc51f8a0d145203b41ce8abb08260f241748472873b1e6c2448487075a03c42ed85e10ac62c1a039cc8d04261ffc4b381c315ae2ce41ce83d315f601cc2b98a0e80e7139426f81f500e6238c30f43d38426070c56b8c8d0ffe1b641e982ff13f10f4e3ff8c8d04261b640dc81c315ae0e743bd807512ce0d9c1e9847880eb139c2728345082601d21e9c1f713f10e761098c8d0ffe1b641ce868f1ad10e765338aa9073a085c594439d842632343ff86d90d0235a21a0c341066a0bfc1bcc1f708f1084e95b8213162a075cb8c8fa2842719fc75b868b04250b9657182cb15b5084e3468a53256e085c54f41d783862b4c3458ac2838732340e187ff105a0f4c0eb8d248387070c59e8c8d042619f42148b3905ca2ca46948e8b161234f42b8856d141e2bec34780db1ac60bc610b8aa885cb323421482131a52084c64684290d0234f2109c1c304262cd2165c01d004e30d4ab482df21b5084e0e181d78d162bc20e1c1c303ae0a7410981c303ae0fcc17282cb0d161c1c5798e8b321e1ce43cc87b506f21a345298adb15ca281456e8aaf15ce0d64115876101de1e14292831107fe5342165c2e505962c92172cc8d0ed60de433f8d2515ee282c74589d48427070c0eb8c8d04260a741f982e505e234943458af285e3139c26f8e8b073a52b417887990a62113c336867f0e2d14c626f868b0cf25732227c6ef15da294c56d8ae515ba2abc38287610a4a0c446218ae685cb1a443468aec8427070c0eb8213053b2c543458ae28427070c0eb82e50d1a070c0eb82e5053a19fc3458cc914b6084c95b8aa287e71214244876d05be29542a842e583ae323424584891a4a2a5451e8e8b08022c143c282cb164a1a1c3b58a5f06f242841ac8229059a282c55c81c506220e84452889885972bb43488a5f256e352a14ec1c303ae1a2c50e81c303ae1a2c01184df01520a7453982cb13c50b7e24284890b8628aa14ec1c303ae1a2c0f689e2844f2b9c33b8a5283af323441884290046137c5148d3d0cfa0f4c0eb822715761ed4c8780a9053a2a0487189f705970bdc05b429d89ce00a4adc422783ae323421488310f3e0e841f9896b044e0d440698aa6844f32343a5867d06220df421483d3089e28fc2018d3d044e563c2f78b0701e60a7454082df070223e444b82e508861c2478b429d89ce00a413b8272844f1d2c33e81e9062228fc20184291a7a122c26f84871aca27dc2988a81059630bc47c88fb11ee23344858445053a089c11686691a550a7644b817905391d2e33e81e9147e100c1e984291a7a137c37787050e1634ac6b2822d13ee14c454082cb185e232414f453185ee2f1a1f9c3a10f3e0c442148c8d106219f41e9844f03ae28fc2018d3d06b6071407683f3112e12d617287050e1634ac1168d6485cb089c6468d3d0916121c3348d2b045a08ac6b28d630846) (q (ReplayFast.packedGroup 6 0x1c1c2ed8ae70ac65d44a8346d58daa2bc406c8757105221844248ac315e60b3c3cd840514e61b5c33f8a9f2b4e0eccc2a899912fa432c350880686c308fc57783610052007401180270ef61b5457880d910c221245618af30ee2216417287a7890a12243bb8c148ee3101406c88290eae0ee4223899d12191b563b886d48ef708fc5778ae50ef61e9c3b08af08f4f0d84014801d0046009c06c882910c22124ad48ac315e6268c10b8405131e2a7c22380dd077221623bdc23f15de0b9656d856d0ae6322211fc489090e216c17280d915e2583c8298a05066e159c11f408593ea293c042877b13c502160428ca28ef727d42428487003a008c264955f2aee1dea3cfc3170eea1d4a3bfc5250d8611ca3becb1904e51dee4fb89e50ada279a3b5c40507fe2afa36ac48b090a1b54326476783123cea3b1c339068a11c2042c0850ec312142448ba48ebf1dcc6e747058486122c24281530ee2193436a8958883f2a9c10b8b2681e32cdc069c6f71659021620f801d0046323c04289f50d1627dc651841f003a008c64780812aee03c404289f510c21a0438289dd01e227e41b0841f003a008c647808113ea279c4f6875f042e273c06989d88ebf0ee441487570f22266c4a4884913f62f642b889e5139a115406d89d88e9709841c08a4a8e171214244877b0aa11c2627384d931f51c1620f89d283eb07d482546e5af9a41ba36ccb35154a0ecc56943f387e6322a1deca7f077a2a9233fc48b090a39b233ec48b09120c5cc6843f387e6337a334cf3304f23c8a333c7870f12219232ec219160917f65938a090ae22c0220fc41f13e917e61d995a08b572bbc2b88adc8b172bd45038573162d11ce57f847315e915ae42e884b0a63149423aca0708ea2bfa292c4e50912137c24385630ace040430544b58912121c080856a88eb15c458b44738ade281a227cc99014908c61189628883f1a3c4f143818f3e0ffc1d08380882b2ce43a38b288387070c06c8ad680e703640398b3c88170d2453f4409891612143aa875f0eae193459343f387660e8454d43ef9e1a1f2c78243db8e86513203ac41900e90f4e3598c04879f05a496643cd8c22369a1d5c2ff07550dc61b8999c87970edc69b43ad89fe5b9a1a0c86106810e761f787a687070b8cc84436989de4f7a1b1c52f0bf10c36286866685f71064b7240d98f760362174d7c7102d0b6e281993685971434bfb42a189ba49ba11ed4e1299d084e0a6935683c718448604171837e05c20eec5050b15075e2409396838309ec460412782a25a92078c9f901b303640938b1501e20bfc65140f1838232340eb8127162a259c06c80f109ce00a423b81dd061a4da413941dd824e328a0e0c0d9191a075c093896708322c54078801d004e0bd4ab593d3079d049e10980d901e2049c1b88b5903ba121c34780230052121433a8241099201ec30f8489299606e403989fb0f1210642fb96dd0699049e10980d901e201cc00e802703c60a8423b8127073a606a093c07301e203640e081e31422084c1508c3d08ee05bcab583cb184228b40938abe83c707040b781dd0426036407882cb08ee078cab5823d079630844e689db024e273a0f1c0f101b2084c0ee82cb03c63282165c2fb090a0074011848705d107060ee821301b203c4242801d0046121c0e082cb05f60b6c174c2ff14290b6e1ed847703c60f34cc842cb8382084c0eb80d901e201cc59d8a1114860a8420b847905b60b2c36e42db8356187a0e0c21303ae0364078807303822cec5088a43082e0a8463581b7059717c42b88b0a85430bfc4fd41c18426036407881c107a6078ccc841c185fe274439394ac824f07040938eec8427077424284870992084c50581dd00f627d2109c21300e62cdc7459706843315c4505421383ae2cca0f7c4e70052079e179826e83bb2bb40eb80d901e232340ee82fb1ad1077606c80f103ba294c4f182ff00ee434453983671ab9078e868833509ce00a4c87870b0f6a58a4139823d1cbd07760eb8d691919075e06c80f100e60dcc0eb868b15e6434417f89e283af03641b980f100e6075c23a8419166d075e06c837301e201cc27380290f2e1ce459b84190cba4e346714153935e296c5248219148903660eb81c301e22b2406c861e81d7061c77640d983862b5456480d9153a0d5c187807315b217bc2fb8ac71462054c556879f074e03ac2b88a0282a703cc0e18ad50efe323469e807315b2122c24487b521424da4c8786ef0e0a3594695840d045a23a44b989850ada2b2c3bb8ac481d7070c0398ad915aa2b242f78ac70bee03ac06a914e81d7070c5188ad501b22a741ab8763089e286a06cc07303862b642458489256e2b5456481531436077485081e3158e03ac2fb8a3101b2070450180db229d03ae0e18489091601cc56c81dd21422ab418880f1256e2b543ab8c8d1592054c63f8789062e45fc3cc83db0efe34f40ed81e714624634212841f036a1bbc3858705036e280c0488d651a5603ac1b18407045a23c430e82a11362169c16387d10d7e06220f3c489091601cc0e18ad903ba428407892b715aa2b240a98a1b09ca13640b780d90382280c06d85d70c39078e244848b00e6070c56c81dd21424adc56a8ac902a6286c24385ef03ce40b451880d90382280a0eec1c301e24adc564815309ca13643bd99a682a7) (ReplayFast.packedGroup 6 0x1cc0e1837909b2139c06c81ef0dc61224243853d07c2158c3088227145e556c8069017328a3e521f0c1ef16090efe1de853506f2082403981c303ce1e4c26c84e701b207bc371866709ca122424388690b9e14f4746917f101e158c58243bd83de089c3ed856f14150e763ed822686f307bc06c96f8868313dca5f41e783de082403981c303ce21920f7c1ef0d16089a0f7c085041201cc0e187310e5607bc631820900e6070c04281ed0c2e12141138487190a13220f7c1ef15410cc601794c085cb0d743c889b32b0507d628e8d61287507be11387db090a0074244802703de154483c92e9041201cc0e1872b0e62139c01481f502b205941f041f5841201cc0e1872b0e62318c04241ef844e121c3ed8535041201cc0e187310e56062439280d9091207bc43386170c22158c4b085fd090e4fec31c81f19f92406480393771f2507be042820900e6070c395873109ca136442485d502ce318a06cc0d90d02089a06cc0d905ca079e10480730386089c4368b330fb63a2c32e40d9841201cc0e182e510c901d6039820907e501ce03a81f101b2089c03987db0ad501f6273848b07ba30e203ac20900e6089c0f7801d004e01f43af84d909ce08240f781e70eee1b8c03981f101b201d44318419010a00a40fa94d5005207d404281eb09ce6444042848716360bc61e4901508e907d604282f307c60a2a0f3c20903de01cc0f880d900ea218c20c8789010a139426c84850912121c2a885d502d607ac06a833122fe203c2b1847480eb01cc0f78209010a139c27284d9090a00a4244876d06e601d42a885d502d607ac0f3847083e308240398b1c81bb122424386010ac501f627284d901ba1754385407383de0824244848718d2089c3ed81f50e1601f459c8a0f0ae22c2474585630c2201ca03ec1ef18d2089c1048485090e0214264807d03e22ccc0f782270912121c0fa870b01b218442b18209090a0214264807d03e21f6c32e41f58412089c2428487010a132403e81f1154a08240f78c69044e12142438085099201f40f881f506820bc417983bc86832ccc06c882908a90bc610481ef18d2089c2428487010a132403e81f103ea1f6c0fb8399077e0f2480a82f1010a082427384d914521e9c3718c6285e30d042b889fd05e227fa1a0ca5714420bc610b87a70bf907d62428487010a132403e8b3503e302140fb82ff10c20d043408c6b01b201cc59499a305e2299a0f7c209073a10641bc81ef03e221340fa8e8b01b22c2459c8571141d07c61bc858b03de0e7420c808509ce00a400e802703e22c6c2e086c311ca039a361c08503e207bc273839d08322c6c2e080293221170600e80270c0e0f8c0734379873a082404284e70052079c42380d906e610641bc8b1c8a63021427384d905fe0bcc374439d873a021429881f703de318a298c39d010a082403982270fb621840fb84e709b2007401386e30dd2191417980750c0e03921cec227010a1f441ce858a87930cdc8cc439d8412007401380e50f0e139c27283170ede45fc3dc83c9003a009cc4042e58d0a089a104c2270b820b94298839d191a08243458b14873b0b9458a872b073a089c172808500f6213c3ba45318d860f9c04281eb0efa0b1c23b87630a621c1c1988e4e8a63021436181eb07ce1df4163847710a60b942e0822719a2021403d85308efb1b0c1f3808503d6298c0f784770ec6393c631477b9446281c0e38ac886630cc453182c708e11b0e113801d004e1b0c3ed877b0f0e037c1c187d5256d1dee17282270fb61dd62e085308d87089c0428485090e1ebc17285c10efd0e76042873131e10b96113801d004e1f6c3b080e1073a1b0c1728317010a07b43ba83390ef60e0a3bac6c305ca0facacd43edb3763d646f08f46873b1b0c113981305ca1d843ed85c1010a00740138c8d01c207b41ce88791aa10b9601382e5044e1f6c00e876101c10b9617288550d861dd42e483ed09ce00a43be831709ce136472786e706724e72361c8170b92089c3ed801d004e1b0c0724899810a121424384c900fa1a5243cc3e529790b96172808490bb122c242979090b33d242ec8ee2902f089c3cfc01d004e1d7e3ed80de8b83089c24284870f3e1d7c19f8331202a1f6cab98c370b8211d23edc0850fa3121424387ae8f3f089c0428485090e1e7c3d7c07b09911e7e01387890f520e0c00e80e48ef7021427380291c9e1ebc63182dd04e91dc6430856a8e0f0d1419d8e4e80eb0cec03a470396562aac10b8a688daf2c8451b85e115fd1b5627284df0a4a18121bcc08506f2070a1c1c48b09121e7a171c2e304dd0d863ab835d26ca1e4217ec75706ba1c0c3c842e583da565a11fd38321065aa20f7c1ef0109079e17381e683df0b9c0f78084844f2b8c576823f14a6089c3468aef05ca218442a884915862bc4579868306c10b9611f8a530d1a2bbc0dc8c8d01b22bc417e8ac3105e2bcc6e7877305c90d86202879b06ba036441480850912121c5728747133225b48658de32b06201c54485db0dde158c1c18add0bc228ca17ec8550cee021417e81f708ee18846b987f10e6508fe042823f15de0d8416386d50dae2bc442a8c8d0e0e2b0c0fb84770c421fc40c494aa8e0f20bc1668af328422a2236bc23f15de2b94244848701b220a443088492b522b0c5798999059a25b48658a892b06))) (q (q (ReplayFast.packedGroup 6 0x20a42728027164e299456a8b39150218dc4c08247083e25bc4ba83e907a225244c78a29028a2aec0f783ff10450bf617e83bf14c90bf603981db10520bf41bdcacb192a294217ec22d00e6076c41482cd06ba296c3a389a11309086617f80f10c9e0b8c3478399059e01cc0ed882904320a3437b837b150229c45418a6b05f90dee14683790dde0d2449a80f10d1e01cc0ed84e709ca1364242847d005209d41c583d107ae3bcc381970f1092175479e421981e2021432782e305fe0b3c242848704321ebc03981db109229d403981db109203c4347808503720bdc1bd826115190dee1cc807303b620a42738029082a0fa41bd82750892102452d8a6514ce29443a58637212e267447c440987321afc20f840915ae3efc56544498f1202140118027037e02dc1ce809d267110565648a590ef61afc58b840986b201cc0ed88290456268c4c7844907fe2aca115c07303b620a420a84090f21086617f80f10c9e0b8c3478399059e01cc0ed882910ce1f6c10c8a8514d21c0c56c8b3b165628441ac83e907a21dacad48a2d1346071cacf421985fe193c17182cf043208ac1bcc073090a3cea115c0f10fb61bbc167878300e6076c4148085090a0d2449b893d126a435446c8989125a5ca416a82d32aca1e6c202822b04923a6470583df1dba02ac7838379101208244dc8a0d0212225a1bcc48500e63c1c2438f39004e176c1d6861b118a3bca10cc21900e6076c24287311fad0866377839900e602142428349126e4354b94821905ee3c6210cc79b00e6076c4148a8114e2271410c820885ff03c432782e30d1e0214167807303b6121417f884b0e4a140478c8379085201cc24286f705aa236449e94031e75140654283dd0e050de603984851e850d260398485090e500c28e84f71fed0bae53482cd15b10b3e039808509ce1214014827706f20fcc1678319069209bc17598fe888f09fcca3431980e6284a171c89901e10b3e1bc827707e6193c03981db0916121424482cf0d2a0c6473c8e7b0fc63ccc13b8073010a139c242802904f20b8c7ed431984ee139c014827b088e0c641394447810a09dc273802905c61402167c37904ee0fcc078807303b612140dc868f1e8220f442b8731088e1404167863c8a0301cc0ed848b090a122473087e304fe3c5a223c37900e6076c4148a5b14ca29a4528875906ba10143c889a3131e09fc13d844687e701cc0ed84e709b21cac373437984ee01cc0ed84e709b20fcc25a83f306f201cc0ed87e70fa609dc24498d321720ce4acd8704896b1cac37443f387c20de433f862286f30de41f0c68101e10de6078868914bd0b96039872b03b508663ab807303b620a41ae87911336252423e83610f9e1604b5a40f186f20f8410c80f105ca1224243856315ba2bb403981db090a1cc439289610a3a24d41f985571fa90b96576807303b62b8c42a885b10920b921f9c073090a2bb40ed872b1e82271c414847d15c6215442d884910c22bc45778af315861d5c2ee8405087251ac6cb421986f201cc242821887c30de407885a7037e186c57143bf859a2b52172c86105c90ef6b1d978085cb01cc0ed882905c90e76244848701ba532c64e8a0686f32bb403981db06f2212457143798bb62bb403981db10521b5442a885b10c20b965798af115de2b0c104c75705c903c6078820900e6076c30a8ae2844f13dc4d693c884333fec24484870ac601cc24284872ea23fca104c0f115da01cc0ed80850412154c571885b03e616ac5024209890e1224aa541f180e61cc40ed41ef80e6076c24287251f51079e03981db090a1c947ee41c381563e1a078c073090a121c7db80f103863ef425a9750838703c40b78073090a2bb40ed8fb90e563d043928fc1090e3edc23e8ae30c22148c7dd89352e1e4104776938103563b5a078c073090a2bb40ed872b1e821c947e086a1090e3edc2808fb90e623ebc272802309be03c476b80a9051a079c86a81c303de182c3ff976283df121403984871f6e140472a8e5115da076c41484e509be216c42488610c22148c3078cc51f7624d42a98ac32e5a247c2548a3315de28141ae94150ca6229448441c388fa2bb403981db090a1cc47d787251f823ee43958f410d4203c476b89c7090e3edc28081e711de137c01180a9051a070cbb141e795da121403981db0e4a3f047dc84871f6e14049ec41c3890a01cc7de8489090e17742ef8a3481e31214039848727d63eda06cc0f11529034e3ea917e80eb08645994073873a01cc10481ef0386034c434837903ce1e4c26c84e701b21b8c3338489090e3a148bf880f0ac611cc245820900e6070c0f38793091207bc069886921420de426c84e701b21b8c33384e5090a137c2a88bff2aa601d479940d381a60de410480730386079c3c9878f09b2139c06c81ef0dc6121424484df090e21141de85350aa2184430b8227145e556c33c871312c207c428d8937126a24e448a9041126212442ba800101263e342ab8f9883e3121c0f843bd873a07bc50581ef15ee15bc1f940d383de2c541de820900e6070c0f3879303de1214244848701a6158c308855115ed034e1f0820900e6070c0f3884509ca137c0b785530c1e0de426c84e701b207bc3718487044e28bcaad86790e260efc2f09011204240647cc80d328010efe0f78b36877b0ef41df83f38412) (ReplayFast.packedGroup 6 0xf5e998809a877f50f478643abac6a124a1c0c3811e050e762c993f0870759bc7874381abae3c221bdc62117850de69f3905486cf0074356851509e24d3c9534361807613f40168cae86bb6194a5043498a4610ec891433f8fa64a6a19ec0ad1d723afa19cc0ab05e20adcbb8431982b60e2cb4b431789da05742eb4315857e46cc35c80bf00425e4a189c01d018a5eba17fc70f25210bf60ac941c85e302ac1c242eb86260c5443742e5803a344a171c04732f90b7e35792c132c10b3eb4984ef25750a766498c81059a321a115c77721e9086630d8bc283e314d4a8541ef8a3e079e8d185ac83b7482c83741c3905a20bc5e94153a7a265da078c01d26d259bc85140dda28202da06cc83b2131034e276851318c902162408581241101f600f892923e101d626194ce80e70e2c0ad965504e9009e13a83d104dd008e1a885f8803b0074078807303b6139c26c84850912121c013807510b61a14371807d0bb6158c01197091fe9008e03e807303b6007403a885b09ce211426f80f1090a121c33c871308fa008c2ab8ff71fe6272c59b85dd2d6901f603981db003a01d442d80f1090a1e4c42f87db0912282c03e82df0aa2184430b8fbd15a6071c513407d80fa01cc0ed801d00ea216c07887db141615bc57b407d80e6076c00e807510b6139c078848509b2009c34286e31e82008e03981db003a01d442d84e7108a137c0788485090e19e438987930d0a009c3c384e50912008c205807d32c6159c19f917f0f72098406c80a91fee3e1cca28ffc80fb007403a807303b6216c5824075853a0072013c01d01e201cc0ed808509ce121426f883b109e214401386d50a4a1a4433c871300ea0c5c19d833d1cfa39d406c86d702a6027416e82c480eb0074078807303b6214441d85250f0e0214242848701a61ebc2394027803a1a14078401d81e2009c33a8073090a009c042801d00ea29e417b8f19004e01f403981db10c2021407883ab0ad501f600e8b2f00fa2cc43ab802700ea29e4078868f14ba01cc0ed8829159a0b345488261156e0e841ff88772b4d01f6013801d00e6076c42a8b0e80eb03c43478a5d07c20854591402988ce21b2013c37901e2121424384c900e612142438f3909ee03c4042807b003a146c49a891f00ea12a200ec1f1004e03c427384d903ce01cc0ed872b004e007403981db09ce136424584890dc61de403e867d0f320374384836710ca428459a8ad315720e8401440dd803a136427380270dc601f433e879907320f74014c027005201cc0ed882916662cd41b08ad280fb136427386e30ef201cc0ed83390cce01f43844027803a0c5c03981db03e21f9c72783392b3500760f881ef003a070c327807303b60214273848509be1f943ef87e705ca009c7278dcf28ee39fcbe3821901b1009e242822a803b03c400e80270ec2037210cc1eb05ce1d8a0f7c07303b607c439581c303de07c4078801d004e037426c84e70dc603543d3808500e6076c243886d0a6207ac1f182f083e300a418c41ef805201cc2428f4101e2139c26c81e787e61a0437441c38f3e03c2014c0f100521a0401486bf059e01cc0ed8829166629fc33f8aa510ba115404283990db20bcc14540dd8fb60392014c1f1090a03c424384c900e60b8c2428f1901e2021403d807303b61c940f381ef0d7e0b3c242848700da070c35082fd0052037417f86ff0ffe219c175821885ff01cc0428485090e262c4c488db112624f489894031fe63ee484480ab1f010bae3e584870d7e03c4042807b00e6121417582ff08720d741a4893520820dec7bb90891f6d0dee03981db090a185c79e435d80e6076c2428ff90c2e3ee217fc073090a121c56a8a032e260b542b88ff31f02644c46842eb890e03c4042807b00e6121405582eb15aa29c450193b5150e15cc7fc8261158a170c63f42eb80e6121421c8f0681bb01cc0f78d2c805303c434781e703de01cc0ed84850046137c14686f7052e0bac424802905fe1f2c7be847501ba02a217fca67059a2b5a014c28d00e6076c27384850052122401184df004e121c433847501ba0e742b180a91dae3e0c13a98e720710bf6039877103b5070e078808500f601cc0ed87250d1e07bc2428fed1ffa0d2449e893511b241040e1877105f9070e242848700e63fdc04291312086070c7e041e783ce0b8e167864f00e6076c042873114fe0bbc34a41e783de193c03981db09ce121426f82e303ce3fb43928713107e2c520f3c2e30f7607bc35f82cf0c9e03c403981db1052121c17f81f10d1e20f442b81e705fa01b4b89851d086a10ac49b893d21aa236436486cd05a61a944c0896d12e626644dd8747100e2cea17fc07303b6139c24284df1cde3ff43928713101a1c5c53f884104c20e0cc608ad285c71eec1678073090a086639b8f3a83e3193c17140d380e6076c24284890ee6034c2a841ef83de07c410c422b986e2a8210cc07303b60e641678829166629fc1f58455154907c603981db0fd21394245848508fa122426f81b910aa1f8c737911b1ce21c9473b8e7f0b022724b5a41ef8c9e03c403981db10520b8c34782ff043207c40f382fd03de0dec078868f0d7e0b3c1ae822b133225b447a838114ce29143a58a46870326045948a8f14ee0e041308ab483df193c171821903e2079c17f80f10d1e0e64167807303b6)) (q (ReplayFast.packedGroup 6 0x5284771893d127e14d4318894311721acc143863d1c0a3f943108f6308861e9c0a4815f03a2073477c857302de05dc41b88391eba1ffc3dd8c0c8f4f5bcc1a6811f2f0d01c63da84f72dde13dc2938f611e3e3cbc01893eb28064feca5084391dc624f449f8631009a236445c80332ac655441468243042e1e9c39587d1020e045c0e881cf00e205248e5816f2cd901c65d38071172d1f4629a87d1018a00ac072820704160db4c3647d18a6a05b48e58c3f17b603841b6856f0ae603f463047a78c4211dc3d38d7f0f9f2e8c345807b1b0215cc5f847b5891a132405d87af976218843958bb28f57551474f47a78c4211dc6ba879f8872648a3cdc2bf04dd1e4e221851b127e22e465981cc8f2322e4a8d47898a2251dc82f84ea878f05441e394068f0f575c74c477f8492554225ac7e709691df61438fe48ef705440a68eae8ef300e4a6d4775811e4eca3b8cf1f20ae3a7a3b5c5110cfd149e19e8f088857144c02681390486096c12982d326620a3406e80a287034c4c307433d88560e0474980ad1dae0cf439398fd1e1e144435c957d31790efe409862113590cf61df876b098e4bc401a842b07020cf427b8481027237e47898ed71e22023402398fd2806503c49b8935051a0a6c86a81d72082247c9c084ab095a156429386510ee23c3427689a7093e18c432486410a864c143a9915104ee0fcc1c682708ee34bc47888df31bee5dec2c287713166064431b98768ee34bc4788827707e64bc478886a104b2606478a94030f8624dc49a90d52e1e1b1477686312a061dbe26e94f08ed70e0474947638a221b623b0c6710e2d007600e8ab08ebf007463d474b803a44fa368c01d0da11d1e00e91608e77007462a4737803a620a387c01d2bcd1c3600e906882070074081470b803a4c02384c01d314517ae00e85ea8e0f00749644705803a1c32067c01d019d1c0e00e933e8dcf0074a7f46d9803a452236bc01d25ed1b5600e90fa8d8700743d546af803a501211bc01d046d19fe00e935a8c4f007482c45fd803a41aa275c01d09d500ae00e802a88570efc1c08e930c4e17f476b80b7003a1ae433f84ed280a10aa33fc4c70cfb2ecc392994c8bfb189c1c08e930bfa0efc781827b0a2a37e427b8139098e1ae435d867d286233c44d3467d809a46cc0b782bf0d72147449a892d126e435426385151e1a19f4a85853517ba3c5439289691b2a204c30d467d8c624c5c9cc86c70ffe3c5426985e710263c3a313c3811d2617f4781827b1e260efc24084c70c4e500c49b90d5260a18c4a7889a709b63c34bbd94391dd91976121825304b60b4c8e992388c7b0e1c15d82708c4f3c0c782919d09ee11f478645fd9e220e0474992f1077d103609c933116a10efe1df83811d263c1c35f955b081a3b5a2e1d6251e25137e2cf934a877f137c7888f07006213dca508631050e1accc2583be86cf4a1c38b41c9803a1c7c35684f120d20d9c0e4873b0cb2521c31744df9e0e170c26f8f11050a17f2311c01d2cdd17f627b80310e5a59949a645c18d5a13dc4cb94a1126a18c4945957c89bf0e042e184df003a0a2c7498f030b823b5c9f58f132cde10aa2e0c01d00660134c518f0f132e24d448f892d2192002c2e0855709ee134c26685e31e261ffc38f89688b83007427b8481279e5afc2bf8eed018a05849b844df8b863c1c782801d006217047818f1109be628cb378ed727d63c4a26fcf03132e24dc48a84930c624e6c78a84770c3e137a2fcc02501865cea2eed6ef1e19170e783803109ee0efa2e0c2791e0516ae40e871c8b171ca4c0f45758a7a13622b5d2bd006259922a8c27f260914c646c898907bd14962c699148a031f14bb986cc89cf36d46d844e5b0724d4a26fc43b1a0d0b6e35c82da89b34694a39448b8e4a0b6a244c98d1269121e27b96ee890b13dc01894a088fb5dccb964475811e1634b5a44738b0256fc2d844558e564a62224c2b50a2a029c889802128461ae413a80550e4e40ac8a9980b06121ed40d591db1771105688980212fde4fca1c1c6b319d50e061c08383082a1bbc1638df71be60d8476b442bb1fa3c3a20fc4f70816146a20acf0907020e0c1ffc51509ee146c1ff8934881b64b478343ff923e0ffa1f9c27f1e090e0e0168f0900c20e0c1f980b31dae10347899403126a24e448f888123ce4644874854b0d022eea206cf13280637dc6f983e11e190e0e1c192ff1e25102e0168041090224d4175893507c6247c3c1960a88131e2cbef438387063c421ffd60b07bb193cae8438382720e041ee83ff08123b5c00e83dd07064f340b7818722723bb2204c6ad0e5a1454b7494770cb20d9a1ffc3811e120fcc03080b31dae0a14396802d2c6a0ffc318864708110fcecdd838087bb3c441ee83811e120fcc377840b1dae51cc6fb8df307c63c32205c4f72dd2193c9e0960a87e70e04784806107e602cc76b82850e5a00b4b1a83ff0c6210262498f0687ff00b49e28b81042a2f2a1f9c02d07023c2427b89eb1f9e50f47e043e98a360f86046802d09ee120449b89352082247c82193812c1650fc9e282990de60a6c079824b11de4cf41f043e3811a00b402084f7090224dc49a89392082247c44090432702582ca1f8067045a1034079824b112e23c445689750caa189c477945f0b0e06421f0c8970b0e64aa1eed2710701) (ReplayFast.packedGroup 6 0x569c9b68cba8f9b013405684c70272390477f842b029a44240838993022e217c0e5459182ea1644b708edc8b2301c427983ff02ea13dc09c80ad009a556c78c8e110a3e09ec49e893511b224b42c88f430a2a1ae415f86d9236615fc0b796031e7e10ac2fd81af03620ae44b4871d069a19d44c945918a4e10340ba84f700e20ffcaad80ad1e32147cc7189351e521204b5b86a110ba0e2ca8b8f3f0c3665bc99e855715f90ffe29383ff2a923a3a1ffc527081a05d427b85910f9a1f6c39382b507fe146c49b8935123e24b44378e9110f23a842c090c910f700e4b354879856a14540d580a900726224256486fa2b212040a685870eea0eb4bd6869f1d42461475347cd89ee0b1cc71851f01761f3449b889d2bae1ae415f92dd16a200840b7827506fa0e2c748814d24692176b708ef28b2316449db95491d4916462c887dbaa923a522c8c0bb09ee1204c71851f0f9a24d4aeb8ea52d6e1a84748838b23863a8430d89e9267910360ba80710a4e04e47718e292a923a7c056804d2ab63c7c79e8c1b098e164428a8523127a23642068ef90cba64c488488791eb9103602682bf015a3c7c2918935125a24f446c8e29075a3d7421582b9132610322c8d55b1e7a131c0568f1f18360134714852702723d8429198b3127a24e431886330c6e236449892132a16135c26d85350b223be432e9109020e58e42be8be50f1e155c34e8f5d0e6606ac3ed93ba8b23556c79e84c71ec262cc318950b0a6a1a840568f1f0a4624dc86a86c9127e22e449c8931126a24b449e88d9009a38a47118e27011e0eb40eb8f5d0b22163c2159109020e1e242be95df0f1e20a499d465d809a19720bac0710a4e04e47738e3910ba3d04aa48ea3009a131c0ba8f6b10de46ccc9881a9034e3d948d6910910f34d1430d8daa90df149c7af95491d46131c02681391dfa05348d9886f1eca186c9a18daa90df01348d9816f098e38e427b81b1035e46b4884810710cf535c0e541759ebe21747a095491d4602b479184c7009a04e40ba886710de21de26d943890df131c01a8e3929e2210424f48678a4624fc45c893d11b219a47998151087253ec0e88243020e44220bacf5f2a923a8c0568f231c6e38cc0ba8efc90bf46e40b7964a82eb148c49f88b9126a247c49e88d9126e13dc0ba485daab600c49f48ea290af09fc3e5851b126e456486a922e90a746b49a34851890213dc28f89370b0224fc45c8935125a2274c71814d2e1e05dcb3a96bd2bd5213e32081390c4e144435b911f04564c52426c4392aa2326c0e848418a8e0e3c900444f809a113a41fc7310c4120f68cf8816907705bc05f48398a6a18c487f855a904761049ae94f4902f09fcb954809888e5cac78b47db9092183a3c9c7cb22751e2621c973286834edc768407180e20d043c480ad0a4e1cb497884871dba1e4c35687d3a8e61f4c49a47ab80324e923c9d2f1015a3b74c808e110e5a096429381391e864ddca3998b71b1a3cfc49b8935127e3bcc0b7859f22b2410448f88b92086536c1468553050a310495783031e52081c214815103a215bcb6e986f210a3d123c4c0710a4e1e24aa492711d311e26243834180e213dc2938789015a3b8c12c872d25e2011c79e803132863d744cb9561068224dc49a879302de05cc327891520823be424984912086167c3188535051a60c434a929f255e0db4a6c4793926e24d448a891f092647cc25647898a4e552474f437b8a221b0c3c442558062124a038c52700e21eac12a837b25e213dc28d8935125a247c356871f0fa63b7428a87d50f263cfa3eac5810aae178c25487ff0c9e4e9a3c9c6ad09ee146c49a871f0fa63b74026879332623bca3c9c6ad09ee146c49a871f0fa63b7478c814d0f263d1415f91848fa74ddcabe85111e7d0dee3c380bb0d5a1c7c2de87d30fce0dea3e9c6ad0e3e16f43dd864709de13dc3e6815124b64ef23e6ce972bae3c5a3c3c7871e31095603882550a4d1eae03885270fa64bc4293807104aa1f4c35f84f702723d0c78c8e0f1c164fac2918edd126e24f449a893f22b2236448f88b902ea3bcc3d587d50f9a3ca23eac1512a36558c93f816f051a592c79f47cd9c22120409c95170f9a3cfc30d95b30aae1334b8647ab89ee1afc7078e0b0a4624dc49e88d9126a247c49f88b902ea3bcc9f58edd1c22120429a87cd1e52054421c951b2ac61eac0e8816f051a15bcb2584ab31423cfa3e6c033009a031401582070d660a1c31e815f0f4d05d68ac8481029a161cb6187750b6214dc29f86a70d521eac43d894b13521f342219795039a0424087856f02ea60f23e9c25509ee04e4aa48e991bb613bc32386b324b61f4c3e88e968fa7146c49b915902a261bc9de8ea70f761cac2de47d1850e31d23d5c4392ac60744379972484ab3cf478f92f123563a7a038c4f72dde01c435684f70a4e04e43d58e290e3e00c44cb8937126a24fc48a892d1172124429a80330fa23b8c026851504aa1f4c062815f00565bcc494906d266e474c5a847d389ee1eac4cb8935125a24fc45c8031126e2454356871f0fa23b8c12a8033057e0a1c3cd8271004a626a3e8c047328655f43dac5111eb9095638f804d0f6a25a48d999310ffe05bc12a8f5c8f6b3c7c79791cb19663e3a038c4f70a4e1ed403896ef09ee04e47b08e291e3e00c49f5940327f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb42548ef30b321de479495630dee0584b41908c8ef316643bc478989e21e22411d2c71d311f3e2fa8f6727263a921dfc52700e20d041df8ee70a2e3b94a3e8935125a0eb476a87cd8b3217f21dfc52700e200c41a083bf132e24dc49a8915125a124429a87cd091a149c9db88230062265c49b89150922121431880710d661e7c22a861f08ee0cd46bf87cf1ae9208e26480bb0fb72ec45d9872b0c3d1f362788f67075a1e2477f47bf8c621e7e359828730951e26bd3974130c11de60b183d286830d043bc8ee7258e3b723bcc1390e123dac71c8f41276e13b479185231272220482a8ea301a600d439bc4c7093d17d69788f4286835514242863106823b9c77484f10bea4c2476c45f58062265c49b8915092214d4aa28e8f006613c449f88b9126a247c49e88d9090a18c416380b70e0617d476a87371db60a1ccb5473782961e24426856f0ef117d689c85f530c10d062c985130bfa0d021dfc3bf1ed51b2e2cc86d88d371ab494b465d8cf642cc8d645918b261b622bec6b90d5d0ffe81b94f0877f4edc0c44341aab60d040c443358f3e3c9c21e8f1685c70cd439b423b8b26144c2754175a986455a038c52700e205d402382e3077e65f41ff96e12a9208ec2be85910c360aacb0e869b26ee36347508e2f1c563cc40bc827f098e34bc1638259098e33545d88d0d11860bcc6ba4591808e65f411d857d0a22167c35c82ab221a1884113457d8e4e4ddca398efb126a1444820891f2afa410c2ec84e9051a193c4d693130e2908eeaa496e1008e65f404880b7047615f42c8861b0cba131c5d84591808e5b84048997d2a9208ec2be859f0b221ae404880b7098e122cca6423b9de63a4477784c704751a6e79488231e7d1976ca18ea08b2313dc74a98e30a3e3a5c49a838b208208222bec4f30dae650c79f43ff82ea149c1718047077e65f404695490afa1644163865d280624dc49a90d503ae410440b857f2702410c0b7828d0d361b2c2068259098e500c49a9041270205bc821893721aa205c48f804732863cc4a5b85d90aa6193c37b95b707fe4da431086088d9750e474b469b902e3a447788259098e0a0cc0c86211e023354686867d8f860854bf0465d808e65f477f937728e636347b38937126a05ec2cf9041123e410c2ec822d053e232c48189850c0650e479a460384fe1f2c0a886ca8b235524023997d011a024427b80b70a3624dc86a859127d6075c77788090afe50e22c8c4f71d4a3bfc79284c731c665345d88bb31e6a20a4424838b176e1c6c5cd457dadc2011ccbe885d1e864facca194031e323cfc49b89350b3e435482088172702410c794816f051a1036141838b2a410efe0ba8527081a4ddca398f5d126a1444820891f245a4e04a5b8ef902de154c2cf83bf0c1d10361718175008e02442938f6132865b847ae8f3d2a923a7c263947325b2503c49a8f1f051a410448f825927022164a5b816f0c9e1bdc2a983ff0c4265346ca90e50c120bdc9b4827085c705d402380710a4e3d7caa499391d463d0401a84c705c63c8c206872726ee51ccc5b8d8d1eca24d477e816f0a22167cabe84dd29e2213c24f440d8a4e3d7caa48ea305c63c8c12c84c7008e3dacca18f6528e662dc6c6893d126a3bf40b789432082247c82194b70bb20a342a9864f0dee0ffc7b68621329a62fc6ca90e51e660bdca8143ff8e62365434d88451b410b8e29395491d46131c0238091058e4fac05b8f6b05c63bf49bb9473329a36347b28935102605bc288859f123e52e43074209a702410c0b7828d0c06051a0bac527081a05d427b83ff0b2200d4263857d0cba0824774823b1db2587442b8eda84770b1c05b867c841313dc28d893721aa24d46f584810272205c76d82091db209641c58283018a605c0af823b054e04fc4948c4728dd082635082c704f6495c05b97291dd62ecc4ef8bb110b64cf44248861176a2edc1048ba08cbb131c27b84810a4e3b540a685872d6e3ba432e8ed90e4e146c49b893522b21dd449697ad0d3e0eb477582ab230a3b9232ec4f709025adc7748587029a0b1c28f80b7126e4564bd68eeb0e4a2eca2bec3ff0b22131c293840d02ea13dc24080ad009a15f428d8937126a4354496865d0f7e3c948d9993102de3c84a3696208f7f02b435088092a2e3c8430d87cc8cbb13dc28d8935125a02b424081391dde5adc1d68f250f7e3c822bec3ff009a16442638527081a05d409c857d0cba51848d981a7035246b415c899323a5197629384f70a3e24d4c7184c70cba186c13d87db316618c490984db10a216044a0977490a313dcc7194391e611f6e79a8f670716155ccb78d908cbb149c28f893d13122364c7184c70272144c2cf81ab2c96447c146827b0cba1f6cbc091ef3166193c3ff86310d2e2894310885b0d311f6ea8b8f348afb13dc28f893f117224d4496891f126e22748ac804d027215f48d9816f0f7e1f6c0a696c329ee072c006856f09551f6eb888efa8f7f01348d982bf28c2145426381af036246b415c899307ad15f627b851f126a131c240857d0c361efcb5b86a11df61f3656f933c8f7f3bfc4288f668afb09ec27b851f127e22e449c8931127a262446c893721aa013405684c709021f34b5b86a12f5662ccc5597291be237b431886330c6e1efc215950b221214d406d81070aee15f42aa894b1336) (q (ReplayFast.packedGroup 6 0x176432794b70aa6144426392f12afa1c743ff88191066102c2b889ad083e52bc5fb4321894e01c41f18047012213dc1908f3d1c4a38a401a84c70d721aecc7e8f5d0a221474a078935051a247cabe94b710b2154c32787b486430f8c19084a700e263f4a398935108a3d042b78f3e908b51cc49a891f296e154c2ec864f208213dc0238095051a37d403092f1006a131c2158e391089155628f832d926e4e645ee81f18c6207c2190c4f70a3a24d448f85d90f0652dc49e8943126e4354023940f0526129c03883e30dde43ac2aa827b06421f0c5ee939924ae14fc2b686a5065a20cc405c9b910150c8627b851d126a247c87585d90c9e41049c0816f06423cfc4c88f44864313dc28e8935123e43aca5b85530bb2193c023940f051a00d426383211c8a39247b488458d721aec288957d0f6b1c7440e88190a82102c4d681f32466107e263950b24021a0c3d585328817136c2cd920129e10c863928bb30e2a365442281f33231001e13d894b11e20c8431b8247000d0f8e1f1841f1d461ab438f84f70a3a24d448f957d0a2243ac75043e38dde13dc2538071037e102c78f8dfb1bfe0f8c28d440b883e102c7af86ad0e3e51d443e891f2afa43ac3da440b894e01c40df840a90f3575c78c441f894e107c03880470dde13dc2408e9f1d2a37646ea851d281e1ae449b893d126a0a34149828f1286410448f93810bb252dc0b7864f01e621e4748877525461a8c75086550a2226444ba871d1d4e23c43ff87c3326521e684798fd1d41107e253841f037e01c220fc08d0dde575c20f8f1e90e3494482a485f901e4802106c3950411005600a820d041e4ee2428c37d0449208e35c95d289131224a3e47f78e624f523e9c2ab32e640e438a4315a8fa24d448f84f706291ef6288876b06f61fdc32c93748c1f136c26b881d034a183a3d3d2e104b65a2a205c997011a1bbc205479daade51f23c4c58722991b2e86a926724ba2f722fac59d09d517a623b83351741171e28998b08adf1ab438f82b288573d949788ea086cb3dac2fa8ea4862b4d24a1e421182a25532096c7cb1c961e4a038c52700e204b41b28211062a10ac2b79549233a1e22215c52709ee146c49a85930a22466c215458f86960d140d9911e885714442c990410d7e3b749169381208626b4779816f051a15f426e85c72afa44a4393802504de443c14543158a4e01c40968365042204e428a842b062a13b42c78035098e53c424f86410c92518481a458faa92145427b851b126a24b475083ad0d963a4218ac51509ee146c49a892d123e1afc79f95490aae0eb474c84a91de602b432786b9057e0c5438e816f0ffe17a2215c5150b26466c28a852709ee146c49f88b9127a250c46c81391c22552474c80ad009a3c6413d842b0b1e13743d38f45088658ac146964b014a05bc0d796f70f7a06ac3ce8ef28f7b164c2df90150c0a1ffc41b85711b66345403b8d7a8f4f18443928911230a02745e1479d806602b478c804d1c22110cb15828d2c9605bc0d896f72d9607340838f29029203843d3802521ed163e2c9843f8a2a1b621b2c21102720d9421f856f0b1e1e249788ee726ee3d923c4cea126ee3a3a2c7d393258e3d922b7cf3f26ee3b7221fc5930a22466c7a08edd0d5a1c7c3e9436583923d044118f41053f14542768590839314540e44211932e24dc48a906f132e24dc48a8935125a551437781390062124429a834104223b9c2c787891dca0eb476a4211932e24dc48a8031092214e42428935123e410449e84f7090202340239561245a410ca9c94b70bb20bac0bd87850ade15b4116898512de25d443888cf11e200541078211053e10fc1b2458f8a221c0c773434181220d0428a955b03931ab438f947703910d067518e8f1bb6072214ac6232ab504b61a0852700e221440968295233a13dc28d893520824e040b7922d2a920f0e89c8e90852b149caa483c3276e0a521e1c5272a920f0c8ce8e94878709ecad798b2852b467474742918c221cca096c52700e20d0442884f70a3624d482096e1025a21e476e412d9c1613dc28d893d13121a84bd588d9126e435449a86bf0b4e12040b88f1904f662cc36486330c6e04b479f85572eea002c0258049128207742c4894b0522577cb9b9131048e0a5444a42919052200c30f87331b8e261c6d9412d89ee146c49b81711e32382c49e89890d425eac49f88b911b2169c148812d2cb63bca096c27b316618dc31990d50d421b24480808f03ae1e742c795df2e6e10e4b65814b318604b41e1429182e23c6413d98b30c6e18cc27b851b126e435435086c92a923a64705893d13125eac49f88b911b21ef4221983b2c560b64794828d052a0a4412396cd2c963bcc0b7808f039e075c084858f20912146b708f432a921f3e8ce8ea4868301c4293834110a2217c7a0991f0f9d217e42f991f008e4b6444c92f10c8e0efa44cc523126a410443cd22d270221bebab8ef290bf4b1c7a1485da91217f2428c34100e2149cab0816f02e61214318877927d62134c28884fa2723bf2426d1391ddd1de689c8efe877f13c49848e94868301c42938341077e1de47a088239eca4e4c3e7d19d1d451de63e7877910464edc76e8ee525e24e4c74748239e323c849c992f11d291de629189391102415441192f10a4624d4496891f127a236427b8f3f0aae) (ReplayFast.packedGroup 6 0x200462184a881db01dca08803109ee4fac28e84852bae24d449c8631110202fc076827704f20d9c74b879f083d0d9e253807109ee50ec1b3853507a24b8c1bc816930850f463cf8eda81db01dca0893eb017e13dc28e8939110200c4253807101da0f4420fd43d0ee10f46aeb93eb1d1e13dc28e8935123e24f44a188d9006250ec29a84850c62123425380d30e121e7c7538ea11d2e200c21d82d9106e090c3c784c90d3215b4bc440ed80ee129c03880ed09ee147449a803127d60d9e27b943b0a6a0d94971853d1eba586426696bf1df10d96a1e8ee281db01dca0893eb017e129c03884f7006250ec29a84850c62147449a93eb01a603b41b292e306ce1e7c1bccf31099a5864b5f8ef086cf13dc28e893d11b210ec16c82432d150d969f584f7006250ec28e89350a6a13c424096192c263b547728321899a5c6a076c5351dd64b8c7b484cd2d7e586478040d38e565a0205fc1891dcd01de27b8481094e02fc03b8dfd01a601c47928e0101da3c7c1908e95005a093428d8f21126e24d449c9159123e22048f3908f1dde5dec2c38f230b5e1f4466d4339a4e6019a190c0ed1e3e3c9424092f11e460934bbd94031e423bbc49b90d523122022076c0ed1d2a0104bba91811e4103b62768e011e4a37f497894f11e4618c4a0180ed126e3b6486a98fd260a3c842238613062f05a493542c9a302149a069cf1900ef02fc253807100ee034c7a182c91e8213c418b83391d324b8c0558f3f0aae13342918321127a24d47a28989125a47fc903828d02de0bc219cc04108f65dd42a990ef1e7d0c5e2538edd32024b62164ce111c1a120443c86a128063a6449a904121123b74971804d1e7e5dd4b8d89411de615fc0ae965d2f36065ca8e801907220ce2069c077094e01c405f82c901a60c5a190c6170fca2ef4ad985630b2a173a18bc4a700e2575c9f5808301da168a069c4ed04f6575ca018937126a435482093052e52422431887bb29e213b46eb8ddb1d1e0c5c75085930c26034c2e743179bb6375ca018935123e1a8427b85572eea5afc25489411d22193c2bf965d2f360c5c97980cb072a63ca164d5d70f9d01de2538071017e13dc03b8f431e7a575c74c824d0a363cfc49a92e32082422476e4077894e01c405f80771ec20b247af92f12bae3a7a164ce291c4a09ecaeb94031d3e24dc49a8035098e43548209305211218c477194f1009a02ac26b836680ef13dc28d8937126a24e48ac90411102415403b836521120934215808325c6144c75184ef0c8e1acc92d84eb0afe167c3d685ad1d221eec0a78320849b133412640839d1e4bc4773407784f613dc28d89391102415449a9041126e4354240807721121a84bbd98b3102e18c4041824d059200d4a2e84c729e2013497180ab09ae38c41b3d69b0a810b261648ea0849b13dc28d893509025ce4bba40839d1e3b5476d887729e101de27b84a71d4a00d4263855500ee3ba402692e301563d9c0418557268a2eba03bcf6f1d4a13dc28d8935123e41040df804731fa02549c094b71ece05bc2a986150c122ec46ca8d0d108601dc5f98d7500f2093466a43219b7a3a5a164d0d50eea46ec0f7ce9123123a5a076c035009a131c05589a71cca2eca072c035098e13b428a849f094215243209034817f0c8427b84a700e202fc76e851510f23a6428e995725c644dc49a8ef31e7e05bc496858d197102fe2538071017e3b6428a92df1d2a010401680e51e3e13b4bba85911e41039602084f70902146cbba8937126a24e47909159123e2204a7795f3211e193c77797a10b0e1dd42d6869f0f760b2438f85bc817f129c03880ed25be02fc276811d01ca0de48778b550b261f8430987052f06015480a909f0acd047635f8df50391039628a84f70aae147c49a891f125a12a432786d90afe1ed205fc4a700e203b496f851509ee107c42c80bf0d5a1c7c277864706d21b8c96082770f7615fc0728e9f24b607ba072c4f704924154442887d11b2247ca77864f06cd02fe1bc81a30a2a13dc41d827b2bae3a7c6ed8dd71d4e146c49b86b9236602fc5ee801f002e008402a85350f362fa4853828b07a2047407248598e4a21621bcc4f706f23a8242cd5d72d8e3a8220fd5d71d3e155cbba8581007232cc13640ed89ee129c6f380ed1dc613b442c8eeb0a4624dc49a893921aa24b4440893120aa3a3c9788035098e269c773849f0c6209ec29a841f0d9a1b1c77284d3263921660768ee309da1c9430b88590afa3b9242cc55708f63a3c422c4c71b2911ee27b905524e650fa076cde51bd213dc28d89391102415474792f1098e3b9c13d85551dd61c946ca8bb31a1e18540f981ed03c207dc1458ee517ea315c64b8d7707325dd4076835b18e2100c025847a9077575c75147b58d720afc28a85db0e2e1c7439287ff214620ec2f3460582ce4b6a20fc5110b26150c309911b240220645fd8c5d0c090c8620f8321094e01c48ce84f731fa147479f95c712691e1e06591e4883f107c74a8dff1bf61bbc1b0441f8f0e107c19045a3a58e3a8a20fd5d70d7263f4c008ea0841b168c10643e3872a48ca190c3e3008e13dc2538071064237f478c8f1f1c024bc401a84c731fa3c842889473127a24d44a19041123e02549c085d9051a05bc327899105923c9c35c871d083e207440c8541081607cc4d6441f923e))) (q (ReplayFast.packedGroup 6 0x3b403b82c7025501c62888d0a802b03bc00a80ed00ee129c03881bf03220bac93884f71c1e382c1f48f3c85d71cb403084a70c2649c42648d94832303bc046801501da00b402084a700e206fc03b82c709ee12040c893c700ca019c125810b280624f449a89891286410448f82eb20864e04a77943f05361bcc3c186f70dc215c41f0890906ca3d7c7b18833106e1f14222419181de005407684a700e24604309808d00c212042538f410992500cb5a89352082423c0b393811de604a462940ef802a03b403b84a700e203bcbfd84f71dd2146c28889350307247c1ee94ee81df0054076806100ee129c038819101de1cb493881831db903be07797fb1dcd03be016804109ee1204350940327fe4f1449b893d126a24e486a8989123e2204a1f806501de0d94bfd848486cb1e0c0df82c710521cc42378615162235fc1758dd1290a101437f4191802a129c038807723025fec76e401581da148400a85a100ee38bc715836501da0b1c1b0412b811a00b4020848127fe265c3c1893505d60d8200ac0ed00ee138c1b2808d01da00b402084a700e206fc27b84810b423d947158e2f2d6a500ca079525126e24d414d82990496410448f9381287e03cc19784cf032204ac00a45a1b1fa0d961b280ed0a4313dcb8e85208b230104bba8f6486cb03b403b836509c7591c9388f3e86cb0d947b2964701d90d961b280ed008201dc16384a700e2298427197751c624aa47b344e38b2203b21b2c0ed005a01042538071037e01dc16384f70902500c9ff93c5127a24d449c82431312247c440943f00ca03bc1b284e310521cc42378591015e27c41848ba705d60a346e8840523dd1646b238ee489c7500c49b90d5005a4f14b238f5d1ed2136633e97f2890b3bac771867d31550d9607694031272220449a891f005a129c038807706ca591c8f38f3f1dca02bc2a58bba86cb591c79f90e90d024642113c727236a47e4be140ed81da01dc11384f700625b8475182c706ca107ea1e8e9e877f419c8fb4365890a18c41df42f58e5a0936142841e844f00c4253807100ee13dcb70943d05ea09347af80b1044d093612c803109ee0934a1d42f5815a3b9c056872d006263141b2424d8a6a47a20f7c2ab253d03b603b80ed049a02b40f7424d81da01dc0f78077094e01c407680b117823b747a08227abfe4a7a0f7d8c71d3103b603b82c7094e01c45308481044e02b46ed92a91d4a500c49b90d501da3a7c12681ef1d4103b605780ad17d60aa4748964d01da3a82113c4a700e201dc17a8e991d1e63f475084d91d3e13b42c987630b26184c0238ea52806503c1138937126a0a3427190d52082247c9c094b70bb205bc2a986090b223a9c9b4827104ee0a0cc5745918c9e13b43098ddb058e2984398846f239a0f3474b827f260a5ca431887bb25e6629a26cd8fd1d421204a398937126a435448f85d90c9e07bcbe78ea483df5dec40b81ee85eb129c0388077090213642638edd320263f479f82f51e7a51cc49b893521aa247c2ec864f0b225f3c7a14591aef6205c77991891e510bd6c7e8f3f0b26184c17a8511044d0bd6c7e8f3f0b26184c7058e0f016209641638f432806503c1138935051a138c820891f301e4e04a5b816f0aa615643048b7117864da4461827105ea2e8a26cc4a700e25f5403b4183815e060a254c5a129e1121e2c384d888f7059c1ed8c4a888319c422641d183a2041ca3744358a26094412b83d688575184954441f815e47f4a9a82a900420c1c05280a108c658dc0cb92e687a321749a6411d8e4e0b1c5308259006a60bc6a940ed89ee120426698090a3501de253807701da01c408e83d1090e3c7a1e8ced907a213c427b84a7132e4fec49a8535123e52dcb09946c823b01dc0768031094e01c427b8db707a204747928997083e5c7474a441f932e24d49718f21099a5afcaf743d1adc23c8a1b3c63124490d0630b8bc2862b50f47ae42939c623da4123c167246103b607680770062504427b976b132e24e44408247083e3a8c752871f00ee129c246811d016a060a123c077048e09dc1b3834109ee00c407684a700e20c541b2829306f350f47b042938e3e1702123c367068201dc4cb8935123e410449e88d9126e22ec01884850c6a18c4076848106f20234023904327021764a5b82eb051a0a3c149878301e619544ba88f1048e0b64220843506a2086c10283d123da3cda1e8c4f70efa50f47974379868201dc07684a700e200c41bc831581564b8c02692dd1ece0c547b0437989ee0d921b3c34100ee13dc0188485091a50f4636434180ee12143188997126a03b4a0884a700e20d0413b827906ce13c481f879f1e690d9e13b891f20823dac33480bf008e410c9c094b7051a05bc2a987a123d63bf49518f64868301dc4cb8935123e410449e88d909ee00c4a1d8535090a18d431880ed2822129c038848106820234023904327021764a5b82eb051e0a4c3c1865501e625d4478824705b2110421a836706f25a04a4a87211e690de63cf8f3686cf3ccca4a8f6c868301dc076976b094e01c4a088df5094e0d9c1a0804d25c602ac7b385570066059c08d988d2abe158c5df4367890a18c427b8031287614d4a0880bf01a613c44cb8935123e24f44a188d90c763ba46f28eeb0d5a1c7c37187bb0fe23b6c21d82d90c463b9441a85390aae) (q (ReplayFast.packedGroup 6 0x197c9d390b305571ab438f947709e213ac37394890a41083e1468039293106362f7861c81e3180425f40a5814a03bc0788e9f041e3b8c01d84fd031a4852122c5530bc503c6078820fb1aa0292078c0a501e200b438f99272e861ab476e84fd0076485c0c6c28d281903c60778e8f01e264e474c40f1b24e02960c680ef01da3d2474d80f1041e3d2c0768e9b1e3614540ba8039057e6474052420f81de03b474d8f1b09f2160428d893512721c7c496888110f6455a078c02d01da3d2435f8df5041e3d2c9d88527048a3ce4c6680f1052b053477a4245acfa4ec435685150e460ad438c80ed1c3213bc9608fa1250617ec13b8289014e0bbc16e420f8d5a145439182b50e321ffc35f8df50bb613e42c087170a4e146c49a892d0bce05dc1558ef4831b03bc076818d1dbe3a6c0f7c4fd325106360768edf1e363d2493887b4831711fc016803b011a51f49e689371272062c0c68915110253cc24992950a76092c122820f278503bea1980ef0ded028e66080a281df50cc404803103de0dec29380ef01da3bd43c882950bd63d223c8c0310d7e37d47a584f9039250f47a4437ba5be07ba077c1ef326203ba078d825319903bea1980ef03de03c441b80ed009a1ab47a58f490e3e13e42c082bf2dda59ac1bd816f12c61e44795483781da02b478d480981da4bc479c40ef83de03bca198526900315cc59f47eb8b0e4e3a3f0c0312e851f5645988b1113a4104a3147d38c3e32423e7c0330d311ef6bd4868710c907bea1981ee8e1713bc379961083df07bc37b46df8dba55fa2f5c14d319907be0768edf03de4bc438f80ed0a4e1ed43de8f490c6213c4311879f0a424af430f8477066a02dc5d143c7972a146216ec0ed1e563d4421e8f4902a21ab416e82f3078e1444385871902da17ac62743c79ea210f47a487c70c3a3d2c6c18ccd078e1b7c10b8d7c8f7b3ce41d5c03107551ed6c9c8f388f4f067c02d47a1851a21423bec1871ae107bea1981ee8ee313f4386c14f0b0e14f43d646b191b24a1a0f7c6f70d6203b40f792f11dbe3ce401884fd0e3e13c4356870d0fe21c86b3286e28e1b3cac01884fd1e36386435f8df50e3e13c43569473126e00cc08d8167122a48c424884931ea214d431884e72c32038c07086e3051a0094a0f82748d631ac437bc0ed1e8d1ac607692f11dbe1abe79c99391e9107be05881ee8cc313e427e8f8a8adf24dc8ac97dc88831b8c3dd97dc86d314fc29b890681e313c42cc870c81db03c41638a610e46005407682891c420da477082b50a2a5ba49cf86610d5e005407880ed06d211047704369802a15bc78580f10d5a1c8c076968505120da479d80310e423d4a2b7c0f10d5a1c8c0769685002a0a241b48f3b1ea60b1c53096330e2e3a7477086b10ade450a358c0150d5a03c439182c714c203b4b4287171dc20a241b48f531e7658cc74e86f71dee1ac48a146f7802a1ab40788723058e298438b87631dc11abe40e843529ca0f5a220c7230a2a0ad49cf828923fa1104c0890a281db03c43b880ed24e2005407882c714c21bdc3578ee08def00547a98f3b0dee3c2c01880f10e461ab4390c53d0e42522a37bc0151e7600c407882c714c21c8c35687171dc214f42488913123e15bc37b46af855606ac142979885571c8c1558285255e1024cb98021040e25a48d990a323a6095cc1a40ed802a13c43b885990e1a3b8402386ad0d5e3d540768bc51e1503b607882c714c216640ae92db2a3a13c439186ad05560a149a692af17da413c322863f040e0e44076878b0ce20d3423483028ee318b407847178a2a51dc954408b8242022a316c72305560a143e999732072454c316871730911d8e00a85251ea91c5ecc3867106050ace0a78ef681e30acc078871f0ec600543568e211e3a3a7470e804122ae21fc43e8915123e48dcae28f3b1eaa13bc32385bd2b92153c3e887bc856703c4978871f0ec600543568f3b00620acc29e84911226247c49687171e161c8477085150ee213fc3ea4717802a1ab4358877c856700549788f3b00623bdc2c382b31e1605349c744418a2a1ab415f8969050e1c5cac6964308810ace00a8ef725e23cec0188e1d1c421c7c35687a71dc214f429284911eaa0acc489420d8f766504c224209808221c2078c0f1002a3b8470e81c881e31e84278870b002a3d54078801526ee3c2a078c01509e238840ae859925b633cc356871f21d6249c449938120860834104816f051a03c48f28715019619643a990b90fd61b8a3d0c0151dee14943118f5481d705f4075479ba54655b42f24785816a2eca3c1c0c502b24b421e9c15b07a51df60778ee08ee364c47aa4763802a3d4a390c047002a4104abe930b0a223d52382c4431afd14be29784ea8def43ac7aa46f3a6c613aa370cf2d066a5d6c7d846b1a08255f49c084e10d811a6e0b7884c8d330314015467d89e2589a148cbb105222eca32ac54d266918260b78173109d17d6414861e8b83161c77745a38f021e14a0945a189c24912290c4f10e421a6a271c81925651216bfd8f6688f7423c79043e98d6217d21f0c53f0a6e252a1eec6b306f70a1ca8143659dba4b8c79f42eb9d4a02b477442c392220e740b78553217a4e020c8c0b108f504aebd182672c9503be0cb945081db0aaccb9837b32e901de21282c2802b03b4290801501de) (ReplayFast.packedGroup 6 0x12fc2698244920f13246d0438581560e12481c0ab17a10e16412958f03420e1241ac3c1076a20d2390c84d1b8e10a485886ed259d0eee0528f590e4203b405286bf1bea0eec7a18903058e20a47208f35087609e48938ea505e302ac1784903814a240a1ddc4f9014a3d0c01883bb120713e447ac03106f11c8605283151e490bc6b4581670236096c8fa82f12eca07e218ac24d01db0c547aa83151dc20c5439080ed11ea141414b91bd1e5a10ec13c93ad02de061c89c8ef691eb03b4390831511ea3cb477082b390063d4c2c087c72ace27044df9159208261d42d6924d056614d4b0c8e9c91eb0c5447a8ee091ef2094ac7958c91eb03b439083151c4223d470e830b1ded23d60c3945512c6224c9b940ed81da0c5478e4721862a1ba60528f588ad709e4124973505b10f461248348862b03b4052831507a23d9c7908ee5052e46f479897351b610f4618a80ed014a13e41e888030dd215ac3908edc909b371cba68d7e8e4300c4278851f127a250c35991bd1db610ec41a87bb0e4115ae27c86bf1bea0a5c00a84e70a3e24f449a8989208224b48ff924d25d61a7c2b5915d1e56131446646e9814a03b418a83d109e23b6440184f91052147c49a892d28aa3bbc374884d295a07845e846e99b8e42c4b1743d19dd213e479280151e861e1c7a780311d4a13141dd8f3508762ecc6ca81f71aed0eee27887f102d2595ca5085350c6261ca18ac0a507760f447b3803109f60c521e8c4f907760f44257d6ef1dc50f461dd80310d7e37d41e884f9095e0a5c273851f126a410497596591e5e3be4714830a8ad73a5c6ed830b1d2112be1dd803101da13e46db43d1814a3ba401880a52c363d821ddcf3f014a54340768f430a3e24f44a1880307763cf479495671e310eee05288291e86200c14381650e220ea2185c28711e903b61858f55014a3d644018e2110520b1c53080ed11ee3cb42788167050a1acc9a683d10dd218fc32294890a2e1f643a98545256a12bc60c8c5b1a220ed41dd8d792b3a3522185c0a501da13c4c4a856b06151e1e9e6816f030e1de2185ce110f0e02c412c816707b60c2a3c3cf3f1e86200c7088edd09e20b1c53088291d32239477985990bfa0a149a6963718321f646e38bd1217207843c348fd850a0f4247bc8290fe25a140b4828908c65a84cb692b71b0d03b607688fd014a3d547ac8803016223dc5e848fd81da0294c4a88f711fa3cfc480c031062923f605895cf11f73d0c47ccee932723d8247bc8292e9a563c91f42258a12061ca2a956d013103b641480a501da0894ba68f591eaa200c1d2cdc703ee2f42112c3a501da20a41638a61014a3a747a98ee11eb23d5471088e50b02142401d88031dee0a1435988f7208224b4ada80950bc605bc1468553060e0894137830326d20e4401280211b8e40ac0f9810491ef450c7a948f582b64fda472d4b5106755b4a2a43a59e7603b605283a5106603b2471d61b1d3d20ce142883281db38ec0764833806213ec41480a5294218c422690b1062a20a440183a98c32371a076cee91d4a38fc7b080ed1ecd0e96052950d074a3d0c28f8937127a24d48ac8943125a3ca479e8f3f0f8e160440197dd106615b42f143a5814a543428f893520823a6476e8f3f296a56d46228ef287470e8c6168cf9074a33fa1d1c3a307760ea469d43a398920e8c61f48e1969a2d3c1d18b488287056c0a1482f9aee36744178da091bf135cc9048adad325e5a2cec2c7088d102e2ce840a8893518422443f987f222b208ec4c70239233e2788cb684571e3411546618b364ca2253c7292f6d0cf627b866085c3129c19e423185c208c2466c5051b59232e7ff8f90919313c47f748c3811a473a460c4ed18c90b3616688c2915b05ac60f474bb1921d2a24ec4c1093922961ad88a486ab0d549df47d1b1921f42453c49919f9226604689328543130c15041e983da07a4044487b9e56053c77a4879857a1c5243bc6191b29217605b8bc2874f10ec1d340dd882e037242ccd1b17c121460758f751ef1210e4218f851f7a05cc7d3484381d63ddc0bb8f72875f370c1d78dc490772f345e8882b179d20b66e38dc5105a35fa41bcc251e590ebe4158dc687370ebc1cd43a79ab2350c1d38d889013316461d8c4c83872f540e18bab17511e466e5981d1b9220b46c047238f1a5a1a0a2c0c5255605121d7c3af074652ea1d7cb93075e2e6238fc71f32ca35aa38fc71f07660e9c6ab471f9a720e846a047179e5a0ace1598f5282834aac0a046f78ee65a4a360cdc71b8620bc6bf43cb8d8252a41e58d450746356a373cc5918520edc62646c1885234fca5446ad84f20d22316c61b16e1188e3f687528adf092466a418b8ade51f2077c03b328503b6cbf818a814b029407680ef1e8d0aae01c915681df0294356850d0e3e197c9d390b31c3a0aac05280ef1d3a6354770803b324e3cec7a997b11e3a17ee91b920b22ad17ae414861887372ddc5bc839b16f514ee00791568a430594a24437b80b2509495680ba85df016488a42dd84865fc2093c7c7024e10f40b7989f0789029607780ed014a0b7474d41c9826a003404c40a5814a1afc6fa80ed05ba072476f837b1e360bbca3a437b81da3b7c3118f4b195600ecca185270c5a166436093cc85df220449c862328fa3d2a16ec0a50d7e37d4356850d0e3e)))) (q (q (ReplayFast.packedGroup 6 0x3d2a1f6cbe92359068689e950f033a068446543e5a6e60dde449889884ab0a2c69041c781ba4b1c052882901ba071c12a88031b8d095612a8479014a20a406e81c725e20fb47f18ecd09aa0ddc85a99530ac64e2c804437790520f94360824920a60ddc67044d58c8e13bc9504479a4e203721f6c0dd07da4b1c2f543ed814a20a412a90b107da037221ec49d2ebe143c9eb43ed814a371c401801532a63d3a12ac25501b90ea66c381f71075095635985bc838f65b485885bc81bb09547aa81c704aa03b441483a9002a037421e859907da11dc19a8ba71e964c7c05b443d84aa071c1d480dd002a03b441483ed1e6211dc19a8907174e02dc77d8f4b0296143c62885b90bf90fb68de80dd81da071c414861d075209541f6885d120e2f0c05d815f018a027c4948f210e0a11e45e480dc87db03b4414861d0752071c48380ed038e20a430e83a9014a09547b3885d162613ec09c8f211eba38c477d87052806053400a8bc318d624dc6338f4b01761dd4ab5850f0d3e15aa1ddc6d3254d071e12a81c71ea90e9e2849358838f071c12a80ed105202941d383a907763cfc7b383ed02920314c27913902de18c427d8f31087a148c49f88b9039e041c7318ea1015a00cc36e92d087db09541d481c7074e20a407683bb1e6210f4291893f11725d5c0e643a784aa03b40528f0f074e3cc47b383ed02963bea1f6c4fb1e6210f477d84d51dca02b41f68ea089ab05cc5b7852287db146c49f88b922f10e9e8de81c6862b13ecaec41c784aa3d541d48255038e3cc47ae8f3f02a2148c49b91590a7a61ba0e3c0a501da20a430e831507520a241d3815f18ce1ffc414861d1786071c1739816838f20a46bf882d0d82071c8698c02875303b412a8f0e862b03b4414861d04aa0c548df816d18cd0c5605280ed04aa3c3c1448f551ece13ec79f8f5d1df605342c398b71dca02b4750802f0a36528449b863122b25c5212ac25501da0c541d483ed0dd246f441483351006029430f884c87db0ea40768255062a13542fa8599014a4c7c1f645f5850a46f40528f2d1eb24edc401843d09e220a42fa80a518323614a698ca502ee60547d544d5814a095418a83a901da46f47968f59100610f4414884d09aa0a1427880a518325d5c36f44d5814a46f47ac8803105266cc42881b5050a13c460c8c130b92588a1ddc61f0fdd0ea618a80ed105218741d48907062a09541d48f2d01da3d4c3748505100602942c0815130ea253449685e702de05f4770981507d90ea612a80ed1052187405286e9100623dc6e343a7905221346e384292162563c96784d506050c5612a80ed105202947e58803075213c418a8fb1237a3cb423b86e11b162094946996d074d0c560768255105202947e5880307520a142788314875320a430e80a51f96200c4268dc7104a4a34858958f1ace37141d0958d1e590e96b4c8e8285e324f449a8989125a233212ac2f101da02941d284f107760ea4a3e8937127a24544a187212e621eec35986e30c620952390c2c7088620a4052861f105221344838d7f0ffe1fc43f783af1dfe0dcc0bb8479082e327a1d4c0ed05e20b1c0528721002a0ea47a14739998613aa390c8290c3e21721ddc52707760b1c41480b71e263b5c401829717a2563c5c743a585e20b1c07681391052029430e885d074a110c4838721178635fc40180bb18d63d841438b13162262d434f80151e9e143c720856b8c7a4ea21ddcf13070b091429142f181da0e1441480a51e4a200c39082f109f2005428f82451e350bc67818ed9016e0bc21c2c0ed07761ce41c2856b10520294401861f0e410e961d28f12870b0eec07683848e4320a43904315814a0c521c2c285105202941c2880309e20c521c2c4f91e263ba428f994302fa24fc01d88b91d4a0e1479a843d2d4a073c0a4814b020e1de477f80330dba4b4a39ccf19014a03b47a18739276e0ea627c83a91e711ce605280ed07763d0c40188291dba3c1c0be91bd1e5210f442686df2e9a52b464946df99521b7c6c5456b812213c405282eb30ca52921c2ce4107090eee0768829014a18742b5881f07761ce4792490788ee0cd46bf43bb90521ce41dd481f90521ce47a1456b905215ac39cc8030e4115ae7928f1309f2147c49a9041126e45645898b111ec23ba42b598b7316a05f4a4182891dfe1a7cb0b456b9ec22fbc79a43bb81220bac27c802f06f10ea628f82458a1e016440184f904890e9640184f90a4e0164287851f048b24d41229511125a0a34327913d28d212fa1c2c28907f10c5660c934085e305f4a9540ed870a3d5435f8df5074a0e140768829014a46f47988315058e10ec7b38e3105e215ac7504315870a0c5479043a5870a3d541c280a51eba6254b778f3e870b0eec4838385105202941d48f2d0e723cb421d8803074a362a1d3d0b1066663ec1d343a9a37a241c1c283a91e5a10ec1dd88031052029430c884c87530eec076882910060ea239cc825251a5d3440f90b106661ce419483a6920f0e1418a8f1c8753029435982870c7a20941d44903afce4a9a376c0af11420a24b46438581da20a40528903104a5d34858958f070a068489e86ed099236746cf88311aed240e1dd880301da371c4998903120d24ce02c850f2a1e2436146890b8a46091628780590a0a200c49e89352a222624496864f23fe) (q (ReplayFast.packedGroup 6 0x24d4496893d11b206fc2c0881f2c42178c1468781082238cc751802d049201ac37082d68007000c00498b4803b404c2ef9372800f04140f684f90282001c00e852728fa005449a9041125a09ec02480b71dbe2e040be997705162d9c7a78399036a34041c588c5173e3d2438d90448093005413d804909da012c1ff8f4e8097005470c813901c90126026801528fa24d449684f91e921604b358f4f0c362c44589946a803b001c0a0801d016e16e427685f4803b04140038139028215ac0a080750092130c0038035020a306c00e4049800e169c2dc81050b4e05042618007006a158a00ed43309a9001e0a0810503da096c00380151c3238547a4870504f6346418b828a800f07b408281410802160400e848131fa155ca3e85a31bca504c49b89351176247c49690c91972002c006804b0092250420898b50d4a1a8c40389b7137226f41b48483000d00760f681050282096c2008581006a13e47a88e191c2a3b7ca3e808d04f624d44618f4f098e00745c0854113e60a2c15e8815070e62d41cc8b8f17a21bd45cf401d898e04140f6947d126a41047a88d951c2a38642d381f303c207dc00e8ef525d6061c146829d10225b7432e47059ea2185c7a44401898e597a12dc27b04b50d9ec75826284b750cc26184f90a3e24f446c825b080204646ca81f30bea0d9c26b9285184d100667484c3320e365412182d308020a5c7b786171ec1100677586171dc5096ea19811b0b0213e428f8935127a236449b8ce90986641c9258aeb04860b4c1468d9503c22ba4a35945f1dd21a7c64b81871dfe01cc3824141820a050400a825b0a4e46ac74d425b8176486410c4141820a07b40a080151d4e20dc7a8420f81ae0b2a0a0c10503da00542008dd71bb63a6ca3e84c1127a24d44c4814104b63a7a0a0c92d2082005474d8581107602d474789f313e205046398ea50d3e24ac10792169077130427c89b520ca207c752864f329d100600a88371c2e384ca3e827b005a092449b893d127244948ac88bb11b22204169915700d61004007803d007e041c088821f0436239c3188637063e237401b919130ce0c8c7a487891de920de260947d127a2ecc6ca88d9016a078489e828d32f1207ea67977d22790bfe43682ff10d504160828f568ec3135cadd46e180ce0444afb4375a1c20dd407340298c2e1fa401446df8aae2ff46dd85731b49179626186de86cf56ec26b8035098663ac25141e987e220da0a2c3950289068605d8218820b07a413d810506ce07b47ad8e9d0492068490c8f528343388470e84c10b0206847ac92630a1a5464495865f01ae154c7708039242e1c4c283828d0ffe63e20d0ce1d0d42497c770850f299e419402c85530c9e198c213897911a21b2416987bb051a0682213c505125a24bc2f2923b26a90dd684a80de84b713b424e86e083d304141b380bb1d3a3c2c124810d03d2486430d41e9968a2dc4ca5837482831a844f9933c820b0d9c0f68e9d04123d1a044c1072561007635d8035098e007404380890f5600840278be90ad247c43ca869d17e619240f481e10281007635c84c704a6096c00e949721fa46b440a8426803b00d40278195003a032408295b332de127c251826709ae1d8232ed1ad098e207ca78950b09ae137432e90b317e6196430c9233057a265240fc6870ce22fcc30c881510f1109e0cc8391084d1c86028804f21f9118608096ec86cf11840f6827b0e42207ca19882d1dc23d6428386a102360a5c01a84c71a3a090c169862b11a623440078001117624bc10f83670df920b62638825320e20b484a8c272fda135c33694f0905b00d4add84a309ae19b4883482580a6131c343867b336a53c240fc461098e07b47a385571b2620462b483372a251c8623084c701562eca230d19d08c11b7e30d8d9488f3204443544618c362112131d0952a1507b67908f651eaa1c840f6826308c211e405a83411ed111e623c94330dbd1fbe08d8d1c8dbf1b7c2728f3e88c31c84230477989da52441e784672f8e1272390cf5503da005490c8f4a8e0b0a2c68746e1879e0a2c13d8d0e856f130432f850d28e22f7a0f6cf651eaa0adc0f68f5d1e7e5cfc75041ed8dc23d5415b826309821e1426089b5299e43847ae8ea11ece148c0ba8bb315d6365449a89412e1e07b42bf90f11df50ade7b28f5504c61b843908705098a0624055942513565a6473a82bb056e4992390cce90e0b50cc7728f6704f613f428f8e2b0a6324f429889348dc73cfc0c48ee48dc311e47aa46dfa822400236ec2972f010f7e13d9403316624dc49e89350c72435446c89891f0a39cc1ef972884c73c847b482631ec917d6a7888a72b75098e7aa826308c202dc23c85f50db914c6298845a8dbb3c3c79f8ee531ea3a822fac4c5176511860c48f3e84c73d542308263016e00547a584c11765098e09c85f5017600547a596990a1e509424e943104c61b4e13d8b808beb04e423c856b89da131c01a849f0a8653c432492772d32143c8a8943088c316e47aa856b002a02ec09c85f51e9613042878059299e41944d5969b0cc659143ca827b17020a2c230861b252517d64da84788ad715ac2dcc61b10b915ae7aa803508f2131c2b1c075286609ec26ad0650c36040c68c825f04ca0a2c89e8d67073204042b287490a564ff42518dc70c6262cc38d4479802a) (ReplayFast.packedGroup 6 0x1c0f6804b028213e40148f03068a02ec74a80151e3603bc78c851b126a4104af181f31db103be0c480ef1db10d1653080151e360d5478c83450bc90d5600a85a31e3507cea1289ab084208640b592fc805305040f6804b000e3c9c1aa83670052062478c837f1e3e16040f943b38f6e0fd20f9d5551dde023c26089b5076500a674a84f914c200a428d8f1f126e245491b81f31e310dfe30b8778805300a4a4a876d0fd2119c30b88690cce05a405a81bd03fe5f14b16838f265e1e542a293fd250a4c3433290a086ab07b40a0804b000e2984793836706fe0d5467484c31e3e3b642c0808d28660ece7928aeb2d690e7e58996b51e490dfeafa8f1886cf001c00e814086ab119c3f4866702d2185c9354341a496014c26180350bea135c1b384b88377135c27083ce8097001c79381ed1e2e012c0dd8f1d06820d5405d8f031d2a09fc00a8f1b09f23c5c086851b126a24fc82088b92bc63b644d5942502de2e048d381cf04c20e7c5cf435594c2005478c8f1b068b13b4add9611114e15ac05b434183763c5c13f83fe83bf1e2c25e41bb9e3a3c7c78c81df0b023c5c00a8f1b03e626d40dd41f3802a3c6c260878483bf160478b80151e3650cc0ddc28b1e4a09fc0f9404b800e3c5c0258c63051609fc5c0404b8096001c79381ed0282062400a8ed91e3606ecc788e9503be07eecbf8eee83bf00bc27c861702ba57b40fd41bb8c2e123a0a0c0071e39012e00381ed009605020d0d4331fcd05060038f1d03123b6478f989d1d29012e78e81891db2023400e847f28663c9435098b51e3d007600a8f1a800f001c00e804b1e81032e1d9821a810b145402c865f227a12fc38a84252da1012e025801d000e05040428f0723563a62042c14103da007404280070376032c3558f450c2e3bcc00a808f0b1a3ce418781a11e85032e00e80071e8a077c003801d037605040f680850c2e032c7a18ef30b1a023c187cb132d69077e0dd8977010906ee025801d010a001c05a81bb2cc23d140dec1690c2e1fa423381ff2f8a21a421281bc8377012c05a841881970afcbb3896881935a64735404b8096050400e8085000e07b427c80150192032c783947d126a24b479c8ef30a1e5ab42a98c2681970324b30828b084e032c13d8f431de616340f940cb84f6032c0b08c2c819704e400a827b009a13e428f8f07127a236479c96990a1e032c0d381a92751032e0548c83051a4eba064c0ab08320d047a2404b8282007404285a7000e07b413d804b027202dc20c8b810732077c092859902c64834887838b118a2d5c5cf80cb019206ec1a283fd08420dfc8c38e4d11fe1f743aa89b1115e2f3a0efc1b510862d9a025c0150096109c0ef8f4502d2185ca4a87e908ce21a494683f501b607f421295a527fa165c1e784d7184e3ce20efd66100971674145841914fa109c0258ef31dba3d0c2c6818707c9012e2ce81bf0b4e04940ae83e7185a320c0f081df03b234245f1830f19f20db40258e811f123cdc80183b908b50c3e18783b106aa3df422d8fec884f0054a198f388683185c23391fa8283050400ec427017e15041a0801d084e07b4751803b32863c421a0c085084e15047b698f106811506042801d084e15042b185a3898a318c5d94563803a109c09f45419eda185c247813e89ff3aac0bb8ea889ab005476f43ff85160ffa247c4c51b29120e00092a2884f504400e441985161b4a200c16f03e90f9e0b791e52d560ffc8518d230bc20f9a1ffc6171a310f9e8708d16803b00747ab43778d4208fa1b4d08d26ce5bcc0dd431b89fe4dfa18bc65b0d25007600e9784857b185c8fd8721236900760c481ed057a50cc7708f59011a141c9c2935312f24104497801c857b06240f68f4724fa3b82042c007010a3d0404282bd1ebd0bfe0a98522857b07b4bbb80851ead0a76286972e83431ae415f9216820b21b420c8862810b02140828007034207de00a8f3883430684042c10503da05040c48f471dc2011c283808d1ea607dc489894d0a7a0214247893a84b70ddc84441f79dc25f047a34141800e3cea082c141020a0686afa81ec8283068408281ed09f2001c79e858128fa24d40a08edd118650cc7a141419e7a51f449a892d0b02014c27c850f2cd63d0c2628c27028241920f9ca7d14f65ad20d0c10503da57d4082800703da068405a89f113e63cf476e8e9904f60924c5a803b0636497c34f828d242e3d0a0d0c4f90a1e01647a28f3d1d3209ec124858128fa24f449a88d9125a0b641698429051a44f4a12881f02de02ec2f3950f0ffe3384348886a820b041400381ed1e760624a198ee11ea6642c7ac4143803a230a0a0c64f0aa6109a082c0072f0a3cea024c0152019001e0248007020a04fe00a8f4c8093486400381ed020a13e402484c302823c447b68f5f0b02148c2dc893d126a01d44cf906511b224b42a9881f0bc65ab4146809d0ffe3bf4ab18f330716186c41690e110c60bfc1f3813e82830124a1984c300c2041400381ed19d2020c7b58523052e24d4a4e90411dfa4dcc0b78141051619a468741418716056c0a1813f09c24384613404b90d64a4c21281fc809306842608105000e07b427c851f127a24d446c892d00923d7c3c284c109f2207c751828d0cd2440a024c10503da001c26087851ebe1304a678553073213e428f89391102))) (q (ReplayFast.packedGroup 6 0x66caad81f48337066c03881051e82556c0188ee728e6595c00a9743126a14d47a68f5f125a5864a1984c51dfa3dac6ca94550c263d920cdc10500e2066c706827b04aa3ce418b94331dba305c7a1851f052e60e4b948a4d1279095600a8070838313947b0419ba82201c678e80711ead0656309819a80e30654082803302360b6c79d835304aa3bdc13d8f3b00e23d1c68e943304863d64315800f038101c679d87630c2641bc038891286a7046c01988291ea61f0c29e83531dee161c2d68951122e4e0a094c5990252443a1a9c165211e03141c7861925d21fcc6e242db9e76041479687c504fa5c0a038d04100e242247ac42559052423c997986721464adc1ea83531b0d067e3fc8254832b1d9c770412982de0e2c04b828d17d9030e01280c307da1eaa082c105032a067c09492f125c63c9c0528f45182e3bac7b792d90002586ca1d8f630a6a164c309918a82530b6c082819f0d7e37d40ca812900390b6e0cf92f1032a04140cf86bf1bea0b6c094c0530a161c8c30a812885b7041400a819f014a06549718c171dbe3d3c79c940325b224dc0008915287a0d9c7a441218cc646b40909906833f06540cf82db23023c7c0cf8f23033e06540828f27211e185497180151db23bbc78d9433011a161c1cf42db833e3c8c0ca819f020a4b8c78c81f5b25a3b620e9c53d090d067e082819503a607d48c0819f1ec63db484792e305b6014c7758f0109fa161c28f8935118624ac7b743cd88be114c1a642db802a3d420cfc2db002a046c30a816508ce07f40d2819f2f8e46043a183cd1e910b6e08d861502ca119c0fe81a5033e5f1c3a182db079a04fa16dc11b0c2a059423381fd034a067c0b797c70e86423c97183cd002a3bd476f808f0b0e13f428f830f126a3d3c820851110261ae4c11948283eb04140fa8f6d28223d120fac10503a6065416d861508ce5f1c971811b02ca07f40b781f5034a1d0c0cf83cc83eb00547a48edf1e72525427e81f485b7065408d861503a6059423381fd034a067c0b797c70e86041497182db079b142c9d442db802a3b7c6b88f3883a7074c7b6810503a6005479b827d05b63d42190d4331ed50b6e14584c51a1d074e0ca86150516074c3348d1883a709ec68c4105820a3c72094c4c5184e0b6ca964105832a3d6c0948321032a3d6c09492f1068a142c02986151c423874019811b098a309c68e89932a5a15842ae90ed0cf6074c3ef8104868b3d4c79d8f47014a3d649718ee1067f422429e937b11150c862c9860485b715842ae865b0cc643f419f82e8825304a478e423f8902161c475894d0f1104a60ca92e31eae3b847ad861506420b6c7ac86a1052e0f3c1a28129292a0f3429a84ed047d04a69718ee10a120a5c3508f2d04fa164c9718ee1211e424477b8f3b08fe0f9c214808d05aa4eb4469812911dd0f9e08d827d029256240b783e7012d0d167ac86a1029218547a9837f08ce142c9718ee11eb2142408d908f03fa3bdc0b781a5012e222c3ba847f15260d1479d43cf8d42052430a8e211c3a3d1c1e783ff1e5a52549358535047f08fc79d43ff84fa4b8c770829709021424350908f1dee096c844812907cf222c9d690d507721b221e7cf53052712049718ee1211e0a4c77b437fa11e1c5a16dd43305b50c8630a832125c63b841e78f590a120a5c7ab837f0a163cb413e83e71ea6059c1458c2c87cf1a84029972d12f224bc37e864f098a12ea1e7d43306ff3d5c9718ee11e8e011c30a82db1eb21a8414b90892a62222c44887ff21aa23641bf83211e590dfe30a827d05aa10a4cc0886885b74b8c77082db1e8d0d16ab8910686430594633419b8b26066cc73962f01fa5efa149c58704b5094ec92972c848f13bc29a8499088107b600a8f4e832b06549788028832b00a405282931e4e37f478e8f251c0206541238f1e832b3c847008dfd0236065476c80ab062e46dc78d8253099a07b43ce808f1ddd06562c08f19032a1df47774195823600cc7008dfd29f205bc0cc819524f246b468e8f1a852700a405286bf068a37d41bf82931e8a384412342938d7e37d4149847f0d7e37d40b383cf28fa24dc49a891520820d9c1f3831712ee3d441908f0087cf3bac9b9816f030e53e478043cf9c8248c47b7437f805202941a286bf1bea0dfc7a183cf1e790f96266879c879f3cfc1e783171e7220442ab84cd16061e721e7c11b0066384476e8015052e3ce4a4e8d1d1de6094c0f6437f805202941a29895120200a41a280a5312a1afc6fa811b06fe02ac18b965f236e204434880310a3224dc48a943d09223d2429a86de86ff146c49b8935122a410447c837f2dde3b8c77c8297030e520a1bfd37d2c310d160148e1d1eb6388412380a51eaa0dfc70e8317009a02ac710834486ff3d647708f3b1ea614f41bf8ef7030e00c49d0937286ff046c01985811c423874a7c816f0332065493c91ad1a3a3d1a1b3c7e50c2e059ca4696cf27b507d629a81f486ab155cad98d92868b046cbd291b6862f013405584c52d325b220f9c4fd1f3507b608d803329f2619c0cc81953209074e12991ad21fa11e485c83170ea505060f592d08053001c0148f2281df05841b4404b8a0e1604a7a804b129a1a84c9a404b82fa1604a7a8151129a255c820892d326a22e49859539012e179c35281cd008a50d420781d28053) (q (ReplayFast.packedGroup 6 0xddcb1e8ed9182e3c947908519126a0cfc49694551ddd0dde08281f506aa02941cf4367820a01c40fa80a506aa0d9c2788ed91e4a500c49b8935122a247c0b3837700623c6c24894b70a6a5854a36436786aa04140fa80a506cd07d6082835503ea3c8a1b3cc171e3e3b6478b833f0e1a3bba1aac1051e390d4e1858f38839316340c381c883e713e40f941bb8e7607f2082c1c100e204141e9835503ee06ec1a983d306aa0414038837703ed06ee038810506ce0f4c1aa81f7098a06ec399435587a60d9c082807107520f3c082836707a60ea40388355077a005470c43558e56135400a8f4f06aa3d421d4c0710e660ea426281bb83760dde262830b079a19dc1bb43d39e760d9c082807107a61cac7ad8ee11eb20a5c1ea84c52c620d4c7aa8f2d1b622344496892f11990f567708f59052e38847a383bd21123cb444888d91b610f4e7ac970b1ead0f3eb1883cd06a71e7c341830a837706ec1a943cd898a014c019811b02ce264c18592d10cee4384bf643bdac7a145c3a5436786ce109c79d8367a86602941b3813f1ead0d9ea0881051dc23d1c018863924fa124c7aa95c712250d1613d8f56820b04140e0c0ab00e104160e08f3d020a070400a80711dba3ce427e83451e860a5c1de872b098a3d1428c82f106ce3cfa1decf43052e13f400a8f391e8213141b28f3f0a1654b432783bd0a3d0d9627e947d0b02230c49a4345820a109c0e0c345038205940828071002a3d2408d803307990d160e08165023600cc082807106ca029460b84af079a0d121b2c1c102ca046c019810500e20d941d483cd80a60c2c26286772a5a5fb4285855f21c230c407043a9802a3d342728f4e86cb0054a1987251e9a3b7c7a884fd0c7209ec9cc41c186ca0704052810500e2305c7718f2f1ec20a5c28e893d11b236c43958f6286cb1f840824345802a1ed219fd61929f214d420041c1820a005419f8f49286607047af433f823600cc0828071067e014ca1984c506161ccc4c9867710521e0ca9697ed09ea142c87092d102920d1479995f51e610d161a2870d1df90d163e5847307be3d9a19fc105002a01c40368ff1002a3d3400a84e50c723d3c9cc976c85674ba429680e08333525c2d541059e7601c408280ab809a02ac019811b2abd041677081051ea60d140528f59052e01c429e82b3067e13140cc8ef706ca0d9c7aa43778a1654b21b3c50b06a754b433b830a856702947ac82971ea63cb41a982b31ea90d9641992ea868b3d5c3e1827b2e050c2e01987ee833336bc1e983dd03321384ab8952c820b3cec7ad80711ea614f43958f570e4a0ddc7ac407186ca0d14038810501da142c381836700e2041407692e30616029478c839f9e3e0dfe60b96ee86cf3c74185c30b06cb4bc4038430b868a01c408280ed0a161c0c082830b068a01c407680a506ce13ec97185db06fe12bc1b2437f8a160a5c1bf8f3d280624dc49e893522b223648208db126e63ca40b78daf050e3bcc2c3803302360594106844d098a3474338952c86ff142c019811b0062595c2628d1d2a5a2fd433d85731b390d9e97188fa86170d14038810501da142c381810500e203b49718ee1068a0414038836701da142c262952d0c9e3cec7a9853d1c36387c70e82970cc6309c2b0855300a61c8c1a98399079a0a1c1858ef706fe05249d4838707ee1bdc6c7437f88fe0a5c04685090b0e488c35486a7006216bc4aa894d12a22624820903d122e1c0482d8495001a18ec0998529264e17ca1a9cf2d06a6456c6d843678dd201c21a9cf2d06fe61ba1a2c3451e36005478e834580e24bc403880a5020a03b41a2835325c6005476f963d03da0d5614b84fd002a139c7954353820a01c407692e31dc2041403880ed068a58f479686e9052e36c4468904121123d1a1a2c345002a041403880ed25c63b7c1a280150d5d0d160388105068a03b219fcee11eb23cec7a9833f1e8d066e844853d274101c60cd8f23020a0d4c038835503363a142618ce900a650cc71c8ee71ed60a5c29182f1127a24d47b288d92082142c6d893732a5a12e4799816f0ac246240908efd070e05946af435586a6066c09f435383363d5a16dc58d1281067e41486190752142c2f784b8833701c40cd819f26a213b401a8f1b108a184c79084c705b5067e082819f033601c41a98f1f19d23b6427e87c3098600d428f893722b243541aa8277088e50cc79292cb0c62128c9098535288e17042d64355b15650cc7924353833e066c00e4317b282128a0cfcf1d033701c40cf935103350b6e1aa849e8337067c0cd810500e2131c00a8e191c2a09ec2768035134e127c31887770a8662cc7a7919521f21ad419e8f4b1dbe147c2808937126a3cac86a9041125a05a436686c702521eec2698ef50d7648040c391d1071a59a43dc419f8336041403882db19d209ec0cf8ee309fa147c49b893d21aa23644c494331ec20a5c3d19728833f130c0cf913285b709ec03884c7033604140f88070833f43540cf8bdc83e300d400a8f491c2a3864c5581f121f23d3a12ac4fd09f23b920f8c01522da15520cdc071098e066c03890e91ea5066e08d810504f6169c0cd80710f86169c13d8165098e00d44148d0f1b3e54141f580df01c61eac2a787f30f524f8c417419f83e2499a0cdc8291e5a1f140cf407183363c8c0cd8f1900e2) (ReplayFast.packedGroup 6 0x411a140d403126e435401684d92a49063e49e8989126e43548ac86a11c7a4b2c8ff85350c620a3491441858e6218546ca415b88c606fc1cc80f309f61304ca98e391dce38cc71b803b050651cc01694c1126a042c088905d20823bf40498095030a0a6447488e7118e242414084451a05049641e947c81e70ac416598ef276e0a5407996472ff213ec2d440f385620b2cc778de1276e0a5435084fb01e65fe4183808f2c8e3bea079c463073202442d38125032e056cc06896503fe4d14183861910521cc45818acf1472112c20180f3121222ac0c74307890262d49e7857f0b0e0c6477d42b185960a5427d851b126e43541f684fb14c2146c49b81710a4e02bc35085a708c60ac415482832fae45ac1838ef50e621a3c3ba861915c10ac623180af1c32144c0d1964d181e0ac4b204295881a0a52209c08f2b61103693898ef276e0aa4b26859087530e3491942cb87520b2a1f6c8171e550ea600a8edf002a0ea479583cd907a51ca1d4c03b005a0054a3982832a4a503c49b8243051a4354c0c84d91ea10d8600a83cd1dbd0b2e00a8295a4e23d32097c13305960d8414a83ed1e2613041d48f6707fe00b4c0a816f035604bc77f43ff829205348d08efe875313e4a3e8935125a0ea21f6c1ed052b04cc16589b5052904be2c3812e852b04cc16583ed06c2149c2068419002a0a5477a8587002a0ad428a802d025e05bc054803907fe104c795412f821a072c45988b5113a2204bb0812e8833149c00a82b50a2a3d2c0d5859f01524234c18803902923cac0168413b1ee44744a991e0881b149c20684f9002a3bd428d91352351103627c8527002a146c49b915929ea587479544018f8611ca1ffc0212fdd0fb64da83eb814a04fa1b0c36124220f9e24296471e9d0f7e95280a687a71cb437640a1855254d401080a0879f13e4b10436194c210aa165c13305960f3c71d8e3f06c1083e1e9820e879f0f7c53083cf041f143426084b7041d0f8e7b494b51e010f7e53083cf07a71c9c28884c117be197c25b85610aba035c38990b3103240ac9008696879f00547098e1706c10b2e0998ee914c20b2a107c7270982270c10742cb802a3b7c6f5850d0e4e13045ef865f1386035c6ca87130bde0b2a1e6d91f0a4d0c1640b897f20e21e220a0c581326904ce5308e99005a0f340998edd280624dc49a893921aa22040a095011e0d050627d803b20820254146802d079e3d043968285255e009400d94c100ce041c12183050606118c2348140879f13ec01d904107a6025414683cf09a2023401683d51e8a136494a43d58e62185418743d3807613ec04a828d012605bc0168f3f261652d47838ef300e63ca440b8f410e5a0a1406e8f4508de32b2039c40d09d201ca1e7d70f102e3bcc794839f82b60a0ca94413389f63a640168e0b1c1e005479c839f0a3624dc49c888129d23c1c08698f700d60034008803f007a092c09998d91de504ce44e9159029a53dcb6187750266542429f85370d4e1aa439a439f802a3ce41e78f29280624fc45c839f1e0e0544b319814879f005479c85a7079e3d0439680dd0dda3d1423287e729c6186c43686850cda41921e7c0151e7205c49088f06879b3d0c1dec0152f623ce2078c2b5227a016428a87270cbe03c438a43a98552207a1cfc01524223ce21bbc2870d6612d21b3c38b018a057ca0e892923a50d169a990d726e50a4eb9682971306236c898427d8f9618e49c185b31236134cb57425b905207c63928028825701340d5812b0f9d04862859983184d020e0a88082818709f47ab40ab8826105cadb408382fa3004cbb4071820a4674036c08300da007478e406d80e204840364071820a01b4055808300e21c949718c1710524bc400a851f1e9e384c76f8f4d04f614c2036c10500da3d4c9788f5700e202ac1a280831e8e096c7ad87c30e6614440dc8e210816131c01a811b02ca423c77b85870d721aec36c80c301c214d42a392330b5a07c440c8955048619dc358871c84b74bc47ab8f530e4a0a4c7ac4253802a3f7a0f8c165023600d488487ab18de24a4307946e8157020c129801d020a4bc4129808303e201c405581c1802a0702129c08303e201c408280ab25e23c747ab8f471ea63d547708f590902160412d4121820a020c26392f1024107c603887250c32041404184c700da00d408d816510222fcc34692b70f56037a0e0cf4b1e923b7c7a683651e9d048600a8f4d04f607c2036c1c100d9046600a8f4880db01b4041c10525e250cc041406d80da3c7400e806d820a01b412992f101070414261803500e206e43998083320e04641aa878b0cd60484b0884a309ae136c613928121290d562618053220e5fb46188760867f2c6432487730945094ea19806c83eb142c33f40838cee1a0c88384d72c2101b6082919d00e2041419f92f10e66094c1aa806d03ea01847718ee908fa020a1aac82925e200547f8813f002a3d3c70985312805094e7708f47020a467419f92f11e5a3d647a982531ead0cfe19f80710e4a0414263919d25e200547f881f0867f3b847a38f2d020a01c43928f5b08764bc47ab87c504fa46747a98e210372368c14686bb22be0df419f87171dee0f144828788867f0f8cb0c41f5802a3dfa0f8c0151ea207c47a64105838207d40828f1883eb0414038836703ea02943958f2706aa))))) (q (q (q (ReplayFast.packedGroup 6 0x51f449a910b208252d477a4269801209a2165c4ed0a964644a7685d684d3298490c8ee31ec23d74714803b2806650c49a8f0d208256d4a5a816f1df2130467641df8f1a077a12fc46f0c2e21a4436928d06da1c7a11ccdcd22d1079e94687110fce0fda0ecd27101c348647af40098012038474a411580ca5562070c009003a03840048f1881c300240f381152296038208ac0e100b244440708115299e0afc0cfc50f00b2509489e928f033a076411c411581c20afc07080a50a1e0164b4c8a6106f6509489e928f210206740ec82391c12199487382df064a038c24b85470a9e48cc85f86c30765040e79282451e41038607099530982419432780bb05ce5092070d95309824194327805914c20b2c1828165006e130483286630cb6533c28780592d3243840818375064e0c94873825d227a097c1348267057646e408a942d01c21d4c0cf849b060e1cccaf0430788ce1f8c1fb419f8982169c25086c309d619b433587b30052067c1d742cbb2a60b2c16f4305af060b9e1468523127a262479297811e45061601b865b09821ccc3358615030a1284919880f23810b7e8998f1722b23bbc3c48f2285971304b4c8a61032e33b213ac151235d08e601b90e118ee15920fdc2670625079e00481e71db2647c78141e7816a08e40f381fb0a1a29847908e011db213f401d9473126a410404a828d09822f7c32f80d7176217bc38e41fb83f63b620f3c239016a3bbc2c3995303cd08e611c847b1db251f449a803b0b0213e428686b917be197c123c553208224b404a85e3051a5c5a11cc0b532a611ec2c081e789823b647928f23011a2784b5a4013805217ac5e140098012004c0994145832e0282025c1510802012a032d04100c904ce00a8e9a802704cc0048145136a004a0a2c1330012004c9088ea532a604be75181711d25004e5308013025d04deb0e8e90825f083c752406582fa01940a040eb81d613fa009ce8f011a298400999531d461a840978ea1026e3a442c398b71d26500c49b915921aa00dc26083d51d4e1f0c96590630b5904de53080131d1e654c75186a1025e616c750412f811a62d4a3e8011126a650c8208e9325465264748828d073d0496bbd8ea28027004c27d8e971d26654c42b8ea28027004c0928e97060a3a42092c013211e3a5c0928ea081e71accc3c401380263a8c27784fb1bb63a3c74b8e910b0e053c3d684890a6a496c750932b03ea4d82009c0131d45019685d94828027056401b84ef0026128432180c501e6151c2a78ddb028a4d82009c159018a03cc2a3854f0a6a423c24c8ddb1d2e3a8403292d503164b043dd87c70026237a079c0372b9210cc039d39d01cd019627484e109de376c7478e971d4251cc379893724b657248ac818b048e1f1c009c72f1d4d0026099812f00e603cc530813704ea03cc03981e72422545c0b88eed0b0e023c90780910b4e500cb5a8937127200240088013113a22046f9806500ce0d7c085823902de027409a82df0be20b2a16fcdf309f61a84a01893d13125eacb5a8a8b0452101c83f4239a80624f44c496b50d4213ecc6b913d14760c3c14682e70c421bfc37e8ad1105210446e841e781e601cc13a951714c24844287969903ce13ec7888efd052a146c0a68945127d079e2d38289186608e429a857f270e594c3dd81e728050a560868f1084eb03cc039921104ea605414182cb006e04040db85650c7a14ac26e922a84eb60540af8294826f04dc0b886a109f6169cc0a92110a3624d413a814923960a560d391a1052a0b2e26094ce84eb05bc2d3921b07de3bb423996da827b04f4c52423989de0fa461982df246504de2d39211026e472c0b680370a1e0164b4c82a9241e605426092e520ca533c79986630cb6040414a81b10aba17c499882cb005608e42a780d12466393435e833f05e6202211cc5a7093e137413a833f04710b2e08082950c020d8c01b80250866153c91991510e8e126c16582710f720bdc3fc8795336d0b2e01281011e6600dc19f82650596037c843880885975e3c3734295806e41dc2a38564826f484427d86ef00b20c4cb4c9815040e082c0d581a723a606a40c78137029247f42d3861b302a05bc90782a9006e130483294cf0aa6159439e87490a8e209c3fd849f09461374336866b04e2218c17987911fa2408c08698ce831f031401b92bf246610ca0add4032346156a039c07302b603ca039c07301e60a540c742b1841609ba14ac295209a3b6a14ac4c1007606fc1e68e071c0600b4a39940f2a4a530449b810b21aa1364b478f37290a1cc46bb42818a8e4caa0c7c07301e629840c792711dcd063e2609271007606fc27d8f331c7238cc71b9473126a24e48208881012602540b7802d29824a540858ced1dfa161c0a792a32a823d947b6948508de18546ba4185806e1304251849f2656217c8e0407381e601cc0adc0b30982169c5d9883f176101ce0ad86a101e613040398283030a3bac3988ae91b2a2bac30a98b51dc9061627d851b126e43548ac87c3031e4b2c772863123123b542c38037062d01ce14084fb0d4203cc26080730506118c0df802d056246240c2802d0076391c7218f012ef6503ca9294c1052a2b02158c03b1ed2503ca928731308d01ce01d808d0bb662d4a3e89352082024c04a816f051a01cc1f1873115d50a5614c824b0216) (q (ReplayFast.packedGroup 6 0x169cbd88f6b294a18d4017947d126e24542488765127e22e449c8881126a24b427c8e371c6606fc23f8295293e01ac29c800b007e00f412581dd0e6a22a4478817f100a072c0e79749085a055210cd7b102e20db47b3408584320214293847f085625dc7b28f4d1dfa3dac047858d099a0c6a10cc0850a4e10ac4b0897704320bb4ae18f4e85db0bb4b238ef485db1a84b824219adc23d2a042c0851eca3c4405782ef059650947b5890d1ed90216017808532765d2c787408580b2589410c82b5222a1c9c0424219a4223c4a07ec00901fa005410c40fd84be0124b2d80fd037e0024182828307aa60540b782ec860b097c024965b01fa002453083052d3260540d883d72daa05ac0d7816f055206fc0178f6b09f640ac14a851b127e5284a1d88b90c6214d40e797e7265610a43ee83030ba617c45a943d782d60aa428985932fde1b64012801b040e0f5c192845d0866172c1fd430584be03f40df830507ab3e74c0a816f07aa03c47b543d5837e13ec14a8866860b097cc0a816f01fa0024176c17101e23cd477f906f029624648b391a681fb097c024800901fa3c4429380f1060903f62c980af21de068ca7486132d46059c198938927ba03f40ff9015002e0bb40734331815e5932182c3bd29d2170a12fc305009200241988ee5294a18c412f98511dcd097e1b68ee483fb029439680dd1dd607f43f2816904be3b6a198c30500920024198848d0e5a03741af8f69279a05bc0c391391e010d7e396992e86630c1412a804900120cc41af80492f620d763c38f66866358947b293cd02de061c427430587aa0124198830509a90cc619883d5009200241ae9631005e5404788435d827e1cb427884fd005e0d72198c0490012184c0b384fd005e0cc4a1d81070a6a038ca4697b327990f9e01795011e250f56b6a8008879b1cb4af2436d8c72529210ac6391cc501260048049042a0db41e683e705de0f521f3c015014a0f8e0178f4b294618e47a643d58a2a00bc02c865f097e154c1ea802f2e010f56b2c8f0e879b0294017848d1eba31b4a51436d802a029407882199e9a00bc31c90dc842b085400a8049001200bcbd8961b1dbd085eb0d8ee6842b0124bd881188143068c0504049879a01240048215042e0c54789802f04320ffcc664219b12a50f210bc3cd0012012410a82f5005e5dfc7b542159ebe1cb47b083d51e1a13ec017848d0a36043449b8939122a2204249806b0c62085c10a80151e92016410c8f630c42037468c82892cce0f8a10cc0151e92538c1f198d90c36086468c8c031a9a0bcca64836d25250f8e0b691cb050a30b21eac01524223d221e6c3cd001200bc1bccc1706f10f360248009062a00bc7718f5f079a540478643cd89f63b8c396803b005e1474a508cd3126a090c10a904129320a34142987d1a3101260048049077b0054b128f4e80930024024802f2c4a3d8431c906f2946245c7b3893929d23c4c28d84cb07fe4e42024c009182e00bcb128378801300240248f1887670e1401443af8206500a1d3c4ed12562f7c26080170f1a127c8ca82b680130024024801524323c6a1cfc1692c29002602480091e3d0dd6166821a8093012474c80490266012400492191d3d0cf627c8ece853f3a3c097c12f1d490336276843e8093002402483bd019a0cf44da8a610856149c016801509da1c9c14f8f4b09f251f4c7b8935007224b421f857f2cd50d862cc843e867b00544da8f48819b298419f8361019a460419e84d506bf00547a59473126a41048e294b502de44e477a433f94c2083a0c0c4ed22f90336107811880930024024818101990c66287981523fa49b42fe43178e5a23f20c0c1811e7909a63f2872f01e506067a182691e0e05c47a093b703010b2e30b846f0e620164a7488a12d221e549494269815e0aa4907964d1e72591c79f40cd8092002406641fd8e5a185c918846f2f8d033679e8edd182e3d0c0668f070a4600ec49a904101260e9c43740cd9dba305c066801503033ce43969631050a1acc06e88cf1e8903367a18f410d42005479c803b2806503c49b893d126a059c86a89892082024c0b791391de652d40c08f3f0c26142c8a287ff0df60a6c14c8e0b1c1e00b4a9294c106be041c47481fd12e6118c32b85511e51012600480cd04d249c40248527002a3d340b88f4e809301241f38a61027e02bc154964d0d4213ec18b82cb2c8e38c2165d77305950c5e05782a92c9a1a8470c8f4b28fa24dc187d0d5059746440b386410c9247441654049a4e201241878f492c8e3d72187c015201e05c4bfd8fc284d30334004826885d30d1cb7842e789f65e32164c7310c2242141744269a4320b9c7b0817124223c32066c00904d2033408c84d5005a540416440cd84d2002406641d98c2a4da2066c0cd24323b8a066c1d9182e0334530850b098212dc00cc4c109da142c460867f093e52cc00c86612401033601d8a611ec2389c7148e23281e500c1468299053624dc49a8037050243548208093005a5404a9294c11e1a0d7c26080cd11462424187854f06320c5c84543199e1a3cbc0ab844502ca118c626431784fe60ecb948f630f7618542378731101e21a2187ce29093e128c26e863124024c1413b827f04e20e347974305ac623b9a173d2711ebd09a600482690232135416fc0151e9600ecca18527002a) (ReplayFast.packedGroup 6 0xf9a092c145024a028407580a51ece1efca5241458e1203aa092c0a1014a3cd4075800b049209e47168631014a1acc22a83491edd028607584fb1cc618c43cf80a1001655740758edb280624f446c802f09f650ec29a8e630c62557412482792aa20b6476b843b01a63baa044c24922ae022403540a18a1e5a6427d8e630c6203ac27886bf1bea028413b86b30dd65f9c46440e38a6a002c163824922ae5bac035800f051a041c10d9425227a0c7c05d81d501c503ae0758125005e02941bc4125824a03ae05280eb2e7e3d82075c3151c46389c00594031272220449e88d9005e13eca1d85351cc618c40a28399012203ac13b82c70492455c035803f007a041c7f28f63048a3d74c9f828d05ae5314088857308623c34473832f02ca068c45184cf01c6055c0c992b7182105160a280eb0016029413c8f34828b0c5400580eb04f23cba075c00b014a03ac0a2973f2a8e3e5a0a2c0eb024b002caae83151dc503ae050802f014a0b02074c2492dd502860059403127a236405082c7017625c4a1240b3851a5baa050c02f001613eca1d9403126e22ec49c88810a6a0164287824922ae01acb75800f020e0a3410d928f01d1021609280a1010a002c00480b301d60bb47498ea1028a3a3cca180010f7e528a0a2cea1014a3a946ed8289070a3a9c39783f8816702140058009016658c40a2963101e2052a07dc1ab135502ce00581250012021453080a101663a7c07d81e71d263a3c1098d7109be3a420f3c0f1010903ee74f80fb0b3e545cc18816f03cd02cec2d80b283cf35c474740b39d3e02cc0f38e910b0e08640a68e92843315d474741e78512142cb4c805927125a6c902845d079902ce059951703ce3a4c74f814d1d21079e0528ea509f602ccc0a91fd02de0df474f93d9113a48d474841d3a0561fda092c125001604ca0e6c28903ce1f9c39787bd29c504be27e812e82ab023435092c328a904be27c8eac824b0284042800b024a376c82e412594c200240058085014203ac09780a5024a051674784fd048d04be092814b02d21fc4b1e828903e63a4428d8937126a245482096951d1e120c7504125815e54f41e982cb29d23a840579425051a54f423f81251d2211d475241259da2242c76940eb810a5ec407540fb88fe3a440928ea481d7002c75280090062002c27d841e814300540058e9b01425ec404240a1801604cc0058e970012002c04280a1025e03ac0e68e9301f63a947518ea10d4251f449b90d502a903ee2cc8319050a0b940598e8f1d4a3a84753817d1006148c0a2893d0292250c84680fb106a2e120e6c12f010a002c004824b2c62074a0a2c523226a5a92075c015010a002c13a801500163a6c004800b010a0284097814501d6052e75296251d4503aeb188e97050a07cc0da80b31d223a4c7508e8f029616340bb80eb0faa2d945ae81cd0b920edc5b54145802a02140058275025e0284042800b002a3a6c0488319053d04be0058e9f028a0284042800b0012086400a812f04eb5ec474d412f825e0aa4a9a80210b8e5bbc27d833c828b002c05080850012051413a816d052a03ae05981b5168e03ac75e8eb302e63ab214ac275052a0bb675084f9048d0a5605291fd06fa0a5449b947d2ede146a14ac89d1d223a84b3a8e9284eb09d47628ebb02963ac213ac2750ef63ad20a2c0a1010a002c00481451d2e074e0e98ea2828b05b40a28e911d3e3a3cc5b8e92828b0a142468513055247f4a9a8e05004a008400d80a9036206bc1cb874120f210ca050c145001600242bd80a082ab09fc8c740a18012002c04280a1028a3a8c278815504d23a9a0aac48d02a90516125908f0289092e0058e96828b002404281450016074e13f96ff20de3a9448d858b0c1a5f4c753414580163a8c0058a61014202141429631028a1acc278859302ce584c98190df0a8a1f641df4145802a377a050c0a10016002474b8145211e074c12a8247abe23a8a0e9c00900160214c9d8ea32dc23a6a0a2c0090016021474f814504960024005808501423a7c0a281d3091a13cc23f80911d463a44750808f048e477c20a82ea83a702bc125414583a65fe40a241d3815e05161768e9081430024005808503a602941778295028a0282177d08f0143028417a824a81433a7c74b8e9101420bb63b88e8e83a70024005808503a602bc052908f052b07cc12fd6ef1d3d092e74882471d1e122475041d3810a002c0048e91048e02bc74f81d31d1d091e74f814f1d2d086601888e31d1d085601c8246810b3a54005c00b0012021479181891db213f410a40a3897e19d425c40858016086404280a3014a012428e893520823c8476c94b50d364712051c00b002a3c6c0058219010a002412580bb04be26ac02c850f091a3c9c06e8b5302021f34051425f9356016428796990432021453087e5052a097c051429589e216640b087392f4d097e2878101204e1acca67866f08a9092e00580a51e4a002c052821900920214004802f04960ebc793424b8c2e1f94bde948c843302140059631003905fe40987250e25021600580091e3e48dc48b893928e6500c76c8f25014a0622024c4fb09f23fa2005c25f00920024530800b0e1202141af8015091a3d440aac72d01b903f61228f14810b143cb4c83168017002407e801507c62984004804904be03f404282191eca))) (q (ReplayFast.packedGroup 6 0x306c67a8ee28007008c350800b00121604a3e8003126a24e41248941215d02867728f6700760a5c13d8232810b00540428f4f00461a840058009002a09240508f49002a385470c80391e96016c011947d298a24dc18785268143002c0048023002a00e40718f4a810b016c90c805b09824194050828d0016002416380230d7e00e40a58829005219dc2878059010a543c011800b001200e402d84c120ca1afc1638829005219dc2b740858016002401c82490109052e01c80230016002416386bf0e6621da07dc53b043d038ea3e858102ea250449a403981f6038c02d892b0072002c0ba800881f703ec071805b0982002c0048145182e002c00482c7016a008c35f8bb30a3a1ccc49a9041249a09245d894c50c2a3b5a0a2c1ef1dd103ee071800b00120b1cc9f828d0143002c004802304f6092405040e38016002400a80e301f63b7caae8f4e81f7038c0058009002a3d3c12480fb00160024124802304f613ec0ba96f52dd503ee00a94c51e11038e07185930a22466c02d40e381c6002c004801501d307bc76f40e3802a3d24011800b001209ec016801501665b147a840b38016002401185231272220449b88bb21aa45643e1925717ba134c29a85b10292022202dc00b002a3ce4005800900b600b412495251db9016e02c850f012202cc005800900461afc1638f43053a154c15f913d327e0dec0b786e300b63bca059c00b002a3ce4011800b001209ec059824924be3b72059c00b0012024401184fb04f61afc163824901661b8c00580090492143c27d8023058e500cb75893512720a34440837b22ae0b6c77940b38016002416380b3327d008e00a80e300463a6a071c0e3002a008c7a640e380160024074802301c6191c12480150d661e7c22a8f2b0d5a3d42074c0a5002a008c7a7802301f6038c00580091bea55740528961002a3d2476f8f4b0b02092400a8e190c8e03a4a6281750a4e00e40cb95c9248a153c189812584164aaa07dc0a5002a008c7a7800b0012557400a80231dbe038c0118513314a167c2bf84fb01d3191c00a8f491c3257243e8853510f61eb2071c00b002a008c79c40e18cbe035c39280eb0051008e0118ea332a6002c74c40a1a8f6148a042c00b00120b1c042409d851a207a042c0bb0c59008e005800903de008a02dc58d04d9008e00580a1010a37d402d8ee701c613046fa808500b6008c070800b001209247b28f6b09f638dc71994cf0aa64194163947d127a24d449c824511b224b44408007079e207c33b866b0ce60a3416b824902ea01ac66c8cd7007e0d6c45287590eb5008e00580091bea021402d80e31ed613ec71b8e330982533c832864f2d320b1cc9f80190ac20a347af91b90a460d3c49b893d047a09240ba915911b2262405d809d007e00f416b87010dfa101426986a70d52537444a83e1030a0c9446e85ad0046351a071cdf5010a016c0058f4080b7002c00482c70d660a1c02d80e909824b94323975f09de005c00d97e70f3e1bac0ef95bd04e61fb4071841b059e4bd416240e980163b74005805b050e002479f8f430a4624dc49c8245117622047a28fe50fce0924016863122ae003c110831f298a5454783405b850e1acc285805b0982191c27792c1096e5f9c0fa86eb0b36188a02dc00b1dba002c00482c7327e3d0ca018937127a24e48ac88d911020924b188f3d051a0a1c70296990d66531403582d71e0e041c214918903463bcc0b28587041a0fdcbb48267064a555c2fc805a810b002c04280a1814a3d044da8ee6810b002c0048085058e3d042608ee70cd20a2c8328d0f049219dc6584085810a37d400580090d66028476e8edb0c8e1154124827906923baa050c6b3058e5a64287843d0bfa35bca4484551e520f447a24085810a028400582e71e823d7c773800b00123d9428e8935125a130440f828d058e19a407440a1810a654c05040e38ee613bc28794cf25821b0c29592ab0b490286005950d1e863b7479e8f3f280624dc49c88bb1102002c7948009058e35bc016824901c64494ae083b90315021604280a109f63daa050c08500160024163866905163d042608b7d016a64fc14680e8810b0214ca984fb00163d0a042c0a132a6002c00482c70176021407d8edc8143423c042c00b00120b1cca98d6f0a3a24dc49c88bb11023b747948f3d1de6161c0a7802d01c61eb2005c085282202840058ea281d714440bf4085802a002c04240bf842e3d7a005c00b2a8e002ca0880a100160b1c05f4085810a3a6a069cea31d3e0cac74b40a181a6028409940d381420294752808501d602840698ddb1d26500c0a58e97028a3a8417f81251d1d052e042893f117258c475082ff2db23a3c748850f0f990516b1880d281d7028405280eb1d490496287874a81d7021405080eb1d1e0a5c0699403126a41049b9963102de3a8497583c281d7028406987091d4213c427d847f280624d41228ea70fca185cb178e912e361a7c01894a10c621152069c0a109f6097a050c0a1001603ac0698527002a02947a784fb2806398c49e863111b21dfc3cf8f2a81a700540528f4f09f6398c318879f002a3cac05280151e9e500c49e88d909f600bca1d85351cc618c4124827905b2034c21d8f5081d7028400a802f014a3d3cbbf8f488143049405080eb014a3ba4b1a94f30a6a0d7405284f12c26) (q (ReplayFast.packedGroup 6 0x142c25c855d0046002409c81df0052012403f901e8093008c00480290a16000c05681390986014c0ef8061182e0bac7898f6b05421c2ca3990751dfd00a601480030986014c28584b90aba008c004813903be01247af407f89de07d49d540298006130c029850b0972157401180090272077c0148f11009313bc1f493aa8053008c27d80090006130c029850b09721574056813903be147c014807f1dce62dc0678efc8053000c261921309de24dc8ac950b0a6a5b0c0248efc8047000c261805300da02c48ba400980460024014804b816e0d04001402980963d84350804b00060024011805309863d747868ee302fa51f4ca189350022410487994831df20a340148259221100a67ae947d127e22e400181070052072c3188149316609dc13f95291e5d012e011800901a63c4c71d81f30272000c261805303be018412c91091ece0bac71f8107005205f40258f3510ce19243208149029a3bfc42092ab06d1034e004802301a6000c02984c304b244247878ed700521604a3e8631126e24d4c5990d52082250413b83f325965264c168f1481a7008c00481f30a3624dc49a915921aa1a8400180530986096488480290c624b2c362812d0f76034c3988eeb02823da2069c0030d42186c4168b1316224cf47b4921f1e6100a602984c324a900260048f610012000c09c80230986014c0ef8ee900523c4a067c4c30093014c0674029800662dc0908efe801702dc0054009805213ec35080030986014c28584b90aa6441c32781390012077c78f9403127a262437e86fb051a012413b827f01c603a47974049a80624e4498893721aa000c02984c331665ca4318950b04b214d488481070af21e3c41592d70d3900a601484fb0d42000c28591070c9e04e4261805303be500c49e89890dfa0a34024827701a60fcc07180e9a426542c26e826f04e2082c1d440d38052012413b84fb0d42000c28591070c9e04e4a01893d13121bec3ff86fd051a130c02984b90ac2077c071921301a6136c26e882904e21884305841d2751038e26180530a1612e42ae8561220e077c33886292212038cadd84dd04de09c4103866b24020c0c1c68393307d038e24d81f50455034e32786a109f6500c49e89890dfa0a3449b91590006130c02981df2426542c26e853502b65b0c12c80d31e02606477840d384de081c138905107223cdc398824e809313ec35080030a16441c3279403127a262437d86fd081e0a3449b90d50052176c00484c3315662ccb9486310f96562c90989bd09ba263c0248f051e2a112c232828320a229bc3ba8eec809313ec35080030a16441c3279403127a262437d86fd315624dc86a9729098662cc318950b0a6a1f2c3ff915900525b0cb9487bb051a034c78087310091034e00184c300a604e4067c1df024101260018f011de211941418865104a6062014c0030986014c28584b90ac2441c09c80230012077c01a80b724964884c759403023e19dc87692132a1624d44f984db01aa5c3c9b38eee8047002435f8003015a008c02480390a3e040c0144023800602b4004802309f63c9204ec0192751008e00180ad0012008c78f86a10006130c832864f015a014ca01893d13121bf4146964b0b8e05bc78192891ddd008e00180ad1e4a002600182c70012008c05b834080470024c4a80090d7e0b1c01c802900463d841c28f5c8073000c261906500ea014c33b8038804709ec00182c70986419403a86bf00a60274c5598b3005218c433b8022813b0b1c00184c30a3e24d4496893d11b2419403a86bf00a63c4c7b3881f051a0f1c1698029048600e6335802384c6442200cc1b1057644f2004c139058e002c05b80030986014c28584b90ac2077c004913d05764ea2004c0530a1612e42b081df0011002e00180350986142c09c80530972158488381df24964884c75811f104a19dca858bcb046a2f3406780db01aa0ff40d6875904162e5c5ab923306ae472c8d88799071a0c8c43a8b9e801306c49d440038012002c0018e988013002400181328013006400180d31d3e00e404e801900063a84747800b001204bc0118ea528fa24f449a89890141034e04e8019000604bc00580091d1e3a842c0802306ca3a94a3e89350d7202ce2868bdf0cbe085449540a1a082050a00cc0a10006375c6ed80188143027400180231d1e002c0048e9f01421ae427e851f126e09ec32f80eb1d4e4e645ee86310a6a491a050c0031d3e002c00480230d7e3a94069809d00063a9474784fd001600240118523126a410446193730afe161c0b798311d21027626089b520ca5a6428780030046002c00482c70d7e02847528dd71d4262541c280290cd6027474f84ed093a37bca5984eb0a92454204ed0650c9e008ca3e893d126a2624496809d2f010286832864f0006002c00482c700463a94c9f828d3005016e2ae811280732f7c3a883a6800702840058009002a03a400580090072028412a80030a3e24e4440805b055624aa050c0230016002401c80150006016c4da8f4b09f2147c49c8881126e22ec050827b22ae00b41248cbe81430054001805b136a3d2401180390016002400a800300b626d413d86bf058e021401680b2810b07c47a8400380b600e40058009002a008c35f80850006070416f8ede8007016c90c80230016002401c9895010a028435f81450006) (ReplayFast.packedGroup 6 0xa4405f4093812601b400480031eca0bfc19040938012000c03682c700e23c42036c0091e4601b4001804b2ab600240498f3301423b9cc9c804a8143000c004804b2ab63b9c04e9473006613f449a90412a7224fc45c8053037e01847198e371ebe1824a418259098a34741468107039e0b341418cd518fa6064b8f94c6812701b40498151009600c4c6640938006012caad80091dce51cc49b8935127e22ec82088b9013a000c01984fd2a72012c00480611c6638dc7af80310c12024ca4182591a3a003c08381cb039e0ec41da8374813b002409f406d813a000c025955b00123b9c27e8031287a01b204ec009000601c47d9406d8006012caad80091dce00247af804b09fa002400180310a3224dc48a84910a6a3c4412c91e8809700240008f40808b553c8a385ce8087198c1528240804716340aa400980060024021955b0045010e00480010006383479f84f900963c1c0218f1928fa005449e89351e7226244968053286613147a186a101423b74a6790650aa6193c33196ad0dfa3bcc14689931159010e000804b1e0e000c0568edd005202340be94331e861a84a019943126a004402180452082250403290f303ba520c2c48f3d1de60a34b3f8f290002000c056802928663d0c76e9403126a4104a41829b127e22e47058e0f04fe62cc31b86331296225421b810f039d012e0008003020a02b476e825931fa0d4a011c2552be10026036804b00125044011406d8012012c011818900da64e476c406d8046000c12996250341008e0018071027201b40118001002a032428980031e72309c04bc561013901f60008f06804701f400180011c163b7401484fd286609ec28f80231e8501f60008f1880db000479e405f8a7a15da025c04b0012017c00180ad010a50cc60b95f080bf00540018f49286658947b0404b809600240008003002a3ce40568edd1e7a3c1cc5b8ef31c220b1c39f81208097012c004800304b202c402f8015000602b403e806d2866021604296ee80fb000c7a4943300f9017e000800302ca017c3a295fc810b13dc8b6407d9e5e1d3c7b0406d800602b41bf404b8012012c00080031c22017e163873f00660122025c0011e7a017c025893680bf000c056800128e63b72025c0011e5245643c4908f1de50026036804b002a0024a088f1a8013017c004404b80960022036c003001250cc0258003015a41bc48b8939002a51cc76f404b800650cc01440098096000403680091e8650447924009ac4a142c00184c52a5a193c613856100a61c8c004813900023c64291893d13121b7404e8edc80db00040f680151e36139479c404b800601b400481390096014c28584c5184e1c8ca96855d0ac2196c3ee800300a61c8c09c828302d64ea4228838707ed01b6001800100c201b47a1992d05d501b603680092c4a000c029850b0e4604e40008f29280609fc2628c27126e54b42b090d50cc65ca4c0287bb05923d12036c06d005209fcb7f81ec80970ef4014400980060004082800900a6142c3918190805300040fb40098006000408280151c320642000c01500020024052800328663d32000c003001250cc000400b8a2a06ac1c093ba8003000c014804b0232002c00a800904f6029426380011e96021427c832d28f90006001802900e2002400080151dbe04e402696c1098e3864b7681af235a0ae44c993308097000c0148071002a386409c80090002039476f400b80520072000c07d00020fac004400180fa012c1cc80d3002a13f40488003005201c400486ef006a02dc78d851f04f624dc49a889d117624b40748f4b328605f400780010016046430d80cf0b020e2c2f39721173a136c365871a8017410427e817d012e0a3400486b9002a000c01a800b23223bd4318898d0b1a088c0a4912f063e152c07340e980121ae4c00811930b6033a071d6d91de9012e00a84fd000600a400480a50096467408c40d3800600a4038852700fb002402fd4330005012605884633236059408d81a500fa4a72014c0030012017c10780ad09aa01240018009023a00a402f820f0232149cb0e80cfb16e005477a407f82fa633a014c0290092000c02f80ad001202941078527023201b409f80151dbe13f442b406d802a3caa024d19d0005002e0b181288013000c8ce801500123d2400a800b00123d3a005c01500fe0024001800b015a012427d804b800601c42938f1b1e56638c7a64049802a01fc004800b0006131c05680710a4e3c6c7a6852304f662cc49b863122b253c4a8584db0a6a5b0ca1c8ef48017002408c800325e2002a01ccf1b1e560a5cab1400b8012002c293800300da00a65e08002804762ac298400b801600240f6400b8012002c00a9403126a13540328f4a803310a422c846b03a1002e00480151dbe62dc00a8ef50b3e3d3427d851f126e435440b94391e55002600192f1004600247b5800b0052008c004801900720ecc7b240198016008c014804a8017008c00181390986014c28584b90ac200a40ef800b00324ea400140298052000c011800925e23d7a014c003015a00a40f98023001204e4261805303be01840248f6705d63c4c7b5995909de14d49098643246651f483a95c11dfe05441c78f348093000c011800900924bc478840498052008c004804900ff4bc40014049800602b47b281151dcd00a600184c300a6)))) (q (q (ReplayFast.packedGroup 6 0x3d5400e8f57007200040118f2d2cc23bdc29294b51e8e222c90c804e8073000430b81e11eb644e44728ef68047000470e8e2100463cec8c89203212100a600091811e7600bc30981670076142401484632c7a3d5c8378913123a41044438238805300048c08f3b0c26164c0b38e1d1c423cb40118f5709e21cb48c5802921bd008e0178022802b000477080091d3a00e402580011d3a000400e8f571eaa3b8402896611dee061c2c680150c2e537c7ad8f4728aa48644ad804fabda3cea00ac0011dc2007402896611dee118c0168f550dde080c0278107002a3d6a027c4630e621fa40de804f10d1007600081671c3a3884963872d24620072028c0011e5a00b47aa8ee11eae008c79d910b24323bdc7a381872bb9013e946932e8073000477080091d3a00e4025c8891e3900e6000861302ce513c70e8e210072118c10181ff2f8a06944d2902b2fc900e6000861302ce3a748c08f3b005e164c70e8e211e5a008c7ab84f10e5a462c2ea80298a8a1f6469340238c7209fcb69401d81da3d6a00ac03b28aa08944ae828d110201a41418300801300040388ee104b20c2c00080710162096470e8e211e8e059c08d8191057a0f6c0fc8f551eb605bcbdc40038a12008a000c0030002002405280391ec20054c4a96ee802b00240528001003a012c00a83a50051000e000801d0126005400480a5074a000c02686bf1bea012c2629065299e198c2a989932dae3bfc02798952f163d9a027c0090e120072025c00100c900e60008050803b0214000c01d007213ec000804b009e002405280030a1e309c05680710c3613146ca872b130e419433b86630aa6147c49c8931002a01b402686bf1bea00cc4c9809d1a3a0aec083902d227a22b4ac6805f216a1be40b691cb31223d8a027c001003a13ecb7781188097007401c84fb0002012c027801500da00a2027c51f126e456400a8003023214f4b61812b1de9012e000801d000600e4056807109f61772000c01d0072000c056807100fa13ec00486bf1bea00047088f191e7a146c00a893d126a3ce446c892d098a143c61390650aa6198c0148f3f2d5a207c779828d06ce558c79440298006143c61380090d7e37d404b401d809e00a4001803909f6012c00e84c50a1e000c056801500da0024359874b0062022a00ec003007202b40388029009613ec027801d002a147c7a5893f1172002427886b300624feca5185350c6211543cf861f1e566184071401d800600e405680290096013427d80090d7e37d47008f21003a13142878c2720ca154c33189932dae146cb7d8eee803b000c01c80ad0039013e014804b000600e40568001002a3ce4287800300023c6400a8f39184e384479f807100121afc6fa86b30e9617f479485950b3252241b184390aca3bcc22a8c6b02ee1f4a025c0090e1200e2014c003007202b4038802900121afc6fa82e10a4e332c28786b30e1217f4787948928fa115407e40398096013c01c404b809600e405f80c9002a06fc0148003016e028476f40c980520024772803130a6528a05fc0092c6200540148ede809700a4001804b00e23b5a025c02900121afc6fa80011dae07f40148deb00963b5a049c003015a01c400480a51e2502160148009014a3ba2036d6991c31013e27d8029095d00e601480011db900a6014803909fa01b40494029810a00e4014804f012201940df8003016e0282049c03900a1021601c80092c62019600a8009014a3d3a01cc04f005200e403281bf0122000c05b8085098a1ebc004406580720192045c1bf001252843188455012500e6045804f005206fc0488003016e00e4050c4c50fb60022045c0092c6200e60458029009e005427e80090a3a0eac49e863111b21e7c01c409388ee0cd430f8d74811700a4027809300023c6429181531e7d00a600480030052028402781bf0e5a024404284c52bf2000c12c805300860024142872d098a60bc0454085810a0462050c02900120a141d586310e5a4d32014c02900a3000400480a51e8500a600480010e5a00a403280511e8a58c406e40658002013c708802909fa002435f8df500063cf428f98b7126a3bcc03281211e7d024e04980288117022c04ec003098a014c00486bf1bea00cc4c9930f1a39010e103804281171164153830280a30d7c004404f8116014402785270122002405280031e263c3c78180b728fa0a5c26282f117661cac78a408b8002014402780091e0e00c427e85dd0a3213c449b891530fe124a027c04f000600045eb8104809f002400084fd014a022c027806d1e85013e0018001020a022c12c80b109fa02740188519126e245424885352c32013a04ec08d00023ce479e83e51e7d022e0008003020a002405280910a2e1cb4076800909e21afc6fa831704d23922028c4fd00a2022c04e85dd00f9022e285800300a6131425d86630e46002435f8df50002041405882590e5a022c22b82a7061102760288093ac620022028c0510a4d01b600480a511e901460008003020a0964058908f009f46d40108051009e0004001810500121cb4b1980b10d660a1494f968d24f60a9c3a0404b801213c40008003020a1cb412c963301621afc6fa8285211e4a7c1c1968d054e0a9400d924e80130024001804b2ab63b9c04e80930006027426294330012000c025955b00da0b1c0388c630062) (q (ReplayFast.packedGroup 6 0x11441c3830304e219ac3b7406f80a64bc4097801d098e00cc0a8827f030e135c25c855300fe034c09081150f1205ccc1b4019a5e204bc350801d058e29842848481008e006403781152872136c254406f8eea222c9e54019a5e204bc350801d098e00cc1638a610a1202340a1827f0f965ae411f80d3022a102c062806f0d92054400e8259058e29844bc897f2082459c8b89043018e0a34082873100320c0a037c4c7058e298412c801d011a4bc409781432d72034c3508509047e04540d6931b081609fc17b80c50f96054426392f10066169c364897912fe41048b890712702156c0b78535028e128c1be8265072a19241e283130ff607140378c08830f1f2c26394f11072127a0bac09100c5000e0df8091000505660488026811300b40444131850e4fda093c27f04f9046e67b8c2280bb626418b404380ba010a003c2c7000d03ce2ed81c681a3448422440c782a2049a039c31d0bf1019e014973d023d016e23f8509011a1a840d040498c96153cae4402780060462004c2810c2a00248e0880f2402064a004c4c1006e127c25081f53279000e001807102ea008a001c01d00c600242848049023e01cc231816500060a24938802908fe14f491b89131232410481e892d20e2009c069858118e616b43dd905d07ee04541be81872c3e0722013c027023e00a491b891920e214f4144816508c6050400e86ef211e04542c3985d0e5a016c08285ad0f765a841fb92b726d2361a02dc72d0a160a240b2846329c61f9c30a863f0c8a5a841fb886910da0c94850866d00b5009e08f8029246e24648388913123e14f423f828902ca118c01d8509011a1bbc02784c92eba12b4069872d211e04542c388eb0b5a1bc43dd8d951b4207641fb40038012018c024811f0a12023409786a1000600a423f853d246e18e448988f3267a161c0d24003825e1a84031800900e60594024811f0076050400e8509011a1bbc82e8283022a009c06995b1009e019c08287110c32000c4018b1e80cf13040c38587050600dc07980c70a8e127c26d85330aa61e6a013c01d20ba04542c38283006e1a840b284630282009c033804f0502130408d85350a9e16b48a889550c1a1b143188193071a0fc41388273064a034406d82a700421e9c11b411b850600dc0b2849f09461374900838d04e209cc15282a7004a1892079c1650236480432080f282370594bf3819301e70e341834067805a02340eb975510fe24844a691e70b59009e00e905d022a161c141816508c600b401d8141027e04cc284808d0f761f0cb5083f7020a0e341c38615004e013c0eb887f1116248439894b70ab2019c0c58094804f0c941938283006e05942318281261a1d4c8a8820b0e1e4bb40dd802680e7012408f8141003a050c039811b005214f491b891920e20a140988159211e034c2c095e9197a16b41e087c701e6041426d846f248a54749b38d0703c2074a098d237123241c429e815b022a161c2d7411ba4e201ca04cd041207a02643d0813081e71eec3e380f30e5e0412039c1430092047c09786a10f9609fc0c880370d42050400e808d02360564062908f257e034cad8804f032619040c7923300e5064e26080372fce48cc251411b828609fc3e5815b022a161c2d889550c1a5ca2024c141003a142404686ef0066046c058819308c60594024820301a618642c081cd025e2f04350802908fe49020d0d5792705064e0c982850341069608a908f01a506860c98141003a02c412c872d30b246d20c9c143025e1a843e5827f17820646bff802881272224049418ba90a35fa0bec02d0076092495c407d82fa01f2032c17300c9018e03180e4830b076ca2540c38b3203ba031c0c3030a008c00a818b023e00ec926810d005a0924031418b837e008c05b8015233a05fc0149373068a223c097916709e2062c02784c500a64bbc08396f7039e041421c83770285062e0bf8345025e4dcc44584f1111a248c44888d9122a00c414b90eb01a6164cab1814302d61fc4ac3879e830b030c0c2811f021a0054016817f310d06160618015233a0614396818b09e209a4b1880dd0209062e39684f10282005400e86ef062e03cc95e84e10a2e1f6485c8545256a17b42ff9861022a05cc64f4185a33a00a40198259028200740df818502d6598414181150316013c26280531a3a264c0218117069a1144b038387054e082c138816307ee606426e84e901b61f742e8932b0c3d062e0978509008e41bc9348912830b4674014812f0e9e050a0bfc16f02e644e408a41759112047a061c0e50013002408c40018002030a0b1c00103d1056e000871682af0004b3b4155800266ca0a9c001045d052e00082a2828b0004743414380023cb20a0c0011c3904fe0008e1a827300047ac41338002387a097c0011ead04b60008e5a8253000472e411f80023a7208cc0011e1504560008ef6820b00047ad410380023a2207ec0011d9503b6000901881d300047e440e580023d4a071c001202d034e0008f54819f00047e340c9800239ba05fc001203502860008ecc813b000480e409380023ec2045c0011f9902160008fc480fb00047d6406580023eaa02fc001200901460008ec6809f00047a3404b8002402a01cc0011d9100a60008f3a8047000478e401d8002388200ac0011dc1002600080091dc23a7400a80b50052) (ReplayFast.packedGroup 6 0x4bc0229061004501160238029025e41bc489891f2f62013c281927d008a53ba023c005003a050408f8071016209641134045afa2034a021c59909d5001608c8027014a001201cc599018a4d9c04a4005800a009a01bc14d2d12253cb5e4005825e010c01c803702860014072811f04225c9c45940438072001401b80e50086024c08a8173023e00ec0868249039622dca934043807200dc08f803b021a0924a93887d2082578c35c943901a6136c3134037806e00140729433009e0454281809302e6161c91687d511162234491807e806f00e401b8043025e050c0008439058e024405b87cb05162dec5bf82af1705010e00280e4806f001407294332872167c027998501a500162d38063000a13b401b857d00720b1c04880b9008500de27680370a9605840628fe130c65e9a002c039058e024403180b900ca001402284c900a204142218ba118d6132416380910172014c0bf8b60808b00e403182c7012202e40328005008a041422185930a22011c0bf8b6516be2d9c36c85bf18d62d8c5b0868b06e220045b440478072018c1638091017201940028045020a110c2c98511219a1b6485b8ba3174e17142f885f703861a2c93140458122164c288858f058e02e400188290c220e7448888130ac215740d9833b0842105c20e8045008e1c72002c06500720b1c04880630172001426480672cc217a2033c2c3009d00160b080912746019401c82c700c602e40028105088659840a184770002465a002c5930a22184488d91050009019601c82c70122018c05c85a7008600e4163809100c602e40b091391a3e1ff407f8101053a13245a1810d023d018e03184ed0afa152c2d38091018600e41638091016e010a031c12f286600a40bf804f19f64e02029c1050886176c1638091016e000c0b781b300a60ff42108417083a2074084810f170e2e645d6828f06221e943c08897101501461ce891102020142029c1050886073c45890412702013a028c2c70c22078c48894930366108420e915e808f12c45cd8bb7008e2e82022c5930a22137435b8044808f10e438d4043812206d403e803900062d9430f8829000e20a4048807d036a2d9442d885510c221245b48b6b16be2db43ab8439085e365a01cc023004e00e4097804300a2047a021c12f0072010c2889433009e574432786e4800b14440024043807204bc029927d01a500e601c8091008600a42a59351009e656c06993790afe16340778114808700e408f802902fe0434021818101a600b4c344043823e013c2818cc68073008c07280030272010c01c848d09e6011c069998500a750cc027404784261b5c08a4039808e038c01c805180760612023c00330ae14f405080fd008e050c0a88126808f615c10981368087008c072812f008600a402380d3000604e419f9985009d011e0018139067e013c00181390b16000c09c872704b2131c08286210f8614440238d990fe61da4324869c808f1adc2714043804e00a408f833f0086013c393802d0a22208c8ee4043867e034c0218039330a0142021d5e3111a248cae2804e804f000c09c40058ed616648a398608007056404880630006009c021853d00ca169c023848d00ce00740a08115006603140af89290062066c02780530f9e057c062943907ba510c10380988007000c01380430a7a019408a4003804e010c29e8297091a001400186ef012202dc033801d0282050c019843901060544069806f17122e345c38b4b01aa02ac6348b4108e22e441b78571263602042598b8a8133311c1594095a2ee181c06f406f818a06b4162834705c5011e09780272e16010e023802900864bc408f406582e65b0c9ae9372808f009c014809100c60014021811f0122000c05b8297008e01bc049850900ca222c446888f1246459c03f4093829a045203fc89d22b204540b996c329ee4ccc00684ab009d0196844806526e501f60b9807c80df131c2d3803700a617d41a09221249649644c981df09ae136c26e811721da63ac251819301aa036c1c9881b0f7201bc0a187d70c424fd45c6406f8732054414588e0808f00140488003016e010c08f84c70b4e011c0a194390b3e59e2023c2970dde02441cc8083000210e4149828b01da05147428b7516f606b4118931a808700140018093021a05f4013c00500450066c25865532d500160028019000602440138062800b49c400240278052615c08c400580320244013812f005a04fc099809100c6043401d8509000a4be4c349887022a21fc43e888301a605bc0bd81790b3e45648209167211a60c404a814902860a648bc855b0c061e4c21b853f0a6e18cc9af4019858e006453185090122009c031811f0a7a010c097872d008e050c144801d00b604542c381732d8625340a6903d2a3e026202dc15f0261011e048802700c6054429e8043025e00cc018813f026600741638a6308fe0234248821326de4e3c4898919123a045406985850b06410448f9071024206b42da804f0f92011c2ec94b70ab2194c3288735018221cc1028699255e47c4146834f00de51fa021c5090d424e0c02d8043123215fc08a90710ab650e40a1406f82f623c2021c14d02e660dcb61401982ea047c0148091004e4bc409786a1003a09642638033058e29842848019009e014c68e80431326041c08b8355069a0a9c03781430506))) (q (q (ReplayFast.packedGroup 6 0x464978804d057e4c5c03b8067235a016c04386210db635d2033c81304b501960018063002a00140338003002a018c0028065006a02b4038861b08c22fe40378687244d01be0018063002a0014263806e80cb145407b806500f201be1a58343066e517401a946f01ea5bb2033c1af2dd9019603d80f680c700d4276873680bf0054056802280b7008c2218104802b000c00a404981ca000c0028157012616bc4a68957125a22e408a80d3075a46a40279433023d00ee09c80d30b160412018c0030009009e00180a50009006e35f82c7037e169c3fc8477066a472401d400fa2a20ac43a94005802a00060728001000a003c009c119025e05c409c400f800a0044007800502326364b38814302a202b408f80d30b024e44014850f23fa04f4c0a401182724edc027400f800a02b408c8139023e045404993b70b0e013c9c899530051002606780bf1bc2017a003d6990a1e0a148fe9535302a04ec00d841d036e0cdc07a810122ca533c089866f0e5a1132002c005015e48f40034005a4e202bc1638a61000a118c17a8007032e0bf41c482ad003a5902003c0ad023e0aa49088331025e04e43508008800b02b408f80af05520cc4002819707bd00160ad8157272200a2000c0e50046001409c80110002003c08c800702a6013400987cf040e00741b34013825e024c08a827b0b0e023c35080330026013cbaa84c72491004e00e827b0b0e1a8401981530a1e130c03a92490aa624b4bce809701a5004605d8001000e0464008951702be0e2ca1c8013283a0d8c5a9804f023e4e4c06940118272024c05d8007025e047c08a810d04f600b4124808f0b0e004402781d7225500464d5942502de0a340e588d705a5003e00680078002046400392f100520074019804d0daa0a1c70283670062045404987ea800f046400080630282007408f8029021a14f40179237123224744a39071110e154cb61960d022a013c5a9805a8003008c003814302320544097813900025cb4350897f220245c483880d3004e1e241be97a30229001e0118007001e4bc4014400f800e04640a1815100624e549c780d30b0e04ac08a40078232001c0a1843902a2050408f801d005202ec108804931c222cc8ac864700ca4fbcae440078286047c1089163246d00160728005001e00440038022802301c408f4007827255540c4800680130454027841301a5001e0978115011e161c003804f00825d5443e9156800f04bc13d802902825a6400381a300ce234c86a97f300120412003c587011e04bc350802901a609242828007110a23b40089156800f09ec28780590c1a236416997f3051a001c0cf80a280cf25c489e400f800a003c031c01d0fa1003e09c8071023e301c08a8587005248dc48e8887123622fc46c82871c0a05940118249005a1afc1cc81bf0bf6415c035800f009e04440318105238e1eec3e0806701a664fc14682d70852243c41883f72ed24da419292b704ba33ba033c5db1006186438880dd1b361a3c67340638fce545418f82210c623f92002c005028601c4006812f0272039408f80232e5a25e44bf891f20e2018c02795c501a6423c033406381ca050c011972d12fe41c403180678f120452006c1890051001609c80e5000a01c408f8023009e00b4124800d0052010400e814100ce034c19c95c480cf13bc32395c90082144c33f923325e6193c19c952e80cb191c39595c9315a16f2006c53d2eba034c847811502b631e2002c0e500e2047c0a1800500c6056c08a850f314a15fc2778023028609e4032824912aa25344a888d9207a2204169800d22ad019612482790b5e16c429a916f0c62019446a889f05a60b6414683a1317644f2032c249005a220445e80fa800b008c12482790a1e016401492370a7a246c48c88d920e2001408a92ad211e0a340698cbd05a1001691b891920e2246c45f88d90046092413c802d00e2053c00295e901a664fc14685fb05a2003c06540638a1e0164038819706f607ec17e400d851a00349b5913c80a7220404440478b3201343e6913902c21f3c9b3809f034e081c42940458d7209bc896828b071a0e2c8ea403ba2e63cda013c4390f960f12001c027014a000a002c587029e5d3a001c12f000a014c0388047008a047c099813f0046018c0728065009e423c08a86b9091604142c38503090200ec001827b0492455c930887f10fa0a3c8ac90d50eea247c71a92670d461a94a77853f0a6e5192032c045008e00140298071012202d403180e50046050400e80d709822f7c495865f061a03ac08287c3211e01940a1815b0ff210ecbf18b5a80cb15840a0801d0a220194199819880cb005c00f85212619014e023804500a60b1c19f87270a220014027850300c6039484781150b0e0194231802d00ce21f416e929480cf140c240808d11d61a7cabe406581ca04540a1878903062532031d1810009014e002811d023d014639e97ea808f04bc028800501a6008c038811f0076011c438804e808f034c0288023008e039435c85810a0e050400e804501660adc4bc924704f618c493380e10209011e002814101a6011c022405180a200141638a61008a034c28385810e4e083c08e804f023e155cae2852529be249408a816f12be178c3ff85a122a5014600282c714c2011406980e5008f0e9c027852522160452022c0470052) (ReplayFast.packedGroup 6 0x2b40188515056a1c9c20480470086000ca1b8c028007005401e8031014a0ad43938043008a02b430e82c714c2102428a8047256e0124377811f021a042c0968129010a022c07487c31a66360c0018229045a339433d8dc0808b005428a80450f52017a024c11f069e04440918bf106a22f9a021c015058e29840188727056a102428a8047014a00f430e80ad008600f40824043a59e1b0402894090f521594a6487f30ee62fe201ec015058e29840058049007a00c430d8515014a0ad43948409008e01340318057210a460c40a902b00860c0c3ca805510da15a48498dc31b6615b46d44057802a094402b82b880c7005428a880d00bf1adc38c4055802a14544ca865f0f2a1a543ae886c809b00f4b0e8030807b012401e835f007f004c00a403d802a166406680150092002c056811f005200bc08c80d3007a4cb4027403d802a02b400582c714c21ca415a84090a2a011c02480290232047c08680a5025e04cc09f86ef00b244f414e816f0aca1cf43a6864d0c7241bc48c891d22ce221c0e7944b00d60d6401f803d000634d2024c015015e065c23791930002057430b81fe808f005419b8343034e026a021c01523a6026a01cc06d276e040a01ad20f0029005e3848014801700542cf81ab0a2600340218039002e016402a8001056a029400580a70ace405402380350e4e01342f7881300a25e6483982f30cf20122026c7190e2a137433784a4808f0054021803900aa0164006859f0002002c2b3851303560ad40539015014a008400b8727008e127c25184dd262e445c886818d0cda014413782f300934b3c0824047802a010c000859f014a13cc21f4043acb6005201cc0150b8e0ad40184035802a02b402c84c8803f0afc96e8043014e008402a94392d4d003600a8049003e00342898035008e164c30990ef286213b43d888210686446400b80590ace405425285cf073e191c62f4035801a00c402490ef005200e401a804c8073012400f800d00b253a488c8189104213c401c4035803e003428980af2712490c01a404d8e120622024c00d16aa00c200fc14103461854bac800d0a26012401885932502019400f804d02ce4bea026c0f906d6429a00fc0650a26068c00680312ff6017c381804d051606240a18593250218548a280632072597400f978304d650c401440638062018c1cd40658a26068c00680312ff6017c381804d0516050c2c992810c2a4514024975908da211c42582fb214e4e242b080f903d6065442c9039243a0e8a031c1630796079406c85cd10b1017e0d1800d006201240b487e908ce5254ac480db2c720fec1fa8261227901362238668809318540d193f9008f00c4006c00d2222015402b8021002e007c9d881a30a26011c26d84ef2d4644848aa8be90516148485340478a261b643af800d2222008400b801d0282166c2749201094a48cc32c862e801b02949d8800c808b1da43f94043857e4b74053802100aa508ca2d81b6806b20840d880348033006403840398a260fa201ac423014d00660568014801f047c00a800f028606fc00c80a52ab600a4002854b01ca04bc05680232dda05bc01a9517007200de08a8037020900d60df800f0286047c00c8015009a0294aad8029003a00142a7854b00661b5429a8049006a50e201cd6c5002900d600a82bf014a001429a80ad009204940224019802a013401980050062152c014801d2ab60a1c052803109e215142a686d525aa08ec00c821d0c3d006627886d500321fc40b594890ba9003e01c811f006a005401880a52ab600a40a980050a6a02b41cc854f0a8e0a2ca3082bf12f6003c1ca8048806b00c40df80430c42204c00a8047006a21544b44035814a00540568399051600d440981bf000a04ac0b6811b20fa4872023c81310c225a2021c031002a0294056812b073206fc8e58035051605b46154039823e005402680ad000a0e640df80350a9600cc2a6854500521b54aad84f100be10e400e92d50476034c02381490296166434c80432272143c9a1804f0aae018c30f8039241a341201cc039119d018e68a80391af5011e00a81bf000a152c014955b015a13c42a2854d009a00cc36a801d25aa08ec0698399008e143c27580430b7616dc08a8c4f02ee0f2417c8c0a808f0054002854b0052556c27885450a9a013401986d5003a4b5411d80d3009e6214023811480b7013436a850f2d3254b432d8706806b09e4011402b8e12009a012c6b9194d001600a8005014a556c03240038006548a002c003000a00540568071023200940158161022900ae09c805f0056050c01a805b11625b64069405b925a00d40698015075a5e7402785530a1e309a01ac035002a1c24aad80288057000c02d8025806a00a40018005002a02b40388119002a556c056807100c600ac05e8709004a0074069811500ce40f4458806f02865b6402f406f8d660a1ca58807280cf05dc2c686b3264604d40aa837d1b7d00ae00e8003002a0194aad8033000a1c24359804d0056081c05680e708661b54b79807123720d34ac6939d30c6174c22a861e80cb00d401440638006005402680330daa5bcc01a87cf018a10cc002859926ce018caad80c92631018e2cc97db0cfa4c0c194405b82d6001201ac06500c600d4263849f0946135c26e8003000a131c00a80ad00e2517401a801d089e)) (q (ReplayFast.packedGroup 5 0x4c0088001002a006a008c017004e04bc072801f0232003c030801d0056004435c802104de00d444d803d02de00da00bc017003e04640078061232243a400e82490d021a245b94017803e00a40168119008e003c0178017265a034a023c0270059011601880a5008700b4014401f8012003406980190412047a00ac01f002901060368014807f016c00a403db1d20052000c00104b500ee4da801480732d4c00a4035802a00045a8402d802a00040c4402ba5ba0052012d13d0029008e4d58014803b000405d40138a2a0052008c2bf0029002e0ce80148013000401140078a1e0052001c0590029000600a8003000e0004056811f022a002409c8013001a034c2c68731020a002cb39804e8017005400380092422004a004c72700070054004800b00060ad428a80ad023e0464086804f003a0b1c530800122a6009401693930042477406996c10152220c21a816f22ce073c0e584292fe20552005c0150012013c056811f0082000408a801d058e298400680af01a61634ae28927110e0aa40688139006259cc016810508de185c184824304ae094403490e70401002600a8007006a02bc00982b5227a046400080ad023e0434004800b3056187c601400b802a00d4057800701e2004a004c015006a02bc08c8007025e05c4414803b002a000401a80af000e004c15a913d0bb6002419b9324801300540038013056a44f400082e900b20b1c530829d2c8a197c2534007802a000408a8007001a034c2c680a5027202b408f8009009e002c39796730209002e00a824d000d002600a9211000f005405282c700060004530800700560052001c0110029000600a82c714c200042158031002a2fac000c00300021cb401f4001802a000c0008039007a002c30f800901e6004a01cc015007a010c04e4001802a01642878003000200e45a994cf097e19bcc27803e80730054000803d001600e439698d7034e1594942873d0e92012cc1987f4807300541548015001643842878003007200041638a61008e44f42b29285035240ac0248663115a0134022804a809b0054000850f000600e402e40458e921cf401e87f5008a5392024c015000600e41638a610a1e011c89e81a920561d3439e80010b324194260804900961b44326404b807a002c30f979e80931cf4000803d0016187c0018039058e298434a879706e60c0cbcf874d077601163a4873d0fea0f646674003802a002c15a87270a2a000401e800309ba1c64851932e800700541b08001801600540018000807300e400a4003802a000c3938969007a428c02282f332e50116068801480874edc0254003802a00f430e82c714c2) (ReplayFast.packedGroup 3 0x1009e0504004800f005200b4003800100821acc2fe8003291200e448140038012000c0078029005a001c2fe8363000a00740114009801e0112001c003014a00b401d8028800700c490c804302ce006408f800d0006001c00981b90146002400b800b004a0a3400a8010802f13c494285650d9e14ba00ac007000201043a585fd0286522413c843b2fce0b548e888d311aa153445d80528027486400680dd002500160528031000a00cc262854d0a8a00fa009c141002302940188167000201049188104801f00ec90c80308003002400b8031002e009c09780e5003e04640078061003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44434 : (runProg 6 (evenMask 217) (s44434,get4 s44434 0) p44434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h36 h38 h44 h48 h56 h70 h74 h82 h85 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s44434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3214,Z7761,(R u1 Z3 1)⟩,⟨Z828,Z4076,Z828,Z828⟩,⟨(R u27 Z1558 27),(R Z5037 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,(R (R Z6056 u6 6) u70 70),Z2427,Z2427⟩⟩,⟨⟨Z188,Z3353,Z188,Z188⟩,⟨(R (R Z1119 u6 6) u21 21),Z4360,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5204 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2685 116),Z6565,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3599,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1248,Z4628,Z1248,Z1248⟩,⟨(R u37 Z1970 37),Z5452,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2831 u56 56),(R (R Z6931 u6 6) u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,⟨(R Z1469 u21 21),(R (R Z4809 u8 8) u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2278 37),(R Z5735 u48 48),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7129 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3259,Z7846,(R u65 Z26 65)⟩,⟨(R u18 Z907 18),Z4160,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u91 Z1596 91),Z5085,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z6072 u6 6) u70 70) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z347 u69 69),Z3446,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1173,(R Z4444 u48 48),Z1173,Z1173⟩,⟨Z1761,(R Z5295 u48 48),Z1761,Z1761⟩,⟨(R u37 Z2703 37),(R (R Z6726 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z608,Z3644,Z608,Z608⟩,⟨(R u18 Z1322 18),(R Z4672 u48 48),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z5504 u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2887,(R (R Z6977 u6 6) u70 70),Z2887,Z2887⟩⟩,⟨⟨Z758,Z3862,Z758,Z758⟩,⟨Z1504,(R (R Z4849 u8 8) u36 36),Z1504,Z1504⟩,⟨(R u101 Z2320 101),(R (R Z5785 u36 36) u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3116 57),Z7347,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3294,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z4248,Z985,Z985⟩,⟨Z1624,Z5124,Z1624,Z1624⟩,⟨(R u116 Z2570 116),(R (R Z6096 u6 6) u70 70),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3496,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1193,(R Z4515 u36 36),Z1193,Z1193⟩,⟨(R u116 Z1847 116),Z5350,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2758,Z6823,Z2758,Z2758⟩⟩,⟨⟨(R Z666 u69 69),Z3697,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1387 91),(R Z4737 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2131 44),(R Z5601 u48 48),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2935 121),(R (R Z6998 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z778,Z3888,Z778,Z778⟩,⟨Z1520,(R (R Z4883 u8 8) u48 48),Z1520,Z1520⟩,⟨Z2367,(R Z5845 u48 48),Z2367,Z2367⟩,⟨Z3170,Z7451,Z3170,Z3170⟩⟩⟩,⟨⟨⟨Z141,Z3310,Z141,Z141⟩,⟨(R u85 Z1070 85),Z4301,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1645,Z5169,Z1645,Z1645⟩,⟨(R u116 Z2627 116),Z6456,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u74 Z507 74),Z3566,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1232,(R (R Z4563 u36 36) u48 48),Z1232,Z1232⟩,⟨(R u101 Z1895 101),(R (R Z5399 u48 48) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2799,(R (R (R Z6893 u6 6) u70 70) u104 104),Z2799,Z2799⟩⟩,⟨⟨(R u74 Z704 74),Z3756,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1403 27),(R (R Z4774 u8 8) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2214,(R Z5676 u56 56),Z2214,Z2214⟩,⟨(R u57 Z2952 57),(R (R Z7025 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z812,(R (R Z4011 u8 8) u36 36),Z812,Z812⟩,⟨Z1539,(R Z4959 u48 48),Z1539,Z1539⟩,⟨Z2401,(R Z6000 u104 104),Z2401,Z2401⟩,⟨Z3196,(R Z7661 u104 104),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3234,(R Z7774 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z872 65),Z4100,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1565 27),(R Z5052 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,(R (R Z6060 u6 6) u70 70),Z2431,Z2431⟩⟩,⟨⟨Z192,Z3382,Z192,Z192⟩,⟨Z1136,(R Z4384 u36 36),Z1136,Z1136⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5240 u48 48),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2689 116),(R Z6624 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u44 Z572 44),Z3614,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1252,Z4644,Z1252,Z1252⟩,⟨(R u37 Z1974 37),(R Z5460 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2840,(R (R Z6937 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z740,Z3824,Z740,Z740⟩,⟨Z1476,(R Z4817 u8 8),Z1476,Z1476⟩,⟨(R u37 Z2287 37),(R Z5748 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7136,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3264,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4180,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1606,(R Z5092 u36 36),Z1606,Z1606⟩,⟨(R u121 Z2516 121),(R (R Z6080 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z352 u69 69),Z3458,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1177 85),Z4464,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1786 u36 36),(R Z5309 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2714 37),Z6732,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z622,Z3661,Z622,Z622⟩,⟨(R Z1355 u82 82),Z4688,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2086,Z5526,Z2086,Z2086⟩,⟨Z2894,(R (R Z6982 u6 6) u70 70),Z2894,Z2894⟩⟩,⟨⟨Z764,Z3873,Z764,Z764⟩,⟨Z1508,(R Z4856 u8 8),Z1508,Z1508⟩,⟨Z2336,(R (R Z5798 u48 48) u56 56),Z2336,Z2336⟩,⟨(R u121 Z3132 121),Z7360,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3298,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z1001 18),Z4264,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1629,(R Z5134 u56 56),Z1629,Z1629⟩,⟨(R u116 Z2581 116),(R (R Z6100 u6 6) u70 70),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3538,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,(R Z4528 u48 48),Z1202,Z1202⟩,⟨(R (R Z1866 u104 104) u108 108),Z5360,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6857 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z671,Z3727,Z671,Z671⟩,⟨(R u91 Z1391 91),(R Z4753 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2160,(R Z5616 u36 36),Z2160,Z2160⟩,⟨(R u121 Z2940 121),(R (R Z7003 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z3946 u48 48),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1527,(R (R Z4888 u8 8) u48 48),Z1527,Z1527⟩,⟨Z2371,(R Z5850 u48 48),Z2371,Z2371⟩,⟨Z3177,(R Z7465 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3314,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1081 85),Z4312,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1649,(R Z5175 u48 48),Z1649,Z1649⟩,⟨Z2646,Z6496,Z2646,Z2646⟩⟩,⟨⟨(R u74 Z511 74),Z3574,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1236,(R (R Z4573 u36 36) u56 56),Z1236,Z1236⟩,⟨(R u101 Z1901 101),(R Z5404 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,(R (R Z6899 u6 6) u70 70),Z2803,Z2803⟩⟩,⟨⟨Z713,Z3780,Z713,Z713⟩,⟨(R u91 Z1422 91),(R Z4781 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2221 u108 108),(R Z5690 u48 48),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7030 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z816,(R (R Z4021 u8 8) u48 48),Z816,Z816⟩,⟨Z1543,Z4989,Z1543,Z1543⟩,⟨(R Z2407 u48 48),(R (R Z6031 u6 6) u70 70),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3200,Z7680,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3241,Z7788,(R u1 Z11 1)⟩,⟨(R u18 Z892 18),Z4120,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u27 Z1572 27),Z5070,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2464,(R (R Z6064 u6 6) u70 70),Z2464,Z2464⟩⟩,⟨⟨Z300,Z3388,Z300,Z300⟩,⟨Z1155,Z4404,Z1155,Z1155⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5261 u48 48),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 Z2693 116),(R (R Z6715 u6 6) u70 70),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u44 Z585 44),Z3620,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4657 u48 48) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1998 101),(R Z5472 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2852,(R (R Z6943 u6 6) u70 70),Z2852,Z2852⟩⟩,⟨⟨Z747,Z3835,Z747,Z747⟩,⟨(R u85 Z1487 85),(R Z4823 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2296 37),(R (R Z5761 u36 36) u48 48),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3074 u52 52),Z7144,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3277,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u91 Z967 91),Z4212,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1615,Z5100,Z1615,Z1615⟩,⟨Z2541,(R (R Z6084 u6 6) u70 70),Z2541,Z2541⟩⟩,⟨⟨Z396,Z3469,Z396,Z396⟩,⟨Z1182,Z4484,Z1182,Z1182⟩,⟨Z1799,(R Z5317 u36 36),Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z6773,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z642,Z3668,Z642,Z642⟩,⟨(R u91 Z1378 91),Z4704,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2106 121),(R Z5567 u48 48),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2903 116),(R (R Z6987 u6 6) u70 70),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z770,Z3879,Z770,Z770⟩,⟨Z1512,(R (R (R Z4861 u8 8) u36 36) u48 48),Z1512,Z1512⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z5813 u56 56),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z3142 121),(R Z7426 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3302,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1022 116),Z4272,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1634,(R Z5144 u56 56),Z1634,Z1634⟩,⟨Z2606,Z6309,Z2606,Z2606⟩⟩,⟨⟨(R u74 Z495 74),Z3545,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1222 u8 8),(R Z4539 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1882 37),Z5371,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2784,Z6881,Z2784,Z2784⟩⟩,⟨⟨Z687,Z3745,Z687,Z687⟩,⟨(R u27 Z1395 27),(R Z4757 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2164 u108 108),(R Z5636 u48 48),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z7008 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z3984 u8 8),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1531,(R (R Z4900 u8 8) u56 56),Z1531,Z1531⟩,⟨Z2377,(R Z5870 u56 56),Z2377,Z2377⟩,⟨Z3183,Z7487,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z175,Z3319,Z175,Z175⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4328,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1653,Z5182,Z1653,Z1653⟩,⟨(R u116 Z2677 116),Z6548,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u27 Z529 27),Z3579,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1240,(R Z4584 u36 36),Z1240,Z1240⟩,⟨(R u101 Z1939 101),Z5417,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2817,(R (R Z6921 u6 6) u70 70),Z2817,Z2817⟩⟩,⟨⟨Z725,Z3787,Z725,Z725⟩,⟨(R u91 Z1426 91),(R (R Z4792 u8 8) u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2233 44),(R Z5703 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),Z7057,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z820,(R (R Z4033 u8 8) u56 56),Z820,Z820⟩,⟨Z1547,(R Z5005 u48 48),Z1547,Z1547⟩,⟨Z2415,(R (R Z6040 u6 6) u70 70),Z2415,Z2415⟩,⟨Z3204,Z7702,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3251,(R Z7809 u104 104),(R u65 Z21 65)⟩,⟨(R u18 Z901 18),Z4144,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u91 Z1586 91),Z5077,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6068 u6 6) u70 70),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z326,Z3437,Z326,Z326⟩,⟨Z1167,Z4416,Z1167,Z1167⟩,⟨Z1752,(R Z5281 u56 56),Z1752,Z1752⟩,⟨(R u116 Z2697 116),(R (R Z6721 u6 6) u70 70),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z596,Z3637,Z596,Z596⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4665 u48 48),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z5490 u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2856,(R (R Z6972 u6 6) u70 70),Z2856,Z2856⟩⟩,⟨⟨Z753,Z3858,Z753,Z753⟩,⟨Z1500,(R Z4838 u8 8),Z1500,Z1500⟩,⟨(R u101 Z2311 101),(R (R Z5772 u36 36) u48 48),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,Z7164,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3290 u48 48) u56 56),Z88,Z88⟩,⟨(R u91 Z977 91),(R Z4237 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1620,Z5116,Z1620,Z1620⟩,⟨(R u18 Z2560 18),(R (R Z6092 u6 6) u70 70),(R u18 Z2560 18),(R u18 Z2560 18)⟩⟩,⟨⟨(R Z404 u104 104),Z3475,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1187 85),(R Z4500 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1813,Z5341,Z1813,Z1813⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6784,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z648,Z3691,Z648,Z648⟩,⟨(R u91 Z1382 91),Z4724,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2119 44),(R Z5591 u48 48),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2931 121),(R (R Z6992 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z774,Z3883,Z774,Z774⟩,⟨Z1516,(R (R Z4869 u8 8) u48 48),Z1516,Z1516⟩,⟨Z2359,Z5829,Z2359,Z2359⟩,⟨Z3155,(R Z7445 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3306,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1034 116),(R Z4288 u48 48),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1641,(R Z5155 u36 36),Z1641,Z1641⟩,⟨(R u116 Z2621 116),Z6316,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u74 Z500 74),Z3550,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4552,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1890 101),(R Z5379 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2794,(R (R Z6889 u6 6) u70 70),Z2794,Z2794⟩⟩,⟨⟨(R u74 Z698 74),Z3750,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1399 27),(R Z4765 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2179 44),(R Z5659 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2948 57),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z808,(R Z4000 u8 8),Z808,Z808⟩,⟨Z1535,(R Z4914 u48 48),Z1535,Z1535⟩,⟨Z2381,(R (R Z5955 u6 6) u70 70),Z2381,Z2381⟩,⟨Z3192,Z7646,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z184,Z3339,Z184,Z184⟩,⟨(R u18 Z1106 18),Z4352,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1657,Z5190,Z1657,Z1657⟩,⟨(R u116 Z2681 116),Z6558,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3593,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1244,Z4612,Z1244,Z1244⟩,⟨(R u37 Z1960 37),(R Z5439 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2826,(R (R Z6926 u6 6) u70 70),Z2826,Z2826⟩⟩,⟨⟨Z729,Z3810,Z729,Z729⟩,⟨(R u91 Z1430 91),(R Z4801 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u44 Z2246 44) u48 48),(R Z5716 u36 36),(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,⟨(R u121 Z2981 121),(R Z7074 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z824,(R Z4044 u8 8),Z824,Z824⟩,⟨Z1551,(R Z5022 u48 48),Z1551,Z1551⟩,⟨Z2421,(R (R Z6044 u6 6) u70 70),Z2421,Z2421⟩,⟨Z3208,(R Z7742 u104 104),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3219,Z7768,(R u1 Z4 1)⟩,⟨Z829,Z4080,Z829,Z829⟩,⟨(R u27 Z1559 27),(R (R Z5038 u48 48) u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2428,(R (R Z6057 u6 6) u70 70),Z2428,Z2428⟩⟩,⟨⟨Z189,Z3355,Z189,Z189⟩,⟨(R u85 Z1123 85),Z4364,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5218 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2686 116),Z6596,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3602,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1249,(R Z4633 u56 56),Z1249,Z1249⟩,⟨(R u37 Z1971 37),(R Z5454 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2834,(R (R Z6934 u6 6) u70 70),Z2834,Z2834⟩⟩,⟨⟨Z737,Z3817,Z737,Z737⟩,⟨Z1470,(R Z4811 u8 8),Z1470,Z1470⟩,⟨(R u37 Z2281 37),(R Z5736 u48 48),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7131,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3260,Z7847,(R u65 Z27 65)⟩,⟨(R u18 Z908 18),(R Z4164 u48 48),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u91 Z1597 91),Z5089,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),(R (R Z6077 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z348 u69 69),Z3451,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1174 u21 21),Z4448,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1762,(R Z5296 u48 48),Z1762,Z1762⟩,⟨(R u37 Z2706 37),(R (R Z6728 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z616 u108 108),Z3645,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1330 u10 10),Z4676,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z5505 u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2889,(R (R Z6979 u6 6) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z759,Z3864,Z759,Z759⟩,⟨Z1505,(R (R Z4852 u8 8) u48 48),Z1505,Z1505⟩,⟨(R u101 Z2322 101),(R Z5789 u48 48),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3117 57),Z7351,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3295,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z4252,Z989,Z989⟩,⟨Z1626,Z5127,Z1626,Z1626⟩,⟨Z2573,(R (R Z6097 u6 6) u70 70),Z2573,Z2573⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3508,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1194,(R Z4516 u36 36),Z1194,Z1194⟩,⟨Z1848,Z5352,Z1848,Z1848⟩,⟨Z2771,Z6829,Z2771,Z2771⟩⟩,⟨⟨(R Z668 u69 69),Z3701,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1388 91),(R (R Z4741 u8 8) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2148,(R Z5604 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2936 121),(R (R Z6999 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z780,Z3891,Z780,Z780⟩,⟨Z1521,(R (R (R Z4885 u8 8) u48 48) u56 56),Z1521,Z1521⟩,⟨Z2368,(R (R Z5847 u48 48) u56 56),Z2368,Z2368⟩,⟨Z3172,Z7455,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3311,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1072 85),Z4303,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1646,(R Z5172 u48 48),Z1646,Z1646⟩,⟨(R u116 Z2630 116),(R Z6462 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u74 Z508 74),Z3569,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1233,(R (R Z4564 u36 36) u48 48),Z1233,Z1233⟩,⟨(R u101 Z1896 101),(R Z5400 u48 48),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2800,(R (R Z6895 u6 6) u70 70),Z2800,Z2800⟩⟩,⟨⟨Z707,Z3757,Z707,Z707⟩,⟨(R u27 Z1404 27),(R Z4775 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2217 u108 108),(R Z5680 u48 48),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7026 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z813,(R (R Z4012 u8 8) u36 36),Z813,Z813⟩,⟨Z1540,(R Z4962 u56 56),Z1540,Z1540⟩,⟨(R Z2403 u48 48),Z6022,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3197,(R Z7665 u104 104),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3237,(R Z7775 u104 104),(R u1 Z8 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4108 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1566 27),(R Z5066 u48 48),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,(R (R Z6061 u6 6) u70 70),Z2432,Z2432⟩⟩,⟨⟨Z193,Z3384,Z193,Z193⟩,⟨(R (R Z1147 u70 70) u82 82),(R Z4395 u48 48),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5251 u48 48),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2690 116),(R Z6626 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u44 Z574 44),Z3615,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1253,Z4648,Z1253,Z1253⟩,⟨(R u101 Z1995 101),Z5462,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2841,(R (R (R Z6938 u6 6) u70 70) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z742,Z3825,Z742,Z742⟩,⟨(R u85 Z1481 85),(R Z4818 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2290 37),(R Z5749 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7140,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3265,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z945 27),Z4184,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1608,(R Z5095 u48 48),Z1608,Z1608⟩,⟨(R u121 Z2523 121),(R (R Z6081 u6 6) u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z384,Z3460,Z384,Z384⟩,⟨(R u85 Z1178 85),Z4468,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1787 u36 36),Z5314,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2722 u21 21),Z6733,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z631,Z3663,Z631,Z631⟩,⟨(R u27 Z1363 27),Z4692,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2093 121),Z5527,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2896 116),(R (R Z6983 u6 6) u70 70),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z765,Z3874,Z765,Z765⟩,⟨Z1509,(R Z4857 u8 8),Z1509,Z1509⟩,⟨Z2348,(R Z5799 u48 48),Z2348,Z2348⟩,⟨(R u121 Z3136 121),(R Z7362 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3299,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1003 18),Z4268,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1630,Z5135,Z1630,Z1630⟩,⟨Z2584,Z6112,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z450 65),Z3539,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1203,Z4532,Z1203,Z1203⟩,⟨(R u37 Z1879 37),Z5362,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R Z6860 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z674,Z3729,Z674,Z674⟩,⟨(R u91 Z1392 91),(R Z4754 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u74 Z2161 74),(R Z5633 u48 48),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2941 121),(R (R Z7004 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z3958 u56 56),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1528,(R (R Z4890 u8 8) u56 56),Z1528,Z1528⟩,⟨Z2372,(R Z5851 u48 48),Z2372,Z2372⟩,⟨Z3178,(R Z7466 u104 104),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3315,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1083 85),Z4316,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1650,(R Z5176 u48 48),Z1650,Z1650⟩,⟨(R u116 Z2674 116),Z6536,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z512,Z3575,Z512,Z512⟩,⟨Z1237,(R (R Z4575 u36 36) u56 56),Z1237,Z1237⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5413 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2804,(R (R Z6900 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z716 74),Z3783,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1423 91),(R Z4782 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2222,(R Z5691 u48 48),Z2222,Z2222⟩,⟨(R u121 Z2974 121),(R (R Z7034 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z817,(R (R Z4024 u8 8) u48 48),Z817,Z817⟩,⟨Z1544,(R Z4992 u36 36),Z1544,Z1544⟩,⟨Z2411,(R (R Z6032 u6 6) u70 70),Z2411,Z2411⟩,⟨Z3201,Z7691,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3245,Z7789,(R u1 Z16 1)⟩,⟨(R u18 Z894 18),Z4124,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1580 91),Z5072,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,(R (R Z6065 u6 6) u70 70),Z2465,Z2465⟩⟩,⟨⟨(R Z322 u8 8),Z3390,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1156,(R Z4407 u56 56),Z1156,Z1156⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5264 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2694 116),(R (R Z6716 u6 6) u70 70),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z586 u10 10),Z3632,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4659 u48 48) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1999 101),(R Z5474 u48 48),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2853,(R (R Z6944 u6 6) u70 70),Z2853,Z2853⟩⟩,⟨⟨Z749,Z3837,Z749,Z749⟩,⟨(R u85 Z1488 85),(R Z4826 u8 8),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2304 101),(R (R Z5764 u36 36) u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u116 Z3089 116),(R Z7149 u104 104),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z3285 u48 48) u56 56),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z970 91),(R Z4216 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1616,Z5101,Z1616,Z1616⟩,⟨(R u18 Z2548 18),(R (R Z6089 u6 6) u70 70),(R u18 Z2548 18),(R u18 Z2548 18)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3470,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1183,(R Z4488 u48 48),Z1183,Z1183⟩,⟨Z1800,Z5328,Z1800,Z1800⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6774,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z643,Z3670,Z643,Z643⟩,⟨(R u91 Z1379 91),(R Z4712 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2112,(R Z5570 u48 48),Z2112,Z2112⟩,⟨(R Z2909 u104 104),(R (R Z6989 u6 6) u70 70),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z771,Z3880,Z771,Z771⟩,⟨Z1513,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1513,Z1513⟩,⟨(R Z2354 u38 38),(R (R Z5819 u48 48) u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3143 121),Z7431,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3303,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1025 116),(R Z4276 u36 36),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1635,(R (R Z5150 u36 36) u48 48),Z1635,Z1635⟩,⟨Z2613,Z6310,Z2613,Z2613⟩⟩,⟨⟨(R u74 Z497 74),Z3546,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4540 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1885 37),Z5372,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,Z6882,Z2788,Z2788⟩⟩,⟨⟨(R Z694 u10 10),Z3746,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1396 27),(R (R Z4758 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2170,(R Z5639 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R (R (R Z7010 u6 6) u70 70) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z804,(R Z3988 u8 8),Z804,Z804⟩,⟨Z1532,(R Z4901 u8 8),Z1532,Z1532⟩,⟨Z2378,(R Z5871 u56 56),Z2378,Z2378⟩,⟨Z3186,Z7633,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z176,Z3327,Z176,Z176⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4332 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1654,(R Z5187 u56 56),Z1654,Z1654⟩,⟨(R u116 Z2678 116),Z6549,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3586,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1241,(R Z4588 u36 36),Z1241,Z1241⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z5424 u48 48),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2819,(R (R Z6922 u6 6) u70 70),Z2819,Z2819⟩⟩,⟨⟨Z726,Z3789,Z726,Z726⟩,⟨(R u91 Z1427 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2239 44),Z5705,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),Z7058,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z821,(R (R Z4035 u8 8) u56 56),Z821,Z821⟩,⟨Z1548,(R (R Z5014 u36 36) u48 48),Z1548,Z1548⟩,⟨Z2416,(R (R Z6041 u6 6) u70 70),Z2416,Z2416⟩,⟨Z3205,(R Z7733 u104 104),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3253,(R Z7810 u104 104),(R u65 Z22 65)⟩,⟨(R u18 Z904 18),Z4148,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u91 Z1590 91),(R Z5081 u48 48),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z6069 u6 6) u70 70) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z331,Z3441,Z331,Z331⟩,⟨Z1168,Z4424,Z1168,Z1168⟩,⟨Z1755,(R Z5285 u48 48),Z1755,Z1755⟩,⟨(R u116 Z2698 116),(R (R Z6722 u6 6) u70 70),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u74 Z602 74),Z3639,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4667 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z5491 u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2857,(R (R Z6973 u6 6) u70 70),Z2857,Z2857⟩⟩,⟨⟨Z754,Z3859,Z754,Z754⟩,⟨Z1501,(R (R Z4839 u8 8) u36 36),Z1501,Z1501⟩,⟨(R u101 Z2313 101),(R (R Z5773 u36 36) u48 48),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z7165,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3291,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),(R Z4239 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1621,(R Z5117 u36 36),Z1621,Z1621⟩,⟨(R u18 Z2561 18),(R (R Z6093 u6 6) u70 70),(R u18 Z2561 18),(R u18 Z2561 18)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3489,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u85 Z1188 85),Z4504,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1814,(R Z5342 u36 36),Z1814,Z1814⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6787,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z656,Z3692,Z656,Z656⟩,⟨(R u91 Z1383 91),Z4728,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2122,(R Z5594 u56 56),Z2122,Z2122⟩,⟨(R u121 Z2932 121),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z775,Z3884,Z775,Z775⟩,⟨Z1517,(R (R Z4872 u8 8) u56 56),Z1517,Z1517⟩,⟨Z2362,(R Z5832 u56 56),Z2362,Z2362⟩,⟨Z3158,Z7447,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3307,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1035 116),Z4292,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1642,(R Z5156 u36 36),Z1642,Z1642⟩,⟨(R u116 Z2623 116),(R Z6317 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3551,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1229,(R Z4556 u36 36),Z1229,Z1229⟩,⟨(R u101 Z1891 101),(R Z5383 u48 48),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2795,(R (R Z6890 u6 6) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z700,Z3752,Z700,Z700⟩,⟨(R u27 Z1400 27),(R Z4766 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2196,Z5661,Z2196,Z2196⟩,⟨(R u57 Z2949 57),(R (R (R Z7015 u6 6) u70 70) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z809,(R Z4004 u8 8),Z809,Z809⟩,⟨Z1536,(R Z4917 u56 56),Z1536,Z1536⟩,⟨Z2382,(R (R Z5956 u6 6) u70 70),Z2382,Z2382⟩,⟨Z3193,Z7649,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z185,Z3341,Z185,Z185⟩,⟨(R u18 Z1108 18),(R Z4353 u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1658,Z5196,Z1658,Z1658⟩,⟨(R u116 Z2682 116),Z6560,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3594,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1245,Z4616,Z1245,Z1245⟩,⟨(R u37 Z1961 37),Z5441,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2827 u56 56),(R (R Z6927 u6 6) u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z732,Z3811,Z732,Z732⟩,⟨Z1446,(R Z4802 u8 8),Z1446,Z1446⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R Z5725 u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u121 Z2982 121),Z7112,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z825,(R Z4048 u8 8),Z825,Z825⟩,⟨Z1552,(R Z5029 u48 48),Z1552,Z1552⟩,⟨Z2424,(R (R Z6053 u6 6) u70 70),Z2424,Z2424⟩,⟨Z3209,(R Z7743 u104 104),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3231,(R Z7771 u104 104),(R u1 Z5 1)⟩,⟨Z830,(R Z4084 u36 36),Z830,Z830⟩,⟨(R u27 Z1560 27),(R Z5039 u48 48),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,(R (R Z6058 u6 6) u70 70),Z2429,Z2429⟩⟩,⟨⟨Z190,Z3357,Z190,Z190⟩,⟨(R u85 Z1125 85),Z4368,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5228 u48 48),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2687 116),(R Z6618 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z560,Z3604,Z560,Z560⟩,⟨Z1250,(R Z4636 u56 56),Z1250,Z1250⟩,⟨(R u37 Z1972 37),Z5456,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2837,(R (R Z6935 u6 6) u70 70),Z2837,Z2837⟩⟩,⟨⟨Z738,Z3818,Z738,Z738⟩,⟨(R Z1473 u21 21),(R Z4812 u8 8),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2284 37),(R Z5737 u48 48),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7132,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3262,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z909 18),Z4168,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u91 Z1598 91),Z5090,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2493 57),(R (R Z6078 u6 6) u70 70),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z349 u69 69),Z3454,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1175 85),(R Z4456 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1763,(R Z5297 u48 48),Z1763,Z1763⟩,⟨(R u37 Z2708 37),(R (R Z6729 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z618,Z3647,Z618,Z618⟩,⟨(R u74 Z1345 74),(R Z4680 u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u57 Z2067 57),(R Z5514 u48 48),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 Z2890 116),(R (R Z6980 u6 6) u70 70),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z760,Z3866,Z760,Z760⟩,⟨Z1506,(R Z4853 u8 8),Z1506,Z1506⟩,⟨Z2325,(R Z5792 u56 56),Z2325,Z2325⟩,⟨(R u57 Z3118 57),Z7356,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3296,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z992 18),Z4256,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1627,(R Z5131 u48 48),Z1627,Z1627⟩,⟨(R u116 Z2578 116),(R (R Z6098 u6 6) u70 70),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3510,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1199,Z4520,Z1199,Z1199⟩,⟨(R u116 Z1854 116),(R Z5356 u48 48),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6833,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3722,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1389 91),(R (R Z4744 u8 8) u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u74 Z2150 74),Z5606,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2937 121),(R (R Z7000 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z783,Z3914,Z783,Z783⟩,⟨Z1524,(R (R Z4886 u8 8) u48 48),Z1524,Z1524⟩,⟨Z2369,(R (R Z5848 u48 48) u56 56),Z2369,Z2369⟩,⟨Z3173,(R Z7462 u104 104),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3312,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1073 85),Z4304,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1647,(R Z5173 u48 48),Z1647,Z1647⟩,⟨Z2632,Z6486,Z2632,Z2632⟩⟩,⟨⟨(R u74 Z509 74),Z3570,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1234,(R Z4568 u36 36),Z1234,Z1234⟩,⟨(R u101 Z1898 101),(R Z5401 u48 48),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2801,(R (R Z6896 u6 6) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z709 74),Z3763,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1420,(R (R Z4777 u8 8) u48 48),Z1420,Z1420⟩,⟨(R Z2219 u108 108),(R Z5688 u48 48),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2954 57),(R (R Z7028 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z814,(R Z4016 u8 8),Z814,Z814⟩,⟨Z1541,Z4979,Z1541,Z1541⟩,⟨(R Z2404 u48 48),(R (R Z6029 u6 6) u70 70),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3198,Z7673,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3239,Z7784,(R u1 Z9 1)⟩,⟨(R u18 Z884 18),Z4112,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u27 Z1570 27),Z5067,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,(R (R Z6062 u6 6) u70 70),Z2433,Z2433⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3385,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,(R Z4396 u48 48),Z1148,Z1148⟩,⟨Z1712,Z5253,Z1712,Z1712⟩,⟨(R u116 Z2691 116),Z6662,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u44 Z583 44),Z3616,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1254,(R Z4652 u48 48),Z1254,Z1254⟩,⟨(R u101 Z1996 101),(R (R Z5466 u36 36) u48 48),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2847,(R (R Z6940 u6 6) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z744,Z3830,Z744,Z744⟩,⟨(R u85 Z1482 85),(R (R Z4819 u8 8) u48 48),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u37 Z2291 37),(R (R Z5754 u36 36) u48 48),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7142,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3268,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u27 Z954 27),Z4188,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1609,(R Z5098 u56 56),Z1609,Z1609⟩,⟨(R u121 Z2529 121),(R (R Z6082 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z385,Z3463,Z385,Z385⟩,⟨Z1180,Z4472,Z1180,Z1180⟩,⟨(R Z1788 u36 36),Z5315,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2729 101),Z6743,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z634,Z3665,Z634,Z634⟩,⟨(R u27 Z1368 27),(R Z4696 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u121 Z2096 121),Z5529,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2898 116),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z766,Z3875,Z766,Z766⟩,⟨Z1510,(R Z4858 u8 8),Z1510,Z1510⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z5811 u56 56),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z3137 121),(R Z7372 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3300,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1014 u52 52),Z4269,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1631,(R Z5138 u36 36),Z1631,Z1631⟩,⟨(R Z2592 u82 82),Z6136,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨(R u74 Z488 74),Z3540,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1206,Z4536,Z1206,Z1206⟩,⟨(R u37 Z1880 37),(R Z5366 u48 48),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6861 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z675,Z3742,Z675,Z675⟩,⟨(R u91 Z1393 91),(R Z4755 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u74 Z2162 74),(R (R Z5634 u48 48) u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2942 121),(R (R Z7006 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z3976 u8 8),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1529,(R (R Z4898 u8 8) u56 56),Z1529,Z1529⟩,⟨Z2374,(R Z5852 u48 48),Z2374,Z2374⟩,⟨Z3180,(R Z7467 u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3316,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4320,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1651,(R Z5177 u48 48),Z1651,Z1651⟩,⟨(R u116 Z2675 116),(R Z6538 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3577,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1238,(R (R Z4576 u36 36) u56 56),Z1238,Z1238⟩,⟨(R u101 Z1936 101),Z5415,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2805,(R (R Z6917 u6 6) u70 70),Z2805,Z2805⟩⟩,⟨⟨(R Z721 u70 70),Z3784,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1424 91),(R Z4783 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2226 44),Z5695,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2975 121),(R (R Z7035 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z818,(R Z4028 u8 8),Z818,Z818⟩,⟨Z1545,(R Z4995 u48 48),Z1545,Z1545⟩,⟨Z2413,(R (R Z6037 u6 6) u70 70),Z2413,Z2413⟩,⟨Z3202,Z7695,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3246,Z7794,(R u1 Z18 1)⟩,⟨(R u18 Z896 18),Z4128,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1584 91),Z5075,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2471,(R (R Z6066 u6 6) u70 70),Z2471,Z2471⟩⟩,⟨⟨(R Z323 u8 8),Z3403,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1157,(R Z4408 u56 56),Z1157,Z1157⟩,⟨(R Z1737 u38 38),(R (R Z5270 u36 36) u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2695 116),(R (R Z6719 u6 6) u70 70),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 Z592 74),Z3633,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4660 u48 48) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2000 101),(R Z5481 u48 48),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2854,(R (R Z6945 u6 6) u70 70),Z2854,Z2854⟩⟩,⟨⟨Z751,Z3841,Z751,Z751⟩,⟨(R u85 Z1493 85),(R Z4827 u8 8),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2307 101),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 Z3096 116),Z7160,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3288 u48 48) u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z971 91),Z4224,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1617,(R Z5111 u56 56),Z1617,Z1617⟩,⟨(R u18 Z2551 18),(R (R Z6090 u6 6) u70 70),(R u18 Z2551 18),(R u18 Z2551 18)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3471,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1184,Z4492,Z1184,Z1184⟩,⟨Z1811,(R Z5333 u48 48),Z1811,Z1811⟩,⟨(R u101 Z2738 101),Z6782,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z644,Z3689,Z644,Z644⟩,⟨(R u91 Z1380 91),(R Z4716 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2117,(R Z5573 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R (R Z6990 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z772,Z3881,Z772,Z772⟩,⟨Z1514,(R (R Z4865 u8 8) u36 36),Z1514,Z1514⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z5820 u48 48),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z3144 121),Z7434,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3304,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,Z4280,Z1032,Z1032⟩,⟨Z1636,(R Z5151 u36 36),Z1636,Z1636⟩,⟨(R Z2616 u52 52),Z6311,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u74 Z498 74),Z3547,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4544,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5375 u36 36) u48 48),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2790,(R (R Z6885 u6 6) u70 70),Z2790,Z2790⟩⟩,⟨⟨(R (R Z696 u6 6) u10 10),Z3747,(R (R Z696 u6 6) u10 10),(R (R Z696 u6 6) u10 10)⟩,⟨(R u27 Z1397 27),(R (R Z4761 u8 8) u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2172 44),Z5650,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2946,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z805,(R Z3992 u8 8),Z805,Z805⟩,⟨Z1533,(R Z4902 u8 8),Z1533,Z1533⟩,⟨Z2379,(R (R Z5953 u6 6) u70 70),Z2379,Z2379⟩,⟨Z3187,Z7643,Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z181,Z3333,Z181,Z181⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4344 u48 48),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1655,(R Z5188 u56 56),Z1655,Z1655⟩,⟨(R u116 Z2679 116),Z6550,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3589,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1242,(R Z4596 u48 48),Z1242,Z1242⟩,⟨Z1958,Z5431,Z1958,Z1958⟩,⟨Z2821,(R (R Z6923 u6 6) u70 70),Z2821,Z2821⟩⟩,⟨⟨Z727,Z3792,Z727,Z727⟩,⟨(R u91 Z1428 91),(R Z4799 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R Z5710 u36 36) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u121 Z2979 121),(R Z7060 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z822,(R (R Z4036 u8 8) u56 56),Z822,Z822⟩,⟨Z1549,(R (R Z5017 u36 36) u56 56),Z1549,Z1549⟩,⟨Z2417,(R (R Z6042 u6 6) u70 70),Z2417,Z2417⟩,⟨Z3206,Z7738,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3257,(R Z7817 u104 104),(R u65 Z23 65)⟩,⟨(R u18 Z905 18),(R Z4152 u36 36),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u91 Z1591 91),Z5082,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2485 u104 104),(R (R (R Z6070 u6 6) u70 70) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z334,Z3443,Z334,Z334⟩,⟨(R Z1169 u21 21),Z4428,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1759,(R Z5293 u48 48),Z1759,Z1759⟩,⟨(R u116 Z2699 116),(R (R (R Z6723 u6 6) u70 70) u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u74 Z603 74),Z3641,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4668 u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5492 u48 48),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2858,(R (R (R Z6974 u6 6) u70 70) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z755,Z3860,Z755,Z755⟩,⟨Z1502,(R (R Z4842 u8 8) u48 48),Z1502,Z1502⟩,⟨(R u101 Z2316 101),(R (R Z5783 u36 36) u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3111 57),Z7337,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3292,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z980 91),(R Z4240 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1622,(R Z5120 u48 48),Z1622,Z1622⟩,⟨(R Z2562 u52 52),(R (R Z6094 u6 6) u70 70),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z406,Z3491,Z406,Z406⟩,⟨(R u85 Z1189 85),Z4508,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1815,(R Z5345 u48 48),Z1815,Z1815⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6788,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z660,Z3694,Z660,Z660⟩,⟨(R u91 Z1384 91),Z4732,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2128 44),Z5595,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2933 121),(R (R Z6995 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z776,Z3886,Z776,Z776⟩,⟨Z1518,(R (R Z4876 u8 8) u48 48),Z1518,Z1518⟩,⟨Z2365,(R Z5841 u48 48),Z2365,Z2365⟩,⟨Z3160,Z7448,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3308,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u82 82),Z4296,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1643,Z5159,Z1643,Z1643⟩,⟨(R u116 Z2624 116),(R Z6319 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3563,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1230,(R Z4560 u36 36),Z1230,Z1230⟩,⟨(R u101 Z1892 101),(R Z5386 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2796,(R (R Z6891 u6 6) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z701,Z3753,Z701,Z701⟩,⟨(R u27 Z1401 27),(R Z4769 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2207,(R (R Z5665 u36 36) u48 48),Z2207,Z2207⟩,⟨(R u57 Z2950 57),(R (R Z7022 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z810,(R Z4008 u8 8),Z810,Z810⟩,⟨Z1537,(R Z4930 u48 48),Z1537,Z1537⟩,⟨Z2394,Z5986,Z2394,Z2394⟩,⟨Z3194,Z7650,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z186,Z3351,Z186,Z186⟩,⟨Z1110,(R Z4355 u56 56),Z1110,Z1110⟩,⟨Z1659,(R Z5198 u36 36),Z1659,Z1659⟩,⟨(R u116 Z2683 116),Z6562,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3595,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1246,(R Z4621 u48 48),Z1246,Z1246⟩,⟨(R u37 Z1962 37),Z5443,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2829 u56 56),(R (R Z6929 u6 6) u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z733,Z3813,Z733,Z733⟩,⟨Z1447,(R (R Z4803 u8 8) u36 36),Z1447,Z1447⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R Z5732 u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨Z2998,Z7118,Z2998,Z2998⟩⟩,⟨⟨Z826,Z4052,Z826,Z826⟩,⟨Z1553,(R Z5032 u56 56),Z1553,Z1553⟩,⟨Z2425,(R (R Z6054 u6 6) u70 70),Z2425,Z2425⟩,⟨Z3210,(R Z7746 u104 104),Z3210,Z3210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3233,(R Z7773 u104 104),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4096 u48 48),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1564 27),(R Z5040 u48 48),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,(R (R Z6059 u6 6) u70 70),Z2430,Z2430⟩⟩,⟨⟨Z191,Z3359,Z191,Z191⟩,⟨(R u85 Z1130 85),Z4380,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5231 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2688 116),(R Z6620 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,⟨Z1251,Z4640,Z1251,Z1251⟩,⟨(R u37 Z1973 37),(R Z5457 u48 48),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2839,(R (R Z6936 u6 6) u70 70),Z2839,Z2839⟩⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,⟨(R u85 Z1475 85),(R Z4815 u8 8),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2285 37),(R Z5747 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7135,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R Z4176 u56 56),Z936,Z936⟩,⟨Z1603,Z5091,Z1603,Z1603⟩,⟨(R u57 Z2499 57),(R (R Z6079 u6 6) u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z350 u69 69),Z3456,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1176 85),Z4460,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1765,(R Z5308 u56 56),Z1765,Z1765⟩,⟨(R u37 Z2712 37),(R (R Z6730 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z621,Z3651,Z621,Z621⟩,⟨(R u74 Z1352 74),Z4684,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u57 Z2076 57),(R Z5525 u48 48),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 Z2892 116),(R (R Z6981 u6 6) u70 70),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z761,Z3868,Z761,Z761⟩,⟨Z1507,(R (R Z4855 u8 8) u56 56),Z1507,Z1507⟩,⟨Z2329,(R Z5796 u48 48),Z2329,Z2329⟩,⟨(R u57 Z3123 57),Z7357,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3297,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z1000 18),Z4260,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1628,Z5132,Z1628,Z1628⟩,⟨(R u116 Z2579 116),(R (R Z6099 u6 6) u70 70),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3531,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1201,Z4524,Z1201,Z1201⟩,⟨(R u116 Z1860 116),Z5358,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6848 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3726,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1390 91),(R Z4751 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u74 Z2152 74),(R (R Z5613 u36 36) u56 56),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2939 121),(R (R (R Z7001 u6 6) u70 70) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z789,(R Z3934 u36 36),Z789,Z789⟩,⟨Z1526,(R (R Z4887 u8 8) u48 48),Z1526,Z1526⟩,⟨Z2370,(R (R Z5849 u48 48) u56 56),Z2370,Z2370⟩,⟨Z3174,(R Z7463 u104 104),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3313,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1079 85),Z4308,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1648,(R (R Z5174 u48 48) u56 56),Z1648,Z1648⟩,⟨Z2639,Z6494,Z2639,Z2639⟩⟩,⟨⟨(R u74 Z510 74),Z3572,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1235,(R Z4572 u36 36),Z1235,Z1235⟩,⟨(R u101 Z1899 101),(R Z5402 u48 48),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,(R (R Z6898 u6 6) u70 70),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z710 74),Z3775,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1421 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2220 u108 108),(R (R Z5689 u48 48) u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z7029 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z815,(R Z4020 u8 8),Z815,Z815⟩,⟨Z1542,(R Z4984 u48 48),Z1542,Z1542⟩,⟨(R Z2406 u48 48),(R (R Z6030 u6 6) u70 70),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3199,Z7676,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3240,Z7785,(R u1 Z10 1)⟩,⟨(R u18 Z887 18),Z4116,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u27 Z1571 27),(R Z5069 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,(R (R Z6063 u6 6) u70 70),Z2434,Z2434⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3386,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1154,Z4400,Z1154,Z1154⟩,⟨(R (R Z1733 u36 36) u38 38),Z5255,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2692 116),(R (R Z6713 u6 6) u70 70),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u44 Z584 44),Z3619,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4656 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1997 101),(R (R Z5469 u36 36) u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2850,(R (R Z6941 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z745,Z3833,Z745,Z745⟩,⟨Z1483,(R (R Z4822 u8 8) u56 56),Z1483,Z1483⟩,⟨(R u37 Z2294 37),(R (R Z5757 u36 36) u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3052,Z7143,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3271,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z964 91),Z4192,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1614,Z5099,Z1614,Z1614⟩,⟨Z2537,(R (R Z6083 u6 6) u70 70),Z2537,Z2537⟩⟩,⟨⟨Z387,Z3465,Z387,Z387⟩,⟨Z1181,(R Z4476 u36 36),Z1181,Z1181⟩,⟨Z1796,Z5316,Z1796,Z1796⟩,⟨(R u101 Z2732 101),Z6768,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z640,Z3666,Z640,Z640⟩,⟨(R u27 Z1377 27),Z4700,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2102 121),(R (R Z5544 u36 36) u48 48),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2900,(R (R Z6986 u6 6) u70 70),Z2900,Z2900⟩⟩,⟨⟨Z768,Z3877,Z768,Z768⟩,⟨Z1511,(R (R Z4860 u8 8) u36 36),Z1511,Z1511⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z5812 u56 56),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z3138 121),Z7424,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3301,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,Z4271,Z1021,Z1021⟩,⟨Z1632,(R Z5141 u48 48),Z1632,Z1632⟩,⟨Z2594,Z6276,Z2594,Z2594⟩⟩,⟨⟨(R u74 Z489 74),Z3543,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1212,(R Z4537 u56 56),Z1212,Z1212⟩,⟨(R u37 Z1881 37),Z5370,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2781,Z6876,Z2781,Z2781⟩⟩,⟨⟨Z681,Z3743,Z681,Z681⟩,⟨Z1394,(R Z4756 u8 8),Z1394,Z1394⟩,⟨(R u74 Z2163 74),(R Z5635 u48 48),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2943 121),(R (R Z7007 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z3980 u8 8),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1530,(R (R Z4899 u8 8) u56 56),Z1530,Z1530⟩,⟨Z2376,(R Z5869 u56 56),Z2376,Z2376⟩,⟨Z3181,Z7477,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z172,Z3317,Z172,Z172⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4327,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1652,Z5180,Z1652,Z1652⟩,⟨(R u116 Z2676 116),(R Z6540 u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3578,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1239,(R Z4580 u36 36),Z1239,Z1239⟩,⟨(R u101 Z1937 101),Z5416,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,(R (R Z6920 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z724,Z3786,Z724,Z724⟩,⟨(R u91 Z1425 91),(R Z4788 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2227 44),Z5699,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2976 121),(R (R Z7036 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z819,(R Z4032 u8 8),Z819,Z819⟩,⟨Z1546,Z4999,Z1546,Z1546⟩,⟨Z2414,(R (R Z6038 u6 6) u70 70),Z2414,Z2414⟩,⟨Z3203,Z7696,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3247,(R Z7805 u104 104),(R u65 Z19 65)⟩,⟨(R u18 Z898 18),Z4140,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1585 91),Z5076,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2477,(R (R Z6067 u6 6) u70 70),Z2477,Z2477⟩⟩,⟨⟨(R Z324 u8 8),Z3410,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,Z4412,Z1158,Z1158⟩,⟨Z1749,(R (R Z5273 u36 36) u56 56),Z1749,Z1749⟩,⟨(R u116 Z2696 116),(R (R Z6720 u6 6) u70 70),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u74 Z593 74),Z3635,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4664 u48 48),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2009 u104 104),(R Z5484 u56 56),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2855,(R (R Z6971 u6 6) u70 70),Z2855,Z2855⟩⟩,⟨⟨Z752,Z3854,Z752,Z752⟩,⟨Z1496,(R (R Z4834 u8 8) u56 56),Z1496,Z1496⟩,⟨(R u101 Z2310 101),(R (R Z5771 u36 36) u48 48),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),Z7161,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z3289 u48 48) u56 56),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z973 91),(R Z4228 u48 48),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1618,Z5115,Z1618,Z1618⟩,⟨(R u18 Z2559 18),(R (R Z6091 u6 6) u70 70),(R u18 Z2559 18),(R u18 Z2559 18)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3472,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u85 Z1186 85),Z4496,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1812,Z5340,Z1812,Z1812⟩,⟨(R u101 Z2740 101),Z6783,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z647,Z3690,Z647,Z647⟩,⟨(R u91 Z1381 91),(R Z4720 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2118 44),Z5587,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2930 121),(R (R Z6991 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z773,Z3882,Z773,Z773⟩,⟨Z1515,(R (R Z4867 u8 8) u36 36),Z1515,Z1515⟩,⟨Z2356,(R Z5824 u56 56),Z2356,Z2356⟩,⟨(R u121 Z3150 121),Z7444,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3305,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1033 116),Z4284,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1640,(R (R Z5153 u36 36) u56 56),Z1640,Z1640⟩,⟨(R Z2618 u52 52),Z6312,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u74 Z499 74),Z3548,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4548,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1889 101),(R Z5376 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,(R (R Z6886 u6 6) u70 70),Z2792,Z2792⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3749,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u27 Z1398 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2175 44),(R Z5656 u48 48),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2947 57),(R (R (R Z7013 u6 6) u70 70) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z807,(R Z3996 u8 8),Z807,Z807⟩,⟨Z1534,(R Z4903 u8 8),Z1534,Z1534⟩,⟨Z2380,(R (R Z5954 u6 6) u70 70),Z2380,Z2380⟩,⟨Z3188,(R Z7644 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z182,Z3337,Z182,Z182⟩,⟨Z1095,Z4348,Z1095,Z1095⟩,⟨Z1656,(R Z5189 u56 56),Z1656,Z1656⟩,⟨(R u116 Z2680 116),Z6552,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3591,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1243,(R Z4608 u56 56),Z1243,Z1243⟩,⟨(R u37 Z1959 37),Z5432,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2824,(R (R (R Z6924 u6 6) u70 70) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z728,Z3805,Z728,Z728⟩,⟨(R u91 Z1429 91),(R Z4800 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z5713 u36 36) u56 56),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 Z2980 121),Z7072,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z823,(R Z4040 u8 8),Z823,Z823⟩,⟨Z1550,(R Z5019 u36 36),Z1550,Z1550⟩,⟨Z2418,(R (R Z6043 u6 6) u70 70),Z2418,Z2418⟩,⟨Z3207,Z7739,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3258,Z7840,(R u65 Z25 65)⟩,⟨(R u18 Z906 18),Z4156,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u91 Z1592 91),(R Z5084 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z6071 u6 6) u70 70) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z335,Z3445,Z335,Z335⟩,⟨(R Z1170 u21 21),(R Z4432 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1760,(R (R Z5294 u48 48) u56 56),Z1760,Z1760⟩,⟨Z2700,(R (R Z6725 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u74 Z605 74),Z3642,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1307,(R Z4671 u48 48),Z1307,Z1307⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R Z5493 u48 48),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u116 Z2886 116),(R (R Z6976 u6 6) u70 70),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z757,Z3861,Z757,Z757⟩,⟨Z1503,(R (R Z4845 u8 8) u56 56),Z1503,Z1503⟩,⟨(R u101 Z2317 101),(R (R Z5784 u36 36) u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),Z7343,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3293,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z982 91),Z4244,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1623,(R Z5123 u56 56),Z1623,Z1623⟩,⟨(R u116 Z2568 116),(R (R Z6095 u6 6) u70 70),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3495,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1190 85),Z4512,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1817,Z5349,Z1817,Z1817⟩,⟨Z2753,Z6791,Z2753,Z2753⟩⟩,⟨⟨(R Z665 u69 69),Z3696,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1385 91),(R Z4734 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2129 44),Z5596,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2934 121),(R (R Z6996 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z777,Z3887,Z777,Z777⟩,⟨Z1519,(R (R Z4879 u8 8) u56 56),Z1519,Z1519⟩,⟨Z2366,(R Z5844 u48 48),Z2366,Z2366⟩,⟨Z3166,Z7450,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z139,Z3309,Z139,Z139⟩,⟨(R u85 Z1069 85),(R Z4300 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1644,(R Z5165 u48 48),Z1644,Z1644⟩,⟨(R u116 Z2626 116),Z6454,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3564,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1231,(R (R Z4561 u36 36) u48 48),Z1231,Z1231⟩,⟨(R u101 Z1894 101),(R Z5398 u48 48),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R (R Z6892 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z703 74),Z3754,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1402 27),(R Z4773 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2211,(R (R Z5668 u36 36) u56 56),Z2211,Z2211⟩,⟨(R u57 Z2951 57),(R (R Z7024 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z811,(R (R Z4009 u8 8) u36 36),Z811,Z811⟩,⟨Z1538,(R Z4945 u48 48),Z1538,Z1538⟩,⟨Z2398,Z5996,Z2398,Z2398⟩,⟨Z3195,Z7654,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z187,Z3352,Z187,Z187⟩,⟨(R u18 Z1113 18),(R Z4356 u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5201 u48 48),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2684 116),Z6564,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3596,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1247,(R Z4624 u48 48),Z1247,Z1247⟩,⟨(R u37 Z1969 37),(R Z5450 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),(R (R Z6930 u6 6) u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z734,Z3814,Z734,Z734⟩,⟨(R Z1468 u21 21),(R (R Z4806 u8 8) u48 48),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2276,(R (R Z5734 u48 48) u56 56),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7119,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z827,Z4060,Z827,Z827⟩,⟨(R u27 Z1554 27),(R Z5036 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2426,(R (R Z6055 u6 6) u70 70),Z2426,Z2426⟩,⟨Z3211,Z7756,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44434 ok44434)
