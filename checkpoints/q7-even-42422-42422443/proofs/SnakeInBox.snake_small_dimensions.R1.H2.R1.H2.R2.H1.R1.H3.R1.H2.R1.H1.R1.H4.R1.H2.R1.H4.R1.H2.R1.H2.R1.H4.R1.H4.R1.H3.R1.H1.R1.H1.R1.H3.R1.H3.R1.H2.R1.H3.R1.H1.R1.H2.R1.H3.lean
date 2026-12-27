import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s29507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 8264916056523206393896) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007083520135) (lf 8560009903114404757516) (lf 127007083520135) (lf 127007083520135)) (lf 17114652847)) (node (node (lf 1155085) (lf 1026927928967725100) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 900825490267832366) (lf 7315234853) (lf 7315234853)) (node (lf 1108003719927611542) (lf 8707800029585975410702) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284664)) (node (node (lf 2214797321) (lf 1144040762276560998) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 806229004821676040) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186910) (lf 108862657576996) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 8658083961)) (node (node (lf 18144022454287) (lf 7084306414808068325404) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 6051171642093026263048) (lf 139100906021021) (lf 139100906021021)) (node (lf 13134568226422340206628) (lf 8560289170271767347292) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3178785))) (node (node (node (lf 1597603) (lf 878300893584719896) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 900825489865179176) (lf 125906229502117) (lf 125906229502117)) (node (lf 745551) (lf 122055186694156) (lf 745551) (lf 745551)) (lf 2023669)) (node (node (lf 11745222791) (lf 1035935128759353396) (lf 11745222791) (lf 11745222791)) (node (lf 130304812884109) (lf 9298167918430513791028) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794139) (lf 114359544709146) (lf 1794139) (lf 1794139)) (lf 70926889492573)) (node (node (lf 102814874558611) (lf 8264852997332330070040) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416524441) (lf 1112516660705427468) (lf 12416524441) (lf 12416524441)) (node (lf 1144036915530088606) (lf 120958896275516) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304359002361)) (node (node (lf 122606218043535) (lf 7084333436405832597532) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 7674584199774221926408) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1892455) (lf 3391797))) (node (node (node (lf 4764852231) (lf 878307490923020316) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 9150548923247225389096) (lf 11745419399) (lf 11745419399)) (node (lf 5436465167) (lf 8707863078881247084556) (lf 5436465167) (lf 5436465167)) (lf 8121131109)) (node (node (lf 114359947870344) (lf 1116999922857476160) (lf 114359947870344) (lf 114359947870344)) (node (lf 368681) (lf 9371954901322555981888) (lf 368681) (lf 368681)) (node (lf 68725987057749) (lf 8707908122574102265882) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719085)) (node (node (lf 1946378253) (lf 9150368770466037219352) (lf 1946378253) (lf 1946378253)) (node (lf 16845856923) (lf 13289021510) (lf 16845856923) (lf 16845856923)) (node (lf 53332555735073) (lf 140750776959046) (lf 53332555735073) (lf 53332555735073)) (lf 3162371)) (node (node (lf 53330676293661) (lf 1008916278163537948) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 140746616209416) (lf 17114325167) (lf 17114325167)) (lf 7047258153) (lf 3342663))) (node (node (node (lf 10268778631) (lf 109964250382376) (lf 10268778631) (lf 10268778631)) (node (lf 1044936279962468516) (lf 7084387488397454164012) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7852499029) (lf 8191093037137563779086) (lf 7852499029) (lf 7852499029)) (lf 16443416757)) (node (node (lf 10182981059645553180690) (lf 1008923977362178134) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 134702859460773) (lf 1117019164847833190) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218701) (lf 140748226822176) (lf 139103322218701) (lf 139103322218701)) (lf 2089087)) (node (node (lf 88521223397517) (lf 9371900836136794882072) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311917) (lf 1112516664597741638) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564942032) (lf 8117504250012521594950) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162383)) (node (node (lf 123705863938201) (lf 900812295054360606) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231151776) (lf 8707502790911056789516) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1117020815994978472) (lf 3211615)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 9297933724652820332584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 8191093036038052151308) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2080942)) (node (node (lf 9887652997285959254020) (lf 1144021519279570988) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 1026930677881012270) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120885333) (lf 8117288053041151606810) (lf 8120885333) (lf 8120885333)) (lf 8523849851)) (node (node (lf 87971199107208) (lf 6198808653873847435288) (lf 87971199107208) (lf 87971199107208)) (node (lf 9076653869361316282518) (lf 999897532694511624) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862875) (lf 127554355527716) (lf 140202833862875) (lf 140202833862875)) (lf 8658083905)) (node (node (lf 86441664369572064459407374) (lf 8412471988117571960860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557073053) (lf 8190993954647226564616) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474425509) (lf 8707908159957497610334) (lf 128108474425509) (lf 128108474425509)) (lf 3293473))) (node (node (node (lf 73733) (lf 954870333587488792) (lf 73733) (lf 73733)) (node (lf 8412526040113757855906) (lf 954873083440300072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794253) (lf 7674737324360576057356) (lf 1794253) (lf 1794253)) (lf 2007219)) (node (node (lf 10805698701) (lf 878307492936286266) (lf 10805698701) (lf 10805698701)) (node (lf 11745419407) (lf 1135017069743407162) (lf 11745419407) (lf 11745419407)) (node (lf 6376087579) (lf 129752707727386) (lf 6376087579) (lf 6376087579)) (lf 114852675792889672658419804)) (node (node (lf 120409073901723) (lf 8264898033328603856920) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 16577151002) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 140750105870396) (lf 70925010329693) (lf 70925010329693)) (lf 141304358969537)) (node (node (lf 8191210140627843104918) (lf 900818891990007836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 103363220307976) (lf 4362592287) (lf 4362592287)) (lf 15638257863) (lf 3359035))) (node (node (node (lf 13355786375) (lf 1008913529384468508) (lf 13355786375) (lf 13355786375)) (node (lf 2751766537) (lf 9298167911833444024360) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 6051225688587089690638) (lf 1712209) (lf 1712209)) (lf 8389566517)) (node (node (lf 221203) (lf 117661167542358) (lf 221203) (lf 221203)) (node (lf 434227) (lf 1008922878186094676) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 8117306070738196004896) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224653501)) (node (node (lf 51129237069837) (lf 900818891721572376) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026797) (lf 14899634270) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838113) (lf 129756331606096) (lf 8657838113) (lf 8657838113)) (lf 3178761)) (node (node (lf 87046201075363972919820312) (lf 1144024266984898588) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8657575997) (lf 8560226073697495678984) (lf 8657575997) (lf 8657575997)) (lf 128108608659657) (lf 3244369))) (node (node (node (lf 10268778629) (lf 1026927928699289640) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279962452104) (lf 9298023798844391161900) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134155184283858) (lf 120955809267726) (lf 134155184283858) (lf 134155184283858)) (lf 974951)) (node (node (lf 10268893319) (lf 1135024766928781398) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296319140) (lf 8265105231896812109908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8265136760400524181660) (lf 8191291205416773091360) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358985951)) (node (node (lf 121506572230797) (lf 9298167903037351002136) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 5239505895649074839560) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564843680) (lf 8560280150977884684358) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293455)) (node (node (lf 15100813465) (lf 7895981169550786134046) (lf 15100813465) (lf 15100813465)) (node (lf 581699) (lf 6936669403027247153164) (lf 581699) (lf 581699)) (lf 7315693613) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 7822230227550390878248) (lf 125905424130211) (lf 125905424130211)) (node (lf 128106595147913) (lf 7305757406889440149516) (lf 128106595147913) (lf 128106595147913)) (lf 1056877)) (node (node (lf 13758603405) (lf 954870335063883822) (lf 13758603405) (lf 13758603405)) (node (lf 11611185293) (lf 7084387492795500675124) (lf 11611185293) (lf 11611185293)) (node (lf 8120885273) (lf 7305649328194964455450) (lf 8120885273) (lf 8120885273)) (lf 17114833147)) (node (node (lf 101165808427144) (lf 900805697581842456) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639529) (lf 1112492471449255948) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 8117459195324550135844) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590849)) (node (node (lf 122606352326811) (lf 6641602571436743295004) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971885) (lf 8191047997842755108872) (lf 139100905971885) (lf 139100905971885)) (lf 134705812644005) (lf 3260709))) (node (node (node (lf 303109) (lf 1035935126880305176) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 1035937876733116456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906513101) (lf 8117504218126684389388) (lf 15906513101) (lf 15906513101)) (lf 2056403)) (node (node (lf 14027071631) (lf 1035935129162006586) (lf 14027071631) (lf 14027071631)) (node (lf 1433743) (lf 1008916280579457088) (lf 1433743) (lf 1433743)) (node (lf 14832853147) (lf 8707755000186771390490) (lf 14832853147) (lf 14832853147)) (lf 114852565098911132447113276)) (node (node (lf 981886983952629915) (lf 9371702677753190219800) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819341499) (lf 1112479278651703328) (lf 12819341499) (lf 12819341499)) (node (lf 6510338081) (lf 8560280145480326545468) (lf 6510338081) (lf 6510338081)) (lf 141304224555201)) (node (node (lf 1318945) (lf 900825489059872796) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 8560136001704948105224) (lf 12953575611) (lf 12953575611)) (lf 15503777959) (lf 3350935))) (node (node (node (lf 13355901063) (lf 1144021518205829148) (lf 13355901063) (lf 13355901063)) (node (lf 7046766601) (lf 9298275998224501112872) (lf 7046766601) (lf 7046766601)) (node (lf 15101206729) (lf 8559982882616152113166) (lf 15101206729) (lf 15101206729)) (lf 16712114405)) (node (node (lf 945853788618670227) (lf 138551888470140) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1532083) (lf 1026938376207237206) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441811996) (lf 8117414157129253093408) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104664395965)) (node (node (lf 6241394717) (lf 954873082366558232) (lf 6241394717) (lf 6241394717)) (node (lf 33539064504349) (lf 15839158380) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212065) (lf 129757136912476) (lf 123710025212065) (lf 123710025212065)) (lf 3293449)) (node (node (lf 10805829789) (lf 9298167905236374257692) (lf 10805829789) (lf 10805829789)) (node (lf 106115691421857) (lf 9445777875628221857800) (lf 106115691421857) (lf 106115691421857)) (lf 128108608430249) (lf 3227993))) (node (node (node (lf 11342651529) (lf 1144021519011135528) (lf 11342651529) (lf 11342651529)) (node (lf 102266259734690) (lf 8265096202707324796972) (lf 102266259734690) (lf 102266259734690)) (node (lf 1761367) (lf 140747018862606) (lf 1761367) (lf 1761367)) (lf 2023639)) (node (node (lf 10671546503) (lf 1135030264486920288) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 9150593984532266614870) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 8707863089876363362336) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17114816735)) (node (node (lf 121508719763613) (lf 7084261378811794538524) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187757) (lf 76974940848136) (lf 106115557187757) (lf 106115557187757)) (node (lf 7181492323) (lf 9445777909713082318918) (lf 7181492323) (lf 7181492323)) (lf 3277077)) (node (node (lf 11208532131) (lf 8265006123018195828766) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8117261023746805940236) (lf 1630279) (lf 1630279)) (lf 139104127590573) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 878287699444989976) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 900822191330246696) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747592) (lf 8707709956493916209164) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 860241)) (node (node (lf 9961593097067773902854) (lf 954870335466537012) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218125) (lf 9298023803242437673012) (lf 15906218125) (lf 15906218125)) (node (lf 8120967193) (lf 103364428267546) (lf 8120967193) (lf 8120967193)) (lf 17114816699)) (node (node (lf 85232590831888008332066826) (lf 6346391613663047041048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1112503466565697548) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479638) (lf 8707854084876131860516) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 8658034785)) (node (node (lf 122608365609119) (lf 7822194192156302082076) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697964) (lf 8191075019440519381000) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1062977070778040484) (lf 3211569))) (node (node (node (lf 90169349832837) (lf 878294296783290396) (lf 90169349832837) (lf 90169349832837)) (node (lf 11745435815) (lf 8265096200508301541416) (lf 11745435815) (lf 11745435815)) (node (lf 15906480269) (lf 8191345237617185357836) (lf 15906480269) (lf 15906480269)) (lf 1728691)) (node (node (lf 14027071625) (lf 963877535526600768) (lf 14027071625) (lf 14027071625)) (node (lf 4362461225) (lf 1135017070146060352) (lf 4362461225) (lf 4362461225)) (node (lf 14698569883) (lf 8707800036183045177370) (lf 14698569883) (lf 14698569883)) (lf 141304224768189)) (node (node (lf 2214830107) (lf 8412490000317058220056) (lf 2214830107) (lf 2214830107)) (node (lf 16845873339) (lf 12013830180) (lf 16845873339) (lf 16845873339)) (node (lf 6510321745) (lf 120959567364166) (lf 6510321745) (lf 6510321745)) (lf 9482770506747171569856)) (node (node (lf 35736342749209) (lf 9150449837458353291292) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325103) (lf 120955406614536) (lf 12819325103) (lf 12819325103)) (lf 57731273498665) (lf 3162439))) (node (node (node (lf 9740061028098481635332) (lf 878296496611885096) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 7084360466799689891884) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 6936714440123032567822) (lf 14430134419) (lf 14430134419)) (lf 16980549845)) (node (node (lf 5704687641) (lf 1035944475614822484) (lf 5704687641) (lf 5704687641)) (node (lf 4094074917) (lf 1135030264822464608) (lf 4094074917) (lf 4094074917)) (node (lf 121510733455517) (lf 120957017227296) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345000124)) (node (node (lf 4093878285) (lf 1144024266716463128) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977645) (lf 936857586157355078) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345474257) (lf 140752387571806) (lf 141302345474257) (lf 141302345474257)) (lf 3244301)) (node (node (lf 123705863954585) (lf 9298275991627431346204) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197728417) (lf 7674485122781442850828) (lf 141300197728417) (lf 141300197728417)) (lf 136904835670185) (lf 3244381))) (node (node (node (lf 7379454317793297612932) (lf 878307491996762156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12483674274) (lf 9150593961442522431532) (lf 12483674274) (lf 12483674274)) (node (lf 118211661586583) (lf 8707754993589701623822) (lf 118211661586583) (lf 118211661586583)) (lf 141303956283577)) (node (node (lf 1253401) (lf 1135032463510175844) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 9150621013826612281444) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 103365099356196) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841401)) (node (node (lf 990895282853224602) (lf 9150296715071022415900) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103916399665309) (lf 8559919828922833928200) (lf 103916399665309) (lf 103916399665309)) (node (lf 1035953273856082082) (lf 8707863116264642429008) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244315)) (node (node (lf 1859747) (lf 1144024267119116318) (lf 1859747) (lf 1859747)) (node (lf 12027736550504384708614) (lf 6936696424625011425292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 138554371768492) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 8412490009113151242280) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044231) (lf 6936714439023520940044) (lf 127008023044231) (lf 127008023044231)) (lf 2080998)) (node (node (lf 1206980094170578948) (lf 1035935128222482476) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094009357) (lf 954873083842953262) (lf 4094009357) (lf 4094009357)) (node (lf 1108007568553853078) (lf 8707908115977032499214) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1121531563521933496)) (node (node (lf 88520954929289) (lf 1135043458626453624) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023615) (lf 846775145363636232) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 114360215797796) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808609)) (node (node (lf 52229017165851) (lf 900812294920142876) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138605) (lf 6936615357632695353352) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604255219359170596) (lf 9445732885811436437596) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211553))) (node (node (node (lf 873787397950718084) (lf 878304192119652376) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565637) (lf 8265006128515753967656) (lf 125905692565637) (lf 125905692565637)) (node (lf 647179) (lf 127552744914956) (lf 647179) (lf 647179)) (lf 2056437)) (node (node (lf 11745353871) (lf 1116999922052169780) (lf 11745353871) (lf 11745353871)) (node (lf 1062952877763625100) (lf 900825491073138746) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376104027) (lf 120956614574106) (lf 6376104027) (lf 6376104027)) (lf 70926889492541)) (node (node (lf 120407060603027) (lf 9297870665461944008728) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622825) (lf 1153057303689166860) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 122058407919676) (lf 1843297) (lf 1843297)) (lf 141304359002337)) (node (node (lf 122608365592719) (lf 900815593455075356) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 8117306057544056471560) (lf 1564735) (lf 1564735)) (lf 13208400238713586335782) (lf 3424565))) (node (node (node (lf 9597689991) (lf 109964250284060) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 8412724196293774934056) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 8707908114877520871436) (lf 6375989319) (lf 6375989319)) (lf 8121131061)) (node (node (lf 114359947853960) (lf 1135014321366990912) (lf 114359947853960) (lf 114359947853960)) (node (lf 532525) (lf 9298276011418640646208) (lf 532525) (lf 532525)) (node (lf 53332555767837) (lf 9445777885523826507802) (lf 53332555767837) (lf 53332555767837)) (lf 141304224719069)) (node (node (lf 4093878299) (lf 9297942723055982067736) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 16577511494) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313249) (lf 120960238452816) (lf 70925010313249) (lf 70925010313249)) (lf 3195139)) (node (node (lf 53330676293657) (lf 1026930676673052700) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 8191246156226359771144) (lf 17114325151) (lf 17114325151)) (lf 66527500738601) (lf 3195211))) (node (node (node (lf 11342520455) (lf 954870334661230632) (lf 11342520455) (lf 11342520455)) (node (lf 1044928033423917192) (lf 900825490133614636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 761941) (lf 103363622961166) (lf 761941) (lf 761941)) (lf 9298276040562678857908)) (node (node (lf 10182981059645553180676) (lf 1026938375871692886) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 846777897163571364) (lf 1144040762612105318) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103322218653) (lf 7674737335355692335136) (lf 139103322218653) (lf 139103322218653)) (lf 14093889002893577470014)) (node (node (lf 103914654638235) (lf 8265105198911463276568) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311901) (lf 1153057307581481030) (lf 68723839311901) (lf 68723839311901)) (node (lf 1013431976714698912) (lf 8191291226307494019142) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211535)) (node (node (lf 12953329821) (lf 8486258965512056012830) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231119008) (lf 9445372553860781031436) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1630370142566047842) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608580) (lf 900815594260381736) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1035945575395639430) (lf 8560027917512914272268) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17047535790)) (node (node (lf 10537246853) (lf 878300895061114926) (lf 10537246853) (lf 10537246853)) (node (lf 59926403915789) (lf 1117002670428586030) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167513) (lf 8560009910810986151962) (lf 5839167513) (lf 5839167513)) (lf 8389615675)) (node (node (lf 101165808427158) (lf 6420169582758764707864) (lf 101165808427158) (lf 101165808427158)) (node (lf 4362543157) (lf 806222408020246540) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195679) (lf 129753378816036) (lf 123710025195679) (lf 123710025195679)) (lf 70927023611969)) (node (node (lf 88521357615255) (lf 8486258964412544385052) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472877) (lf 8707502788712033533960) (lf 139101174472877) (lf 139101174472877)) (lf 130307497681061) (lf 3326241))) (node (node (node (lf 2483101701) (lf 963877532842246168) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 963880282695057448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 8117459182130410602508) (lf 1794243) (lf 1794243)) (lf 2056439)) (node (node (lf 14026924173) (lf 954870335869190202) (lf 14026924173) (lf 14026924173)) (node (lf 1433767) (lf 1144024268998164538) (lf 1433767) (lf 1433767)) (node (lf 14967087323) (lf 140747824168986) (lf 14967087323) (lf 14967087323)) (lf 114852675792889672658419772)) (node (node (lf 120409073868947) (lf 8412471985918548705304) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104751533025091634) (lf 891811142845382682) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690051105) (lf 8117459208518689669180) (lf 53332690051105) (lf 53332690051105)) (lf 141304358772929)) (node (node (lf 8191210140627843104910) (lf 9297969746852769595420) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 7305757404690416893960) (lf 4228341791) (lf 4228341791)) (lf 15638257831) (lf 3440955))) (node (node (node (lf 10134610055) (lf 1026927927893983260) (lf 10134610055) (lf 10134610055)) (node (lf 7046766629) (lf 8486529186987256873000) (lf 7046766629) (lf 7046766629)) (node (lf 184724396580942) (lf 6936669404126758780942) (lf 184724396580942) (lf 184724396580942)) (lf 7852564565)) (node (node (lf 10403111059) (lf 123158725681248) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 1117009269243183188) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 8191093047033168429088) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224522429)) (node (node (lf 51131384569883) (lf 900825488791437336) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026781) (lf 16577708126) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010214945) (lf 140751448047696) (lf 70925010214945) (lf 70925010214945)) (lf 3211529)) (node (node (lf 10625756967207516225564) (lf 8265096193911231774748) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567457) (lf 8560280116893024223240) (lf 70922862567457) (lf 70922862567457)) (lf 128108608659625) (lf 3260753))) (node (node (node (lf 11342520453) (lf 1035935127954047016) (lf 11342520453) (lf 11342520453)) (node (lf 11745468579) (lf 954873083708735532) (lf 11745468579) (lf 11745468579)) (node (lf 16376307922) (lf 122055320911886) (lf 16376307922) (lf 16376307922)) (lf 2040055)) (node (node (lf 14429659287) (lf 1026943873429831776) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675319574692) (lf 9150548947436481200212) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9298167940976811344028) (lf 9445669802431304302624) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17249067231)) (node (node (lf 121508719730843) (lf 9298275989428408090648) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 5682227753418909384712) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214430625952) (lf 8560289158177139441734) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3326223)) (node (node (lf 15101075617) (lf 8264916051025648255006) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 84671790792716) (lf 1630403) (lf 1630403)) (lf 8389500973) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 8264952085320225423400) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035209) (lf 8117414146134136815628) (lf 128107132035209) (lf 128107132035209)) (lf 893009)) (node (node (lf 918828892453707908) (lf 1116999921649516590) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218149) (lf 900825490670485556) (lf 15906218149) (lf 15906218149)) (node (lf 8120967253) (lf 7674584209669826576410) (lf 8120967253) (lf 8120967253)) (lf 16980599003)) (node (node (lf 1269787) (lf 7822122132363240767512) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 12013633548) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 8191246171619522560036) (lf 122610245099679) (lf 122610245099679)) (lf 8658067553)) (node (node (lf 88521357582479) (lf 6862963500321660567580) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971869) (lf 8559982879317617229832) (lf 139100905971869) (lf 139100905971869)) (lf 134706081079461) (lf 3309861))) (node (node (node (lf 9463472261) (lf 1116999920173121560) (lf 9463472261) (lf 9463472261)) (node (lf 6912548903) (lf 1117002670025932840) (lf 6912548903) (lf 6912548903)) (node (lf 14027432077) (lf 8191291194421656813580) (lf 14027432077) (lf 14027432077)) (lf 2056371)) (node (node (lf 10805682313) (lf 1144021520219095098) (lf 10805682313) (lf 10805682313)) (node (lf 12819226767) (lf 1026930679088971840) (lf 12819226767) (lf 12819226767)) (node (lf 14967070931) (lf 8117504225823265783834) (lf 14967070931) (lf 14967070931)) (lf 114852675792886373586534460)) (node (node (lf 981886983818403986) (lf 900814493674995736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105016045559963) (lf 1112492472791433248) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329681) (lf 8560289152679581302844) (lf 70925010329681) (lf 70925010329681)) (lf 141303956119745)) (node (node (lf 18144022470681) (lf 7822284264148849655836) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 8707709954294892953608) (lf 12953575599) (lf 12953575599)) (lf 9076843046387410583718) (lf 3440961))) (node (node (node (lf 13356032135) (lf 878300893987373086) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 9372080988917983051816) (lf 92919941079177) (lf 92919941079177)) (node (lf 123159329734856) (lf 6051252710184853962766) (lf 123159329734856) (lf 123159329734856)) (lf 16712114389)) (node (node (lf 5704458259) (lf 963886881576763476) (lf 5704458259) (lf 5704458259)) (node (lf 1466531) (lf 1117010368754810966) (lf 1466531) (lf 1466531)) (node (lf 139103322218715) (lf 8560136014899087638560) (lf 139103322218715) (lf 139103322218715)) (lf 139104127525053)) (node (node (lf 33537319477261) (lf 963880281621315608) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 16577822828) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490641) (lf 140752253354076) (lf 141302345490641) (lf 141302345490641)) (lf 3326217)) (node (node (lf 106113677910173) (lf 9371954881531346681884) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 6051171644292049518604) (lf 141300197744801) (lf 141300197744801)) (lf 136904835899593) (lf 3277145))) (node (node (node (lf 13490135177) (lf 878297596391964716) (lf 13490135177) (lf 13490135177)) (node (lf 11678351522) (lf 9150539918246993887276) (lf 11678351522) (lf 11678351522)) (node (lf 6376054855) (lf 7674737325460087685134) (lf 6376054855) (lf 6376054855)) (lf 8658034793)) (node (node (lf 14429708439) (lf 1144037463741677664) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 9298276029010826690656) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 9445732852826087604256) (lf 1826911) (lf 1826911)) (lf 17114587327)) (node (node (lf 121508719730829) (lf 7822131141761518780444) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 7305541231908302716936) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023779) (lf 8191345275000580702288) (lf 15504023779) (lf 15504023779)) (lf 3326229)) (node (node (lf 1351843) (lf 1008916278297755678) (lf 1351843) (lf 1351843)) (node (lf 12027736550504854511682) (lf 8191048000041778364428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 130307497500845) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 878294296514854936) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 8486340035802906968104) (lf 99517145063557) (lf 99517145063557)) (node (lf 127556839325832) (lf 108861046964236) (lf 127556839325832) (lf 127556839325832)) (lf 1056849)) (node (node (lf 9961593105863866925062) (lf 963877534721294388) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915460010125) (lf 954873084245606452) (lf 103915460010125) (lf 103915460010125)) (node (lf 1549304248956272724) (lf 8117414153830718210074) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 16846119099)) (node (node (lf 85232590957989897477251082) (lf 7084261376612771282968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 999897532962947084) (lf 12953526441) (lf 12953526441)) (node (lf 1008928926708973726) (lf 8560289139485441769508) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 8658034753)) (node (node (lf 87421577519247) (lf 8412490002516081475612) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 6936714436824497684488) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1099005867797004452) (lf 3244337))) (node (node (node (lf 1105927) (lf 878297595318222876) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 9150539916047970631720) (lf 15503532199) (lf 15503532199)) (node (lf 1062970472298815628) (lf 8560280119092047478796) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 9224480056518695862450)) (node (node (lf 87970460827784) (lf 1008913531800387648) (lf 87970460827784) (lf 87970460827784)) (node (lf 385065) (lf 1144024269400817728) (lf 385065) (lf 385065)) (node (lf 16846119067) (lf 8191345245313766752282) (lf 16846119067) (lf 16846119067)) (lf 139105067180253)) (node (node (lf 18143888236557) (lf 9150359763266782461976) (lf 18143888236557) (lf 18143888236557)) (node (lf 138001394393243) (lf 16577232932) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838173) (lf 122059079008326) (lf 8657838173) (lf 8657838173)) (lf 1157564759124213952)) (node (node (lf 53328528793625) (lf 9298023790048298139676) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 122054918258696) (lf 12819325087) (lf 12819325087)) (lf 8121032807) (lf 3211591))) (node (node (node (lf 1188963496369373188) (lf 878300894658461736) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104447385737) (lf 8264952087519248678956) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698569875) (lf 90169483231246) (lf 14698569875) (lf 14698569875)) (lf 16980549813)) (node (node (lf 5704687645) (lf 1117009268907638868) (lf 5704687645) (lf 5704687645)) (node (lf 93091568025198314593337380) (lf 1144037464077221984) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766813) (lf 122056528871456) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513899808129212)) (node (node (lf 6241361933) (lf 7896161310237346398232) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977629) (lf 1112503470458011718) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890896033) (lf 129757942218856) (lf 123709890896033) (lf 123709890896033)) (lf 3260685)) (node (node (lf 12953329823) (lf 9372062967922403770396) (lf 12953329823) (lf 12953329823)) (node (lf 141300197695649) (lf 8117206980551277395980) (lf 141300197695649) (lf 141300197695649)) (lf 1117020816129425608) (lf 3277149))) (node (node (node (lf 106507) (lf 109964250415148) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 9298167914032467279916) (lf 1417261) (lf 1417261)) (node (lf 122609976533143) (lf 8117504219226196017166) (lf 122609976533143) (lf 122609976533143)) (lf 141303956185273)) (node (node (lf 2214797321) (lf 1144039662764933220) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 9372081032898448162936) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 7305757420083579682852) (lf 69825364418591) (lf 69825364418591)) (lf 8658083965)) (node (node (lf 990895282651873420) (lf 9297870667660967264284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021045) (lf 8707493781512778776584) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 9445732879214366670928) (lf 1876069) (lf 1876069)) (lf 3277083)) (node (node (lf 1351717) (lf 8265096195010743402526) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 87970325725196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130307430383788) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608610) (lf 8486276985408123666472) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575462789314) (lf 90169349013516) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17047535790)) (node (node (lf 1206988890263601156) (lf 1116999921515298860) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7315365933) (lf 963880283097710638) (lf 7315365933) (lf 7315365933)) (node (lf 9076798001593970114710) (lf 9445777878926756741134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315186360)) (node (node (lf 101715631349897) (lf 1144050657881211000) (lf 101715631349897) (lf 101715631349897)) (node (lf 1368215) (lf 12013600776) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 120957285662756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023808577)) (node (node (lf 52229017165839) (lf 7822176177757792567324) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 78074452492296) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604257418583777316) (lf 8707908158857985982556) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3244321))) (node (node (node (lf 1089541) (lf 878307490654584856) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 9150449844055423057960) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519692063621130) (lf 129751768203276) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2007267)) (node (node (lf 95668115988614) (lf 1135014320561684532) (lf 95668115988614) (lf 95668115988614)) (node (lf 1433647) (lf 1008916280176803898) (lf 1433647) (lf 1433647)) (node (lf 8255152219) (lf 122056126218266) (lf 8255152219) (lf 8255152219)) (lf 70926889361469)) (node (node (lf 120409073885339) (lf 6346436649659320827928) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 12013649934) (lf 16711622809) (lf 16711622809)) (node (lf 6510338141) (lf 127555966140476) (lf 6510338141) (lf 6510338141)) (lf 141304359002305)) (node (node (lf 7010483411371519295630) (lf 6862999529118679597084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 8191093033839028895752) (lf 4362592315) (lf 4362592315)) (lf 15638257891) (lf 3522869))) (node (node (node (lf 10134560903) (lf 954870333855924252) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 8486511172588747358248) (lf 15503515783) (lf 15503515783)) (node (lf 5302181903) (lf 9445777877827245113356) (lf 5302181903) (lf 5302181903)) (lf 8389566565)) (node (node (lf 1204243) (lf 1144021520621748288) (lf 1204243) (lf 1204243)) (node (lf 532521) (lf 9372062987713613070400) (lf 532521) (lf 532521)) (node (lf 68725987057693) (lf 90170691190816) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719037)) (node (node (lf 6241361947) (lf 9371729699350954491928) (lf 6241361947) (lf 6241361947)) (node (lf 1548349) (lf 13960110160) (lf 1548349) (lf 1548349)) (node (lf 8657838161) (lf 122059750096976) (lf 8657838161) (lf 8657838161)) (lf 3227907)) (node (node (lf 10625612834976808796184) (lf 1117002669220626460) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 8560181037701221892104) (lf 1581121) (lf 1581121)) (lf 8121032745) (lf 3178833))) (node (node (node (lf 13490004103) (lf 963877533915988008) (lf 13490004103) (lf 13490004103)) (node (lf 8560118005452542083208) (lf 8265006130714777223212) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134155184283858) (lf 108861181181966) (lf 134155184283858) (lf 134155184283858)) (lf 991351)) (node (node (lf 10268893331) (lf 1035945575126450262) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 1144050658216755320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053717661) (lf 8117459193125526880288) (lf 139103053717661) (lf 139103053717661)) (lf 14093889002893308837950)) (node (node (lf 121506840682651) (lf 9150548914451132366872) (lf 121506840682651) (lf 121506840682651)) (node (lf 33538661785629) (lf 999913478498795600) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 8560226107782356140102) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244303)) (node (node (lf 15100813469) (lf 9150341752166807830558) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620096901280) (lf 5903651734897633214476) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 1941613) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 6862999535715749363752) (lf 95119098552483) (lf 95119098552483)) (node (lf 128107132035271) (lf 8707601870102859120652) (lf 128107132035271) (lf 128107132035271)) (lf 7315726417)) (node (node (lf 11610988677) (lf 878307492130979886) (lf 11610988677) (lf 11610988677)) (node (lf 59927477723149) (lf 1135017068938100782) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120967255) (lf 6936714446720102334490) (lf 8120967255) (lf 8120967255)) (lf 8523833403)) (node (node (lf 101165338640520) (lf 6641530511643681980440) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639541) (lf 806229005090111500) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 140748495257636) (lf 140202833862871) (lf 140202833862871)) (lf 8658067577)) (node (node (lf 88521357615247) (lf 9150341751067296202780) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472861) (lf 6936669400828223897608) (lf 139101174472861) (lf 139101174472861)) (lf 134706081112293) (lf 3195173))) (node (node (node (lf 106501) (lf 1008913529116033048) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 1008916278968844328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14631403714) (lf 8560181039900245147660) (lf 14631403714) (lf 14631403714)) (lf 2023635)) (node (node (lf 10805698697) (lf 1008913531397734458) (lf 10805698697) (lf 10805698697)) (node (lf 12819226767) (lf 8265096210403906191418) (lf 12819226767) (lf 12819226767)) (node (lf 14832853203) (lf 7674737332057157451802) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658288700)) (node (node (lf 837756402579759250) (lf 8486258962213521129496) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94905178124558541550665754) (lf 936847139119169562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338129) (lf 8191246184813662093372) (lf 6510338129) (lf 6510338129)) (lf 141304224751841)) (node (node (lf 8191210140627843072142) (lf 7084387479601361141788) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 8117414143935113560072) (lf 8523341883) (lf 8523341883)) (lf 15504007367) (lf 3522875))) (node (node (node (lf 11208351879) (lf 1116999920441557020) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 9150611973642008690728) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432137) (lf 84671925010446) (lf 14027432137) (lf 14027432137)) (lf 7852433461)) (node (node (lf 14161207443) (lf 125357748936804) (lf 14161207443) (lf 14161207443)) (node (lf 417811) (lf 1144030867007455316) (lf 417811) (lf 417811)) (node (lf 12839492374438441861148) (lf 9445471644047699640352) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664527069)) (node (node (lf 2214830093) (lf 7822284261949826400280) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311931) (lf 15570722920) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025212113) (lf 122060555403356) (lf 123710025212113) (lf 123710025212113)) (lf 3227913)) (node (node (lf 10625756967207516209176) (lf 8412724189696705167388) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8657575969) (lf 8560289124092278980616) (lf 8657575969) (lf 8657575969)) (lf 136904835915977) (lf 3342673))) (node (node (node (lf 13490004101) (lf 1116999921246863400) (lf 13490004101) (lf 13490004101)) (node (lf 12550791341) (lf 1008916279237279788) (lf 12550791341) (lf 12550791341)) (node (lf 134155184283858) (lf 127552879132686) (lf 134155184283858) (lf 134155184283858)) (lf 2089207)) (node (node (lf 10671546515) (lf 1035951072684589152) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 9150593983432754987092) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 8560280130087163756576) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17249067199)) (node (node (lf 103914654638221) (lf 6641539521041959993372) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899919622172) (lf 6051162634893771505672) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1859683) (lf 8707863110767084290118) (lf 1859683) (lf 1859683)) (lf 3195157)) (node (node (lf 8265006124671624773784) (lf 9371720695450234617886) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 7305604284502109274124) (lf 1728707) (lf 1728707)) (lf 68726792429613) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 9150395800859894513704) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557309112518) (lf 8191201122429109239820) (lf 127557309112518) (lf 127557309112518)) (lf 8657903697)) (node (node (lf 1171471) (lf 878304193998700596) (lf 1171471) (lf 1171471)) (node (lf 12684992653) (lf 7822284277342989189172) (lf 12684992653) (lf 12684992653)) (node (lf 6510256153) (lf 8191093043734633545754) (lf 6510256153) (lf 6510256153)) (lf 16980598971)) (node (node (lf 32437673631771) (lf 8264843990133075312664) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 16577036300) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 8191291207615796346916) (lf 140202699612319) (lf 140202699612319)) (lf 8658067521)) (node (node (lf 122606352326807) (lf 7084324429206577840156) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905906333) (lf 8707556831907562078216) (lf 139100905906333) (lf 139100905906333)) (lf 1099008067021611234) (lf 3309863))) (node (node (node (lf 11074084997) (lf 1135014318682636312) (lf 11074084997) (lf 11074084997)) (node (lf 6912598055) (lf 1144024267790204968) (lf 6912598055) (lf 6912598055)) (node (lf 15906611405) (lf 8560226075896518934540) (lf 15906611405) (lf 15906611405)) (lf 1859795)) (node (node (lf 14026907785) (lf 109964250579008) (lf 14026907785) (lf 14026907785)) (node (lf 3154485289) (lf 1035937878343729216) (lf 3154485289) (lf 3154485289)) (node (lf 16846151899) (lf 8191291202118238208026) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 981886983952621714) (lf 7822194189957278826520) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138001528627387) (lf 12013797408) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332689952801) (lf 8707908141265799938108) (lf 53332689952801) (lf 53332689952801)) (lf 1157564759124410592)) (node (node (lf 35736342749213) (lf 7896071240443822080028) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 108860778528776) (lf 12953575583) (lf 12953575583)) (lf 1908841) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 900815594528817196) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 87970459942926) (lf 14430150867) (lf 14430150867)) (lf 16712114357)) (node (node (lf 3557007385) (lf 1008922877850550356) (lf 3557007385) (lf 3557007385)) (node (lf 1466515) (lf 1144031966519083094) (lf 1466515) (lf 1466515)) (node (lf 123709890977949) (lf 108862389141536) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345131228)) (node (node (lf 51129505521677) (lf 1008916277895102488) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 17181335680) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025113761) (lf 127558247841886) (lf 123710025113761) (lf 123710025113761)) (lf 3178765)) (node (node (lf 10805829785) (lf 9150611967044938924060) (lf 10805829785) (lf 10805829785)) (node (lf 106115557171361) (lf 6936615359831718608908) (lf 106115557171361) (lf 106115557171361)) (lf 136904835899561) (lf 3178845))) (node (node (node (lf 13490266249) (lf 878300894926897196) (lf 13490266249) (lf 13490266249)) (node (lf 12483674284) (lf 8265105209906579554348) (lf 12483674284) (lf 12483674284)) (node (lf 122609976631495) (lf 8191246159524894654478) (lf 122609976631495) (lf 122609976631495)) (lf 113643749955258445950943288)) (node (node (lf 14429642887) (lf 1035953271707844708) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 9372063005305799114848) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 9445777888822361391136) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099733975230)) (node (node (lf 846764701413228684) (lf 7895918118056491204636) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472891) (lf 7674476113383164837896) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 9445723872015111913552) (lf 15369789603) (lf 15369789603)) (lf 3162395)) (node (node (lf 15235063971) (lf 1026930676807270430) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 8559982881516640485388) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 139104127393965) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 878296495538143256) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 9150422822457658785832) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747592) (lf 114358605185036) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1007733)) (node (node (lf 9961593105864873598986) (lf 1008913530995081268) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304812884133) (lf 1008916279774150708) (lf 130304812884133) (lf 130304812884133)) (node (lf 1549291054145634328) (lf 8560136011600552755226) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1144052860663316666)) (node (node (lf 85232590957988797898440714) (lf 900806797093486616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 1112511163147206668) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479582) (lf 108864268189756) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926620958785)) (node (node (lf 105014032031887) (lf 8486276978811053899804) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 90169080578056) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1099008066820260004) (lf 3309873))) (node (node (node (lf 1006706695) (lf 878300893853155356) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 9298113868637915480104) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 9445723834631716569100) (lf 5436465223) (lf 5436465223)) (lf 2007157)) (node (node (lf 114358739894408) (lf 1026927930309902400) (lf 114358739894408) (lf 114358739894408)) (node (lf 532527) (lf 9150593972437638709312) (lf 532527) (lf 532527)) (node (lf 9224371956933029675162) (lf 8560280126788628873242) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180221)) (node (node (lf 33537319477275) (lf 9297933715856727310360) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325083) (lf 12617932860) (lf 12819325083) (lf 12819325083)) (node (lf 6510321697) (lf 127556637229126) (lf 6510321697) (lf 6510321697)) (lf 1157564758855778496)) (node (node (lf 53330676293663) (lf 954873082634993692) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 127552476479496) (lf 17114325179) (lf 17114325179)) (lf 7047274537) (lf 3227975))) (node (node (node (lf 1188972292462395396) (lf 878304193193394216) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128105521160329) (lf 8412526040109193527340) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 7305649321597894688782) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547861)) (node (node (lf 10182836931263069306884) (lf 1135023667417153620) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 103916265447589) (lf 1117018065336205412) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218709) (lf 127554087092256) (lf 139103322218709) (lf 139103322218709)) (lf 9335178535360133824700)) (node (node (lf 6241624093) (lf 8265096191712208519192) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 1112510067527876678) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 140753058660456) (lf 141302345474209) (lf 141302345474209)) (lf 3293453)) (node (node (lf 15100813471) (lf 9372080982320913285148) (lf 15100813471) (lf 15100813471)) (node (lf 869299194305118368) (lf 8190993956846249820172) (lf 869299194305118368) (lf 869299194305118368)) (lf 1117020816129425576) (lf 3342685))) (node (node (node (lf 122891) (lf 954870334929666092) (lf 122891) (lf 122891)) (node (lf 4094009381) (lf 9371954890327439704108) (lf 4094009381) (lf 4094009381)) (node (lf 1108007568553951430) (lf 8191291195521168441358) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284712)) (node (node (lf 270361) (lf 1117019164512288870) (lf 270361) (lf 270361)) (node (lf 1466519) (lf 806221308240166920) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 8560136017098110894116) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841377)) (node (node (lf 990895282853224588) (lf 6346436651858344083484) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103916399599773) (lf 5682236760618164142088) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930430971941) (lf 8707908152260916215888) (lf 59930430971941) (lf 59930430971941)) (lf 3293467)) (node (node (lf 29140078370853) (lf 7084324435803647606824) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 7674566187574735667212) (lf 127008023060679) (lf 127008023060679)) (lf 138554371571884) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 9150359772062875484200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963880284776317062) (lf 7674584201973245181964) (lf 963880284776317062) (lf 963880284776317062)) (lf 1884334)) (node (node (lf 1206988891270258698) (lf 1135014320024813612) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7315234829) (lf 1008916279371497518) (lf 7315234829) (lf 7315234829)) (node (lf 6510272597) (lf 87971265249306) (lf 6510272597) (lf 6510272597)) (lf 2056315)) (node (node (lf 828750302635278472) (lf 5829873772398985314328) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 16577003528) (lf 2023575) (lf 2023575)) (node (lf 123710025195735) (lf 122056797306916) (lf 123710025195735) (lf 123710025195735)) (lf 8658083937)) (node (node (lf 52228882915343) (lf 8264898035527627112476) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 7674485120582419595272) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132963) (lf 9445777921807710224476) (lf 130307766132963) (lf 130307766132963)) (lf 3277089))) (node (node (node (lf 872488965) (lf 109964250251288) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 9371810772940340330536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679555) (lf 140746884644876) (lf 1679555) (lf 1679555)) (lf 2007251)) (node (node (lf 9597722761) (lf 1144021519816441908) (lf 9597722761) (lf 9597722761)) (node (lf 3154436111) (lf 1026930678686318650) (lf 3154436111) (lf 3154436111)) (node (lf 6241869851) (lf 127553684439066) (lf 6241869851) (lf 6241869851)) (lf 68726792364093)) (node (node (lf 102815008776339) (lf 6641584554839210524696) (lf 102815008776339) (lf 102815008776339)) (node (lf 9150449853405299277976) (lf 12013748250) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 129754989428796) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969569)) (node (node (lf 8191075032088930599054) (lf 7084360458003596869660) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 8707601867903835865096) (lf 4362592303) (lf 4362592303)) (lf 128108608643271) (lf 3424567))) (node (node (node (lf 11208302727) (lf 963877533110681628) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 9150593959243499175976) (lf 1384489) (lf 1384489)) (node (lf 6375989263) (lf 9445795892225754628108) (lf 6375989263) (lf 6375989263)) (lf 8389566549)) (node (node (lf 188435) (lf 116561655914580) (lf 188435) (lf 188435)) (node (lf 1369129474180087848) (lf 9372081002112122585152) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 68725718556701) (lf 7674584212968361459744) (lf 68725718556701) (lf 68725718556701)) (lf 141304224653533)) (node (node (lf 33537051025421) (lf 7084360455804573614104) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 16577593424) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510223393) (lf 127557308317776) (lf 6510223393) (lf 6510223393)) (lf 3547567)) (node (node (lf 10625756950164884652056) (lf 1135017067730141212) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362575905) (lf 8191291192222633558024) (lf 4362575905) (lf 4362575905)) (lf 136904835916005) (lf 3211601))) (node (node (node (lf 92919001325703) (lf 1008913530189774888) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 8412580083304722071596) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14765695186) (lf 114358739402766) (lf 14765695186) (lf 14765695186)) (lf 1040503)) (node (node (lf 10671562903) (lf 1117010368419266646) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675520925874) (lf 1144052857240010876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9298167940976811344076) (lf 8560181050895361425440) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17249067259)) (node (node (lf 103914386186381) (lf 9150593950447406153752) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 1044956071842349148) (lf 68723570810925) (lf 68723570810925)) (node (lf 9445746397716005126304) (lf 9445669823322025230406) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260687)) (node (node (lf 12953329817) (lf 7084324430306089467934) (lf 12953329817) (lf 12953329817)) (node (lf 1597507) (lf 6051225687487578062860) (lf 1597507) (lf 1597507)) (lf 8389501029) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 99517145063587) (lf 7084360464600666636328) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912455614601) (lf 103363488743436) (lf 114912455614601) (lf 114912455614601)) (lf 893033)) (node (node (lf 11611119757) (lf 109964250431534) (lf 11611119757) (lf 11611119757)) (node (lf 12684992677) (lf 1144024268192858158) (lf 12684992677) (lf 12684992677)) (node (lf 6510272537) (lf 90170288537626) (lf 6510272537) (lf 6510272537)) (lf 8255266875)) (node (node (lf 828750302635278472) (lf 7084252369413516525592) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 1112473779751305228) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 7674737337554715590692) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 105014166282395) (lf 9297915703657241051164) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 84671522357256) (lf 103915996946589) (lf 103915996946589)) (lf 130307766132901) (lf 3227941))) (node (node (node (lf 2483134469) (lf 1026927927625547800) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1026930677478359080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832771277) (lf 9445624755439914237964) (lf 14832771277) (lf 14832771277)) (lf 2056419)) (node (node (lf 14026924169) (lf 1026927929907249210) (lf 14026924169) (lf 14026924169)) (node (lf 1564847) (lf 954873085050912832) (lf 1564847) (lf 1564847)) (node (lf 16846135515) (lf 8560181047596826542106) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672121417788)) (node (node (lf 981871590655615122) (lf 9297915701458217795608) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104750433446281242) (lf 999897533902471194) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8657838175) (lf 8560181066288524214332) (lf 8657838175) (lf 8657838175)) (lf 141304224751809)) (node (node (lf 8191210140077751713934) (lf 9297996768450533867548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 8191201120230085984264) (lf 8523341855) (lf 8523341855)) (lf 15504007335) (lf 3195197))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 13355835527) (lf 13355835527)) (node (lf 3825541129) (lf 9150620980841263448104) (lf 3825541129) (lf 3825541129)) (node (lf 15101206733) (lf 7674539167076483022862) (lf 15101206733) (lf 15101206733)) (lf 16980582645)) (node (node (lf 14161240211) (lf 136352865214584) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 1008923977697722454) (lf 1482931) (lf 1482931)) (node (lf 12839492372788973043740) (lf 103364830920736) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527037)) (node (node (lf 4093911069) (lf 8265006119719660945432) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504365) (lf 16577790056) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490653) (lf 127558113624156) (lf 141302345490653) (lf 141302345490653)) (lf 3260681)) (node (node (lf 88521357631641) (lf 9150593952646429409308) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288241696) (lf 8707863076682223829000) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136904835915945) (lf 3211609))) (node (node (node (lf 92919001325701) (lf 1135014319756378152) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550774947) (lf 1144024268058640428) (lf 12550774947) (lf 12550774947)) (node (lf 16376365269) (lf 129751902421006) (lf 16376365269) (lf 16376365269)) (lf 2023655)) (node (node (lf 14429642899) (lf 1117015865977405536) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 9371954912317672259668) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 9445723845626832846880) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358756543)) (node (node (lf 121506840682637) (lf 6862900449926877265948) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187765) (lf 6936606350433440595976) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 9445732873716808532038) (lf 6913040483) (lf 6913040483)) (lf 3227925)) (node (node (lf 1335331) (lf 900825489194090526) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 7674539165976971395084) (lf 1859779) (lf 1859779)) (lf 139104127590605) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 9297969753449839362088) (lf 95119098552453) (lf 95119098552453)) (node (lf 114362699792520) (lf 8560136003903971360780) (lf 114362699792520) (lf 114362699792520)) (lf 1056873)) (node (node (lf 9961448981879698046982) (lf 878307492533633076) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906349229) (lf 8265006135112823734324) (lf 15906349229) (lf 15906349229)) (node (lf 8120868889) (lf 8707601877799440515098) (lf 8120868889) (lf 8120868889)) (lf 17114816731)) (node (node (lf 85231410240267290920763402) (lf 9150287705672744402968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 936847138179645452) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 9445669804630327558180) (lf 140202699579551) (lf 140202699579551)) (lf 70926889394241)) (node (node (lf 122606352326799) (lf 900814493943431196) (lf 122606352326799) (lf 122606352326799)) (node (lf 7084401006900703232156) (lf 87970057289736) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9003074085041039229092) (lf 3178801))) (node (node (node (lf 11074117765) (lf 878288799225069596) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 7896161319033439420456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738445) (lf 9445669791436188024844) (lf 14832738445) (lf 14832738445)) (lf 1859763)) (node (node (lf 14027071629) (lf 954870336271843392) (lf 14027071629) (lf 14027071629)) (node (lf 385069) (lf 1117002671636545600) (lf 385069) (lf 385069)) (node (lf 14967070875) (lf 8560226083593100328986) (lf 14967070875) (lf 14967070875)) (lf 141304224768221)) (node (node (lf 1286173) (lf 8264916047727113371672) (lf 1286173) (lf 1286173)) (node (lf 12685107355) (lf 16577200160) (lf 12685107355) (lf 12685107355)) (node (lf 70925010329633) (lf 114362497499206) (lf 70925010329633) (lf 70925010329633)) (lf 1157564759124410560)) (node (node (lf 53328528793629) (lf 8265006121918684200988) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114341567) (lf 114358336749576) (lf 17114341567) (lf 17114341567)) (lf 7047274597) (lf 3547567))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 6862999537914772619308) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698602707) (lf 7674566188674247294990) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 5704491033) (lf 1026937276360065108) (lf 5704491033) (lf 5704491033)) (node (lf 1482805) (lf 1117015866312949856) (lf 1482805) (lf 1482805)) (node (lf 139103053766869) (lf 114359947362336) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345131196)) (node (node (lf 51131384602653) (lf 1117002668952191000) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 17181892736) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490593) (lf 129757271130206) (lf 141302345490593) (lf 141302345490593)) (lf 3195149)) (node (node (lf 106113677910169) (lf 9150620974244193681436) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728441) (lf 78074720927756) (lf 141300197728441) (lf 141300197728441)) (lf 128108474212521) (lf 3195229))) (node (node (node (lf 110512261243017) (lf 878304193461829676) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483657890) (lf 9371909854331165917228) (lf 12483657890) (lf 12483657890)) (node (lf 122609976631447) (lf 8560181040999756775438) (lf 122609976631447) (lf 122609976631447)) (lf 141303956283625)) (node (node (lf 7895918115861830975622) (lf 1117018065000661092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 9372081019704308629600) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 9445795903220870905888) (lf 53332690001951) (lf 53332690001951)) (lf 2105473)) (node (node (lf 990879889489084556) (lf 8264852999531353325596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 103916399665325) (lf 8190984947447971807240) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504007331) (lf 8560289163674697580624) (lf 15504007331) (lf 15504007331)) (lf 3195163)) (node (node (lf 1368227) (lf 1135017067864358942) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 9445426597056309575692) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 138554371768524) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 878297595049787416) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 9297996775047603634216) (lf 125905424130181) (lf 125905424130181)) (node (lf 127557309112456) (lf 120955675049996) (lf 127557309112456) (lf 127557309112456)) (lf 958563)) (node (node (lf 10671480967) (lf 1026927929504596020) (lf 10671480967) (lf 10671480967)) (node (lf 130303739076749) (lf 1144024268595511348) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956256280) (lf 108861986488346) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2072701)) (node (node (lf 102815008792731) (lf 7822131139562495524888) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1044933529236733964) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621446814) (lf 114361826410556) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 8657838145)) (node (node (lf 122606218076303) (lf 9297933718055750565916) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 7305649318299359805448) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1099008067021611172) (lf 3375413))) (node (node (node (lf 4764803079) (lf 878304192388087836) (lf 4764803079) (lf 4764803079)) (node (lf 15503515811) (lf 8265105207707556298792) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 8560289126291302236172) (lf 6376005711) (lf 6376005711)) (lf 8389599349)) (node (node (lf 114359947870348) (lf 1035935129564659776) (lf 114359947870348) (lf 114359947870348)) (node (lf 4362444841) (lf 9298167925027583557696) (lf 4362444841) (lf 4362444841)) (node (lf 1810525) (lf 8560289133987883630618) (lf 1810525) (lf 1810525)) (lf 139105067049149)) (node (node (lf 51129505521691) (lf 900815593186639896) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001528610971) (lf 16577429564) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010313297) (lf 129755660517446) (lf 70925010313297) (lf 70925010313297)) (lf 1157563659344150720)) (node (node (lf 35736342732825) (lf 963880281889751068) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 129751499767816) (lf 12819226783) (lf 12819226783)) (lf 8121032805) (lf 3260743))) (node (node (node (lf 1188972293469052932) (lf 878307491728326696) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 828755251310133384) (lf 9297969755648862617644) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1744981) (lf 7674584203072756809742) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 10182981046451145162756) (lf 1144030866671910996) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 134702591025317) (lf 1144039663100477540) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890928797) (lf 129753110380576) (lf 123709890928797) (lf 123709890928797)) (lf 9445872510601273245884)) (node (node (lf 51131384569869) (lf 9150539907251877609496) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 999907980940656710) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345375905) (lf 140753327095916) (lf 141302345375905) (lf 141302345375905)) (lf 3326221)) (node (node (lf 10805813401) (lf 7084306415907579953182) (lf 10805813401) (lf 10805813401)) (node (lf 1153027620231151800) (lf 8559928838321111941132) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1049465172316979368) (lf 3162463))) (node (node (node (lf 221195) (lf 1008913530458210348) (lf 221195) (lf 221195)) (node (lf 3020201997) (lf 900818893197967406) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568553951382) (lf 8560226076996030562318) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445854497302812360888)) (node (node (lf 204809) (lf 1135033563021803622) (lf 204809) (lf 204809)) (node (lf 1564839) (lf 806222407751811080) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 8707709969688055742500) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841345)) (node (node (lf 1302559) (lf 6420223628153316507676) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 5903597689503081414664) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418583777378) (lf 9445777915210640457808) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3440927)) (node (node (lf 55528357437477) (lf 900814494748737576) (lf 55528357437477) (lf 55528357437477)) (node (lf 118210990497927) (lf 8117288045344570212364) (lf 118210990497927) (lf 118210990497927)) (lf 1135037413527748780) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p29507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c403874b1e0303fc02d4eff8d4e133277ec03f1c8d3bee080853d03993be601f8ec09def0b140e6423184b20c22114c231002608a277ac6570db9066e0cd83089de712b431d4d939b26390a778c3250e793abe4cf81e314d11dde40387769bcf0a4472947d79bce1f5a3edceaf0fb53bbe128805e9ddb1d2c775c8070ead3ba610c82629dcf004c7634ee587da10b2771c03f1dc300a47604edf804e3ada76ecd210d4234a276dc3cd1a513b661688d929daf12ac2744ed5892a133a769ced31872052c5f94ed3828e057c65d4ed18d2e1bd2724c0271c91294e5288a490e06294a767c2f102190ab615683089d4f1bb47534ecd8e96016a762c3b51d8a06b21a1c2d107760d0a765c0171c613b2616883429d8f0ac41394ec585ea0f72240c67109013b0e3ab88070e963b06080805a955304545544ebf85223af60f982769d7719ec39e47f390021fca75cc5570dd61cea75bc2511b5d38fe71f82a29d6b005c09a4eb386523a261588e88936b12444da4eb18562395a742ce85026536e61588db89d5f1fdc3a74ead88c6132a755c10100bd3aa672f87c69d4f0acc3044ea581be3a8e3a5876d900e1db23a6c7f90e9a017a750c30107b93a7e3a687f90f353a762988a6483af039c0eb4e9b8eb61e1c0e64dff9caa1bac28c86711bfd3a6607e80de8edf1fe43b74e9784a23a5607f805f8052017a749c1f304593a460fc80229d1f07143bac775100a1e0270dc4ab1c351e2e3d8878a9bfb19c46fe4e8d8562182a745c3c703953a2613c801901493a1e25a842c9d0b007c2164e83865209da740c4b7026139fe0fc82788d8b155c3624e7d85ea0bdc2404e7b87be39e61d882af04f139de379851c9ceb0a941344e61806e3982739c3ef0c7539c6255842c9cdf0a446e84e6d8a6204040e64e6b83e6089a3d7c8070f5d39a618e83dc9ccf14a42664e6586360f7a731c7f70fb6118c2674e5b802204ca702c03703e6396a3afc7b10ebd108e21184211c09398614880928f0f1fdc3c34e4184f2390413a4e5f900e1f5a6dccdb904f139763758e429cb70a441134e59854a395e05280430185395625586eb0a9e1472729c2b11ba1394601380849c9f10a4726c6710cda1462725c1f30045392604187550eae201440387750e960464003805c9c8f009c02e4e458276389c0648e028ef71fdc3bd4e4385621822720c1f3054538fe15881f304f138f629c854719b11b16375851c8d731ae4362863a9c77256424c8ae49c7316a43014e37851e07cc1154e35884e38ce16a82d3004538c615880a48f3b1f9c3ce4e2f8dd614626bdc7cd0fba112c21084ca9ae735cc6bd852d0a72360a6bdcd731aea14946bd4d738a5e151429d8d729c5b0044715c439012538a621a842c9c4f01ec016814d010508ce1198d8a9c4b0c84087469981de11fa1dec66d077a1a6237ac66d0de9388e19182669c430b3c18b82e69c3f016c3b0c761100a1d2270ec2f505e206ba70dc55109d938660428e17889638563af87b10f99384e1db83de88df19ac2374e118ff21d326d6c66b1b59383e1928dac865b0b2c1964e0d85ea0bc40d24e0b8952061c08c4e0986020f8a703c1e307c1381606481189c070464700cd9d0ea911be2ec846e9bff03cc6fec4550901204e3de87f90ec91ed63da87b710211e8e40087a28f53204c3d44dfb847616ca6fcc5870c7537de33585d50cfd37663358dd89beb0ed41f14df38c621b6267ec3c10c0d1e960ae8bf08e8f1d1c3d24387859e0e1c189865b05cd1ffe40087fe981733f41418c0a9be3195c36c42eb859e0baa6f7c6910dad37b6167831305cd06ae3d087fc834f069c18081aa97cb05145f24deb838e37a63ab8de7900e1e0a6f2c65b0db1378e3a387b49bc315cc2ca4ddf8cd619446ed82f30cfd37763358655063219fa6edc5730b651e8640687a08d331a6437a47f190261fc26ecc64f0cfd375e32f82e89bab0b4433686990c750b9616782e485d30b3c1744dd38d160cae165832a9ba307cc1394a3b864228ea6e7c0e5021924ee49d8493126928ee075810c8ee31fdc3b846df88aa11aa36dc4b1025d0b8e16782e28b3f1b7c31186da8b3319ac328896287cb19ac51d41118b3218942cf410982220bd408443e187ca0bc41f04a25944e288c3818a249b9b19742ca4dcb8e560edc37a4dc98642099a0ebc31d03ae043a520c2ff07bd10261f584088d0b19ac237c3230d09119e233862708dd259616a80ed1b2909a6375860884c7098c179826892c70c8c341495f92c6257c4b2848712cd28fe192868494770c943414a37946e29045238487147528de51b8a3f091228e251bc48d092628da4b1c95b12c612244ae495b891a124c4ad4dc78aaa147a6e2c6510cf9370e0798517078611fc31886f49b831d6c6dfc7f70fb536f6015824d00b936ee2188db9804210b26dbc2990bf51e4e3f387929b6b12cc31d4db3896e10b26ccc02f1b32021603d80849b6309246d7c03f00b936b63278680813701f404d4dab8646097a6d4c31d07c51ee640287b88f1b1e34403874a9b4f03ec0e34da58082026a6d1c7551b4320143b04d9f82060c226cec8050ee9366e3bb88070ec536661038d978eb21e3e3fc878e9b2b19bc11d83089b270ef434c83429b23084410f8022949f16dc2e08a4e9b1f03ac23f4d8d80a2102a6c5c56f0b45) (q (ReplayFast.packedGroup 6 0x123c02d50378ed61f3281ac541089540ce3a987cca0631b1c273502f8f2a1f22816ce1500f53aa675484d0884b129c212502b8a9e13b2814cda12039409e00b8078a04b12dc0d650198cbe4062811c6951d9140860158ff28f1b1e34103501f8ae618ea80ec041088a026280dc76b1f99406611082e4a00b0404802501787d612c42165015853209ca809c6a10a861342808c30d0ccd403680680dea01f12c421b8fdaa01b001c02d4fe981923fa2805c7d10d553f5e0c2852b1fad402606f87710e9e016a803c6eb0a413b067ab8fcd0ed61f72211c029007a3b043a587490eee36842115005807a3f62801c7950ef1400621a85fa9fff03cc2414ffd886a3f6a7fdc4ab1c511f8e09d84a9030613fc3f087e30eee1e5408c800701053fe63b987dc9f1f07cc7c742ad85520ab27fbc48b038d06860d081a306113d5e2958f569feb3fbc77c4ff39df200fc794c4431e513fc625584e69fdf1d2c7758f1a8a53009c2948ef89fdb084c0114feb85e206a27f4c1831fcf12a408c419d80960134184419b833a066a7f2c4a7030204647f1c775038d1f4e25381810fa53b0e01e8ec29e7b129c0c08f3d02313f8600c822c9fbf3bb477c4e9988c63a627eec47908b93f6e1f5842c9fb306142988fd79f9a3f560e38fd38f0e1d9a7e8c05306113f362238fcc8847060421180989f9f032406f4fcd830a02627e5c0490fdd3f260208445030204ec7e3c0991b4601ea6d7c24d1b5d14a63a58eeb1c4d132629484c89f7f10e47df4fc584e6004c0494fc38b52177a7e0c439053e00dc0494fbf8532024a7dec07b0ee21d6a7ddc76f0ef13ee613f80849f6f07e42bc4f9d8caa3e727dac1870f6d3ece223818701393ec62ae84ec9f5f197c1754fad819205043344fab83f2166a7d4c2270456164c1734fa78d8e17f27d2c3f5054a3e8e2d086068fb31e543ec4fa18eb2384477e4f918b1e3e427cfc2b104f13db62238f6c9f3b0c643404f9b803a08aa7ccc27f04923dbe7b78efc9f2f0c641734f519b423d446d24f9587ea3e4e4098da49f0b09fc1248f849f233c3c7bb4f8f852608aa7c6c27f04923e2e7288f899dda391a781cf031ca13e1e0048d989f0b39447c1c7591c223a527c0c18d01493dfe7798e289efb00f43ab4f7b897218ea7bcc2b11e193dde21a85f71eeb1b3435d8ee59de63b9431d4f739ede3b7a7b8c03f0eaf009c0ad80ff0eae01ea7b7ceed1ca13db60c380989ed7368c6d24f699dd602227b3c6c10c753d9621a8f638d8e17da7b0c7631dd6021a7afc4570a2211fa7aec2491df93d6e0e880a49bf316346fc4f598e421b627abc4a30995367e0828d9e9eab11ec07b4f3389463cca7a9c75f00f53d461528f0c9e9f0ee47644f4d89fe1f943df4f4b8cb21b627a4c7b90e9138e63758e389e8f03240a281189e8b1a6c1a14f4386123d0607680f100453cfe6d080989e7b1dec3b380989e7718d42ce4f398b52101279bc24900563cd601e80ff00b11d063a0874900b9165e32e85969e67149426547458092008a03ec0c9094e01f43a282a501361d8c3bb800d1e3a07bc741474584e609d40f783290e8a1de408e4f318af6081a797c02b04920172796c7630eee3cae06481189e5311cc3a487b901053c3e0fa8f0e865f182c28f85a108e20cba793c75f1e3d046e253811a902f1eb440b4f258b5a15e2791c4b70d893c862b985969e3f056c0434f1d894e032408e4f1b804e01ea78cc6eb0c053c5e25487b69e2b00f404c4f13850e3942788c28710093c3e2c485a50af139162d486069c1700f402d4d8b807a026a4adc04f014920360398406901711cc19748079dd620160168084900301043fcc47301051fde0c386690feb001c04c47ef8b5210223f6c04101051f9e01e87551b42026a3efc04907d6392a3e9c07f1c891ede0168e028cd301fc70542338cd208ca372c66108d51b8e24c895a8ceb19a46c545a38cd2168a333c6650ce90fee33386e487f3199c371432f87d20fea165c2cb065d045e03f8116823b01fc08e411b80fe046a1f9c3e907e50fde1f483f887eb0fa41fb411980fe046204ec07d01390b6e16482da812f01f404b409980fa0262041c3e907e901ee03d8082810f01ec043408980f602223d6c7b70f590bb640082ec8f6320043f747738f621dca3b5c7b10ed510964038424801b201c00647d1901a202a3e1c80d0fd908de3f382368f7b1fdc3e947458ff21d123d3c7f90fa11e563fc87bc8e8320143a04743900a1f7a2f1c7f50bc510963e1842485db1e9c17642378f2a08da006c74300191d163a2800c8e831d040064da5888a01f46d24e0f8cd6383a6fdc66f1bf51a6622c86989bef0c8c6fb4ddf8b8e377a6edc66f1bb5372e3368dca9b8719b46e14a3f8cd628fa6e2c66b1b89258e335896288170fac205440587d610126c6c3eb1b1911761f6845c8d0719ac341467f8cd619fa33ec66b0cf9034616a80d08d0319ac34042e7859e0b9a2d9c66f0b65101e1f584068af30fbc2bc4d8f8ce2363a23ec67108f91216338848488ff19c423f44838ce2120a786c2931ba116662ea85988fcb1fdc3f24e0380f605040648e0301113b3604287578eae201c7664ef3895e3bca725c0351c953c2e2ba80229e131a5413b4047808a011c1844f078956154428d4f0180523c023a9c7b10ea53c160b286da9e07) (ReplayFast.packedGroup 6 0x34d47db8ef280db12b405e806d08d6194c4a94957811a24e44ab823d095612c40098955035e03cc18382fd08523d1413c8f630c020a8c6c68fb7006a3bcc36184eb0ca6177420d8952927308f425584b1002625540d7830705fa3874111899f1de615cc49c85870c0e09b44e1808d0545270e1ec86cb05d20e6a49cc4ab096209ec49c8aa50532270625090a692af12ac11e84b1002625540d7830705fa255c4cf8ef30ae6180a4cfc6c30cba13aa4abc23d095612c40098955035e0c1c17e893902fe128421486090c063d8c15289570d961b0c77985a5138209ec046899f01722e4c3db8b78938309ec012808d0f3202143aa8da113821edc62849c1807a025a4abc603095612c470e84eb0e6a194c6408ef292ab0efc1dd827892a7254c4e08955091a255a4e0c491091e2b5a4a9cacf12a612645694939895612c411e842b0b6a24e427586c70d961b0c7a2899b035e0bf418380f101da3bcc57881f9004609dc5528fb70c0216d470e868303b61cf24cfc08d054600d405e499b860642124b7c441013924f62148e61011a0ba413b83a11e8924e63cb90988f3716b46c6479789ae08f4358c65307b7076c39f43d387b21cfa165cd45030e319a11ecaeb09d6426c32e89e30ca618a431081ed096212bc1ec905b07a60f6c25684ab0e6a08f430082791c82007400c81f303ee02cc05b830904be03dc23e85a907fa28bc1658cc11b1235f429689c0859728bc65882cb0bce270c4fa8115154d0b2e4fb8aa9138d08f657584eb213619744f1865303da0f641ed84290c0e0a94155823d1cc202cc05b825f0bba107c847893c847b181c1528aeb09d6426c32e89e30cc2194c31081ed096212bc1ec905b07a60f6c1e284ab047a07cc13b827b05961ac449c87968f332fd406490a28f2f425c84946b184f6176c2ee897b048e2b74163840d0f321e5c3cd8eeb1b4238444b788050d6125be4cd802900ba25bc01f81411835266e5c28da51f662f0a4b7c02900ba022401f8c1a859707b425884af07b2416c1ed83d315d6426c31084eb0cba194c33089e3047a07cc13b827b0c0e0a941e284ab0596176c2ee824715ba0b1c20687971b4231e46d28c6e859707b425884af07b2416c1ed83d315d6426c31084eb0cba194c33089e3047a181c15582a5095612fc4f2893d12f6099c1658251179e2ecc5c5896f172925ee01a80751d2524f630382a50852114c4bd49398c0e0a9405c908e847b181c15582a503da12c4257905b095a12ac25f82a304ee006411e847d081224f42078411054625ec49c899a927b0a8c05e825f081a24f44cd8a1b13c9266e50a899b0bce267a49ec2a3127a24e450dc2cb04a2092c5d34939927228561438281050a300a49ec2a313ca24e41408c0a927324e406a8a5d0bce297a49cc93d0bce24e24f2cc831981278e21485f6925b190c80847478e8e2042358cbed16d600fc014805d1d3e0b1a165ca1b13c60b2c4c585bb13190b2e08a892d14a22854345864906ae1ac416588098f522022496c5bb148a126449649e393ca16ec4f14a1b943a16ec50d4ae18b8a16f457050a7994e31b461190a59f6a3552851cbf5182e2f7c73f8c3ea14319bc3368602a13f10a4049801304ed42760288408a1372bac2759099895a11aa597cb2f1951425e0649097181e2f5c73f8c20a12f20143aa8da10c1e425663690871aa9424e3078ca6a12310ac17e80551c652cbe6938d571cfe31ba552c223022127ce3948602938327044f9811515492cae5978b2d165642362398d798a5a2b3a69ac5cd0d0532e6064866892df061c0a1896e99031694341497b896212ac4bd8cc10c3232e24bdcc83019225ec69a81430cd218646404d358c32347a4bdc6191af125be4bd896d06a625ba641cd891a6a4234641508f896212ac3078cb10c2635de68f8c7f1aee42360648e7f828619a2658c613196d19a67d98d9b0cd12bc613c8e7f05a63bca576c6010e692bae0f684d70d861cbc39286031962257e4af86e315d32ba4247848b15d92ba6575849515e11b8e24b86e309222ba2845c5c91bb52d7e6d28b5f1f5a2caa11ec42b003a006400980f7047942262d28ef29adb011c03c4add8546096c05e4a2f945e17042e28adc945f28cc2df8a2e996319bc25684ab08fe0bf477985ad08f931e66b68cb11f6631e2843c4471b163ecc5c9508585f20efc73f8ef2a10712bc25882b121023d140548e40a10307b482d8e88a0ff118c83c507d82fe146a83dc7f5023141e60ad90651b82132a83bc049080d13c602083f489d713ac21484f0a0eb14e422544238272108a839c4b70322146a7a3c4a71e8d41c614c8276a0df118c799506d807a362c15a8e46a0d710a419b90698266419e00e8276a0cb00b40ad807aa0c70cdc09950618bb2258a82fc3fd1bfa0c142d9423d804638cc11e83089f971a4c216441188223f2a82ec73d0e76193c4b1505b87623b2282cc65b0d2a3b2417883b91e1a0b9282bc3a9079d18b6310862d08d541561c98e20a0a71a4437a5051801e1022827c43108a5399e2518e66a09b00bc14580849b3315f46cc502d82aa40b481a504b8d3e17f2824c165096213a2823c6c70e7d41162a78e2ea0871d7c6bd5041804e40fe0aa807aa07b40cc2254f3f9e7e1d2281dc66b0bb940e677590390f8e112a81cc03f0eaa1d643dc8e110106))) (q (q (ReplayFast.packedGroup 6 0x287413782c51406179c504426f9d5e179c533420980da05c4258892704de0a1c10480d3013e136c50d86770f3509be258806d02e2027c104826f054a12ac50e426f924e08240698625096212bc036817102de027c26d84ad1c823b64764826f0c160c0417f80bd0cee16cc06887df0f2e1e6a493c20900da05bc612806d02de249a4e0c42b1c95249e3098c1c8fef15f4611479b826e12c4255879b010e1d546378d570f3232a23cdc137096212ac3cd860d02de12c425589c08f37319c0438755194235143cccd9d1b42111c3fb477b8ef61f2a20ec1f31ba208bc11482ab006a099a137ced920b61ce2104c0d300da136c4f186511435064e12582d90415034e258806d02e2027c26c8193049a10744b1826f04ee0a4c13d84db13c612ac25884d902e205bc3cd82a5026e10a410484530172078c39f85d304c6034c3cc8c5b18c62aa463647998af6098c01680890eba1d543ce87931b421e642238a511b162e3a3cccd231aaa341c12582c704160d741a38a1e81a712c42558799159e249c06984b10956302465c8be681a7092c16c80d2924f12c42558c1519722fa2069ca0f142e249c5068a11069a034c60a866917d12b3e5ea8bd315530b641258a0f142e0d34506420993c612ac258841d054a08245538b0b159e2f62553c4ab09622a9c5548b0d159f3bcc2c386190f312aa625584b119722c6c77980c90b0e18648514aa7986632e45f7420993c608245538587164a3bca553c57b154a347c62f8c7f005e092c16c80891b2e082a552c61918d908264f1857b096208245528d1f19262cb40178ef305b202242c3875d196e1e4c125820a954b278c10484b10c32329c2588587164e3bca52ec5871de5082601689e3054a29442bd84ab01121d743aa87931b42082468f8d1516ca0b64779820b0b0e092c6bb4209854a36942208d8b0136002430c8a5d04120b645d78d33082234b252ecba51a3610446894a519f6619a43b180031ed11076338866b12bd09be036817109b6064c12682a5085610a4258816f013e04dc25684ab0942258c13b827b054609bc111841d08a602e40f1873f0ba61a0c17a80d1004600ec50e90931456021c3aa87591b4238445228e4704a24252522cb851f6a2eea515c60f0f31287659780c9195125560649092883b064c126806d02de05c44b18277054609bc13d82a50962027c26d813703c602f439f841d13ee12c425584a112aa429a4fbc4ad096212ac78785d31de611f459589f713cb00b44f24a158ba6257a4e1c0ef004509be0c9824d00da05bc0b8896304ee0a8c13d84db0f3612c404f84d904de270c116800f004a28547db860103c61cea50ac2a502de136c09b8ef3142a286e0f1873e942b0bbc25684b109561a0c17e842908fe28542d485cd08a62cac4f289f6942b102c4f28b0d13ef2c6c65c8b0a93cb02243aa8da11b3a2d7c59249c3855612b4255842b042e270c77982fd05de424471982670b5227942ec847f080927962ed83ff12bd270e1558f0f1f6e388c576426f832601b40b7817112c609dc15184db0f3609bc4a9496385a607e4779495383e600d4116479b9bda0b9c18c873e883b00d425684b1085601243ef8e3301a203bc3cd8ef284df096c03680350326093426d826f1f6e258c576426f88563bcc0318e32849b086c5784193896212bc036817109b63b6482d873a813f0ac47ad801904f20b446c9406d895e12c403682b10436027c84190810d8e278c7a2899f15e1027e03680f1095a12c421583d90d960a3c14a81ed09d602c4056809f02fe064c12686610736034401c826f0045093614a828f052e0ac410d827b095a12ac57882d11de611fc4ab89e504c610744a9823d138627dc6148c33180e11cc1268a2a93ef27dc2968a87145a0ae455849f78c1a31024e1cb7716e642345ba4953895a12ac23f895713ca270c25589e50c0e15cc4a949f5883a2f245e6908d1789270e4aa89c293cb169430349c3804e12c425089c31c0633024e1ce031961255e2d6840a92ab183c30c8d4892a710745de8bbf17762e745da84730afa2b4249cc03f1e010f6e3bd875b011108f620e8c3f185a11cc6bc8c34843719bc336860a81e30ac425684b104e609d400c82d303f202940ed8f450d960e8427586611de63754335873880db12c4255823d1c3a01b407883db1e8a0f6436583a1127213ac10d893d8cc20ba21edc0f100da12ac258823d1c3a09dc13a82d303e607dc0fc82af04c206bc1838ef30d8619dc1ed46b18d6228543cbc28304fe33fa358ca15183209f460640f180da12ac258823d01e21e5c35889528f2f12ac258823d00da03c470e8013042e09e4155806b04bd03c670e842b1e8a0eec137828f035e0c1407880ed04be01ac011406d847a12c4255842b00da24f43cb83bb04de3d040d74797927a01b411e89530d861e5c2754953896212ac215899b035e0c1c07880ed15e209ac011493d80da08f425884ab12723d1413b827505a607e415781af060e3bcc358c6c30d6213aa49cc4b1095610ac1ec86cb07420e7427582cf0cc20eec0d7830701e203b47488ef280db12ac258823d1c3a004c4aa81af00da09dc7a283d90d960e842758661127a0ba401a822512a602f2036c08d127208f425584b1002625540d780f31c3a255c1ec86cb09d601b44a9c30705fa10a4229873f0ca6) (ReplayFast.packedGroup 6 0x388e013803d1fde017270fc3150cbe087417447ef881a1fba70ec65506321a0a70bc3190caa0b92570c44515c1384e3308dec9c071b242fe4dcf8da617f26d7c3eb07da254a6d3c31f0e52384a6cbc2a504e91bbe37781990a39108621084fe9b270e241f04d8d82aa021a6c4c03505ba095c1134d7d9a4e0a0c6124d79852a09326bbc173182934d60b480929a671f0c2bf4d1b805e3ee267fc27b1ca533067298c6e8da31b4431d427186120ab41988270996f12cc28c4cb18eb2384474b4c83809e008a640c2dd04b2089a63fc159011131e6124805898530a947374355888e0d5260ac0371829306614a8092982b0a6c0494c0d82a2369a605c31b0472099a604c32104bd300e182825e97db03f40e34be786523afa5eac53908c62b225e9c7a70f912f3e79f805a978700f47704bb38e162ada5d7c02b1b5d2e9e20787e980921022210c7e90ed6026208cc7c91c223b8204bc18103961e0c3c087771b42027404b8421000e04625d2c31505c52e560ab8e8a96f30a3c6e84b73809e1fba5b2c4cd16bf37040434b2f853a2aa2596c5930b1618ea1fdc4290bf50ebe1d783fa965706140694b1b809e16b42044b0d83ca3f02585c33704e92c2625d833b1d091fb622287ec9607164c2c58ef296030a4c75e4aff886a39c457eced108592bc62c78aed88722bae14f85fa95c301046d087b91f4a026a56ec2e10c752b4e400804120361f02041c03f08e63d340414ad1894e04fc08c4acf82a602223f6c7b91b4201043f6809908e241f2554c1f3154f0cdc13b4a95807e0fd2548c28701092a161e6899294f3009c0aa8ff494e303cc23f4a678b1e17e2530c4cd1ea61f7252bc0cf08b929462188a458aa6114a518c6c90bf128ae255854f2061287e0288fd0943b01c471249f58f321d524d9c9b313ea26da50dc07303be04224c8c2d904fa2642508c1e7141f01cc0844a0d895614624fac4931371279653c849714e1270674982a2932715240e649478f96112a242c485128e035c4c949959c2e01ea4c9c0d51529253601e8f00928f251c487490d81f60b644864947928e036c4a64955809e101a4a9c0eb09011f0e3e187fc8f2f00f4220874da07a016a361c00f1fc119a621e86378a8e112a2d7c4450fd9121648789a701b226ca20ec44108950f6e3a6875886ab061c78a430798b631bc2be8c6c849b10dc0b98092847b11fc4af422386be0d941aa8a9080db01b40788991068e2652081c02d00522dba078c06d06960d4452c40e995c228cc2dd8a3081a700f479f805c813f032401683db023901b64c98a5706b62982030c09f141a1b0c20e80611e1e18da030c41d03e6283436586c3060e1b1c04f80d300da03e425684b10956128421580610172428405881e71de61cf476c824d04ee0a94300827b1f6e088c33480d1004600ec0748c21143a2f5c8498c0f12aa39fa074c02d100a1d64708805b0f2e2872030c06d03ce01b450686cb0d86040c20e830709b6135c04f80d301f212b425884ab00c202f415880f104362794052827b1de616bc2b985ad007603a46e484850832254c11e8a1b142108f611e89f51337009c7664103896212ac7a2899b049a0ac450740618206018406889c0883b283436586c3060e1b1c25784b1054610748508962883b10741394a1b857228da508cab71566170c510495395062a2c2448a84860f02cc50686cb00da12bc25883071d920c047674307895612c40368a0d0d86093415884db213e09ac152842901a63984363895301661b2c26b809f095a0c1c0468a1114362eda508c6690d620c846c782b1054a284450dc613143928466818249146d283e07381ae860f0c1c17b810c941b01b406981e70e7d27962588af10cf33b6430546698856039607480e5004518de8508ef2883b0abc1518ec904ed09be7a78276813f18a4168824d05620b4c13b863705f6034c0368429013e08241378453017210340f390910e7e088c363859c84df18a416982d104ee0934158826f168a015c3cd8299017909be31482d305a209dc31b809f041209ec12682b1054a12b425884ab094209bc059841108d619e459e8b1302b22792137c27b16122bfc5808fb501922bf4334829502862c0a04fc62905a20b4c13b82ef05fa0b3c16a806d04de0434256809f08392826220809a940711044fbc03d1c3e026a20ec0b3083a0a8a4a9c1e7016e1cfc36582a2924f0bbc17e810c8f37184c5a846b185560abc184467982e21b2c27542098b2a0a4c2cd40d381a612b4104841d82e21b2c23584ea8413034c03683250cd6258c25784b1085608240b780b3021a373c18080e91d92008c046909e84130c9434184ad0956363c3358963096208242e985c70c0e10143018ed904ee19e4158841d1de519e678785870545107613d85c70c061c8430382a50852174c229866b095a107415189f708d604dc275441d895a12c4255846b09d604dc4f28aa716150826173896304123bcc16a82d105fa09dc086809f054609be36389e2841316947db40d380da1b0c32981df09d5027e4e0806712a501b625884ab094201b409b817109b605bc04f80d3041202e40f1873f0e7619dc33c86550ca23b644f18e41054a0aac133826f083a3a4c13d8025143a28ac04287550c1e1ac23cbca4521251ac66d086b118a2421c65f46b1a14a31b2137c6b10546)) (q (ReplayFast.packedGroup 6 0x10d4859517da07202128bdcfdf011145e60c18f16a2ef1a6436d503d8a8e40f28bac4b7033e04ba8b9c33702f919a67138eeb0f8e19a28b8c15b1e3e41be6e0906ea2df18dc042516d90ea0804440516b8062053c16c80dca2d300b40188c04a1230fbc21385fd212217ea8b3cc17027a300264dc141193537ce3138df2a24b136c2ff50b38da64492368c6cb22491afe35f86d09b0715046c14b8d82b205045c64ad18cba119431a859a8a8b151485947f583021fd456851658092103c2035163887a112a8b0c0cf0265457e19b8134a2bb3c24137515b9fb6106a4d4c35d135145662a69130a2af193c36c5039887a40e28aac447179d3b5e2a68ed69a5b11142238d2ca2a712cc29046379dd61f1c31b509b9dd6426a8a8c3fb097237e28a7c3b70c11453616782d3044d452e6d686810ca613ba8a4c40d2245444e1679112a28f1d4c70551458f721d52659c15f028e32ca8a1c5a91e72427430182cd08fe18c437a513d8b5a3eda2c4c5892279450600b8406a27f0dec13b513d8b4e3eda89dca1f08f6102a89cc55b085e13b289bc1591a6144d60ac8d28979f00f45e75133859e0b441cb4fc3881a3f0a898c4ab0fd944be1fe895e9d0319ac336873c832306440b183371d0144b63dc8800a2573dec09a51298eca1e5440051278276060c12a4fa385623e8a892c4b102d613b2891c42f21192d768648b5c9fe310bc2a68ff0a2433b64744511f84920f6c68d506b8a6241aa7fbc4871fed447609d81c69fd314ac7f44eb5896e3ad288cd11904e5446e1e681cca2330cdc15151178cae167288ac17109d5444e1898308a20f0b4416982789d970634765910681bf03fc0a280de832f065c05251118c021772887cf471d6616e2886d02f0ff1442e338866d0a3d19e615881f30cf2394a884ced91c81441e0c68f04a20b0ecc1ef4ceb879233aa881c6a70fad44063ba90dca1ff1ddc7f04e8f83063a3c7f04eb382fe3aca87ec4731191435e07e90d68cf30a3c33c8278a1f710dc738503da07a3be287cc5b1081542f61588e43217a029287bc17f172940ae255902aa1eb14d428150f38de21a72878c66d0cde3a32877c3c7027a3f1424a81c4a1db0e3c11643b5876a0e241ee50eb86ba06aa065c0cb004543a616782d30459439e0018ad085c7085418a838f05c543960218e30a1c711cc1f950e185fe06a286fc25704a60c22835c47320d5049e073830881db03b409350dd83063f1286dc28f1ca53f1609e8e8a8347068c7b1c2b312b53cae09c8f2a8faf07343eb84d09a6b10dc0b982951f891df607d8fe10efa1de43c98e111ec514de21b8d3484ab0f3429b81ca8463095411850d9896e067c15880a5002e006c09780910859435e0a781cca0d7060c25484fe9cb70a5419b816720d6427c72d8092a1ab1a643ef50d3876a0f72093c3bb024e06a2868c043009e106a644c141029a056c6444fed844a3fb27cdc0111f35433e16782d3045d4336253814909993ad60cf8eb50149432e21485fca19319bc338804f081533460ad815919a133ce293853f19e533b60ad8ceca18f19bc20550c582aa3d5a861c4350bed430616782d1073d42fe16a82d10265360e29a854b1b0542f60bf86e10a0542ee0f9826ea17319742354f7b89763dea85bc14100f5425e21a9096a16b10a42ff50b38ce6127a858c0150042089a857c2dd045142b6311862f0b3542ae33880f3061142a61cc811f0741429e3649052a07719bc81d50a584ee2c047d54e1b886a1b4c0b88e1aa123195c2cd4fe581ce042a0c9c03103253cf609f8f3c965704fc7f247e388861f8a3dac7110f69020e221808295a711145694223888e2caa078c22301e1420621e90349f6b12a47da409f8282027a164c029059106ae18681aa8ddf155c3774801888a2002567c027159d1b8e07c86e2a0b30bec84840618aba01827aac0511ea93c8e149908086630a5c19846758b6e19d274bc30d1d2d13c622284f095530a3c5544f1d86f64162709c1911e4516e60a28f1c846716e41194d77886e35da1c2c3851c2524f618b893ca0ab196c82a46998ce21a626fbc6511bed428e21a9016a1371f1c20ec5470839425e36985fe9b9f10d46e75095894613fa833c33720ce04b267ec65f0b290b3667e860285930b3416480fb01b9423e0138f02a11b156422950878e5a383a842c43d15290cc61988274a107001c3c1876d01bd420601a825b03e641f62c7822aa0b70c943405043888241d2818c54717d91dee210877b1fc1406e0108272a023134c2164ff5887e149c2254421887e10827f7c03d1f993fa625184cc9ce70fb47394fe182723fa27e8c29f0bfd3f3e07d8fb982723f3a614cc291b493e9657087489ec7016400482069eb71f043a98f009ea738443e490749e8b00fc3fc4f3f807e1d543dc87f8928f36fc4a34f15a0663a5240bc02901fe4032346c53920ca056c2319042825304a47a244218a6a112a1fcc185088e14ac2518420875b110481a426f84de09ca195c3ad0d1a0cac40b83f883573a5c0d5892c8ff3110c3fc46ad8d161ab2767c6611c4119d611a86749d9b19042e183118622199a757c0f3035d3a7e3d48dd28f6b0c3c31f834d0d160f3c3da86aa9d2f190c16d42e58cb60b92749c72f063e36b2748c68b06593a16342822c9cff04fc04b4e4b8b9a180a712c6cb09d9) (ReplayFast.packedGroup 6 0x35424ebc9d90e3227424c5c9d70b8a16ec4c549d7931a16f44eb4a4d8af616fc52647a582b2050c3d24a4d90da170447b4a4b9496293c5268af8a417131c26288d4a413056c0ac8d20a40f0ff42404d7d9afa0a141438c0e98070c8450e80711805037e014846301bd071e09c81810f32071a902cd9d0f022fb2761c0271d85480e0c2852b09463d32866c43d13293b562538ed52199420e81b8a089fb306147ec908317d945560b48fbe9f9b06148aa4da39b463f328f2c44523c948061669052a0830a4c58081f30bf617f42c9858b22ba1a54739863b097210b27cac041088a3e5233ec67d1b8a193c2fb4e9ba082055474d42e5842a0b928ffc6410b7e199a7ffcfff0d3211f422b8134893711cc297849aa3fb0b640024ea98a823aa481a500b8c8624b4105d00b0ff908160158058800b082c002820497971a6c1374bb197962ec45d14bcb849609245e551fb8afa353a8fcc6350c5e12f28fbc6230c5e1672526c5bd149947d60c28181197d292e2e285bb0b7e292a8f9c5cf1bf5100e34c8023080603d424151f185fe0bc412f516395e2333285fc441217d457e80e903722c53fce0ca819921bd366e3048603048616ca54cc7650f2a3d1253ec0271fe529de7d68d9b06a929d608681ec94d341043ac876f1c2203ec0a684632019297e0bf915e94b314f44f6c46312b91d3601f874c901306145f646df8a9a114a357c6590dbd0dae13c801d02690ace15980a486d338443b7900c86cb1abc1b4836b06ca2a621b4c6af14d20da452c46af86be0d8c1ad8a5e865b1a2c355880906590b9618a82e48c3b1abc30e86b293d307ac1ee44f789ee29d44f584fb14f913de27b89e909ea27b227bc4f709f229da8f7c04123db108481b8fcc8e830fa401f8740a16f05bc0604197809e065c0614db1805636c25cdcb9b20df09245d8c2511a112e6e5d8824b17353f8e0c18fe2a0cf1c148374fb1886a3ec21dac02d216d074e0e983b499e70a5c8334ae98a8233ca3dac3a50f691b8e3718ae89e4b162c79251bb887246ea16fc25905bd01f60a2807c9c9301fc724500d805240328f5c0fb1fad3b0e76190409d5b14e475651e98dce180a3cbc0290a7203fc3cb51e7830e12a42968f4c9e37009c81c8f1aa07b10f481e51e580821bac7cac6090c060a942d08f94a3c70a94722502f888240ba8f0c443007e4436296910c9fc73f8429a813901f63f8a70ace15208546c6158819f2361477e850843103e62c0414985fd0bf6195c34a915d1ce636ca74cc1511d31461e2c391869e4b07d479251dd886e05bc730478d80561e3479a474d887a1d328edc603059a3b428ecc55f08a5475e31a862508d14756206845293270f3408089929d7b0a3c75e51d3a3a6356c30b8d5ea3a718443078d5ca3a3204c2d751cf830e3d327b5c7b90b5d3c7e7b58f1ea39b0dcc13b50eda1da08aa3fbc7f71809472e2318c1e95f71c6c57d51c98e021c2437d8ac295f71c5457d506f8df21c0c55f4bed8a622fb27ebc1511fad3d1e0c38f471b3640727add06502b641ba760c03f1eb63d123afd0c502aa3b043ee80010ebe40fa8e3c4a30a5a41fa886d10d08954716708894ca05f14b4225902f10013ec63638fb08997061429384a309961f543ee8da10f16027415e81caa3870f2c0e651c1854209328dfc2a5140546f60088fbe8feb3f143c187810eee36843fa501f896612d437585fd0bf6180c360901ea3770a847014fdf804e3f7c54851b982923c6a8dbc57b052e17e28dac027011146ce0b38c14945710d451551b1808602922bbc23f0aee16ca8d7c18120393d3622384731e9a16ba875c5c5125926b638890ea8c730a0c13f8cf881e318e4314846480db01b407889ad134a0d244d349ad86b20d3c4d651ada35a46bc55e870915e946be383871f158946b638d87190e022b025f4cc13028a2fa28d5c30505e604326ffc2b11c8933b62558dfe980346ac6768c00a35705440a68c3aa353142421651a7806a08ac18a90df008e032a7d3c4351f4d46960a4807aa237150c88d40ef88b203bc0685195809e1022641cb511906464c589408b85f60bbc8d0808b0b1e099a6c5c16d1f81320e8cd8b51100a1d546418b251b162c1430c8b4d08222b845a04d8b96a2320c59291951009320e8ce8b39100a1d6470880811b162c1401c8c831eba2d026c5c0ad0f350b4e2208d8a81170b4c167829f1f82022c11751a38da644528d0c2d3059e00dc14f822680df0a740374c8385a60b541f58c82a31705948c551958eaa11048ca519f813636843e29074940700a407f8a02a33b0b4458051959b4246546c5406f85a20b3c3698171073d019e037806700451e6e3cd8449232e02fa8cdc27b2321466614b91908f37464c3cd502582ce40920d9d199037606cc4db5199929e06dc487519785a20b4c7cf5195854a441a8c9c2d305a241c284dd09b010d42fe85f87c5075942fe6d08d9d0fe9409617c82fd05a20b540969025217d40a68148754a2ff10f48bf4995805a26523a2c2d305aa0fac3a24119887a00fc08c9034937726ec1a989aca3230b4c1688276a31f044c0bb4e2b854238aa8c6c0c91e79462e25890bea313023c0be51878b1a3dfa0e3c781038d461632f863aa307054460f42df85be1644114463782a618dc0434a5d8b1a29728c0c19f014945fe013903ca167)))) (q (q (q (ReplayFast.packedGroup 6 0x408a94ec0d901b625640f089c8a5370e441724ba5842a2e9294cc49912b14a5e18d83dc8f6b0d341d285e505421ed419681b1231d4a56248845588d2115456a529386260e0c1ee529184da29ba947c2b915564a361368a8ea51712ac2765289943e102a943c25101a506760ce80a4a50b206424a8844a507036c06b8820a50304540db8c86a4ff0a2c5fd813917d549f618f86809b53079c6d44e9f9d3e1e7a93dc31307060f7a93cc66f04860c22869ce0d21a549de30182430c1147ee2bb85b307de008a30fcd5123f634122c2c6b50bed16062c0861f0b093b9621a90a11dc949d611c8126a4e70a7484b5271876a2cb2712c55d1c4949be8ac8fb085170a2c9379131a262050464651bf87b23ae28acca5d1ec944c60a081591932266c5934a03886a17f2339c29704e50a2e0a0828b171e05340a080b9190d126e339849a93370a5c6e7428b964e05340a08c8702b2280c8df8ca10ab603fc016828b1336327c7608e0b194a44c43a44af58ce219bc202499b885e32641478fdb0956374465282a5088e27da145cb2702b205040a68c87140646fc650842f0ab600b4145899b1fb612b464c86d3052e2bd488a499b81fe382c3a48c9f1d824564652428b828246fc01e80ff1952323c145899aa4df050465051bf940605340a08c87194202c46264c97881a413a593c141164d280e0a08a03164f056c6514af78c26320a57ad0b921692b0657a8af70e222b02501c0ff028200b450180850eb2384402f8f8504a22ca46478b27194e3e44646c6131951280e0a0815904f63e141438a031a4e32347bc8f0d237e312a501ca031b9e325a501ce531ba20a945018c4c835b0bd417881aca4db17bc216526b8d920a5c2fe5269a39a024a933c313063608b273cc0211cf149961d98278a4c7109c1509261899217f292fc37904ed47a61f783ed0b2217248f4863aa4bb1964232525b8d6a1b0473952598b8e180a264c6bd0d9e39ca154c4a30d4213220fbc1f7055209ca92bc299056209cc13a8019004202940948ea2a4ab0bfc178826694e310dc04945138a2629c2679c16319e5494e1be85fea4a310c433e504b9cbe412c266449f81fa127a81ec02b2079493e6df87cb1fe9493628182a50dc218220cbc2b1032d2c6e20f8b1a9f67115c28884bc9e5b45742fe4ea3887210b274ac31b0472097a666c355030e12a479640df9d2a3a8c06f411b82360a1c66f43b586723af208dc27f076a046c6664e0188ea102a666ccd7198a163c665c61919b9046e13d9191076a0a0c13f8431198a374458085930b160a941948ccf166e2aa419c8c87165a39cc6648cdb085a3bcc66c811b1ef2315208dc1491f66061c3b1877702353326259842c98a710c42c6923d0bf92cc622b8b2c876b09ec13f9001076a332459885ff08621a346634b3184f609fc1419001076a3324667869f0d9233345988b0b1c02321a598c3b504fe09ec1419001199e33243648ccd23222cc4367869f005a056c7008c87066e09dc00e81f9225605fc152807b0eaa1d6c6d08dbf1cce332c0cf8c53248e02742208cc69c03056c01684a70a7629821dac27b050640046678b2f190e2c041948cd90b7238041da524b8cb60b9a924cb011e1a10e47e0858f0772408c2ff5247886217ea204c29913fd014e02985b1081130a63e28da1185149169118084a48714e470c524181ca042a91fc03f1f4a017291ec6bd0c7540462b182690ad5138627090109d2f0f0434890530db23fec36b43118c861eac3d187ff1d2e092c188523b8e42414a91cc30f246f06d482b5235863e19fa7a1c3bf1e85049e1df8126a46719241ae82daa0b7194c82d523187263792917c321180601c450e81fb060a06ac2da8266a45b07948c44f97878a1cdc57d8d288cab19547cb49c38caa0c6417440f581ea270a915ca3f07ca193c39d50238702408a914c40f08a5489e26f8464a44b13742324b2b81922caa911cae10ea94886251852714c1487e06480de958f0b543ef4a53a3922bec56346df885e1b7a3f3c7e71ca128965128a530dfe1c4438b8af4a43b117c7e750958a56425290dc4810a3d28261528a088a7f14fc2a18cd6a43314447685217938a17144c15215984a053466f521387de460a908c3ed084e13b423649d7a422275c4e752118e321c4c4ec5183884e17f42ce4c8b87660f8a5f8c3b70e520f8a4c3c98723062fea4c7cc89131e2fc409c8bfe97cb1a5c6da4a4997d6051460f4a3d806a322a4c7c15117c9261e0ad814d19b126162198092898f261c26384c5098226124c3ca3d1492130c4c744c7898e261a907c42b0045322e1298c8aa41b05140a08c3ca2cf34c42ff511386ae1ab215ac98313460ad44cb49db9096008a4e6c84300451c3e6988452821f015c08746fd8e1e1bf44ed45c3939e27342e18986a1f310e42fb41f583ea18ea76ed0f91dba336409e8ca2a1f3348464c813f199d3b760ab814b190d3b4e096801d04f1131e51c84c7149134c6214851c993b3b4c69142418766090488949dd8e0627724e9c9cf13a21be44e94c9b80a643e24ebc70d13ad041e0f38073020d322e0f8822a97d3109c21584e88f4b1e945f4815b19352fa63d28be8982f305c0ad8d3095f32be48b38bf495f32be464e815319152be60a3813b19a5293e6538d25028e308a352c6a51dba349a352c6a50d46) (ReplayFast.packedGroup 6 0xdc2c782431846090c3d9858f004a056c6a740258b1e090c3d98d4f1aba163c5a680250d3e01ec3ad8dbf1cce1ce46aa42438c2e00dc61380150bde090c6648fcb16aa2d5c59642438f6635647ad8d52843f087c3d086ad0be224cc39680e92322090a15fc35f029e0afa499c7a1043e163c2f785f12322090c33e80e88487090c7864693a4ee376c30142438b1e090c3498dda8f431ecc01b80250b1e1a7c49987a10bca24cc641873892671ab43d98037002a00942c785ef0d3e24cc4a48995163e2c844ac49959a8e148c2aa842d1802128453049498f66163c6a749338d5a1ecc01a8037004a163c34f8bbd12662d9c6c086931d8235a2499c52318463554251815b14c11ab62c785ef0d5a24cc2298d4692671ab43d98037004a163c2f28c830e721a7c3d0cd4f18461e846aa4693a1421a4a39cc73913f2180a3d0c15b24411a4e2f787a11fb61a4c59648038e5e48d2356c7b3044a163c2f785f108ce1ab433e8e930d92200c2298d1f1266118c6a1493394d62a6c1ac8aae900717c42f78035044a1ce43d986ad1d26163c33e922b0d92200c2338bd490072ee469080ff126625241ac894a8d5b1ecc2338225043e00dc2f785e501d2114c3568c831006118c60f89f91a9a14b421f8a9d01b626524fcc66f002a17bc4acc42d1f9612cc596493b896a2cb2401c80314511ab62338d430d5a118c401c5c515951ece2f8821f10061ecc49d80e90cde162c32b85ef23223bcc00a842c927700542f78e71127619bc00a858b0bde17c432b842d127b4644779493b8b1e24ec01a8d55177a3b0469e493b90064142408c2831a51200e2f885ef0b1e00d4369801322b612c48ae47b38d8e163c2f7867c8e7317c48c880150b16163c2f785f10cae1ce43d983bd21491ed66368d5514ee329a3d9c66d0d9241023d6c46708b91eae32b90a48f470bfc2d982cc8f43003c20384571fb51ce63368be508591b76338869316611ab65198a29092628b230ec3ef1e1517b67a291470f81165e6d18e268afb10f424e8bd30895137e15184310bed1156348864f0e421b5a186c30d23fd09863898260879f0ecc1d3c1e71cd10e8e0f9828f1b110d7e66882bf02ba2ffa188c6950db90b8e49d8495093229ca15fc2bf029a054460942bf99a22fe2065c04501950ae618e83b3024e0c24075852084c3130430e41d9839e07641308ae704cb0e54171426184ca098454f81d905722b9455d869f057e2aac1be8f96857f1c4449687fb0f5217b2132cae504c22a7c0ec82b9039e2aec132837d072a2aac57383a50e220afc1888dd2857f2aec1ca8ae706fa2aac1d28e9f06fa2aac1ca8ae7146a0d7c55d87110d160e942da8643061e0b6c0fd87b507462b348eb8597057e2b7a1d1ca35253a03644ac807102110d7e26f8acd01b225642448a1c84cb0ae41328aba857f374c3d587ad0f46204416d857d0d550996572835f1f2d09860ec838f0572073c5728abb1f2e415494a895883b30ae45728abb061e272415f8ae70c7e1c440ec8a9f1f2e0ddc55583a504c2199c3fd87fd10061ea43e88de31d22444c09f83ce84c316d42e285bf0b7628d456f8ae3062a087411d826083b32b9415f8ae713920ae40e78abb0e2218fc18781d913f248e416287b3146a1e8c3ff82db23fe24b40fd80d515be16d42dd895915c60c843d0823b0ae616cc83b826483b303544ac81d9074d0afe4e482b9039e2b9455d830f0e360d7c22a8acd057e0e8c54f892d01aa200c4ac8de303b248dc4fc445581b62a7c1d1d29b07450d7e2df835f0cae2b7a15fcabb15ca1c6c15c81cf061e137432c82bf153e0d7c49680d5100625646f1923713f20e9e7f2832107450d7e2da85c50b7e16ec51a8adf15c608642f88f20857f2b9494d83911d9e28d44ac85c5037e334c2f082210be247dc1d342b995760d7c4e482bf15ce0d2c555826d151e0d6c54f929b057228d21d3c5f11de90d7e55d8345039e0afc57382e389c648b215fc34506ba0d3454f8aab08aa2e9451a41cf9576073c54f8a3b057e29bc1af83a715ce0d8c1a689c915560b8c51a845585724a321d3d0552536272451a834b251d0d7e15f8a6f039e2a7c51d8ae515b60d7c1c88ecf08a90d7e15f8a6f15ca073c54f893d0ffa1f4455d8adb0e3a2b9c39c863f1a520ddc1c78aab1392131435642bf94762b940e78a9f127a200c6f187fd0fa21fec3d48abb15b61c74187835f074e2b9c39c8d29057e27241bc8aab0bdb0e946e942bf898a187415f85ed146a387c56f43a786be0c5c16790551392070491b83cf13f20e9c1d282bf151e2aac51a927506f60754599435f86c20d7c5739055139128ee71d8ada927b2b6c94c8abb15b61c7451d8a35127a0afc5374a3b891a28763d08ad488ab124c56641cf95ca2b6c55d871d039e123456a849912b2115451a87a180e228ea22ad0eb15c9073e5728abb15b612644ac84550c861c7418787fd10061e846f182db039e27240e09237079e27e41d383a5151e2aac07381d5143a28d40fe9290839f2b9418784551006378c24c89590e3a073c0d8922f07470b1451a41cfa0ae0f3c4fc83a3074e0e940e780e7151e2aac08f80a3034911561ad835d13922b9c2498acd091a139432c8454927b124c7668acd15be088449e5295892e2b3433084df2529019e19080e500ce043294fc11f0776)) (q (ReplayFast.packedGroup 6 0x1a446f28f4b15be217c44b88b7064203644124adf86360c7442d886301b2206a447c0d910c51e8e447807d139a2d345a784c91a4a0f2421383ef1eea376456f88c1102a1c6434888bb0f461bd47a5850d116e2b8e24488b895bf008473d488f80fa109c44785fd102639e456ac29707bd19ce010867295970fbc1f58dfb0b660bcc565886f00fa223c566c70d10d92b2e2d089cd169a2d3c03e84c9157634941e48aaa95770fbc1f5866f0b661324520c2f314812aae1f783eb117e37ec42f4a9b8a1a11f251fc8fd0b7e23d23d1c3ef07d61e8a4e6c61700f926be191888e932b19b43488e7291970c2c91944c18982212231cc639181e09f460248c98ca2166a447c4271bb219fc32885f6911301f46f28e170d222052413c42707da17ec41386911bf114fe29f8d430a963362425c84b11de1c34478487b909e1c34426484b8e261c6448148438a46386241bc89d0e16229a413c8890e02221240ac8150e121c6c4824815918a1c0446048138cd2230c38688c08cd31c6c38a890283771c6c477407d932a2b2c0dd807d19c214a45e041bb87d606ec6a043af884e49820ddc1bb132a01f467086691a9506ee1d781bb00fa114443d82c3056e0b0445a888f10c20c6c64543af80fa33841d788cb037621fc03a82c110cd0ebe21383af0fff104c22943af87da0fac1d787ff119e204c24689531191204e4138499119d1ffe00a801b147e1a1403c43af932a02bc03a80730a6210ac6ac8c710fda1d54016814d01fa0224160881a83772a6c4d78c2704f6021c0dd83af0ffe31c414b83eb1a8235744d78c270eb2384476f8bc11abe18340578d4a875f2a6c1d78abb18e10ebe55585a103762a6c4d78c2716ae01f467083eb1a822d5413d842b084e0fb41d78d4b087a021c3aa8eeb0c261ee43e38d5f07e6108422584c908e2356429185f70a321bc46fc43af875e2a6c4d78c2700fa33841f58d4104f6204c2098bc1004e45ea409c1bb0042005400d801f139a028c1c4888f057a22d23ffca9b15750ebe00f842b03760ebc1be813519562aac2d0807d19c20fac6a08acd18e213c440991ae875f2aac54d807d19c210ac00d801f025e20dc6558183030231c4052860110a20ebc40a87ff108617442e485cd1072212c766884c959b006c7184abb87d635040208445135e309c03e8ce1037610ac00f828f1a1a00bc7e48fc714be32aa555ca9b135e309c13d80870eaa2aac63882b10c0d2aae1f58ae11a812a6e4d78c2700fa053467049f7804e27da42ac5bb0b7a21b20ddc995157601f41f08acb1a5209ec54d83c703762aac55d8d2904f62b2c54d81bb015e054c15d8c711ec236920ddc07d07c234a454d83c7135e02ec45a8a9b0376091c5e08fa1159d06ee54d83c708a2217c15d888d014621540dd882500fa0422565c3eb1a812aee6a58abb135e09ec54d8d29184e31c40a9909a957701f4670807d135e34a41f080c305620f1c44682bb1557217c03a88b4932b26bc6134351870209da172c8a9108226541a882e5112d2a7e06d88b6953b21a42e288f6935f26bc6a580b5135e352c54e80ab18e12a765e0807d19c20fac6a084450856007c014842301f632ac5e7817f025e05a46a9810908ce118c414434f9c222f0a1a4c34910f20d3c44b434986920d1c43a41bb837606e445d4a9b80fa3382537cf091ce526be850861300fa1e6c6708d5f24c626bc69483e104fa0f1c14c8878935f428430c807d0f3611241f592631a520f844d783c7116a29bc20c8d0900ea0a7c42f8a8f858221e2537c07d0f36428493183e11a5218644d783c7116a0a6421385fb10f2175c160885e935f458c67a43e795c21f1203ec9af1a9629bc03e8c710c263de46af407d80fa26bc6138a6f1a960f9c8988aa922690f9e03e8c27005a26bc5378d4b184e0fac6a0807b0eaa36846d282a51e1a184c6af407d81662f0401483eb1a8202a4638804114de26bc6a5843d084e0f9c730829102c205bc655807d1aa529be1f58d41135e352c0108d0d14de309c05480b318e22f040208f2f0e9236846d28613054a40546af4a6f9a1a0fac6a08f991a362f043aa80ad15c231c23a0c2490e8126be53789af0172008400a83eb1536231c51a841b1f3a11bc2e9889910c608b454788d695370fac05c8bc114de29dc20d8a9b01fe008400a882d092620cc7ce846f0ba62084116881b151e20ba54dc0b907d629bc6a08a77083610ac1f68953153611cc6ac81d50a352a6e010801511c2124c4738f9d08de174c44d822d10ca238c547c2011a1929de4658487092a29ce4648daf104d291e24a8497148d29be2aa83ed07d611f46a08d5908e6114446449af88be02e41f580b7184e119c4d7813702ca35045e08cab007e009c06480ff201128ee247848d106528d646a88db14670fb41f58499091a20a44a988d2943b195c2ca49f99f5a400c40049bb9376239c24588329377122424b882a935f10ac1f6846708d6196489c4995908222a41ab88c292b30bd4704494995a630aa499cbef028a30c23d9c9bb0f430d1c1ae89ae8e73129c0a28eac8dbb0cdc14b90688d5b163c611435f86822c0216ac4430082061404c82439fa63a2a10fc58b0b26163c10485fc804b0b540678b2c801f087c2f89191004a1b2400785ef1fb61b74121421f8b1e087c01a841a8487102c3379040804b) (ReplayFast.packedGroup 6 0x1ed4423c38f1c2d1ed63f587b5114a078438b88f910de0804682884720b6118c46e484787da211c3298464908f20d406c88dc8e2f0fbc38b47eb83c20fbc3f5865115c616523f5c021002a3e7411687b588de23423d1c5d50586221a38bc6510b39175616b81e10042167c32786d50d2a0e7e1ca827685af08240f0807d10820e7c2ea884d05ae1c5c385884f10a21a7632786910da90b5e16b883d0baa3e7442642d790921754426839f07da1a7440c82d7109e193c23687a285af0b5c2ea884d073e082442081e100fa0fbc1f6869f0dfe1a94428839b1baa194c3d1469d8baa2134104884100fa421c38a884e8bab082442084c98e3601f21cfc209108201f41cf871b10990e7e104884100fa0e7c38f8848873f0824420839f210e206426e88450856109c1f683eb22960bd4240848b108d0e7e03e842b084e0fb442784ef0e222134119c65308d5082626481eb0992078c10481e10856109c1f682330b3e13a432c846a846701f4425831f0412369c8828608841313240f0807d0856109c104838307120e2c0f381eb109613b411985d5073e4a0c46e439fa41618446a842338856194c90842098042473401082330d3a13243da820903c201f41cf88870e261faa1cfd0c1073e0ce43088021002a2d4c6128e7304fe342c2c8822e8d3b008434e487b8766453a40fc5e711011e8e06c88448993078403e842b003e0f842648d9306e20e2c09987a307c60c7c43d861119be04e465447a380424992264c02109920f843d1802104651e8e1f0801500420c7c03e842724d2008413b8373066e1e8a3dac427002a2222339ca4d153913266458272875f2c9c524423386ea09da104d1d303c301f44e682331116082433983b31b5227341198b4d03c201f4215801f075e0f8470380b1017202dc0ed8bbd184604bc3da91df20dd0ebe5a68b4f048e005400d84c9075e2b2c425829d08a241bc03c8bbc8ce7082433989cd046601f440f888b8c36351a40fc9cd03c208241198b4d084e0fbc1f580b90c0e2ef455d85b320de17f414e8a408ce719cc1f0469d86de09da2c0c3eb082d08ce1048427046617dc2c6927d0b01175694288488b03109c11985f70b1a163c2fe820907da207c2ea85811bf20c0c56a45818d3a16022eac20903c2179417c8acd0baa02e41f1469d884e17f41b8807d109610ac34e83b7104f07ac1f1481f884e17f4104807d05ee0bbc739858107120a841ea8b090f4749fc43d458180fa212c0f583e0846708240f0824700fa109c00a858104661e8c40f82f705de132441383e10c7222260f18092903f08240f0807d05820aec44288730e32322c3f5c1eb10fd1e8e21385810bf6078412382330412005400d83eb063e377c2e982c1057621cc16691051b5201e44474581841200841c58581063e39ea2c0c2090716078412385f1207601f421383ef004200542ee85810c120ecc882927b05de499c7ba87eb0f4623ec38088f68f470fb41008d0508c649743d147eb91461c0445347a391b61c0446f458183c2091c2f8903b04120e2c21383ef076e1a44300927b07be0bbc18e8f751e960aec445881f01b22242104c209052e1e8c54781e08467008400a907c84131e8c0f08a8f00fa082411982931c2e204a119c2090f4607844e685e500fa17c445e82bb111222340fd85810fd61fc411988bf0c022c7a104c29904f61e8c0f082470856109c1f78021002a0fac44b82090be222f4116820105762ce46808b3b180a22347bb826d1b72341478f8c5a8413109c2fb87a300fa0fbc409865115ca0822444c07d07de0b3c70b8813102a17c4444866d1eed045608a8c98963f3e7440a4ae7a2da07f40ff889e95cb22d42e9881295c7174c4684acb884e0fbc2fe85f7053a2322449c391227d223e2ea84c9160e092459d4871891223823d1c2c503c1175658282491671078644981e10c9e19ac21383ef07da36b47ce8e0f05de0c8c40d8f7510b6119444741e19596224c2ea87a300fa109c57188710c0217ec2ee85db25361c6c1f688a30e3e23bc0f089af11b5078606c80db1066213403b81e1021121c603e887110292b8e438807d102a224c2f887a30b1a0fbc01083ed1baa09da565c87110be224c03e8acb15be2052565c8711126217c2ea807d0782414c56588c115bf0c8c6d64acb87da1c6445d850d1172122445b89af8cb24892449c8710f4601f444989af1025224e4388ae500f9175643885d510be01f4010910704f219cc56588930e3621b2565cadf00f9224e335842707de1a547ba91568bab1e8c1f78021220e09e433988930cd617544d78f770d2a455a449c02104f221c43d1807d07de0fb444988c1102a0ef46ea8ae70cb21c6445b88bb0a1a2b8a449c7a310e20af403e888d0c0e1c6c2e78892935f109c2ea85f687930f241e68cce90e30084438831b1cf626bc14b8aca95cf109c30385cb0bed2b2e21385fc935f21c418d80211cf20f7c1ba838b04ed21c65658871135e01f43808e9310d92b366418b4495972b2c4d7866d076e0f7c264838b23212b2e4d7807d05ee0bbc18f84c910da0f8438c81eb10cd26be03e886f0e1a1bec389886d10e2219c18f81eb17e11e8e03e87a3159626bc18f831b159a21ba4d7c07d102626bc572c85f15bf1c544374acb8f462b2c4e68b4d169e01f421383ef1eea132469283c90c06))) (q (q (ReplayFast.packedGroup 6 0x20cc31d485790aa21ac2e288fc90a7214c10085e71149214e2f3886e9097005400d801f07d649dc8fd86028e2f174c38b4849822a1bdc1f783eb0bce23dc44f81ab0b6a37ec41448478b76221241bc021002a006c00f85e713b51e8e1f787a2874b0fbc1f682cf23090cb61d2832c906719ac3368736905b23dc417849111c520ae1f78021002a0fb411790cf15b920a651f85b78b6e16ec47b481f847617442d9481585ea0c14133470b946a1c2c24b849511dd1c2e416870b10651ed640a882b0f6a20a240ac8150f6a123c46a481591c21254469481390261fac470849911cd204e4168833091a20aa079c42b07da0fac23e848101e61472401c05708351fae248848f11dd1ed6245848710591e8601080150036007c4c789da8efb1c7440f88868e3b17ac2f488f88e2f0fbc46444c985fa1322385c49314651c1e1ad87a08e0b05c4712470387da332236bc29124911b563368be48d7f10e47e846a58e122bea350c44320d519862178ed68c67193c401451388ae144a30fc2cf234d1756014877c89bb10a480f44c985ea44ea1e4c54f19d90dbe09c8e8e832709f40c9435187de0fac8f943178266263a16bcae710d2216c10188588283061c64340d78282208441e80d7113105060a0884501b22062104c3b106260dbc1ef41ff909a035441941e187da19842364141a506226406a8828822b07fc09b814103c2132408a86a10412119c16b420980fa045410481ff09921bfc452831701aa20d218bc141022a132445281ff20b61b5a104c1ff02821324104889701aa036c412905b116d04560f0820900fa045418b86330c3d04561a881410cd60fbc1f685d5022a0d4426e8141210e13240ff820900fa04dc1e484848cd30a2c607814317d50c5e1a884c9028207fc09b842b084e13a444e905b01aa20b208ac3510282193c264866b03fe04dc104842b084e0fbc1f6908709ba07748a582ef1ce61afc34a8137003e10ac0978485062e045444a80d51045078626482090daa19a444b88c3028207fc09b81e100fa0fbc1f686a10d4a0e6c6ea8653153d1b560a081ff026e078421584270c9e1a444ca86d505de452a334c07d0e2a07fc26481410cd2416c45286d781b62372334c84b0cd11a86215842707da08cc277466983fe132441a80d5114913267ce8141841201f40a0881288ab09e414a8ed8872304dc215842707da0ebc37284ee8283082403e814107220b3c32d899510290e4610484c9112e0e4423388b7092e12244128daf11710e4603e81e1041207fc22a8391118a1c0c45d84dd153d11563088b5087231a443368e730cb22a7a1a8c1e10b3e07fc09b8427002a0d440f0859f03fe04dc1bcc42b003e418a1a8cc19075d04561a58114862f214c06d885685af237c06d88a6828307fc104807d118219a41a884dd11b60b5c03e81ff0412230433484dd11b604dc0f0842b003e0de4099814101ae20ca0a0c65b059e04dc21383ef07da0c5c71082e90d7e3054594814116290de632d869506f61b5a1a8c3ed24ba07842cf81ff00420de434a8351072209da1bcc8db03c207fc36a865b05ad0d4646d82d781b6228a0ffc1ff00fa1c6c1bc81ff06a20b5c03e845509c619a638f88ee88ab0de43da439f87de33f21bcc37903fe0d4416b81e100fa0e7c27184550c671c7c38488f286f307fc03e863306f21c543f5437986f2270c1bc81ff06a20b5c0f0807d0d421ed4271865b1bde19a2350c02111f50de6104807d06f2204c1bc81ff06a20b5c03e84e303771c7c0dd46698cd223cc38288ee8cd31c74385890486f30e7c1bc82d706a2138c0ff807d15be1c7c43346338cd60d441f783ed0bab1afc1778dac86f30e7c32782d706a2138c1bc857b03fe078403e85d50c662ce436b839515cd1756327866b07de0fb435f8e7308aa1a5441b820119f20d1c456870b11650e7e1cf88d10baa11bc43745d5858a07fa1cfc84b03fd0de60ff835105ae078403e837907de138c1cf911711d61c7447b439f8e2e1c7c475437983fe01f41bc871511f10de603e81e103fe1c5c33441ff8412078403e83ef06f207fc2ce81110cae2b920ffc209117a0de41a882d70412078403e839f1186204c2f38d0b0baa217c10081ff112e211c43c45d584122924342439f87de00841f684e311761c1c38c88c51182193c22a8dd5073d0de616b8021002a0de42ea86a107260e5411745d58baa1a86104837900fa204c3508f9d111d1a8601080151bba3a122eac35105ae08240f0807d09c622ec3838719118a1154460437986a20b5c10481e100fa0de42ea84e30cae1b5c45d86910c3f1c1c462437985ae0de41ca85d58412078403e8ae523a50de616b82090baa187c1bc8ebc8c3f01f40108015044e37dc40945d587023af21a8c2d70baa082430f83511185187e10481e100fa22444248111117a187c3508d5b0b6e1704555484980fa078444888890d4a08244248717117a292442f820103fe2732524c5d91169273643c838f112d224603e869f0412204c03e81e10d4a1a7c010889111f70e3c92f4891841207848e9888f80fa008400a8ae5116a176411645d590961752444cd0b0d423412428c3ed07d62a6a425c71500f9212603e869f0412204a2eac5d505ae0d460f0859f072a00841a845d58baa1ed6104881300f91e8e32f859c8bab0b5c2ea87a30fd6) (ReplayFast.packedGroup 6 0xb9638e85a1022a008400a85b7062a0b943be88370bba349441587350e7e184c1db8d470c0e09b442d81fb045a160c94981e306ad216e69285e506a210ac21382a31a12023c4d780b509da21846a748378efa17941a8811500ea20dc8f882a310b6114405b92970e7d20de3be8351042a22a43be85e506a20454215801f08a21cd439f83b7070a4a5c05b81db025e19a441b45838b6e045437b890311f221bc320858290c31a9c443886f011e09244278157172d217608a8d430aba335a42dc8a906a1212632d899500f920861a8842b084e231a1a5c6131a8d0b962d085b7062a0b941a888a906a24284228846d10e10b961a88115002a0fb41f582cf05a20bf417782fb169a28d459e85dd08a2104c301825f09021c94867889706960b9218ac351022a0fbc1f683150d96428435c8a3506ef1144078c0f110e10c562db85a1062a07ec099c1150856109c00f877d06ee2084415873f07120f6409984ed19ba329c6a7813f106d20ae415835090430d44410811486ef1df41a8811506ee20861b8886086ef1df41bb85dd06a201d401088211d2a09e2410c351022a1cfc1cd8451011e0794061437786a204541c18860862b0d142db85a106a200843be88211a12177403a8849062a0ddc12f823904f1212608a86f7109120863be83450b6e1c742d081150dee20842ee82151093212448181ab114920863be829b06a20fac69e8c231042091c03a8f6f1779208614d842b0042005400f822d21da0e0c1bb81330722234a38ec5a104f6208442e85b710b61c741da428185020a1467c43b584f6356c2ee83b506a201d408a802104e63a54430c73f1057114445443b586a201d45df8b5304f604542138021002a0964139827707720ed469388c91afa3b64049816107ba337c39f83c701f6130c41243b5876a20aa42dc8210b6e09ec42e85a1022a0fbc010801507da21842ee885b16a22d4c436c6b91a4e09f4685822f10c73c24453485b84f6008400a828505021f0c11782590cb6216c17347c3822a0fbc1f68b3919f22cec35c45839d9a15bc3e1858290c304541f783ed169e2d346ad86b9050a349242ec4270bf5216e13d8021227d2086160882090730fbc00a8629229a1672410c27b06a20fbc00a88cd149222544108629169a460c2eb914c9043292444a88cd04f60d4408a86f71072175c4578d5b022220840fd85eb114a0a140d54839949222544668351022a1bdc1f7886f10da17ac5268d2710c216743d1865d10b6218c80580d901b61a2c40d883910ba130c1b9873e90c3225443785eb149a349c5a9827b10c242c2526c89510de17ac5a9827b073e0d4408a836710b628fe8f487a2912b09ec2d08351002a225448285d7229a28fa524c42704f617f48cd85a1147f23043014a33822a1b2459e8b3f24b5233613d88cd119f16d408a842707de0fb442a85fd2122195c364821d2142212c92d87251baa0d2459e48cd8b6a09ec1a8842b084e0e7c463c07522b522d614985fe915f197c10e921290c30ed41d2473383be13b2329c42b084e13b42368be886a3194c46388af0ca6231c53b81150e4e1ccc45a860306a20b1443048af915e233a236c11507da196423686b71ce5194e1f6865308d520be41788348ca7197432988cc91a334fc2398d56919b119c51f8a3311a220a45a788cc947f0454213908c91a328cc23381150bb6448c33788cd822a23342f388d10cb21adc7398a3595ee2d12519c467022a3d941f683eb1a7e0f2423e90fd1aad287603a85d9083527a6293915e8dd31ba424082fd1ce507f60fe88a093b7109c2fe839e938710ac21389c2939b197421383ef004200542fe91831b9a175c11349c389da119a47dcdfd10250e160f180150712023c94b89c083c310ac213838509da0782422c389231120be2f3882e8987114447d41bba16204440dd44c18982237442784c311e1130690584c1108926be1f580b701661062477c84d1032125c42248e785ea3a8245dc5d30bed20a61f783eb105237ec339487187da0fac4388a350e1623bc243895311cd225e2728871112d22561f78a1c90cf22ec16288668b2b0fbc2e985948d2b0b4434a8894913b227443a483b90720aec41d48a987d6105420b80750bb92256335864f1ce521de1c583e086930d244548877112924161f79116907f00541ca808f13810d2e41f883d0696225241fc35b068e20fa47dc3eb00e6105a47bc87d10ea232e06c881c8e8f10ac37485188d57192446587470d550e7e088839f216123ce0b38e2a91ab0b1454748d390720b1442048c98e6e1cd418d89e8911b0aec162888c9043208448148c585de0be41f141bb85ae342203ec1bb0e7a01f2461c42b01e61462453c3ef07da229a44cc071181120862f588848ccf1804139463f8856230a187c899092e2082105c63f061e082c33348c38cba4842460c657132922f611c860691670fb432e9226915f122424b8a72903f0fbc1f5881e915b168430148a7859e196c31d487786b221da44bc8971469227e348864f1eb122762f4889e837706ec45d8719118121c63858a351b5e21c244bc8ef090e239a438c49310e122461f689ae89cb19641f684e508d91236476848d11c9223e2f388dc911308843d14837906e213a43cc4270bee40642fe43578bce20dc1ab88ae906710ac21383ef07da007c0998b0906e2)) (q (ReplayFast.packedGroup 6 0x217a1abc38b07b90d2e1a8845113860d2a196cad31a0d075e0d8811500362c4c5b880bb014a21c4080846d105e075c39f41d386a2024c2e481e1022a207c228801b011e02ec052826503a620fc39f430f8492214c434426180ba07840ff835108a204541f683eb04c20c3c47e86030dd611f4246430f87d62d045a1808106a20784228811507de00541f6881f061e0c3403e873f0d7223044e0430f81020fac73c830f0c1e34f2187c351103e0fac5a08b4303c2114408a842b084e008400a85c904ca21c411689c1070a11b468083d906f213b442987a084c309ec0f0805d04c210ac00f830f170a13c457087c10eaa1dac043901d026e05fc097828a861f09ec0f0805d04c20cb45dd830f01622e5c0a680870eaa1ee4871432d86a2114408a842b23ca1bac28e826901462e12187c35108a20454215844508862e145dd86eb0a3a0ab6051826884c30d44228805d007e394401387550eb21ee470883f70fd6016a0ffc35108a209ec08a842b07d634fc5df803f04c230940ff8a9507ee110c2388e2f1aad09861f58d3f007e02ac63784f10f821d4c797858083c30d441f581e1082d07fe8a28e5083c30c3c0f0808f04f604dc309835100e601741f58d3f184a10f404387551dd61ee43e383f31476112a0f0c35100e60c3c130827b07d607fc5a88b531a7e10f406b846703c2194c1568c2483ff09841a88073022a109c1f683eb01ae07fc23584670cb21974815847d105e124441685e711d10c3e02e8351061e335c1968c1d06ae01cc1be814d01fa20621bec35107d6105402e8d4906ae01cc03a8261061e335c07e83511062172441f882e865b0cb41ab430f87d634dc13d837d183a02cc0548bb718ce00fc27887c10ea60c3a1bec3eb1a6e0d5c0568c67041613c2130c35107d6222413088a9082e207c132832d183a0df40d881eb03ca21740ad88d286fb09841f583511112105c1968c1d04ca148c03988a9103e09ec66b88050eb61e1c0a680fd1dee206a196c3eb1a6e045405980a719ae319c56991e51a890c3e79782911a050c36167811510921cfa130c61304c10ab6291802d1c3109961f686e510e1098613d805d06a20fac69f8d49087a105c03981e1184a082c1f983f508e2000442188128417201c3dd41e187d634fc08a80b3014e337c6378ad323ca355a089c8291ab50176105811300ba0d4408a84510e7e0784438420b84161674156805d0b420d444548d5b16a60b3c1a88a3f0229082e08984270bfa017421381130bee08847d7805d084e044c2fb822104c20e94343865f09de0b3c08a8015068a0e0c1c78e2b10660e4408982ad022a1bdc42688410416213a130c4270bee0bdc6eb411380ba0b3c32d89951159024e1f5841b06a1017602e84ef01260ab408a842b084e0fb413085f70bfa036439f81e3108a42e427340d991660d4426180d9061e228a06cc1e5011e045437b80d911b62374321892d0ffa1f441329189108a05dc1a2837d116e044c19688aa84cb045437b84bf14561acc354835d0d0e1a2445b8dcb11bd03661a884c3022a0fb41f5864d01b220d41328a2b08fa26ea132c1e506a2130c04781150dee46244228177068a0df44128113065a208a130c0930e3a0d4427282610986099447b42618126139402e81150d921b04363871d06a20984047887510fa036450d881c84c310ac1f783ed003e05f40bd81e303a201f46ea813480bb024c09b82ad0b4204545a88b530b3a356c02e85dd04c2023c612830d0712195c4608e7300fa1adc0f188448713023c08a83ed0e7e078c1c482a30b061644235430d87d634fc1a8852308a243346a442618b420ab42ce8d5b00ba177438e8351022a1bdc44290b110ea2414685892d05b2273444387fd10fa1f4406c8261103a130c43f405d855a16746ad83eb1a7e024c09b871d06a2045437b82470bae01d45df8029007e01743a58eeb236a30940478885110221d42b786411a660c322cec71d0b6a16dc42a81110432211a277c5b70b6a0d44467885505cb01d47744093855a0d4408a842707de00541f683eb074e2d445a98d3f09de03e426180730ca62efc6a88029007e016c3a58eeb20ca3094049846709821ae469382e50b030a4468544ef855a0e9c5a98b510b42035c233835107da194c228846b0cba22a21d3c3ed074e035c2358481884e196432e85f6874f04541a884c300e60e9c35a86c1124e28447408e72874f0d4403984c3022a109c2fe85f70e7e1cd431f81e7076e0d2c06182a1074d0c561f5841506a107fe0ff88a285cb0b640ae883c855b0b941a883eb055a175c03a841a855b0b942d082ad0c0604541f683eb11821c9417e8b4109021bac5a4847310ca0b1445c42ad85ca179438e85a106a20454215842707de0c542ce87a30c4218a432e834b0c06181c375887109861cac4288327055a0d5c2c08563017e13bc04788d510b1160608a842b003e02cc2ae81dd03ca04bc1d788d286af16041a842ad8036007c15680a301ed0d2e1a8845110e10c5642a82e50bca0d4408a831513b620e485091e8862b0d4408a8315146a42848f4834a862b0d4408a84510e7e0c541ec8389141e0d5a18ac11506a2114439a873f076e0fac1d3831511ce0d5c47d85838856109c273884486af0d44228863f0e150c561a884510856007c05b81db03c604bc334863f11dd) (ReplayFast.packedGroup 6 0x29c1168b9685cb128c29384cc85af005487d4281802a00dc7868b0103e62bb40508ea300461a6c132c45b1659098600a8ffb03c2461c2d290f91eca48043014245876e1c94829423f89564112116c61319be08fc66a8f9917f608b430d8ce105323e9a11fc22d0c323374662858f0c363d94670422d845a08ce3098cde845b33541168233045700a429c822a84672ffc013811b22f908b666a822d19b210f4100422d80ae1124662829f1ca60302115c0ff0e9908067a98db083ff40cc7fa41fd82be3bfa0f0c015230e3dda0ebc2b11c623a2400c911883a73b045ba41b98476172c6ed41b5802a38a20d9c187088e05247e340e3836606f40dc81b512290386071800301c1070602084451e7a000c7e441bb88e24592099c0151b660ef208ac0151ff60ef2089c015047e09140114107802a2bf2074ca2f1bb603a203ec02d00f903ce3468b6c81e30ac406cc27901af15dc3034093802a10bc216407d8516022202ec33702c63b4a010c5151da1007e1ae86aa803709cc6e88faa802b024c00a863d06a2006c00f85e50b2a0fb42358015004223e432588dc80430054323805c803f045400d80210e4e007c00a863d0cd601f45a486e71ce501f600a863d0225008600f8093002a18f400d866b06a2045421383ed07d600842288acd082a39cc2e985851aae153c2328d5108c2237402ec64511ad008600f8093002a18f400d8351022a109c39d88c3063e355c45d8682803f024c01084270bee0fac69f84f3002a0fb423e8473003e23a2010c351002a18f400d84270e2e165410f801b022a1cbc02e401f8c8a238a00ac01b06a204541f5801508a21c9c7258414802b0364049801b06a20454213807d0ba619dc2fb80f30226005401080f11aae041c049801f07da121c372888f01ad03c6213801b06a201f404985d30bee10ac1f580f108e634fc00f848f0a4a14c44178d390e663352078c115003601f433b866b06a2174c0798113002a39cc34385cd0b6a024c37b88e911c2238c47285250bce15bc354857f0f62203a00ac0d9002a0fac1678b4121d22d2459c847301e1044e0798115085638ba079c01b0cd604541f683eb08fa1ba4079407d822a0fb41f5807d08fa1bac079407d803601f41f682330f69036600d835107d62872010c093003619ac1a88115084e008400a83eb0ba619dc2fb822d1ce61d1c06c8d0b1a02341c239810791d2179c47140d9822a006c33586771ce61d1c1a885d307da03c423580d881e3226c471820110c9036621380930bee0fac06b885311a1035e475848711ad024e00d8351022a1c84725811500361cb439080f30c9e19ac03e86830f6a0bbc236407d86a210ac213807322b5017600d864f0d2a19ac1a881150b2a1ad451985f1114e0d2200fc8f10bce23aa00dc351084e0fac03e801f00ba006c22885f70b92105200dc01f00361cfc08a405d803e006c08a873f00ba0d44261883111fa006c00f81150e6e214424888e4803f006c03e805d1466007c45f8093059e0b4445083471161024e02e801f012623b403e81150d8210ac92d89950ce2393448088e509ea2d2a049c05d003e23f403e81150bca0d442288891159a236492d86710912239200fc07d022a1b1c2f283510cde496c1bb8acc8037045400d807d0d8e1cc407890a124b5006e03e8351084e024c2fe85f7022603640dd801b05ca215a00dc093084e01f408a85f7022603642fe872b0cda0d4400a801b003e0fac8fd86e7060a0bec1798e73090204cc08380d68377024c213807d022a17dc08980d90bfa1cac336842b169a1b9c739848109ce353c260813383c6160a06cc07d0bca01741a881150dee0fbc1f685b50b1a17246ea88fd11fe2284458868b06a6402a049c07d0bca045421380930b6a17f42fb8735022603641d341138626109c2fe838310f1024e18a8351022a114439a407d80ba0d4408a83ef004200541f6807d012616d408985d7103e220c47a85e916a22d4c43683b48227024c03e805d06a2008400a81130b9220e44358883026617ac47f8905044e0e1c03e81131072017404983510b92220c43581330bd623fc0108015120a089c47e830d09862244418849711b104ce1a885c9110604545a991e90f4607f46854113812601f41f585dd02261df469f813320363e541588c6e82670084333411380fa0054010822b012640ec0898d0b10c60b5a089c07d012640ec010886300fa024c81d8015004208ac16b8b3914de01f400a802104560b5c3e18345113a1964140885910fa0aec46a8873079e232a049c07d022a20841cf867302262d3c0dd877d10961b9c453407d86a20fbc0f0845100fa104c03980931b9a1c2a049c1e100fa0d4403980b5082601d422883ef002a19cc0898b4f169a0994438881312f62704236905f026501f60f0805d00fa23f41a8845111da0fb41f5848d0932254c418407d84c201740f081ff06a2114401080150cde207c04985c900fa0994438822d03822e5c59a8cc508da0c3a0e0c35103c2114408a8015016e2c4c4e0846d07a501f61a881e1022a11440e0860100fa1cd4079838b079e204a0e0c1b106a2024c2e481e1022a19bc130805d03fe11440eb81d303821bb430441d3811e078405581150856008400f82690c1206b40978454838307841a884510362207c0e9883b06960d5c433888d0382))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187c19641178c3e15c408b832d0c8218fc6bb879b0501190e89283848c8331bc2b88d77086e0a7c2db463f814e2efa196c3f10102186419641178c3e0fc41168081235e06043b18777019204e430c811717ce046230fc6130ae205bc21b8e61015218fc059861f18dd18fe2b8816f0c7b10dc7df82990026373c7964621861a0e122b8c3f10ae202042f1c619094915c605982a71772184c1538d51054e328c03f80c90ae2341436b85918c32353a2b8c0290e8236c40f78749202a36841528da5015231a2212d1e51a190a9e30c82a7084a32345788ca6854f1864153430f82da38aa153c425191a02041f884a501660a9c1874425887a14e44a387388693184c637430f81020fc425282010b210a9e1538c8d01020fc425280b30b290a9e1878613087a0fa43bb84250b721a3c1a48da10f72369427882a70ae2168c3f985e28c3f2efc2f4cd0b1f4a3cda2cac201177a165468445d78702494a0fac3910bfe0e141c986cf096607d411745b783e63cb22cec2991e590fce21e910c840302041f884a501520fcc21e8b850402316a1f9c2990f2e0fca2cac48f0af636c412487491b42369415282b7202a07bc3c643f38bca320c21c85fb0bfa161c2c6846b1776149c2518ff51e8e1f1c1f9815d20950c5622480c105030a7c14081f3062916460548c6c8b0312841c2457d8c36357a2a5c57d1a4d129625281190a96308c3098f2318491296252822d0b020f9e1f39080894b08b42c0843d206a184c3e48e110232152c11684a50232152c6128f790231160e21d83888b03046460f854b8c26152a2bec5470921152e116857d0a9610f461490348a9716046c28439008247b46c0838923ca32f46c381810a96457a2c0caf11aa115f66f38c6d15e231ba252cee316d1121e14e8a3087e7121c5c7401f894a007a0ebc4391aa10466196811903ad0ab62a3857d17b9075e1168547087a112c3e28ae117ad04661168119065a16041568547087a112c3e287430f72179461084730d420fcc5f585a10562075c305850582fe1b8428242ad855a186c61342ad855a39522c0c581188610d41c28347096230fc3bd8bf48b031e6c61281e1a1420782266c4b1099915e625881b489df0a5c84b44cd82d61b72196c119045a0b5c266832d15a610743e387c50eda36848d7901d194a05fc0b486db018a03f48b584ee899b0b5c1168579087a151c22587c50f9a1d0c3c585810b061a840538c4d092213322c1c0a718d516062a3843d08961f143a1903d086e2eec3508b8f0aff12c41c2457985ae15e4116457d88e603f42be4579887a316c683854708961f143dc8f45014e2e72130d0f104c115be1e3836e86d71d2c3b680e0848740746d2817f054a0daa08cc6130486046461244f5818a3a62272ce5b0712348a08cc6130231133672d8c628233139408c822d1a16010421e918d1952396c26641198232029c637448987221222277ce5b1a4513963098d5089c3184c5df44cd9a4e055c16c84c38a82118c07e8d7b0ee6038208cc6130231121e72d8ba8823308b42438119177d130628e90ab0a31121e243822d207a2ee2243c6131a310046008902688d70e9424444658af6123a121c22d0486119421e90350f8a1d0c3dc854108da11ac610446d894611cc27e83f30dc222b2235c43d206a1f145708bd70c3639746134465845a11942358439014e31b456990bf1aaa0e24653446b887a40d43e6878b0f8a15043cd846d092211aa236c43d206a1f1c72f8033087246ec1508e2b014e17ec2fe813702ce16342c3869f0d7a121c2448fe9217e3292235c0a715c2318a232c22d087a40d43e28ae1087a40d43e48e1108da36c45c2848124ad090e60f822d08ca151c21c846b1a42029c634824315a63b741c48d4c88cb11941164491878e435a247c4391b6d12361e38eda891342846da8384890f186c638424385aa35341c48ca3235e06041214481a376186c5e0446d82322e72232cbb91a0a36c43a887490f3a1ee484285a108ca3484235d1bb0c36354a232c249078e09f416382a50c0d109603f842488c314b470c445587ce410a197c17f054a0cba065c609014634c200ac015019510b600a926c80cf0054033442b802a1382213c0151e81105e00a8f4281eb005407a4403802a3a5a1fbc0152481039600a80e487df005420143ed802a46a21f5c0150c3d0f4e00a8fec879f00547bf43b5802a2bfa1d3c0151c650e9600a8fca873f00547384391802a3a1a1c4c0151b650e1e00a8d90870b00542164023802a008a19cc6eb0ac504a600a829724d610b4158833104ea09cc19c81f90aee18ec30584b3020d036600a8043085a0ac4718812901b108b6309822c870712b42578b2d21690df65748cee86f3021c1bbcf510ea90d5e0438eeb0f8e10f483a422d99be08b430c8cdd166e1e6c0f0422d845a33643468bfa83c3005421a842d03c2461c31285a512c615e21a3c0151ff50c3e3e39042846712a48e7422d99aa00541198437045a39c48178cda846708cc1878cd51cb633641168c870c26186c67b834723ca33c21a9c3291b2d0c3e8dd861b19c108ce119830f045a335400a84391b66336457087c51fea336a1a8d0371fe908b61168c54869736841a4c7c520850c3e1878232868f061c4f443158c5609ba187c22d0892030401981791f7d0c365e58276845b) (ReplayFast.packedGroup 6 0x408c10f41199ca62f5a08bce5318cd007e309822b022e046400f8e5105820adc77e87611b49046600f803f0eaa1d646d08e111b4a0aec7234117803e08ac013903919060d5c115801f1ca2047408c81170c3235f41418d25167e3e421abc22b003e394408e811904f6373c660422b84561384115811d02322c1c5828f910c322ef208ec37706ae186c08e8d5286ef04641ab8c690c263de46a84357803e056c1f983770456007c5dc8ba905060d5a1bbc61306ee007c08c8b27083a2cbc6a8441d82b6007a1bbc37707e73c6c00f4377845604645df829d0c32186c5de858f14622f02115c613045508fe0ad913684570ddc11583f318de40bc6ab823f0af90fce08c801f022e10f41f880ad045a436c6938d7d0c6d0dde1158d51023210f41f8837718de40bc6ab91e50af90dde0568043045a40d42a087cd0f161092115c1191e460ab4115811907e218647bc8c6d06ee08b400f83f31a4a0a0c20e801e87e7386c8178d5486ef04647bc8c6d0082007c1a385971aa908ae156822b0c32353c00f811906ee4192197d22320c90ab630c8d5a845718646ad81191ef231b20e6c1b1172a0f1c0bf8e59058d007e00f8613022e309200fc01f086a08ac08c81170c321ab42fb84350d5a06c47b2927307c212343cd8385068e10ac25884db039a0ab429a89b6855b0ab43569273036204f457c8b111f210ab621a838509622fd45878f90839b2c747c88c3e803f0cbc08b83f317b6007c5f0822b087a40d43e6878b0f921e9c3e38e5f0a8e045c0a880fd08c640c47569013093a0ab40bf84a117c611c4803401f84560fc40d884a5022e0fcc5ed85e5087a40d43e6878b0f921e9c3e38e5f0a8e04640fd815101fa118c2618ead039a3aa42a2801e884b436c71890f71a4d0fce08b822b07e206c425285af0c1a3092076c043006a07cc87290db1ca6008c0768e3e8457184c1f9822b022e10948178c41047e186c623442587e608ac1f8822d022e152a1f9c6130456045c612861f007e10941a383f30c3230fa212c43519060464787858f0bee1aec3668ee48457184c08b8c1f0456410c3e28da11b4a0a9408c81171e1a3092115c117183e045c224822b0bca10f408c83f1045a178c01f83f3087641d43e2842518421ee454a85a1071219e2115c117184a1654225822b183d112e08c8f230895165608b8c2502323de42ca461f822e0fc411685e396e202b45eb45af9ef204622cac61917bd0cee0b1833b026114e622b847c893f118c24f452d852e1e92254c2cd020e180a236c2971615112e08b8b70884b045c5eb423f9caa08fc0bf847123a2407206bc27b0562035c763411da05e47946a641198c320462001c4a7023a000c8d242b387860aca20ec02d24890fd68908e4287cf1ad439b43c983220a2a08cc119087a0fc41e483e7005e3e6413f83f5083a38642a380ad045910765de85710c2610721fac11907ce09fc7cc802f079210f41fa8e19015a38f21fac43d24862ee21f3c119079234241f385710c26342a1f3c43d07e2341429c844b0f8e1f1477587b907ce02b4116903f00023e8c1fa43e79a0a14e408b843d07e22e741f3917f1a0e1094116409f8952027c7598f1687cf10f48f0852d1746112c3e287b90e8611b21e4c11907ce10f41f88c5b005e09fc3098e190b2a31bc30d853918d631c463483c91455165621e846082330f9c08b83f102322f5c6118c050b2a307c2b886131849165608b843d0a72112c3e48e111b6202b45b845718bca320c0f045059c86141471845518eaa1d0c85e4425804e386422586390f8e064477591b9191d10766858f99177d0f9e1f385710c260fc48178425045a154420e87c70f8a3bac6d08d1b235e342c64784350711154621e8d07005e09fc8b744258b2a12ac2a887ed0c361d5468d84248b2b40bc020843d1a0e355c68d827f086a1d743aa87931b42186c04d8d5905763d94935857b23fa348a2b8c3e7022e0fc408c8613184a152e2a5811723ce186c5f58c27096205947d8454b868e30821f3c3e7065e341422ac02f04fe49121f3c68d065d0d2670a8d1a868312ec1a0432f822e115460f4319808236843dc809b065e4072100c00722d5045e1008117054f12c421b838482433ca46d84065806e23cc7e0829f0b6a07cc7378b0105560484011806500c603a470283191f51080630c86130ae20a9c100808107e212940b08fc11aa10a9e153808107e202cc2f142a784020a9c6f38348854f0f9c3098201054e02a40b08fc118dd0f9e10082a70c2605847e08041087a39bc152809b0eca36843ca87c50b5e112c7fa84710a4641cc6ab434988920302100c61907ce02041f884a5015231a430c820101020fc405984a4840302041f884a501520f9c1a48c6f040231b21a4c5e506910f9e1f8854b0b2a08b41f38d510872010408b838923da35322f4c0291f99165604083f10a96183425243418682090a2a5c6130c32152c08b81610bd2015c7df8013202a0a946d287651c223cdc68482011a09152e0598bbf0b2a2ee218ac0610e090a0621b86d3054217f208bc613022e0a0418a85711aee00fc30f83f1045a3b843a787870a950c562b88d7700ae187c18a432d868a0f1c1f08a20822f186408b43158f360c5208bc281022e32a419680a70ae20fc430f822d068e2bc462891ef197d0cb65788b928503)) (q (ReplayFast.packedGroup 6 0x1b6a121c01f048605a414c8e2d0db605fc894901c8487301c5ba802b04923d147a48f34822b10d41c4801f0c46045430f801f15a62ff208ac0b3003e05942588fb1186e045430b8c34822b007c21a80b3163205942588fb1231620043e0876b203a36941a0824302fe0a9408a8f050c0a033c2d2863b1bf21b342fb43e9812a18dc060843500fa18dc31f839f003e05bc3208bc71a2a00ac1248f350e9236841f4464180fa10d431f816f008211147df8013202a0a94894809a8c7f007c5f78379073e30ca31bc095086a01f400f863701660e7c0d3863f028240743b3878704a918fe00f807d0c6e00cc8e08d1f086a0e7c04a80b3034e345465a8ce904fa060424e42558066470468f80b3053212747d382548c6f007c5f78379068e30ca311cc330c3f00cc8aa45e3853210644ff425584fa324c6638d17027a095224ec033093a3efa089c11307c2279c14c80be899b095461b449d85323e9c703811313cd05060c2814080fb127400185e300fa133425881651f623c8c00f860d89be351a266c60d003e319c2de801f1a8a0de4650407d8c1a007c63380030b7a007c03e827f0506345468f84cd13f2324a03ec01f00fa133468f861f1ed611cc6a2461f8eaa00b463f437980820de203ec01f1a8a44b43aa807c8c1b127405685e3803e335c00185e3086a0e14258801f08e614c43f18ca08bc710d41cf801f1a89170e21a8385095e3d942c585931dc916f61a380028a8b052476a449d803e2edc01f8f8d003e151424e801f0a8a000c5d08435170e0e7c5e385af9e1a20041528f928b2f36b417890528a9703d42414545800610d400f8ec1073e351224ecf7917410dde0cc8e7680ff17344af4003803e350c00f807f0006003203fc07f06ee003222acf5b1a890dde83287591c22007c49c8bb680ff003483287551b3a007c633807f221e3282175d1b11a8901fe00f80ad19ae010c83287550e8646c46a28443094614ac85e400d803e350c006807f06ee007c17584551a8a3d1c65044558872019400f839121420e14259854485d7019421c8af10082007c1c4849d061e058414c848f1cb6163468f82eb02ba26421f4cda5054a405416ac0131f7d01fe00683770166007c03f8041088a32848c68cd680ff00cc21c801f01660e244798d1f02ba335c16a8d4480630f342a181ca801b007c6a1801f08aa152c2cb85bd001a317c5c385af189d003600f83e90b8600c45db8ca1007e01fc0648249001a1d2c02c80fb0152335a006c031001a07bc14c8ec68b87007c68145bd8b2e152c22a801f180e2dd45f785af8492037e06480de8b2f007c1bb8595814e319a2bec391070a12cc270454b8a960dda2bacb871d8231f22a5c43900ca007c1c290a1097212ec2a2cb4509c337e4247449d803e2e847608d1488ab019400f8af118390de68948f6c861f2edc66b91eb1a89035e18780c080cb007c6a1801f1a8e035c00f806506ee000e00184551a05000e00f8379003e3c345808aa9054a0ca46508da502921d8c77587770005019606b8041003e019468186171a9647946a28ad31002335c3e080b30ea636f45db43799a3e0a0c0af8378839b0e043d54065853e3f0401b843901ae025403280c1061e03c60b085b680cb0a7c21c85fd1f820fc47378ebf055e019481140d7803e351c00f8c670bca03c41f881cd01ae007c24e41cd87e210542f280f1003e3de406b8d430102007c681824b1a361d743ad879d0f0e02b466b853d039a0ac468f9011052e29b226fc6171a95130e77691b4894b128483f449d9ee62eda21dd0ad08750b5629582d48897116c011443d88fa115c1c2443ba3f212f4313859a884b01cc4af441d877a2c021f9c3ed020d08ae34887230db104763919052822f1b847ca40f181e231bc0788c6d07e60a6407883f3045602d41f8811d022e03c41f9822b04c6491c21c85fd0cae166c2b983f10d26316c1258a050b7610743908a06883b185c0788c70823b0a7c08e43f397ae03c607883f3003e3522089c1131a3d0afe83782bf1791044e2468cea81e3044c0784363931216fc4c642bfa0de092c5d0413386c6285a089c11324ad04a622d80d082270fc4150812881e3045c1bb8431070a0fc47bc841d084a00e40588113248e137c0788e431db2227c1c481330e46308c15f817d04c6170c60f8bfb0a563082089c3f10d260ac407886071db204ac0898dda884b10c406c441d815e02c420e8297248d107621883f10d26087c6118263052e17f432b90a70b360e242b9898f02ee26742de897c86ef007c60e435785de0bec133914c8457007c6334117822e007c115835717ae31bc00f8c6704f6491c21985fd0cae166c2ba8c691d06316c636827d175e318c3a58e5b0eee16e4626435786ee0d5c1f9c0ab18490dde13d801f07e230746a4812988720e14158919124ae43c47638129161600642bb86270c4612f471885150c1508ae1158c6717ae02d45c2422b845602ac1ab80af16f50d5e13d8431248e17f432b859b0aea3b1a115cc1d014e2eda08bc11700ae09ec00f83f119fe319c5eb8c6f023b02dc219924701161a4c2c9858b043e0e1436a811d1da1087e17f8ddb0599047621c8fc10bfa1ad48dd90a10bf62cb425c817882331e1c88d411784f6007c6e882af03e609dc7298117023210cc05a8037130a0e145c58125248e) (ReplayFast.packedGroup 6 0x3404018c097014e036408980970062104468d8eeb0f8e18642108d550c3639746ae41138062104404b80ad199503663118031812e04fc00180d9068e34e4001822d1836346c3ad878702aa0ac40018e5704d205fc0188d4081b3000c04b8113027e08b460d85e51906346c3aa874321ca05fc06c81e11c86327c69d8d390dc2129c21f90f481b304f406c8d38827b346c77587c70c3204f209fc0ad012d04f67fa8d6a8227025c8d88113012e15e4021813f082218646118d55027a353a09fc5790086000c60d8d3b1a7204f668d843f0a6a128c2a84113812e02b42a3822c812f05941a983ad012e428c2b4855d006647047fe83471a3e12840d381131926317c68a813d0302111c2a0825482270d4c1d6809721461574089816506a60eb404b90a30ad215741a3813f034e060401991c11a3e09f424e413f868e069c01991c11a3e313c65a827d0c85025e2b483ad06a6104422a84391fb6351c6818c671a86128412581cb1942060409f80971a3e46ec6a58f2b0eea00c204bc13f0822351c1e384cb1a8a14f430b80971cea352a265c13f0302111c295854121b9072e21c84cb0712347c6a2815704fa0f1c0c284470a56072c3c487810f3a1d0c92682c688ab0eb41a984111a8e15a41d68455183a319c65087d31a8511561d68d03075a30746a18c670ad200bc81f875d0f3a1e4c2358d4504fe092c30b8d4b04d20a9416383c71a3e1b248db8455040d11ae3ad8dbf0f0e1d543a18155030a111c23590c48ad30eb40b28cd68a831e0c3c087771b4241ea236c439054215a21d6c3530c7e0d4c2ae8033082205941d690a323820d1c6658619194e34946aa91f5027a11b21d6c4410aba0d4c20881650a8e18646a78541075a329c0c0861b1aba46ec3fa8d24875b1504208843909960e246aa8d25030a055c74587870f960eb22b4cfdb08760fea2a3c411199511b629a87990f023f121a9c35306db000c69b4353800631940b2864b08721794641856900060a6424785fd0b1a161c2448d010d3e00cc11680031f7e04dc14c84411a76151c0c283531a3a35e42368d3886a709f41e38e8b0f061e043d78da106da0d4c4b7464b8006319400181651a021104001822d0bea00bc32582971b9e40b469c464b805e08b4001827f1a3a02143ad8eeb0f0e1f1c3258347075a34e2325c1530a8e34ec0c28e8a8beb000c60d456982ca000c2fa85691a1d190e0c2849c8ad3000c6718d6518e602fc21c8033053215a46bc84cb1ac232b4306c53d01fa2caa2b4c00319c6347c13e83c70c1a0d1c7d38d630ad20f8474e460d8006338c68f83c716b62d646398d610a7a185c6b385bd1ac6158c30645f58bea18e630c8d088beb000c6328165045a000c30c85f5185a10e414c86392376186c6b84639845a000c2a38b610bca320c697827d078e186c2fe8d710d8e16f42b18d6b0c1b29940c28ec513d517d62a38441005e09fc70c455d82ca02fa26fc3c70a8239fc65783891ad606145ca8fd312dd132e01988f288db118c265446b9fee42520b2c0b302c911560f78297154d05960b2845508da1044322860c88ab11b40b284111a8e137c2368c1d1a8611ac266845488d711b4633846d02ca10443068165082211b468f8c1d2142340c6a38d43168a18e468d824b02be1d743aa875b0f3a36fc2ae8ca10f3235142ab82690dd60a943019277058e16b41e282af1d7241746cf869f0d8211ac76a85f512491576709845488db11b431f816488db059423684110092190c2ae86478c32186c6ae455d8da605c470d90a31eca15741ec899f0e761cfc2cd83e50dda255c75781ec8c87059423690a30822190a322c0610369190e1a483470c3234246538a4f1aaa27d468d46418ca21a0a236c16508da18fe2088aa48c6f326c184446d8c6e18fc0b284110b2211b430c8d09194e346c30d81490eaa35743cc84cd1aa911b62c890430f8a11b46798da1054a05fc4b7463f8c6e05942088639154a10442c88e15010a021c017815f19f118de0b2862388220d2630c8c2282cb000c69b86230692000c60d8c651a02346c3aa83471a762d0c2f28c830c363504937813702ca1e6464f4623800634dc30fc0030c3234f21a4c0031a6e000c60d8c651a020d2469c460b887e110463a45bd89ba0e122d7d0ad043e1bd43494575884e0c2229bc047019a008a277c3d90ac1133636491be849b0a74857407d88ae12f2032c4bb22a1003601b91a10116018c1d3400380060034578807d00c904561c28b030c8501f601b829f049a14dc21c85b6801b16f403e801f001a10d408a857f17dd045600f807d001a04545fe8c33162e000c0c18fe1027236743c085c30999045603e801f022a30ca0e9c14b17dd045603e801f03a601f400f8003015a16bc5ec4003822a000a1f8d0a10872464c14c8331872237e42fd41f78e3226e208ac579086a01f408a81f706620e7c00f857507d30ac469a9256866310d400f8bd9180e2dd458b802b03c20e7c61a8c331d6e110c3a487b91f462a520fbc11500fa007c0fb81138066470468f8435073e02cc053829918ae317c62781a718fa3e9c0c1827d022507de00f83f117b22c5c0f080d9886a0364158829724d613bc19881f7076a0d066ed860a848742dc31e4115888a10d403e801f07d20e2408a8243178e3454619802b049205a4069817f237a))) (q (q (ReplayFast.packedGroup 6 0x37c20e5c9b10e3627120cbc3630b8a17044ea41658c060ff4290413f920e25cc24b8978827705640ae8c3c81af309c6ac91c71aa502268e48a530d4a1c345624031806202245508359157d02261b38361152d00c652d8a7b06ba2992017cd8306f9004e0018013011234da009c02f00260a04018802f0026403c21c8fdb04aa00bc1f48013805e10e47ed8031002616a430182cd01ae0a848dd85fb040648641f9858d05ca12cc79c8469124e285206bc02f0026464c0cb4013811200c45db80891a0600bc09d82a1011200c415f813f02ca035c009802b04ee0ca46338f350e961ddc65085b91a85059609f804f005e04ec8dd82a1011200c415f826308723f6c76382b11c62004c0fc82751c5611b494f85d706e61454285859b0ca228946a5413f805e396c09dc0891a0600bc8c9813f027600c421c8fdb05320c3406080131f7e07440f281cb0722059209dc089027e00bc21c8fdb096e351409d816100620afc7df8013202a0a940158c67029700f42238f350ec2026a09dc03101810226044800302763402044c0310276000c5da8089005e052c2f28c8304c200c4121800302760224017814b02d200ac1a385e5190609843058d3b0492319411180d3053208b40bf8e2d1e09052e31c813b005e000c0ff91bb029507fe09d802f0062000c13181ff17562f1413e824b0bc507fe001813b005e00c40ff413b805e0224140802f011204ec01884391fb6403c12ac299061a004c060816f1f7d04ee01783e9011103662d691da8113000c0448d01005e04ec8dd82a10bca320c21c8fdb01b20b94101413b81121794641802f0062000c12a8d11173e33ec06c925718ba04ec689829905c904ee01e84411fea1f146d0813b01363fbc64882a5045a0a64139816105a9095601785e5190603640cbc255032d036631c8089805e179464180890542036417291bb0c8d0bae367863a85cb10e41c284b321420cc206cc031005e022424080d9005e02248dd80030297186c6a040d9805e02248dd84391fb6080c2c8802f011246ec21c8fdb0406052c0548aa50c3203646aa414b805e02248dd84391fb6080c01885670295080e2d491da829746ec57484391fb6098c837814b1cb610ea0a5c2a1140210e42ff8a430406284c1c9837b213d0226044814b005e0b9421c838509660fc401780890062000c0ffc1ff0c3234ba172c13f0112000c69c800318ca036469d41ff84c61064124827d08110226018802f087207fc1c4819704c602245d4841f05322ef413e824b13fd07fe01782e503fe065e21c8fdb0b52065c30180191db241c20ffc1ff05cb00bc2f28c8304aa04fc0448031175200c420f8263005e03040b0827d053227fc4cb815d1761095621c8fdb097212ec85084e0811300bc21c8fdb0bca320c0188089027e09541c882990c4203040098fbf03ca07440b2d10b0b7a059212ac089005e10e47ed8255032e00642ce4255811207fe01781cb88723f6c21d848e832f16a4301840b0d2e3eca0b2c5fb1be2432a09fd257005d022601784391fb612ec85085e5190612e40b28df90112186409f4165891e00ba09fcd2502ba353a044d0a1005e10e47ed84b9097612dc2f28c83006204fc2fd90cb1bf2195c34f8f7b1636022209fc299005d022685085e5190612e47bd8df90ae6181c1528089088200f404d87630eca397c7088dbd1aaa0b946a7408998d231ac92782e4810b0f0c829402f805e0224681402f81123074044803104fe2edc124802f010a2eda079cf7b1fb500260048f2e810b3e0c0424097809e3e0406140898006025c68080890bca320c09f8639012f00c4001809701e62ed20a5c00300622ed2079c09700622dc404485e5190604fc0448097006205941a386191799025e04b85f501121794641813f01e504f67798ffc81e70d2404bc0890ae2187c04485e5190603cc09e813f0c32428c13f843f0056394404b8e190eaa3d942998da1190a0d54661413d81121794641813d027f16a430182cd214210d41c29159076904f60448619068e3552079c08904fe179464180f3012f15ec124809681e7432489e8f76812f3e1c7c540898062022404b80f31745025e0448d050112301404b80890006340204bc089012e04fc31c4097811204f40188dff032e41bc1588097018504fe72282a518b60d2c169413d9fea1f143a1843f0a4e128c09f4097809e256c7c0817f027a3252044c03102962ee404b808902cb10fc017827f08c1025e0448097007a3e3204bc031012e052c63481971a99052e3468088827b05242538e488113307c09e8ff50f8a1d0c2518527087e025c044813f809e42f209ec089012e00c40cb8c208113025c09e8bd7088200f40448c21027e308c72282a5233d04fe01e8dbd0c2a1d246138da1141209a2044c03d088202246118e45054a0d4404d413d80622dc209dc14b0f31044e220907520663cda06cc1ff1e6d025e0018d3900061a3460d408983fe36f2018c097014e04f409f80d9068e15e40898411006232846a28d031a8e04ec0c1802f04fe092c044875d0eaa1e4c6ce86171fce352c0058f311ec904fe0188d03027a09fc0178113027e06c4018898f01121d643b78ca101923a646a1413f827a00c404b8d431a060bac13f9170827b00c460e4113812e00c40568cd681b30db4018c03101b2104431c40d98006) (ReplayFast.packedGroup 6 0x3be00980ef04ae00d414e90cf147a012413b8f25061217e436786bd034a18ea077c013006a0a748678a3d009209dc1268f9b01de012413b80bf034606841848f5508f62032077c29d219e10e40fa8fc081d70094068807701d6004c14e85fb06f610e405f40eb802600940688203006a0a74867804904ee3c9407590df21aa17e436786bd0c7603341fd87ac81d7004c012829d0406034451e804904ee00d4867824d061203bc075880c81df004c10180d1004a00d414e90cf08ce28f40248277049a0c24132848700ee159c4af80d10026009414e8203006a433c792847907e101de0098203006a009414e80d1219e28f4243804904ee3c9403b84670452041407781291b3e0c240ca8f55019a0fc2094c6f3033203d431d847522a503d635e833505c901de00980250406034401a829d219e012413b812900ee0f4486f8325009200d410780f5090101de009802501a2121c2b0807681df0b84367866280ef004c79280250406012413b80d1025201dc01a829d219e058c07782e1041e3dec1f58333031e04c2077c163006a0a74867822f07420e5c00e86cf066607fc0c590de80ef09940948013040600d40248325041e008c077840700ee119c4af43258026080c01a80d104a909961018013006a0094068848702cb377412a41298026080c01a802501a238da079c9e5126d034610180f301a2004c0248277158e0eb2068c1650026080c0798025053a380c09480d104ae090e43d83e2844b08946358cdb03023292112c14118aa060c6264129804a03cc10180d1002608440948013053a0892068c013004a0a7410180f302ca380c6e280d0834b03343ef40d180263c942c98035082e0e8c14e8e030ace01240d2821301a203d423383f712bd04a635e8128844b087410883991fb61a6c09441a5853a39aa0b2c02501e6004c14e8e03040611a4059836281e7004c2c98203009209dc01a8025085217bc71a80f3044a090c808856b0dd649dc0b28683067221ec15c845503e60f9a0b2c0f3040608940098025085217bc01a80491c6a090c2b586eb053a0bd417882dd07ae0ce4192845502ca0d9c0d242438b260a7479284cd1b8a04140f58243043a07941d04243809209dc01a81e503d207741d0839d00f205941e98dd5048614340668636820b095c16e83d5020a0c9a112c20301e6004c012822508da004c01a80491c6a09dc21c8429002602fc06586f1165a11d464d81a10a35089601a80491c6a10a413b84cd06ee0cfc6e286f1165a11d464d851b1b3e08940ca90df06120f5419340f3804a125c07984ef0ac503ce009859304ca080c341849710f600d40248e350bde10a413b84b307c61cd407986e7093912ce012849708720f641b184698c2e222a132c497002600941eb843908d2185c13244978026080c01a80491c6a17bc214859304ee11b434184970ac21cdc07986e70dda1276233801d03e22cb47ee830884cb09946a544978026164c23686830bde1cfc6b9835308720d8a240c075080d0d8e6a5861906c511b601280130746080a234c6ad0883353c204cf5b1aa90fc685085f90d9e48f21d6cfdb06fb12cc49d4373863609320d2d0a9034908a66ee86850451089616e8213044a15d21afc71306f90cfe72784290a3211d4938402f8a7e00ba173c3731601099630c8d5c844337746fb8e6a8407004c0128f79002603046c580bc83ef080c38f81f68407273c38d89b683a348341458bf681e71b9c3768b2d143e008c06684590c6d0096012801301e602cc7e084391fb605e409187de81e7004c012829f08723f6c7e080f302c2102475f40f3802607442c9802508723f04792800d01824324079817883a3009421c8aeb002500be0178d4a8253012413b80350e8a008c1328fda804b0d841d6802503a103461e981291fb5009600980490b260b9c17a822104260f4c068804904ee004c1af802481a30344318826e819f033c01286e704e507461b08013006a074403882931cd507461b084410092004c01a83ad0b263c94101817b03a2079420b8745085217cc7358075070e101c22a8e770d31080e009804904ee080c8c8846904ae01d41c387e9080e115422c83f10d3203bc59684b7067e04c2234c01308c300d47354455809209dc01a8079080e084407a90de8883004c7bc80be88433c9424443398e7e0ce439b4417809209dc3a280f288131a6c85d43f388f203da06bc0d71a95088e92a831b044504ee09d8d2886433724190925505f6088a1f8c22d12c90f9e85090110ac6105c3758164847f305c11f815d18750eb61f383ad00260d8401a8257249609521f4c90f136a26e21f3c361077f004c1dac0351f1d0eb60098393852617e21bec7190e3e2b0a1bdc22d1ec50db61b682bd057626021b6c97f058a26821b3c56320221bac051816486c731146c3868d1afd0d8600983599ef202f21a9c35315e61c6c55f43538e2a1c4c3868abc86a3271c4d489b0869b1ecc4d289ab069a269a1a5c3c3020d0d267bc801280630afc018433193a61bf44ee89d885cb12d487942bf9582419c57986ff157909de33890c6806300c4694427387ce3d9c39b42618e7e1b9c7b3425583e60a4c11741d383a6347a111c8150446099a121c22d0de60592116c3c3077e1822111cd951179080e149801283a732cc0e98c3083ff3dec09741f9874a)) (q (ReplayFast.packedGroup 6 0x57c5af81fc80bb05fc02e411d9e7e3c4a08ac14f17d904160d68fe481ef09b430340f5850e092c6cc40f3850a348a078cd450c26355a077c201040903ae01f908e80c301841c240e999623c4a06bd1011fc1019603286dc819f0b8c07940a182c64582049c2930bf900461a48010811714f424f4079852616da028c3890c410126255809280630b44018404780a20fca001d251000500be21b81d6804b161c6294013886a3dd2008c01300063c8c0084015884e06ba008c01300062bc405e40038026000c012802f0bca022c00886c9008e01245768015017901260018025008e105401785e50116004405086330d6a1b2400985f1001e0124067807901d1011e01785e500060094045801101421c9436480131d4e1a4c3018577008e00d4056926707b9011e012802f0bca000c045801101421c9434986330832011a00ac015077d01e62f2808b168601e2067c5ef0be203c405e40a18026179400180250116004401786c90142033c00ac03503e60a4c786915d055e005485090de8143004c05083b5019f004c0508aed06b102862f28003004a022c008802f0d921b1c00985f10bde03bc7e080d7037203ac07a80a101e202cc03180cf070d02867e080a90c0e033c050838681eb03dc5b040cf8b16033c0bc40f181e23f02075c59901af03bc012802f0bca000c04580110026003c2f886c90d8e03ac0538693083234f444f80d681d7004c012802f0bca000c0458011001e17c436480eb01ea105406b40f78c322d6a07ac01301de000c01285e50116004401786c70d9203d405985ef0be2359463b8d691a5e339c1e384df05760adc4fe40f59f8217bc2f880f181e20302077c0131ef2009407781b90026087401785e50006022c00885f10d6a1b245a18d1d0b3202f403c86ed0e7a18141dc806d03ca02fa077c025082a000c01285e50116004401780130d9234f400785f101ae03ae00180250bca022c008802f00261b2400785f10caa39aa074cd3d01af03a417981f11f510346312862f0db100be0018025005e350203cc0791659022e6418b58808f34f41118a2e802300440128013008e1bac3498392808f004c1c98025082a004c7bc80130b26162c008804700ef10e42444047817e004c00890a1004a1a4c3788b2d043e01dc045825704a6437c7f980471b3e11dc06680f68117000c012807700260044850837d011617cc1c2408ba1421a4c3788b2d06fa087c2308ddd01160bcc0748d3c811700d40238d6d07a607a40ea84590a3501de0098f79002601dc35f80bc80ef004c2c9858b002201dc2f9848880ef17f421c80bc80930bfc1db83b306810116907845c8023004c1498011004a004c2fc90a1043e011402480770d261b9c59680790b2637b42304077802600442fc90a1004a087c34986e7165a011403c808b082a01da045c049002600442fc90a1004a087c34986e7165a011403c80031a7a118432a873f082a00d407481e905e635b2024c013002217e48508025043e1a4c3738b2d008a012403cc03504ae084429b90de80ef004c0228035002217e42fe84391f4e02fc02180790672004c2c983e48093004c0228035002242842fc80250d261b9c596821f1cd6084c16e80470046033418482ab1e19011600985fd08720d62008c01305260042017c6170c363592008ca0300920094009800300223f040598d41005e0b9c1f0402f8022012400980b3005e1afc14f80d7004a011420a8ad915621c4456b4045806a0882008c0131ef2004c20e8003002600940248011017e350401a804503d63e3c03a82551bba03aa022c049002600d400880450ac235cc15f404582ca004a008c013083a009420a801080631a6c22d863a8023009400980031b8a00c41a4801080630a7410c8d411a7a022452080e8802302fc00980251b8a000c008821d006207ac6b9808b1a8100c60188d1d00ee0d9406881e506a100c61d081e501a23502008c003004a004c05f8b43009237142c9858b006a00c407781e303b607ac0f383130412004403c8d6d2256011412083d1056a01dc0e98c9d0a66022a077c0251b8a000c6a0856101a100c601a8227003201e40f381df074200c2024c049004a10641b08435004a004c0018d771f820a7c7038385022a1354335866d01a22d8a075cd73011501de6b386191ae100c62b08d7300610126009804900ed035e586856681a3073c04590671765022e56d8ad90df22b5a03bc46901ad012621c829f0bf900960098025009246742d486030d220b34850858f1e4a01dc26486eb046217747ce864f0d86380431d40778b520b3430190a10b1e39147929053023a48ec392911104c2096411884792511012601280130526299a012c01300ee00d43a28077009209dc0098025086a3c947ba8fdb095e12b459688b480ef01dc00980d10116030a068c013004a03d40778013214603ac06840f580ee00940098d77018501de009807701df0a4c800802481d70c0c075407780260a4c0098593004a3c9403b830305f204f203bc0770026164c01290a31e4a03ac49e8ffd004903ae3158ec9160103462c98f25027901de009802500de164c792841f15ea0f3a012c013004a080c068848700ee03ac0778373048503be00984870ad600d414e90cf009209dc79280ef0de603d4082863b08ea32da082c29d05c21b3c1cc83bb22cd) (ReplayFast.packedGroup 6 0xaec16082c5150629ac557831d04d60fda093c5530dd609a44ae870f024e0ae47784359830a0d642ac848d07c2246a1acc531030a24821a7cfef069e1d92082c1850ac614f423380fd08c6257408289fa86a33f5480e43499d862e421a0c6eb0aa61cea19fcdeb010d0cee217857e822706040c7878302250ce65dc833317750cd6209904e8667118c0a880fd1fae000407e8fd8865b03f46f4911a86330c644ae4327879a0c52192c14d1c4e06143ad878717d90c662288950862b040429e8e9a818b031452f4313897212ec59683fa861f2444228891485f702b410842e78ab610bc22942e588c6487c7fc84d085c710c4149919120821c0c0124065852e0192076c01101d9033614990ba808f033402340a18972028212ac2551c050b8612a926a85bf09542fe42dd84aa3f6a169c4b914ad0b2e9238010857f09541c242b5a09e0042156c25507110aae6dd8010804b0094923429f83620cb214ad1711add0396072810c851b12ec19d427794862b4451c42659bf2491a130d1711799095e353854500b50956218801084a7252461c424d8a96257a121ca0b058a2a02120c5590da108c60c2818117e508be2a6928a845339840d6422398363b04610401f803e24ca110c01f1a3d087600f8c368427007c6ba4211803e2eda107c01f1a91082e00f8d368413007c6a14207803e3512101c01f1a95080600f8d4683fb007c66b41d3803e319a0d7c01f194106b600f8d028293307400fc4490022184c0d6801e8287316c16c8c6280a307cc14880508227060488e401f8c26007a017c0291d4a017a004c009040d007e017801f029234fa078c14316ed00be0178149177d00be10081fd0292074c224802f1a1600dc14880f1216e29c2078c1491aa200bc68581fd18de00f40e98e6f054a420c078402f83fa05240e98449022610dc101802f0dee06ba101c1d3029207f416b811398de044c6a841fd83fa08060a482ac83fb025410041d382920ab41008149184a074c3b18eeb1ca235f40fe8c25004e01ec1e49214840311240088dff18dd07fe2d48f39213a11fa0fec4490c3600ba0a1cb6f16d6050c65c413d827a2e645c881811711050e5c6814316d507d621c857c83a7478c16941cf860a43820d1d1c50eb1063e775877721ce40fa0a4c449002104f60a081ce82530a340944121828a3332078d04318dd03b637b802e81af267c84c40ad802202b205ec6b116f102b605e861b015902f66a48611015b004405640b39ece17da056c0ad035a184c056c0b3002230746a58d4901da02f40fe82871c2602b407883d91d721b2c6b08c7b0516035a078c0ad18ce347c1438e131a6e32840a380d681db352405e81fd1a92384c14380ed07b23ae434f813d01e232b42538149024104f61438e13015a313c0a484a707b23ae434f812188c6133c79387dc81e30a1c0ad80d681db0a1c25f8e131a3e074c35380ed195a021c2538e630eb503b625f8e1303a60a1c0568c6701af1bac2ab80c1888a030404340c3888a0c62060c3190ea902f6008802e80c30e6c1ce829d05d100ce8148086805f03c409080c11abe352405e802f0346337c72d8ca91af200cc7f18bbe805f03c409080c1017a3524693806119be14d401780d7195100be6a4801f1a7e12fc05e802f202d01866af84bf005e018205ecd49003e34fc30c8d5b082237fc05e40c18c2603c409080ed018604f4060818f1af20a54773418f99ae2edc68f83c7054e063c65041a3886e0c5209ec6130242030c6a5843700c1030e30980ed0242030c05e813d034607c686d81d683473b2c05e413d817a2edc60e82871ca21d647088d030346092477e813c83af0ac48848e4281db184c0eb8c67014e07c40eb80ed18cd07c60eb8c67014e07f46818c1d01e2075c63380ad1a361d543a18cd7008634dc221853108e614120ebc12101e2075c0fa81f103fa34da05fc095017d07c666b8185203a1d8c3b38eeb0f0e07fc6bb81f083ff335c7138c1c83eb07d40fec411034507d66818cd7030a34dc80e87630ece3bac3c3904d183a00cc6bc81f19a3e335c298849083af03c40598c1d050e068c20880b3183a34dc020820b0ff1073e5bf818316f906be2d484a883333fbc87f876280ab0bf417d8055074d048607881211aa2352421f81af177e073c637819919be41d408087c90f9a38443c5805f058a054477d41999a922efc21f90750f8e3bac0cc8d0b015230948dc8e5119522aa46be4199887e066483a41cf9a9235440d78797177d06be6a481ad803e34fc20882ac83433d6c6a841218c2606840908de7024206b45db81a101e2340c0d180a919ae408409ecdff1a6d04860d68bb71a86319c01e830f01e206840d6812118ce2edc6a1803d094604f40d785250b120a446338447168a2d1c73785a9054a0abc301809b0dc21d9c3f2850309fa05fc16584711942102c9448161002e0b7c0ff41af98ce00f42238d371cde0a9454c809a827b04846338bb71a8e094473782a5027904860d18c67176e340c124802b02423914152814a82432edc6818c67007a048469b41ad834203c405981a3035a104469b41ad9a8616549018cd6834b1cfc1db873481db02b407641a18c2606820d1c60f1a8d06860788c1d1eb6350a0ccc2491e29063e07d836e831712440168f690f0505961288f83236904f6014814a8253)))) (q (q (q (ReplayFast.packedGroup 6 0x34a2031c0110862104c03180bf0bee36b432782ef04ba177c2d28488817f004421885870b1a1a04035c2ef0911018e008843108261ffc850838507221c0c1f685070c06169405f80c30596178443b806b00c6096c60183e9074e0bac24640c3a14237c48cc8df8817f004421887ff214217dc6fc82fd05de0be4089810b07be12341f44075854e030c02c8095013a000403680030572263c0bb80bf0596034415a887700ea07dc0cb8cc30c1a361a068c05905720274000809500da000c05f82cb01860044218838507da141c93b860322ca16cc062c29701a1030e02c8095013a000403680030572004421885f7017602fe2338011086202fc15a922900e61a4c4af8511070902fe1c283ed0a0e4594349406d8022154c05f801114a2154c37580330d921b0421880bb0dd6154c9148d9b023e18d439e868305ea383490d40338022180c21885f70e761cd42e4831f0c81000615c846700b2004404a80010aca00cc03680bf866a02ea036c0590572159415a8095013a069c4c78177002210c4001806d245201cc03a81c700e304fc0cb91f480db025404e81a7131e05dc0848181027d00ce02c82b90002159415a8011086217dc0618335043d000604a80bb00b200cc35a80bf00e2025404e81a70572119c4c78177002210c43ff841308221cb439887230c123d3c00080690bc2096c601811480d3163c2f88faf00d9000615c8d230002128c0794001813a0ae44c78d2300d200040624033812a00cc05d421f8212027415c898f02ee061604a809d034e119c2e98115844a04fa019c059002210c405f82df04f60ae42088033070a128403440bf80e2027415c846700b2004421880c3017e0e1435a801123f212f422b91651b361c8c44f8114817f025404e81a7131e05dc0848181027e241c4b9872d1d26125405f41818302061411883491975030e02c8011086217dc049821e80e30b8402c4033813a030c0388032843f027415c8059002210c421d8384838f1a4c10f905280ab1b34850838500aa42248ed41c18bee06fe00890a108620e1402a8a5c837710348a14199802210c41c2842b23b6135c0abd12f0569045621282b481af00442188f650d8e156406b4113859e0b4417782f9104e0e6a06bc4ed01ae13aa04ec1bf033201640088431070a12c425090a1055a119c04e8157022604241998b4901fa118c489808f062624d413e8d06813b35342988185013a1e0408a4001830a14f43af846b013a40fc3c080011fee0fe204ec4471b421d0c926809c833306fc0cc81bb021201640088431070a12c4156846701fa05441998463038d066602c8011086206fc27281bf0376042402c801108620e1425884b90976428415680950a6206641509025236646ec0e082cb04ca098c5d88565000615ec5238276838300442188385096212e425d90a1055a0a8481291b3237609941318bb10aca24a20dfc2a7037701640088431070a12c425082ad016a01a4199853d20fe3082034cd4d08ce016400880fd037605348e58253081e01a20ddc0fd088e0614298880906a21e043a184ff037634e20ccc34f175903e607c81c3017d04d62178240824f055c29e80fd08c6049a08fc3e111ce434c3758553148a147c28e8457240e180a082c6f3089e08b469840f395a634aa062cad3182100ce0aa8033038234ea061cc212406306a019c095044a00cc64f40bf924227c40df897680e311ac6c64059817e14f407e8b2b01860314219807100b20e2465440bf80e202fc6a840c5818601c402c80bf1aa214f407e8b2b08c605442338c25195241943ad8787223612440798d5e8187083c038c0c500b202fc07e846700e210cc05a8109018614f40a884631226023c49a82c30bd61f5a061cbb908460e246514071812a02ec05f898708ce031402c80fd018614f42318b2b00e204140bb89cb0c22154c655410581fa14f42318127096e18440798d41184e34a41a8802d1e220cdc0bf8759026a1dbc27a40f3896e154c37589cb0a3a2bbc08f832b155901c605f8059018a261c061853d01fa2cac2318467174e1044207866f212612dc8e9860f169a01c2061c0fd183e3c443aa875b0f0e2a146a985530dd603cc0618d3881e710443078d4e818b016405f80fd041214f40a884631656049c0d782211cb6160a02cc0bf00b235441998d5680b302fc079810901fa025423380c5020a0ce42198059034e089448f84631a9a0664651405981fa01646a6853d02a2118c09381c79226059c6914059805200f407e83331fde40143b2814f1c22348402c91b304923412079c0bf01e6044e05a8105812a081c082820881e702fc062c0fd130e03cc6a68c210a7a118c83f8113005a4194143833f024e128465287591a461dbc0628e9881e70ccc1928c1e817f071c05f842f01e60e7c07e8bbf0bd2355a079c0bf085e071c08482b9073e03ca117c42f0cc21abc11740f381fa025419d81a7044a03cc483814f02722e3c6528c99007a00a47f78d770eca323c7088c7881e705cc047835901e6246215cc1c7054f025405d41c7817e02d405f8049017e10bc07e8095038e0a9c5698c21005a3f242bf8ca4854f306c1928d3a838f103c8b2842f0676069c112891d1b1e12b47ed40bf817e10dc1cf80fd040e14c415381c7035d049e1e3910280e31bac93b812680d3254403480711452) (ReplayFast.packedGroup 6 0x38c079808f00ba019c02380c101a63c4c3ac8e11129a034e3088bc0818300042aa8e130dd638e4060803d004e3c4c3ac875b1c2236fc70591e5193e151412b869f237e3472060c28b176a0a1c060404781c603cc023860f1779019e02e80670132034c3088d5281a738e48f28d3880cf03cc07180991772019c6a7409980ba0124047405d81c6023c06980f300ba355c5dd8d3b24463c4a02ec4470132017469f8d51177e11cc251852502263d1202ec05d08e6111c08a88008133047c69f8379022d01762238001176a34e401e8027050e3c4c251852503661f9c3aa8129193e0a946d08d1d00ba026208fc11f10020de43dd8eeb1e260cec5c7411f976a3c4c3aa8da106760d5464f41158f761efc3e08eeb0fca1d4c3b58115177241b472840f381e6023a089c7bf0fca044a069c0e3011e034c08f87ef0076052c0d08d56829710440a087571a9a0a1c22391e30fcd047e22080f3023e03cc033814197763d6c5dc411f977e03e67be8d5081a7038c04780010ab602e421791d501f22efc6ab8d5b04a2009c22380d3030e045e19d8ca881f3023c000855b085e475405c80e301f22ef46aa803d1e261d546d08f6d0676329a07cc28700ce2eec19d8fb5171d038e0478c2501c603e460d91e50c22309a07ccc1b184211cc22288010f7e1f9407c8c1f022b14942518113822e13f207ccc210002156c21780f90ffe042e1118b7081f310bc000855b1836308c07c8c270172106c89140f990021efc3de80010a5e126c22f904904662faa071c001011e309407180f901e62dc401e8555183e042c780853b0e96309c3b68e13243e2faa07cc0e3183e30940478c210a4a03cc5b8803d000203e4085cc1f08c6119c564840d0c1e308a07ccb711842157c61384631e021f6c15440f381720002071c08f085e0e7c047800101722dc4610844701fe00a45e7818706762faa05dc0bb03fd02f632b8de08177189c79d4053881a014c2d48fc31b56176a04ec7a506d9023e01a8149041e011e01381a3152100d617d8001811e02740008b37166a33640238431070a128405d8299091e0b7c1d2803519ba07d40688df919b6335425c852502823d3201ac001006a2e5c047809d19b2011c21880bb017a33140158249091e0a6416f8657070a2cd459b85b504c6023400d8ad10c060a940a58cdb09ba14441f68003146d011e0008035172e027466c808f008e337405d8433070a02f466282490056034491f8cd481a316a420684050c0642747af40bd870a3afc7308329024a321c2dc8fbb243d02ee01a82a680cf00f405d40358002023c0338431016a2fec01a8cdd066a10447918cd5198a11140208d1b0eaa36843dc8da5054a182430383ed0b42202c66d4035800202540478067166a10c42da8035198a0e1404e8cd91a361d5405e8ae119a902f625092290a4641fa033c001008e33742088cd500ae03445fd809d065e3362023c0010c1e337a01ac38521420a4c0f98093006a410458082cb0626224c1d2865705c202f42c5837d165a069c7358031038e019c02340bd874602f206bc313085902ee78982511f11027604e8437073e035c000808f01c6337466d809d086e3b0405d8cd481a303440fe40e3811e035c000833b012a336c112844700524a1a06bc001172e027405a808e81a302d45cb40c381fe17b205dd1d50ab206ea04ec0bb011e10bc04e839f0002025408d8c8719b6089478b40bb8676023a04ec00117f5023e00081fc80ff180c1fe8a0c80ef10c41c24071852e0b7a031c29705950166008843105960e542fb400180b200442188001070a428404e806309561c0c233807102f20a848dd80b5021201dc8c9802480ef0b7c00880b5059610c41c290a1000601b4301808d006e0d5c1be407180b200442188001070a018c2558467013a0254038807f00ee0044218870307220e1425580c3091d01de008807700ff004421891bb14a2154c3758f19023e173439e4071802202d40848fc108620e14255846700e2000c03f806d0c06123c046c6570ae6166a036c50900d901fe0088077816a3f04084843105be43e41508faf023e12342424071802202d421891bb14a2154c375811f0836180c019873d0b5a1b0434182ef00ed018e02c8011086200041c2809d00c601c403a8179054246ec165856523b6172415a4075802210c4047838480e3000402c801100c602d40848431070a0254038846700ea15948ed81bb056a173429c895e80eb025402c800100c6004405a810900e2119c04e81a708620e148dd807f00ea161425e8457011a241c4ba848b12e5023604e8095044901d604a80590002018c00880b5021201c48dd807f030a01d415a872724b101fe04e8edc80eb025402c800100c6004405a810900e2119c04e81a7022901c60088431070a12b406b91db037611f4038842b09ae01fc15a4071802202d416f90f9011a06fa031c059002210c40008385013a01d4233806302f20a848dd82cb016a0b7c2b2800323b6071c084815680c701d42338095013a069c02c8011086200041c28fc1016a10ec0848263059643e415083a5097a37cc76e80710e5a3a4c031407580b200442188001070a01d4047c4db011e0b7a03ac0590002027431e406d8a22257a031c0e3120e03e44b84001812a016415c809d02ee263c000806d00ea018c05d40bf869a)) (q (ReplayFast.packedGroup 6 0x10ea00ac013097e00d400086090c0600541658045006e0a4c00880b9007209ac0114037807600dc00984bf008a37cc01a86090002000c233805d07660f7c17a831d03d608f202ec03b002612fc0228035002a0b2c00886030c12000421880b90006119c149803904c60e1413583ef094201c42918069145e08fc02e407184c646b451b813b20de065c5e84069806a11440084045806a005403140318b02017200ac037006a00443018001086202e485085f1011a003c1ab9041006e195c01a85f10026000404a8031002a0dd48524031806a00dc2f881cc802b00448508603011a17c421880b9001e0d5c35e8b2d01ae195c2d692770c1212fc2338b0103e60e1415783ef002a3c7401884a1044e01146e4840103da148c1d7805d897e41fc02ac467239626f201ec431242e0e1425286ac806f00d400886030c12000421880b90076000c00984bf08ce0b7c2fb8037007a00e47d782af04da09ac1f7802300a20f7c18e81eb12bd0146044813b017d008e008843100461004023c1e5056900f60388034807700d400884310002476401d803d0ba601542fb403d806a0044000855f0076325c05c8013097e119c033803d0596011c01c80510c0e03042ee4051806a0044218803d0bee1b2400083850d82004c25f84670abe00ec64b805123b202e4850809a808f00d402e803d802612fc2338035002200042af8431017200ec64b80512142163c2c68587007202443648245070a011c0bd8ed900d2040c01e4067860a46ac241895e80a31cf40f3843d12bd00ee0008035002210c405c91d92142106c01d82cb0bee1ad436080510e421a0c304860305260e14177826b0b5a100401c844b0c75014601a8011086200ec2fb86c10d6a1b24165827b0002476405c841b0abe004c25f84672142010402e8263070a01443038fb714960a940238d09097a115c51b824904c203c2028c41b0b5a091420d84670b620ff4300895f03be249c6e4863b05a60272020c011086247642af86030e7a0ff40f3895e8077000401a80110862476405c841b0abe004c25f857b008200ec70e87210ca2418439482df05260b842cd85ad0c0e09b4028813700ce05048378e2280cf301461184bf2396092c610852504ed014625f8467098e2e6c047834c807700d400080110862157c8ec80b90082106c00984bf08ce014416f82550d8200ec01c8263011a0e1403390a508762e6c092807d011f057c11f824b180901f64c58409184500ee12a82df00224284218803a80a31b9c008843123b2157c2f8873f03b6079c0f1895f0d320ff4303826d025a01f41c240418022428421880330c061b242f8808d0077003c1ab90408027004c01d80350022023c0dd80010172014469c804115c21d2460f8d051e5e0502047c03b0026023c6a740998aee09e2011c17b070a048c011403b80a2004c23380350022428421880010abe476405c80390076325c04886c90d6a1b0402a8099059634e41c28f950136181c2ee8239018309ac44c824c813709142e885a50c02011c0bd809c813300d40088c97214210c42f885870b92180c3038245054a0e148c8804704ca05ec76c845700d21b8c6098bad1a5a27da048c0110abe325c21891d905be17dc2e485d30c0e1cfc0f3895f04d6152a01dc051000200d40088431017200e48ec855f0026119c85082631a9e2ec420d803b0d921ad4360838500ce0b2c04887210d06182430182ef04d616b41fe84010c76116c0224091946e0ff45254067802210c41c285f1011a166c21d90a50c0604ac44f861d07fe28da01dc013000200d40088431017201446a6844723b2106c5d882630abe119c16f85f7006609ec1708faf070a10ec25c80670ca21ca42cd86830b5a0bd4303847f054a09b44ab803b1a42026c3b187691dd61e741638091026e021c60f4091869a1c1c0994067946e1cfc34c83fd0a26078c07b812c80a300d403380131a9e00d40098051011f185c6a940798c060b3485340678b1e017614982ca80ab1c847254051802210c485080370d920a4c8c89040808f3dec25c82fd124e08f201bc0110862024a009c035002210c4000809505ce02e401b80510072004c2068055002210c40e04013802202e417384310836000c023838501b2004a023c00300220b9c05c841b0ab610c402381df070a476c26c912e80a3000401a801100a210c42bf80788027428400989270331011e2ad8431227217dc02384ea80a3156c21891a30da605c489c85f7008f12b485c40378002191401ac037006a083a01ecd231752030c68e4035806a00de02380b7000100d601b8035007a019c0238051044206b416b824901fe0b64104820502ba118c1b54051806e00d401e8067008e00040d6824901fe08143a5876d03220b5c0d7921f041100de033804705ae0824233803704420a14231815d052201440488998806f00040238067006a0b5c104805d02da35dc2338209053600dc02b819103e606bc64080e501fe118c0a2891280bb00040c881af00ba0802033c03500ce023c10381af02420822047c067008e00d401e800102de10dc10381af06aa1d947088f2f0451019e02380ed000205840338221011e15846b9859f013227440ae820881331a8c3538212811f011c01a8207201e3b0410540679cb6011a02ec25101bd011e07180f3008e2efc04c80f8808f) (ReplayFast.packedGroup 6 0x1b2c39d4043808200ec0088149041e0a1c05681fd00a2021c3ad878700860ac405291810089000600081428137000418340998002062204ac00118dd02460008b24811f000462540858002313203fc001189101f60008b8280e3000462d406f80023162036c001170101ae0008c5480d300045eb40678002318a032c00118e1018e0008b8480c30004635405d8002319202cc00118d901560008c6880a70004630405180820524056814d03f9011e1418531031501160bf8bed040d0106053803a807b48147f0403b8002074a004c0090eb100e6218926a806f0a240a391b4806b278451681bd144100ce21784e680630a0c567402b853205e416a830c801309240158e110f1e0022011c011041d00565968aec802716947bd400f80a6103436f80ba8007156c369829d00de05c488a91390c5a0e0a000c0350002000c05b8010800700d400884310002003c2aa84530172004c00185cd0ba63c642fb8dad0c9e0bbc7db84888007004421884530006106c37580330c061b042d6806b0d05004e01a80110002003c2aa843108a60ab4009801503be0d1c233817b00b2172401b4015812a000401a800f002600540088555192e10c4229802310f6076c0f3803108ce257c01c85ab21160b2c2fb838b07be37cc73e4039806a004421880378c0601b41c24031845e3c1a011c095000200d40078013002a0ab401182cb068e14b40008035001e02540098015068e119c01180110172155415681f700621bc401d91ab00c600dc0668898806f44441b64031812a000401a800f002600540088555192e3e546a04023802210c405c855508a616342c385c90c060d1c233803b124e122200ac0110aaa325c21880b908a642843758f190066169436082e3070a122401c9058802700d400782ad004600c401b8035002210c401184670002003c2aa84530172106c00a803d006a00c4165802308ce003c00080110862155422980b90836005400982ad00760c8429681f7032e357201dc1ed1b86257a018c02308ce003c0008035002210c42aa84530172106c00a803103be00ea018c02308ce003c0008035002210c42aa84530172106c00a8031007b079c01dc06d05b900c6011800f000200d400884310aaa114c05c841b002a1bc400982ad006217c432b8df1007a0ebc0fb803b1ab900f6899801108621084131403b86da18044c540318046119c0008035001e004421880b90aaa114c20d8013055a0b7c7748031098e00ec0e8853b06a500ee16289b28063008c0008035001e004421880b90aaa114c20d8013055a0ebc0fb8d528047003c1a38034802b1554301807f07fa119c4af81d51b8d004e00880490dd6119c020400f806a00442188013097e00ec0078015004600c42cb85f6806300440dd84311bbe12a2011c0110862180c2e382cb0bee193c1d282970db100560008035002210c400780b90076004c25f8095002a008c15a81eb0a46079401882cb0bee176c13d869f0c0200f40ad846723962a0c15e8aae807b12fc1c284a116ca0152018c2b5077a00440dd90a10862163c2c68587007200c401e85f120a608ac17882e9072d00f61de83851da241641788f7b00c21e92018c4a90c02172c1b64023807600541de8001006a004400780b90376004c25f8467004600c4008843100ce077c254895f21163ffc01bc05902f500c60008035002600ec007801503ca008e00884bf086200dc0088431017206ec233845100ce12a484585f720a6021418082f114e900560008035002210c400780b9007606ec00984bf08ce180c2d08023059617dc34f80631be6005443d83df05260e1417a831d094208f4291803d2412042a00ac035000200540188046807b45a453084bf2396306c26887d909e1005601d80350022003c0dd8431004617dc00984bf0002018c6f9847d0596119c01882b503d2077400a4031806a004401182cb001e09ec01d81bb002600d400884511f2a46b414a8c2e802b005409d81d90e121c0455b4023801e00d430186090076004400984bf086200042c785c9056a07ac0f28023006207e416f40319f5e17c41368050804700d400786030b92000415a81e503d6004c25f90a1052e44cc03283af001e00d430185c900020ad40f281eb00220a5c89990a1004a10c41c2845703d2077401d81bb002612fc2338015827e27247ca89bf039613ec6b7400f807600d40088431001e00542fb8023077a414c16683c10131008e01a80110862004c25f803b001e00542fb82cb018a366a00ac011086216bc0e38092801f00d401d8003002612fc23380110862000405c8015001e17dc829830105e2043401180591be6079411e4023806a004400a803b0862003c2fb9053059a16b4180800101720bc4086925505f209140428691077a000c00984bf214207b42918451145e00c411f86cf0c7602841d7400f802a000401a8011017200ec0018013097e119c850802305be1a448298085048a195c18082f905e20b3492a810d0b5a023431d800f01ae00f491882270556115c02e403d897e07b42918451075e00f2011c015000200d40088431017200ec0018013097e119c011804502f60e1408384b906020bc423f810d00bb07944af4045806a004c25f803b002a0004011829d02c610ec16e403790f6041a011c3bd002210c414990ad0dea0e141e183c11da6))) (q (q (ReplayFast.packedGroup 6 0x54423183690f0a303477d83a900520b2490f8e99201a03840058007018e1d443a7830b01321ef43bf808b0cca0b142dd82bd046e0bb2023c00308ce27b2022c03b02aa0112000c02b000200ec2098061005600f4035805d00d2000402380ac80c300ec0328553014101760608001805600f4001802502120004233805d00d5000601d802b00c2154c00080650c220252030c02b007a0424012806900c200ec015855309e6000c23380a90202019423183150e12021c1f6896080c300ac01e8109004a13cc0018467015201760808a588057000c0158054808f00ec0ad8045816a01a2015c061005601140348047016e00ea023c00308ce025c01d806b01fa05447ab87d51b3a3f84042804500d2011c0938066808f02d40b381091225011614391708057018429284a30006025c04a800120f201a2007c1390055000e00780b300760184035855b008e02540018c9700ba02e47608024800700ec007806b0172011c04a803b001e01ac2ad8025008a01a403f8071014e0a0c001806680e301c48da407f85160564859806680e332c402c4047801e01140348287007601ac2ad842f008e16d405c845300fe0092023c03b017201640748024808b011401d400f801e02cc04a8001017601a2007c0b300c200ec07e800f018201a40a6802d1522011c015875b00ce02143c38135150a0192007c0fd01660184298809b00b217940d8803b004a0424014809100d202fc0a780671aee01c4007902100b902fe01d80c302d224542ac861100c902460148061036200ec0a68a7d005601ec02e80850eb61034258878722462fb4736806502fe0f2c033816b025e02448a0409b817e01a42da85e5016601840d8853101fa03040128109018a053c0338d7701360444131906f12550316014803b018605a418740c380c206c404281a7044a03247f0890712421de46ce817309c61dbc3c08067124603741ae81c8818302d401d40bf816602ee030803b029a00ac19d80848167012401d40ad865a4192054c06b007a0182053c27f00e101d6763837f1f3d01be0f990db06863e7a00ac553002a2912031c40d232a169c4aa843101623f6c22b847f00a6171c01c88e704e5014e2c280b2807b01f4031803d0172014a01ec03d00de018c03e8555000201a407f90651ee21d6402e8e11192e3bbc02c406380ea029c01e809d00d201bc0ad803d013a01a4143807d00b2059403140a7807a025203ac03d013a01a404a85b500fa00f414380b9014e01fc03a40a780fa155401e80a1810e114a04ec0b700f9023e01e807d00c702e4031407f80b21034075805c80fb00f401d406f807a01bc1cf805480df00f401d803d085e015201ec0b10152010200fc28b003d00ae0c1803c804b018c108807d005601d403182bf04222c1c582806f09720092037c075005600145b8807f17720afc108806f17762e3c0c1818f0f061f848938bc104aa1b244f1829d087603443508bb480ff00ac4cd80758422018c055821100c601d403ec0b1172d01d65df8b71050e01bc5dd807522f22e3a03acbbf005601bc5dd821100c60ac47218e5b21b60cec19b86e116e22e745dc8e8904f2128c0bf818d03de00645cb852b1a3603d43aa8bbd0e861fbc2808473176900ae108802b17720cec10880630156075c108802b1772018c0558b7117520a0c0588b9700de2eec2bc82bf171e12840c187b68057084403180b1172e2ea40558b7102a60a0c0378bbb160e2c14251852b00563634094869f0eba1d6c5df87930f0e0afc4f190dd0af62e3c25c84bb1bf22cb45de8193173901be0318053177e184472e8bc080db390c25b851507e9014e03182ad057e014c1fa85151c85014e108806308621c0c5838b05004b0ac47bc82970c0e0b2c16f80250119004e15686cf002601e2015cd8d1b823fa200ac6eb019500361e08106800b0044055800188720e1401584b90976001404e8015001a018c23280008057005421c83850022014c1cf80b70055014e00a800d013a06c403a848f1f8215ec7d7807d00da01fc029806f01f615ba03ec1b1034e01f40a782d912da023c486813c811f06c4084407d80fa023c691824901f61754161836e80eb005403a8178813b0044022c0b700d5005600880b700d6005415082df0d9e0b2c00880b708720e148508389204a3dec2b98078802b0a0402a8151002a0a8416f869f23760194042854305c90056031800d816a0042002d0a1001a0052000c0710492019c000827d008a0012048c17f22ee0892019c42f09d20e340194087812210cc034842f00aa10c404a844f010e0a1c307861100b2019404e917100c1027621486ef0d8a1bac1348f1903b6065475d9278810f10cc034842f00aa10c404a806b02aa14f41438611010e01943ad8dbf013a3ccc26880610d3e02442188095089e10a430780591e321bac08285ab0e6a19ec260409d885e025e231805480a3053419f4023804600ec1588611040609a4076404581f61e443c987710ea203ba020c1490082081c01d80431cba080a021c61100450106020803b01020044108820f1e261d543dc8f450416013c14382b11c62025c0bf8f17035d010605681fd008205240288043035e00441078287010e1d6c3c387590ede1d546ce802d01923f8407e8e99040e3ee454282090406153c72a86eb02fe071487783c50442) (ReplayFast.packedGroup 6 0xd401b802301fe015c03980090126006a050c04519b9025e2988cab0127156448a405186d200d2020c02300e600dc93f80350cc2117c40b4037806e47740038040806f027401a8007035a3e140a44035804a008a00dcd5f184e03f41438050801b039c08740099336008c1a3801b006a00dc04980090cfe19448614009814a009400481b1006e0f8401a801b00b200341288d5c801b10d40528453006a00940508037003600240d883e100b23564049848d001a022c1a58608801b003403f8047012d0296004803708a212340d883e1004a015c01281011295024e0048037006a006c21a82f1020e02942288093004a06c41f085f71b8a022469480c520de0a7a052c435004a00dc178810705ea002424681b107c200d400d80930bee15fc0d48dc5018a02246ac906f012f288c51384f913bd00de00481b10036156401b81a5208e0f742bc805d016100de21a855908a6009400d8035006e17dc32880770b3612b42b9868305ea11fc04b8802806f02ac2e14009803600440038073004a2fec667811b086a024c2fb857f198a15ec6438009006d006e008801b0be206d40678025209e02ac36680351006029489e8ef2803706d425586c7086a033c00383e1209e1b342fd80d7006a02f400d40d78ba619f205ec0bd019f134c15f40bd8d9a1b1c20191ad000a1b1c3668403017a1b3436386bb10220874591807712c612c413740bd8d8e356421a838500fe12b426b84f71b1e033a023c239019500d605581e08007113c226842f085201cc003800301ba01fc0238035017a28844f782c114c6038c13689b1154604c494040bd858a0b0c4ff89e101c609b44c1813125022862023ca2d058a2ac201ac007086211340128035008e000c06e807f085e01cc05e824f058a09245318ab901ae036c4d840d781ae27ba05ec431000e02f466f40db898a336201ac00700e60094217844d089e000c06e807f006a093c162824905822ac44f78a63036e26c40718ab901af09b40be8aa3068a0e3c1d58a930c920b6c3cf87a9231e3a42015c02b01a5000e0438002817b0094003860f017a39443ac8cdd1c22011406acefd19a902f6039800717f5011e1618cdf0bd62ae2001c44f089a10c401280e11562039455b871900061cfc55c8d5f0bce2acc303860f1aba02ec0dc4003889a03845408003056e298a001c0e1089a01cc0128431085e113c55880e5156e2a0438c80ed156a02f455985bf04764a6c5498003008e0d141ca81ab136207ec06a88991295011e1888e40800703842268073004a10c42278ab101ca2adc94d8a930e322a040768ab5047618a43128659155e037c06d82a30006096406b804681b70e5406d89b081bf08ec2d980df0c1102f62e580bc81db08d42dd82b714c64a6c549892d0ff61fc433a85a3156615b410c911681cb036430340e18c0e113422782bd150e1c7c2178431004a001c11d80d9151603840728899127e070c67040e5858629540fd8215043229fc54485bf135a06ac54683450b3d038615e844d004a0364545823b089e2a1c38f842f00e6001c39f873d0586295494d8a7f01be06e454485bf01c2268c071c39502f903861ad81ab093207ec44c893e81bf009422680a90132145c02280c5042e08341f740d98b9e036206ec24305760af451040d984760c8c06540478436011a06bc33d0181034e0d88023004a034c0808023004a119c8e580570631034e29e853118710336011804980560124011405780ae0422065c05704cd031e02b825e818b015c131401380260afa01dc03b016d030e1288eaa8183021c72040bf8e421a7205dc0871c8902e6042828c816b021c13a4097809e102a032c06506e202d2031c3b706360f8a022c40d012d009602280248003018c0004015802a0002037c06f0001027e04f800080db01b4000407580ea000205bc1f1000102d67cf800081670acc00040b187ea0002057d0db000102b68ca80008157465c00040a992aa0002053cb5d0001029686480008147379c00040a1a1a2000204dceb5000102664ad8000812f2dcc000409584e20002048ce890001022e0528000809b0134000404b80960002043c2b1000102160c6800080ff028c000407381560002027c04f000101c6718800080d73a34000406985e60bfc1f1406785960e2c2fb40659d8e0002030c11b17f5017e2a491c280bb0bd47f5405986be0d4a02ace430001011e000819b033900ee7bc8000805700040558001005600f4005898f02ee02bc084802501fe119c8e589128057002c000802b015e0092015c03d00563364015803d1912321c0138fbd243d00ae040803d0056002c0bb804500760092022c0af000100ee0aa853d007a015c0808109061d00ae005802a805b0b0c16283db236900ae00080af007a3224040817701fa00b401281091222114448a84671226124c48b802b081a176469c89091df20b04261402b9a9e00940b2825105860adc484890f1816242a005c00105620004005833b033e00f40528eb5002e02ac8b991748017000486c8001007a067c758400781620002001c1d7000300040018054800300ac01e806b0002009401d800708a201cc29e80fd008d001e0008025007602d403480450056028483280fd0aa61d6c08c80648003000402c80fb005613cc00387710eda1d3c3e7805f0b8a022a003c53d01f6)) (q (ReplayFast.packedGroup 6 0xf402e80171fbe004a002c001000a047400940058146027400e9021002d000600c8001000a00440028025806e2fea011c3410045005600a80228007000c77d400980123532006c00d1a8100860048d4e803f002469c401d8012341200dc00d1a19003e0068c26800f154c0114001801a008c0048019003600740538d531a72001c66c80011a9e030c3a58eeb0062003a000c00d004602ac0048d53081a010452880a900ee007c22b80010d2e12f200fc023015610c403b8f7b09721634029401d8036000c01b831519aa000c01183150142000c18a811b00dd006e0118007003629e401f802702363c0a00dc0090a52336200cc0230032001c66f40198012000c00c83151aa1006602880228007000c011401180120042009c009183d003e01c8d208007002400181b1004a01cc080800f130e00b2007c00300e6002401540038006001c03e80038046000c0398bfa8007003401283c50236338472887550f72003c009804519aa3d1466d85530006114a009c01319b9003e004802519b2004c66e840d001d004e08d806f0049003e7b88cd4801b0024021800d0dee003c2cf8013086200ea00bc00919b1004e004800d0dee003c2cf806d057d004606680d2801f02bc02a8087001219b4007802300e6001c0558035001a1bdc00c82bf0042012c0268011214e0bc400b8395002605da008c60708621b3c15f80ab055a1b542b985a50bf6019c062801080330024007802300e6001c01a800d0dee02fc00c806300ae414c00d805f03ed006e0048381013605da00cc00d001e00641c58375016900661b68395070202d200bc66d0612031c1db836c801f003400b837f004601cc00386f700ea021c02a801d003200840074017804601cc00380b5066e49fa009c2cb0026023403c401180120e544c7836c801b006c017831b001a023c0ed8011018e013411c808a8023003401781db011e006c18d80110196011c026808a802300240068007013a00bc01981e303d6004400b83311552007a00bc009001a00bc01981e303d6027400386f7002e007c4eb40118dee003404e8011003600cc2e7806b002e02da019c6f7001a0274008802f003639941d880c0802300340038010801b1bdc017800d00d20f8400d831b12b2231401a8033018d00be011802f00e618446128049079a0182017c02f004a0c9c024c025009201cc003801b048e2fec08d8e510eb2384406a402f801200940248073000e006c123802f17f6046c7b78ce48093000c012801b0dee013c03280890166041c024805880cb036423780ac805f0f340308611005d0186001801b0dee01846fb85f680c301642288ab90e1a2ada02bc2ff05e2031a00dc01b006f001c03e4017810a00f40b180b9077a1bd409680170165006e004801b006e022437b80570ad6159402fc44f07d9015e00d803700b10126228850d015100de01b86f707c201c400c8064806f00d401b80490dee37d418e805701fe24c437d892e80af00dc00d80ff00921bdc6fa831d00fe0aec4a089430df22512024c0090dee143c2b3844f069500de37b8df5063a006c07f803712d21c344b340378e261c644b5401b80461bdc02480370036015201bc00700921bdc01b805500060d2a01bc31f1be900ce0f9828f012900860598021011500be0048d50801f002409b8316801b0bdc18183e2801300bc0308035001a008c080800902e605ac5f58029001e3084255854d0066309c3658ff108be3f3c3b8874f1df23bbc60d9149184500ce01a8029006e003402b8061020204dc0118549079a264c4a7878300661db490e400980c200d4017800d026e008c004807b00ba309408080cd181e309c610860f00be308c3c087b91e8a011460d407b80c200d4017800d026e008c004805100ba03346078c21078e39b4307878118461ee48a48f45183501460398c24805f018401a800d026e008c0048081004e01440178d7d236a1d643ad8e110f0e3be406189931a7e356c8a48d5e805f018401a8023001201440808027001a04dc0b58ca9001e03246ab84ab0a9a01ec6af86cb1fe2117c7e7802f0ee209443a78d5b1df2452469f407b806e00d4006805700c2040409b80230a920f344c9894f0f0a00cc22f836880a300d4011800d00f63c4c3ad87870eb238443aa8d9d004e018409b8ef91326030c0288d5d008a3502028c0350046003407f816b00c204dc365805108be3fc40419149193e3f8469d4083994e3f846aa407b801a020401b809302e9018601b805d00c200d45fd807b01d6335203dc0370046028401b803500ba2fec030806f9962394202ec073004501062d380ac807701541a5801b877a0242006c037006a008c039801b17f604040048c25085e021c1c2833b073e12842578beb1842060c29880831836034404c8c23039e01740378251001a031c3fb81111255006e01a8027004601cc01b800900363c4c90a807a803700ec00d875b0f0e05344c98034807700dc0498c87004601cc030842f073e027c66d401b804610bc2bf802300e600dc00d8061006a39443ac876f1c2200ec0208cda807700d400480370046337c72887550f7233847a28cd52292183c66e401b8126006c01a802301fe01cc217839f0076447c68340938676008a00dc023067600d401b802301fe015c039927f0036060c04b401b804601cc01b927f0a62) (ReplayFast.packedGroup 3 0x350002000c003800500123c4c3ac8e11001a3d7400d4009800e0022002c0030016001c0028f710019002e00380a3001d001e06680070006000400580e91e2634f479f8d54801701740018222800f0044000805d0006001401b8bfb00523c4c3aa87590eb61ee47088dbf19aa3d1401f8cdb00b6002c00380150dd6321c2a2869f00461cd42e689f280230014534805d0021000e05d8013000600dc66e401380060004074805d0049002602e800e8007000400187831dd63c4c3c28e1101760024051906f1d5500260618c22800700140a88003000b0174002801f0002004c07480bb0041001600080050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29507 : (runProg 6 (evenMask 217) (s29507,get4 s29507 0) p29507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h10 h24 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,Z5320,Z898,Z898⟩,⟨Z1801,Z6942,Z1801,Z1801⟩,(R u119 Z2850 119)⟩,⟨⟨Z247,Z4348,Z247,Z247⟩,⟨(R u24 Z1108 24),(R Z5532 u36 36),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2220 u108 108),Z7149,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u44 Z583 44),Z4708,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),Z5966,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2405,(R (R Z7522 u34 34) u98 98),Z2405,Z2405⟩,(R u56 Z3269 56)⟩,⟨⟨Z726,Z5077,Z726,Z726⟩,⟨Z1536,Z6734,Z1536,Z1536⟩,⟨(R Z2564 u34 34),Z7833,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z927,(R Z5363 u36 36),Z927,Z927⟩,⟨(R u37 Z1879 37),(R (R Z6996 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u72 Z332 72),Z4452,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1141,Z5636,Z1141,Z1141⟩,⟨Z2276,(R (R Z7354 u34 34) u98 98),Z2276,Z2276⟩,Z3172⟩,⟨⟨Z650,Z4930,Z650,Z650⟩,⟨(R u91 Z1428 91),Z6088,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2434 u103 103),(R (R Z7691 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3291⟩,⟨⟨Z768,Z5104,Z768,Z768⟩,⟨Z1552,Z6798,Z1552,Z1552⟩,Z2594,Z3564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4148,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z5394,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1962 37),Z7028,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4544,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5737,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2341,Z7392,Z2341,Z2341⟩,Z3195⟩,⟨⟨(R u10 Z676 10),Z4976,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1493 85),(R (R Z6534 u34 34) u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2450,(R (R Z7740 u34 34) u98 98),Z2450,Z2450⟩,Z3317⟩,⟨⟨Z793,(R Z5150 u36 36),Z793,Z793⟩,⟨(R u91 Z1597 91),(R (R Z6847 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2660 56),Z3651⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4276 u36 36),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1037 u88 88),Z5443,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2129 44),Z7090,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z482 10),Z4624,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1351,(R Z5780 u36 36),Z1351,Z1351⟩,⟨Z2369,(R (R Z7452 u34 34) u98 98),Z2369,Z2369⟩,Z3211⟩,⟨⟨Z699,Z5028,Z699,Z699⟩,⟨Z1515,Z6588,Z1515,Z1515⟩,⟨(R Z2482 u108 108),Z7770,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3382⟩,⟨⟨Z816,(R Z5198 u36 36),Z816,Z816⟩,⟨(R Z1656 u88 88),Z6898,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z2699 u120 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z5325,Z908,Z908⟩,⟨(R Z1814 u103 103),Z6954,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120)⟩,⟨⟨(R Z272 u38 38),Z4368,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,(R Z5545 u36 36),Z1112,Z1112⟩,⟨(R u44 Z2226 44),Z7301,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4905,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),Z6010,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2411,(R (R Z7527 u34 34) u98 98),Z2411,Z2411⟩,(R u56 Z3273 56)⟩,⟨⟨Z750,Z5082,Z750,Z750⟩,⟨Z1540,Z6743,Z1540,Z1540⟩,⟨Z2571,Z7843,Z2571,Z2571⟩,Z3473⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4088,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z931,(R Z5373 u36 36),Z931,Z931⟩,⟨(R u101 Z1891 101),Z7001,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u72 Z381 72),Z4472,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u85 Z1186 85),(R Z5670 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2291 37),(R (R Z7359 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3179⟩,⟨⟨Z660,Z4945,Z660,Z660⟩,⟨Z1447,(R (R Z6256 u34 34) u98 98),Z1447,Z1447⟩,⟨Z2438,(R (R Z7696 u34 34) u98 98),Z2438,Z2438⟩,Z3297⟩,⟨⟨Z773,(R Z5117 u36 36),Z773,Z773⟩,⟨(R u27 Z1559 27),(R (R Z6829 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u119 Z2626 119),Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1001 24),Z5401,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2011,Z7054,Z2011,Z2011⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4560 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5754 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),Z7405,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3199⟩,⟨⟨Z680,(R Z4981 u36 36),Z680,Z680⟩,⟨Z1502,(R (R Z6550 u34 34) u98 98),Z1502,Z1502⟩,⟨(R u44 Z2454 44),(R (R Z7745 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3351⟩,⟨⟨Z800,(R Z5156 u36 36),Z800,Z800⟩,⟨(R u24 Z1621 24),Z6859,(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2676,Z3691⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4292,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1041 u88 88),Z5462,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7131 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z546 91),Z4644,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1357 u74 74),Z5789,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2377,Z7463,Z2377,Z2377⟩,Z3240⟩,⟨⟨Z706,Z5040,Z706,Z706⟩,⟨Z1519,Z6713,Z1519,Z1519⟩,⟨(R Z2486 u108 108),Z7783,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3388⟩,⟨⟨(R u72 Z821 72),Z5214,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6921,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 Z2766 56),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z5343,Z913,Z913⟩,⟨Z1854,Z6983,Z1854,Z1854⟩,(R u56 (R u24 Z2874 24) 56)⟩,⟨⟨(R u72 Z288 72),Z4388,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u85 Z1127 85),Z5587,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2233 44),Z7311,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4911 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),Z6060,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,Z7533,Z2420,Z2420⟩,Z3277⟩,⟨⟨Z754,Z5089,Z754,Z754⟩,⟨Z1544,Z6774,Z1544,Z1544⟩,Z2582,Z3493⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4104,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z935,(R Z5377 u36 36),Z935,Z935⟩,⟨(R u101 Z1934 101),Z7010,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u72 Z388 72),Z4496,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u119 (R u85 Z1190 85) 119),(R Z5710 u36 36),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u101 Z2311 101),Z7367,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3183⟩,⟨⟨(R Z668 u69 69),Z4951,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1475 85),Z6296,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u44 Z2442 44),Z7719,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3306⟩,⟨⟨Z777,(R Z5138 u36 36),Z777,Z777⟩,⟨(R u91 Z1580 91),Z6835,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u119 Z2639 119),Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),Z5415,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u72 Z2055 72),Z7064,(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z455 u74 74),(R Z4584 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5762 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2355 u38 38),Z7438,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3203⟩,⟨⟨(R u10 Z684 10),(R Z5012 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1506,(R (R Z6558 u34 34) u98 98),Z1506,Z1506⟩,⟨Z2465,(R (R Z7756 u34 34) u98 98),Z2465,Z2465⟩,Z3357⟩,⟨⟨(R u72 Z805 72),Z5176,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1635,Z6880,Z1635,Z1635⟩,Z2683,Z3727⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4312,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5474,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2170,(R (R Z7136 u34 34) u98 98),Z2170,Z2170⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z555 91),Z4668,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),Z5820,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,Z7480,Z2381,Z2381⟩,(R u119 Z3251 119)⟩,⟨⟨Z713,Z5062,Z713,Z713⟩,⟨Z1528,(R (R Z6721 u34 34) u98 98),Z1528,Z1528⟩,⟨(R u57 Z2499 57),Z7793,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3417⟩,⟨⟨(R u65 Z859 65),Z5261,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,Z6926,Z1765,Z1765⟩,Z2797,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R Z5353 u36 36),Z922,Z922⟩,⟨(R Z1867 u98 98),Z6989,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u56 (R u24 Z2878 24) 56)⟩,⟨⟨(R Z322 u8 8),Z4436,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1131 85),Z5606,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2242 44),(R (R Z7343 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z640,Z4922,Z640,Z640⟩,⟨(R u91 Z1424 91),Z6072,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2429 u103 103),Z7554,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u56 Z3281 56)⟩,⟨⟨Z760,Z5093,Z760,Z760⟩,⟨Z1548,Z6788,Z1548,Z1548⟩,(R Z2590 u98 98),Z3546⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4128,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u91 Z967 91),Z5383,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1941 101),Z7022,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u72 Z397 72),Z4524,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u24 Z1206 24),(R Z5715 u36 36),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2320 101),Z7374,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3188⟩,⟨⟨(R u10 Z672 10),Z4960,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u85 Z1482 85),(R (R Z6362 u34 34) u98 98),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2446 44),(R (R Z7735 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3313⟩,⟨⟨Z783,Z5145,Z783,Z783⟩,⟨(R u91 Z1590 91),(R (R Z6842 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2651,Z3642⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4256,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1030,Z5432,Z1030,Z1030⟩,⟨(R u121 Z2106 121),Z7084,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z475 10),Z4604,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u10 Z1324 10),(R Z5772 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2362,(R (R Z7447 u34 34) u98 98),Z2362,Z2362⟩,Z3207⟩,⟨⟨(R u10 Z688 10),(R Z5020 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1511,Z6570,Z1511,Z1511⟩,⟨Z2475,(R (R Z7762 u34 34) u98 98),Z2475,Z2475⟩,Z3375⟩,⟨⟨Z810,Z5190,Z810,Z810⟩,⟨Z1648,Z6893,Z1648,Z1648⟩,Z2693,Z3745⟩⟩,⟨⟨⟨Z191,Z4328,Z191,Z191⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5491,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z2211,Z7142,Z2211,Z2211⟩,Z3091⟩,⟨⟨Z565,Z4688,Z565,Z565⟩,⟨(R u91 Z1383 91),Z5854,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R (R Z7512 u34 34) u98 98),Z2392,Z2392⟩,Z3265⟩,⟨⟨(R Z720 u74 74),Z5070,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1532,Z6727,Z1532,Z1532⟩,⟨(R Z2537 u117 117),Z7809,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3445⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5276 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1789 u36 36),Z6935,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2801 u117 117) u120 120),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z901,Z5321,Z901,Z901⟩,⟨Z1811,Z6948,Z1811,Z1811⟩,(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4352,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1109 24),(R Z5542 u36 36),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z2221 u108 108),Z7167,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨Z596,Z4724,Z596,Z596⟩,⟨(R u91 Z1389 91),Z5986,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,(R (R Z7523 u34 34) u98 98),Z2406,Z2406⟩,Z3270⟩,⟨⟨Z728,(R Z5078 u36 36),Z728,Z728⟩,⟨Z1537,Z6737,Z1537,Z1537⟩,⟨(R Z2565 u34 34),Z7836,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3470⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4076,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z5366,Z928,Z928⟩,⟨(R u37 Z1881 37),(R (R Z6997 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u72 Z334 72),Z4460,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1147 u88 88),(R Z5653 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z2278 37),(R (R Z7356 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3173⟩,⟨⟨Z651,Z4935,Z651,Z651⟩,⟨(R u91 Z1429 91),Z6100,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R (R Z7692 u34 34) u98 98),Z2435,Z2435⟩,Z3293⟩,⟨⟨Z770,(R Z5105 u36 36),Z770,Z770⟩,⟨Z1553,Z6800,Z1553,Z1553⟩,(R Z2616 u55 55),Z3566⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),Z5397,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),Z7031,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4548,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5750,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2342,Z7394,Z2342,Z2342⟩,Z3196⟩,⟨⟨(R u10 Z677 10),Z4977,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1496,(R (R Z6536 u34 34) u98 98),Z1496,Z1496⟩,⟨Z2451,(R (R Z7742 u34 34) u98 98),Z2451,Z2451⟩,Z3319⟩,⟨⟨Z796,(R Z5151 u36 36),Z796,Z796⟩,⟨(R u91 Z1598 91),Z6851,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2662,Z3663⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4280,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1038 u88 88),(R Z5454 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7118 u34 34) u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z2998⟩,⟨⟨(R u10 Z485 10),Z4628,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1354 u74 74),(R Z5782 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2371,Z7453,Z2371,Z2371⟩,(R Z3233 u55 55)⟩,⟨⟨Z700,Z5029,Z700,Z700⟩,⟨Z1516,Z6600,Z1516,Z1516⟩,⟨(R Z2483 u108 108),Z7771,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3384⟩,⟨⟨(R u72 Z817 72),Z5203,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1657 u88 88),Z6900,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2722 u21 21) u55 55),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z5330 u36 36),Z909,Z909⟩,⟨(R Z1817 u103 103),Z6955,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩,⟨⟨(R u72 Z284 72),Z4372,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1114,(R Z5548 u36 36),Z1114,Z1114⟩,⟨(R u44 Z2227 44),Z7303,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4907,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),Z6030,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2412,(R (R Z7528 u34 34) u98 98),Z2412,Z2412⟩,Z3274⟩,⟨⟨Z751,Z5083,Z751,Z751⟩,⟨Z1541,Z6745,Z1541,Z1541⟩,Z2574,Z3475⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z5374 u36 36),Z932,Z932⟩,⟨(R u101 Z1898 101),Z7003,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u72 Z383 72),Z4480,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z5671 u36 36),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u101 Z2304 101),(R (R Z7361 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3180⟩,⟨⟨Z663,Z4946,Z663,Z663⟩,⟨(R Z1469 u21 21),Z6258,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2439,Z7699,Z2439,Z2439⟩,Z3300⟩,⟨⟨Z774,Z5125,Z774,Z774⟩,⟨(R u27 Z1565 27),Z6830,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u119 Z2627 119),Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4168,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1002 24),Z5403,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7057,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z443 65),(R Z4564 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5758 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),Z7406,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3200⟩,⟨⟨Z681,(R Z5002 u36 36),Z681,Z681⟩,⟨Z1503,(R (R Z6552 u34 34) u98 98),Z1503,Z1503⟩,⟨Z2455,(R (R Z7747 u34 34) u98 98),Z2455,Z2455⟩,Z3352⟩,⟨⟨(R Z801 u8 8),Z5158,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1622,Z6870,Z1622,Z1622⟩,Z2677,Z3692⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4296,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u85 Z1069 85),(R Z5464 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7132 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4652,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1358 u74 74),Z5793,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2378,Z7467,Z2378,Z2378⟩,(R u119 Z3245 119)⟩,⟨⟨Z707,Z5054,Z707,Z707⟩,⟨Z1520,Z6715,Z1520,Z1520⟩,⟨(R Z2487 u108 108),Z7787,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3390⟩,⟨⟨(R u72 Z823 72),Z5215,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6922 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 Z2768 56),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z918,Z5345,Z918,Z918⟩,⟨Z1863,Z6986,Z1863,Z1863⟩,(R u56 (R u24 Z2875 24) 56)⟩,⟨⟨(R Z298 u69 69),Z4412,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1128 85),(R Z5598 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2235 44),Z7312,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z618,Z4912,Z618,Z618⟩,⟨(R u91 Z1421 91),(R (R Z6062 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,Z7534,Z2421,Z2421⟩,(R u56 Z3278 56)⟩,⟨⟨Z755,Z5090,Z755,Z755⟩,⟨Z1545,Z6775,Z1545,Z1545⟩,Z2585,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4112,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),(R Z5379 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1935 101),Z7011,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u72 Z390 72),Z4512,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u119 Z1194 119),(R Z5711 u36 36),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z2313 101),Z7371,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3184⟩,⟨⟨(R Z669 u69 69),(R Z4956 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1476,Z6308,Z1476,Z1476⟩,⟨Z2443,Z7723,Z2443,Z2443⟩,Z3309⟩,⟨⟨Z778,Z5139,Z778,Z778⟩,⟨(R u91 Z1584 91),Z6836,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2644,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4204,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5417,Z1018,Z1018⟩,⟨(R (R Z2058 u103 103) u120 120),Z7068,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z463 10),Z4592,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5765 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2358,Z7440,Z2358,Z2358⟩,Z3204⟩,⟨⟨Z685,(R Z5013 u36 36),Z685,Z685⟩,⟨Z1507,(R (R Z6560 u34 34) u98 98),Z1507,Z1507⟩,⟨Z2469,(R (R Z7758 u34 34) u98 98),Z2469,Z2469⟩,Z3359⟩,⟨⟨Z806,Z5177,Z806,Z806⟩,⟨Z1642,Z6887,Z1642,Z1642⟩,Z2687,Z3729⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4316,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5478,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u44 Z2175 44),Z7137,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u91 Z557 91),Z4672,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z5850,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z7482,Z2382,Z2382⟩,(R u119 Z3257 119)⟩,⟨⟨Z717,Z5064,Z717,Z717⟩,⟨Z1529,Z6722,Z1529,Z1529⟩,⟨(R u121 Z2516 121),Z7803,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5270 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1786 u36 36),Z6927,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2798,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,Z5358,Z923,Z923⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6992 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u56 (R u24 Z2879 24) 56)⟩,⟨⟨(R Z323 u8 8),Z4440,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1138,(R Z5608 u36 36),Z1138,Z1138⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7347,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z642,Z4926,Z642,Z642⟩,⟨(R u91 Z1425 91),Z6082,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2430 u103 103),Z7557,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u56 Z3282 56)⟩,⟨⟨Z761,Z5096,Z761,Z761⟩,⟨Z1549,Z6795,Z1549,Z1549⟩,(R Z2591 u98 98),Z3547⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,⟨(R u91 Z971 91),Z5387,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1957 u98 98),Z7023,(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4528,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5716 u36 36),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u101 Z2322 101),Z7383,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3192⟩,⟨⟨Z673,Z4963,Z673,Z673⟩,⟨Z1483,(R (R Z6364 u34 34) u98 98),Z1483,Z1483⟩,⟨(R u44 Z2447 44),(R (R Z7736 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3314 u120 120)⟩,⟨⟨Z784,Z5146,Z784,Z784⟩,⟨(R u91 Z1591 91),(R (R Z6843 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u56 Z2652 56),Z3644⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4264,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1031,Z5436,Z1031,Z1031⟩,⟨(R u121 Z2109 121),(R (R Z7085 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z478 10),Z4612,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1329,(R Z5773 u36 36),Z1329,Z1329⟩,⟨Z2365,(R (R Z7448 u34 34) u98 98),Z2365,Z2365⟩,Z3208⟩,⟨⟨(R u10 Z689 10),Z5021,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1512,Z6572,Z1512,Z1512⟩,⟨Z2476,(R (R Z7763 u34 34) u98 98),Z2476,Z2476⟩,Z3376⟩,⟨⟨(R u72 Z811 72),Z5191,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1651,Z6895,Z1651,Z1651⟩,(R Z2694 u120 120),Z3746⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4332 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,Z5492,Z1095,Z1095⟩,⟨Z2214,Z7146,Z2214,Z2214⟩,Z3096⟩,⟨⟨(R u10 Z576 10),Z4692,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),Z5872,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z7513,Z2401,Z2401⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z722 u74 74),Z5071,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1533,Z6728,Z1533,Z1533⟩,⟨Z2541,Z7811,Z2541,Z2541⟩,Z3446⟩,⟨⟨Z883,Z5278,Z883,Z883⟩,⟨Z1791,(R (R Z6936 u34 34) u98 98),Z1791,Z1791⟩,(R (R Z2802 u117 117) u120 120),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z5322,Z905,Z905⟩,⟨(R Z1812 u103 103),(R (R Z6949 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4360,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1110 24),(R Z5543 u36 36),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2222,Z7169,Z2222,Z2222⟩,(R Z3103 u108 108)⟩,⟨⟨Z608,Z4728,Z608,Z608⟩,⟨(R u91 Z1390 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R (R Z7525 u34 34) u98 98),Z2407,Z2407⟩,Z3271⟩,⟨⟨Z733,Z5079,Z733,Z733⟩,⟨Z1538,(R (R Z6738 u34 34) u98 98),Z1538,Z1538⟩,⟨(R Z2567 u34 34),Z7837,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z4080,Z35,Z35⟩,⟨Z929,Z5370,Z929,Z929⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6998 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4464,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1148,(R Z5665 u36 36),Z1148,Z1148⟩,⟨(R u37 Z2284 37),(R (R Z7357 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3174⟩,⟨⟨Z654,Z4937,Z654,Z654⟩,⟨(R u91 Z1430 91),(R (R Z6130 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2436 44),(R (R Z7693 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3294⟩,⟨⟨Z771,Z5115,Z771,Z771⟩,⟨(R u27 Z1554 27),Z6801,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u119 Z2621 119),Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),Z5398,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1971 37),Z7033,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z406,Z4552,Z406,Z406⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5751,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2345,(R (R Z7401 u34 34) u98 98),Z2345,Z2345⟩,Z3197⟩,⟨⟨(R u10 Z678 10),Z4978,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1500,(R (R Z6538 u34 34) u98 98),Z1500,Z1500⟩,⟨(R u44 Z2452 44),(R (R Z7743 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3321⟩,⟨⟨(R Z798 u8 8),(R Z5154 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,Z6852,Z1606,Z1606⟩,(R u56 Z2665 56),Z3689⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4284,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1039,Z5457,Z1039,Z1039⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7128 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z541 91),Z4632,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1355,(R Z5787 u36 36),Z1355,Z1355⟩,⟨Z2374,Z7455,Z2374,Z2374⟩,(R Z3236 u55 55)⟩,⟨⟨Z701,Z5033,Z701,Z701⟩,⟨Z1517,Z6610,Z1517,Z1517⟩,⟨(R Z2484 u108 108),Z7772,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3385⟩,⟨⟨(R u72 Z818 72),Z5205,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R Z1658 u88 88),Z6917,(R Z1658 u88 88),(R Z1658 u88 88)⟩,Z2753,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z5340,Z910,Z910⟩,⟨Z1850,Z6956,Z1850,Z1850⟩,(R u56 Z2871 56)⟩,⟨⟨(R u72 Z285 72),Z4380,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1115,(R Z5549 u36 36),Z1115,Z1115⟩,⟨(R u44 Z2229 44),Z7309,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4908,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),Z6038,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R (R Z7530 u34 34) u98 98),Z2414,Z2414⟩,(R u56 Z3275 56)⟩,⟨⟨Z752,Z5085,Z752,Z752⟩,⟨Z1542,Z6768,Z1542,Z1542⟩,Z2578,Z3489⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4096,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z933,(R Z5375 u36 36),Z933,Z933⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),Z7005,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u72 Z384 72),Z4488,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u85 Z1188 85),Z5673,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2307 101),Z7362,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3181⟩,⟨⟨(R Z665 u69 69),Z4947,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1470,Z6262,Z1470,Z1470⟩,⟨(R u44 Z2440 44),Z7700,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3302⟩,⟨⟨Z775,Z5127,Z775,Z775⟩,⟨(R u27 Z1566 27),Z6833,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u119 Z2632 119),Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4180,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z5405,Z1005,Z1005⟩,⟨(R u72 Z2050 72),(R (R Z7058 u34 34) u98 98),(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z447 65),(R Z4568 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5760 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2353 u38 38),Z7410,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3201⟩,⟨⟨(R u10 Z682 10),Z5003,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1504,(R (R Z6554 u34 34) u98 98),Z1504,Z1504⟩,⟨Z2463,(R (R Z7754 u34 34) u98 98),Z2463,Z2463⟩,Z3353⟩,⟨⟨(R Z803 u8 8),Z5172,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u24 Z1626 24),Z6874,(R u24 Z1626 24),(R u24 Z1626 24)⟩,Z2681,Z3696⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4304,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u85 Z1070 85),(R Z5466 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7133 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4656,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z5799,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,Z7475,Z2379,Z2379⟩,(R u119 Z3246 119)⟩,⟨⟨Z711,Z5060,Z711,Z711⟩,⟨Z1524,Z6717,Z1524,Z1524⟩,⟨Z2488,Z7788,Z2488,Z2488⟩,Z3413⟩,⟨⟨Z826,Z5221,Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6923,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2771,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,Z5349,Z920,Z920⟩,⟨(R (R Z1865 u98 98) u108 108),Z6987,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u56 Z2876 56)⟩,⟨⟨Z300,Z4424,Z300,Z300⟩,⟨(R u85 Z1129 85),Z5599,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2236 44),Z7315,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z621,Z4914,Z621,Z621⟩,⟨(R u91 Z1422 91),(R (R Z6064 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,Z7541,Z2424,Z2424⟩,(R u56 Z3279 56)⟩,⟨⟨Z757,Z5091,Z757,Z757⟩,⟨Z1546,Z6776,Z1546,Z1546⟩,(R Z2588 u98 98),Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),(R Z5381 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1939 101),Z7012,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u72 Z392 72),(R Z4516 u36 36),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u24 Z1202 24),(R Z5712 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2316 101),Z7372,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨(R Z670 u69 69),Z4957,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1477,(R (R Z6310 u34 34) u98 98),Z1477,Z1477⟩,⟨Z2444,Z7727,Z2444,Z2444⟩,(R Z3311 u120 120)⟩,⟨⟨Z780,Z5140,Z780,Z780⟩,⟨(R u91 Z1585 91),(R (R Z6839 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2647,Z3619⟩⟩,⟨⟨⟨Z139,Z4212,Z139,Z139⟩,⟨Z1019,(R Z5421 u36 36),Z1019,Z1019⟩,⟨(R u121 Z2093 121),(R (R Z7072 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z471 10),Z4596,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5767 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2359,(R (R Z7444 u34 34) u98 98),Z2359,Z2359⟩,Z3205⟩,⟨⟨Z686,(R Z5014 u36 36),Z686,Z686⟩,⟨Z1508,(R (R Z6566 u34 34) u98 98),Z1508,Z1508⟩,⟨Z2470,(R (R Z7759 u34 34) u98 98),Z2470,Z2470⟩,Z3372⟩,⟨⟨(R u72 Z808 72),Z5180,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1644,Z6890,Z1644,Z1644⟩,Z2688,Z3742⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4320,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5481,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z2207,Z7140,Z2207,Z2207⟩,Z3074⟩,⟨⟨(R u91 Z558 91),Z4676,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z5851,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z7485,Z2388,Z2388⟩,Z3260⟩,⟨⟨(R Z718 u74 74),Z5065,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1530,Z6723,Z1530,Z1530⟩,⟨(R u121 Z2523 121),Z7807,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3441⟩,⟨⟨(R u65 Z866 65),(R Z5271 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1787 u36 36),Z6928,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2799,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z5360,Z924,Z924⟩,⟨(R Z1869 u108 108),(R (R Z6993 u34 34) u98 98),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z324 u8 8),Z4444,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1139,(R Z5610 u36 36),Z1139,Z1139⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7349,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3155 u117 117)⟩,⟨⟨Z643,(R Z4927 u36 36),Z643,Z643⟩,⟨(R u91 Z1426 91),Z6084,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2432 u103 103),(R (R Z7688 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3283⟩,⟨⟨Z764,Z5097,Z764,Z764⟩,⟨Z1550,(R (R Z6796 u34 34) u98 98),Z1550,Z1550⟩,(R Z2592 u98 98),Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4140,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),Z5388,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1959 37),Z7026,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2946⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4532,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5735,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2325,Z7384,Z2325,Z2325⟩,Z3193⟩,⟨⟨Z674,Z4964,Z674,Z674⟩,⟨(R u85 Z1487 85),(R (R Z6494 u34 34) u98 98),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2448 44),(R (R Z7737 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3315 u120 120)⟩,⟨⟨Z787,(R Z5148 u36 36),Z787,Z787⟩,⟨(R u91 Z1592 91),(R (R Z6844 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u56 Z2654 56),Z3645⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4268,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1035,Z5437,Z1035,Z1035⟩,⟨Z2112,Z7086,Z2112,Z2112⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z480 10),Z4616,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1344,(R Z5776 u36 36),Z1344,Z1344⟩,⟨Z2367,(R (R Z7449 u34 34) u98 98),Z2367,Z2367⟩,Z3209⟩,⟨⟨(R u10 Z690 10),Z5022,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1513,Z6580,Z1513,Z1513⟩,⟨Z2477,(R (R Z7765 u34 34) u98 98),Z2477,Z2477⟩,Z3378⟩,⟨⟨(R u72 Z812 72),Z5192,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1653 u88 88),Z6896,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2695 u120 120),Z3749⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4336,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 Z1106 24),Z5493,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2217 u108 108),Z7147,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4700,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1385 91),Z5954,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,Z7518,Z2403,Z2403⟩,Z3267⟩,⟨⟨(R Z723 u74 74),Z5073,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1534,Z6732,Z1534,Z1534⟩,⟨Z2554,Z7812,Z2554,Z2554⟩,Z3447⟩,⟨⟨Z894,Z5316,Z894,Z894⟩,⟨Z1799,Z6938,Z1799,Z1799⟩,(R (R Z2803 u117 117) u120 120),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,Z5324,Z906,Z906⟩,⟨(R Z1813 u103 103),Z6951,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4364,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1111 24),(R Z5544 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2224 44),(R (R Z7297 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3105⟩,⟨⟨(R Z612 u74 74),Z4904,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1392 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2409,(R (R Z7526 u34 34) u98 98),Z2409,Z2409⟩,(R u56 Z3272 56)⟩,⟨⟨Z739,Z5081,Z739,Z739⟩,⟨Z1539,Z6740,Z1539,Z1539⟩,⟨Z2568,Z7839,Z2568,Z2568⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4084 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,Z5372,Z930,Z930⟩,⟨(R u101 Z1890 101),(R (R Z7000 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 Z380 72),Z4468,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u24 Z1154 24),(R Z5666 u36 36),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z2285 37),(R (R Z7358 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3178⟩,⟨⟨Z656,Z4939,Z656,Z656⟩,⟨Z1446,(R (R Z6254 u34 34) u98 98),Z1446,Z1446⟩,⟨Z2437,(R (R Z7694 u34 34) u98 98),Z2437,Z2437⟩,Z3296⟩,⟨⟨Z772,Z5116,Z772,Z772⟩,⟨(R u27 Z1558 27),Z6803,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2623,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5400,Z989,Z989⟩,⟨(R u37 Z1973 37),Z7035,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4556 u36 36),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5752,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2348,Z7403,Z2348,Z2348⟩,Z3198⟩,⟨⟨Z679,Z4980,Z679,Z679⟩,⟨Z1501,(R (R Z6540 u34 34) u98 98),Z1501,Z1501⟩,⟨(R u44 Z2453 44),(R (R Z7744 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3339⟩,⟨⟨(R Z799 u8 8),(R Z5155 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u24 Z1620 24),Z6858,(R u24 Z1620 24),(R u24 Z1620 24)⟩,Z2675,Z3690⟩⟩,⟨⟨⟨Z175,Z4288,Z175,Z175⟩,⟨(R Z1040 u88 88),Z5458,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7129 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z544 91),Z4640,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1356 u74 74),(R Z5788 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2376,Z7457,Z2376,Z2376⟩,(R u119 Z3239 119)⟩,⟨⟨Z705,Z5039,Z705,Z705⟩,⟨Z1518,Z6658,Z1518,Z1518⟩,⟨Z2485,Z7775,Z2485,Z2485⟩,Z3386⟩,⟨⟨(R u72 Z820 72),Z5211,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1659,Z6918,Z1659,Z1659⟩,(R u56 Z2764 56),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z911,Z5341,Z911,Z911⟩,⟨Z1851,(R (R Z6982 u34 34) u98 98),Z1851,Z1851⟩,(R u56 (R u24 Z2872 24) 56)⟩,⟨⟨(R u72 Z287 72),(R Z4384 u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 Z1126 85),(R Z5550 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2230 44),(R (R Z7310 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z616 u108 108),Z4910,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),Z6040,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,Z7531,Z2418,Z2418⟩,Z3276⟩,⟨⟨Z753,Z5086,Z753,Z753⟩,⟨Z1543,(R (R Z6769 u34 34) u98 98),Z1543,Z1543⟩,Z2580,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R Z5376 u36 36),Z934,Z934⟩,⟨(R u101 Z1933 101),Z7008,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u72 Z386 72),Z4492,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z5708 u36 36),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u101 Z2310 101),Z7366,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3182⟩,⟨⟨(R Z666 u69 69),Z4950,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1472 u21 21),Z6274,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u44 Z2441 44),Z7701,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3303⟩,⟨⟨Z776,Z5136,Z776,Z776⟩,⟨(R u27 Z1572 27),Z6834,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u119 Z2633 119),Z3599⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4184,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),Z5409,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u72 Z2052 72),Z7060,(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z450 65),(R Z4580 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5761 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2354 u38 38),(R (R Z7434 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3202⟩,⟨⟨(R u10 Z683 10),Z5005,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1505,(R (R Z6556 u34 34) u98 98),Z1505,Z1505⟩,⟨Z2464,(R (R Z7755 u34 34) u98 98),Z2464,Z2464⟩,Z3355⟩,⟨⟨Z804,Z5175,Z804,Z804⟩,⟨Z1629,Z6875,Z1629,Z1629⟩,Z2682,Z3726⟩⟩,⟨⟨⟨Z181,Z4308,Z181,Z181⟩,⟨(R u85 Z1073 85),(R Z5472 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7134 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z554 91),Z4664,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z5801,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,Z7478,Z2380,Z2380⟩,Z3247⟩,⟨⟨Z712,Z5061,Z712,Z712⟩,⟨Z1527,Z6720,Z1527,Z1527⟩,⟨(R u57 Z2490 57),Z7790,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3415⟩,⟨⟨Z830,(R Z5258 u36 36),Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6924,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2796,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z5350,Z921,Z921⟩,⟨(R (R Z1866 u98 98) u108 108),Z6988,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u56 (R u24 Z2877 24) 56)⟩,⟨⟨(R Z321 u8 8),Z4428,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1130 85),Z5601,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 Z2239 44),Z7317,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z639,Z4918,Z639,Z639⟩,⟨(R u91 Z1423 91),Z6070,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z7545,Z2427,Z2427⟩,Z3280⟩,⟨⟨Z759,(R Z5092 u36 36),Z759,Z759⟩,⟨Z1547,(R (R Z6783 u34 34) u98 98),Z1547,Z1547⟩,Z2589,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z959,Z5382,Z959,Z959⟩,⟨(R u101 Z1940 101),Z7015,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u72 Z394 72),Z4520,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5714 u36 36),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u101 Z2317 101),Z7373,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3187⟩,⟨⟨Z671,Z4959,Z671,Z671⟩,⟨(R u85 Z1481 85),(R (R Z6312 u34 34) u98 98),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2445,(R (R Z7733 u34 34) u98 98),Z2445,Z2445⟩,(R Z3312 u120 120)⟩,⟨⟨Z781,Z5141,Z781,Z781⟩,⟨(R u91 Z1586 91),(R (R Z6840 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 Z2648 56),Z3620⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨Z1029,Z5431,Z1029,Z1029⟩,⟨(R u121 Z2102 121),Z7074,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z472 10),Z4600,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1307,(R Z5771 u36 36),Z1307,Z1307⟩,⟨Z2361,(R (R Z7445 u34 34) u98 98),Z2361,Z2361⟩,Z3206⟩,⟨⟨Z687,(R Z5018 u36 36),Z687,Z687⟩,⟨Z1510,(R (R Z6568 u34 34) u98 98),Z1510,Z1510⟩,⟨Z2471,(R (R Z7760 u34 34) u98 98),Z2471,Z2471⟩,Z3373⟩,⟨⟨Z809,Z5184,Z809,Z809⟩,⟨Z1645,(R (R Z6891 u34 34) u98 98),Z1645,Z1645⟩,Z2689,Z3743⟩⟩,⟨⟨⟨Z187,Z4324,Z187,Z187⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5487,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z2209,Z7141,Z2209,Z2209⟩,Z3089⟩,⟨⟨Z560,Z4684,Z560,Z560⟩,⟨(R u91 Z1382 91),Z5852,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z7487,Z2389,Z2389⟩,Z3264⟩,⟨⟨(R Z719 u74 74),Z5066,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1531,Z6726,Z1531,Z1531⟩,⟨(R u121 Z2529 121),Z7808,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5275 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1788 u36 36),Z6931,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2800 u117 117) u120 120),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z5361,Z925,Z925⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z6995 u34 34) u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u72 Z331 72),Z4448,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1140,(R Z5616 u36 36),Z1140,Z1140⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7353 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3158⟩,⟨⟨Z647,Z4928,Z647,Z647⟩,⟨(R u91 Z1427 91),Z6086,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2433 u103 103),(R (R Z7689 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u56 Z3284 56)⟩,⟨⟨Z765,Z5100,Z765,Z765⟩,⟨Z1551,Z6797,Z1551,Z1551⟩,(R Z2593 u98 98),Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z977 91),Z5390,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),Z7027,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4536,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u24 Z1212 24),Z5736,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2329,Z7388,Z2329,Z2329⟩,Z3194⟩,⟨⟨Z675,(R Z4969 u36 36),Z675,Z675⟩,⟨Z1489,(R (R Z6496 u34 34) u98 98),Z1489,Z1489⟩,⟨Z2449,(R (R Z7738 u34 34) u98 98),Z2449,Z2449⟩,(R Z3316 u120 120)⟩,⟨⟨Z789,(R Z5149 u36 36),Z789,Z789⟩,⟨(R u91 Z1596 91),(R (R Z6845 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 Z2658 56),Z3647⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4272,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1036 u88 88),Z5441,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2117,Z7087,Z2117,Z2117⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z481 10),Z4620,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1348,(R Z5778 u36 36),Z1348,Z1348⟩,⟨Z2368,(R (R Z7450 u34 34) u98 98),Z2368,Z2368⟩,Z3210⟩,⟨⟨Z691,Z5026,Z691,Z691⟩,⟨Z1514,Z6582,Z1514,Z1514⟩,⟨Z2481,(R (R Z7767 u34 34) u98 98),Z2481,Z2481⟩,Z3380⟩,⟨⟨(R u72 Z814 72),Z5197,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z1654 u88 88),Z6897,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2696 u120 120),Z3750⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4344,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1107 24),(R Z5511 u36 36),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2219 u108 108),Z7148,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3100⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4704,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1387 91),Z5958,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z7519,Z2404,Z2404⟩,Z3268⟩,⟨⟨Z724,Z5074,Z724,Z724⟩,⟨Z1535,Z6733,Z1535,Z1535⟩,⟨(R Z2562 u34 34),Z7814,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3463⟩,⟨⟨Z896,(R Z5317 u36 36),Z896,Z896⟩,⟨Z1800,Z6940,Z1800,Z1800⟩,(R Z2804 u117 117),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29507 ok29507)
