import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s17346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 76967961526280) (lf 57349) (lf 57349)) (node (lf 62126769446953) (lf 1062946276331012144) (lf 62126769446953) (lf 62126769446953)) (lf 13429788191944845590572) (lf 105562445316160)) (node (node (lf 96217938911367) (lf 130849266237448) (lf 96217938911367) (lf 96217938911367)) (lf 1531963) (lf 2040055) (lf 117659421818926)) (node (node (lf 1302559) (lf 1071933684510867468) (lf 1302559) (lf 1302559)) (lf 106115624272048) (lf 3178765) (lf 1144050653250650224)) (node (node (lf 828759099802173604) (lf 84670985830426) (lf 828759099802173604) (lf 828759099802173604)) (lf 2072795) (lf 3260747) (lf 1071941381091909658))) (node (node (node (lf 1597587) (lf 78070023307272) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 130849266253892) (lf 1466531) (lf 1466531)) (lf 110621361578709332567638062) (lf 1144040762276560998)) (node (node (lf 14295441541) (lf 693631310576697356) (lf 14295441541) (lf 14295441541)) (lf 95507501207548606221221916) (lf 17114816699) (lf 126458199326806)) (node (node (lf 10625612834976808796184) (lf 78071634067470) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 876635) (lf 3326235) (lf 96760446189576)) (node (node (lf 7315365933) (lf 90168543707168) (lf 7315365933) (lf 7315365933)) (lf 15772459235) (lf 3178861) (lf 135805524607008))) (node (node (node (lf 2617319431) (lf 96760244731912) (lf 2617319431) (lf 2617319431)) (lf 1564857) (lf 2056437) (lf 117657945423896)) (node (node (lf 14429708439) (lf 1071933684510359564) (lf 14429708439) (lf 14429708439)) (lf 139100905971885) (lf 16980484285) (lf 837753101091291160)) (node (node (lf 88255274378863047984037892) (lf 78071634362382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14698586323) (lf 3326251) (lf 98415686189068)) (node (node (lf 130304007577741) (lf 129749620391968) (lf 130304007577741) (lf 130304007577741)) (lf 1892455) (lf 3473789) (lf 96761721282608))) (node (node (node (lf 1269899) (lf 846773490995822600) (lf 1269899) (lf 1269899)) (lf 3825639465) (lf 7852564565) (lf 94569274638376)) (node (node (lf 1286173) (lf 846753700323491852) (lf 1286173) (lf 1286173)) (lf 12819226783) (lf 70926889590897) (lf 9371720694350722990108)) (node (node (lf 15503581351) (lf 1071941381091754010) (lf 15503581351) (lf 15503581351)) (lf 8120885333) (lf 3522881) (lf 78068748386318)) (node (node (lf 97318524477583) (lf 8781496945983028166692) (lf 97318524477583) (lf 97318524477583)) (lf 7449976939) (lf 1135014318951071772) (lf 12013535300)))) (node (node (node (node (lf 286739) (lf 76970377445384) (lf 286739) (lf 286739)) (node (lf 106114751783085) (lf 103358791188540) (lf 106114751783085) (lf 106114751783085)) (lf 130307833233580) (lf 1135012668542779456)) (node (node (lf 1204243) (lf 130849266253832) (lf 1204243) (lf 1204243)) (lf 855787295844221082) (lf 2039929) (lf 138550545711156)) (node (node (lf 52229017165851) (lf 1071933685718958092) (lf 52229017165851) (lf 52229017165851)) (lf 1728707) (lf 3293453) (lf 98415820259336)) (node (node (lf 1342130966965370924) (lf 1071941381092261914) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1745053) (lf 3162463) (lf 135800692178976))) (node (node (node (lf 872488965) (lf 78073915621384) (lf 872488965) (lf 872488965)) (node (lf 11363464596172608782372) (lf 8590704708) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 131407344877742) (lf 138551552344176)) (node (node (lf 954862087250788484) (lf 693631313126834188) (lf 954862087250788484) (lf 954862087250788484)) (lf 106115557187765) (lf 2072701) (lf 16912449648)) (node (node (lf 1297071879269629976) (lf 738668408912248846) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 1925339) (lf 3244321) (lf 16576446472)) (node (node (lf 59926672416805) (lf 96763331870752) (lf 59926672416805) (lf 59926672416805)) (lf 1876069) (lf 3285391) (lf 16576938016))) (node (node (node (lf 4764852231) (lf 6308495368) (lf 4764852231) (lf 4764852231)) (lf 1564851) (lf 2056439) (lf 138548666662936)) (node (node (lf 2214797321) (lf 738667309266403340) (lf 2214797321) (lf 2214797321)) (lf 4362592315) (lf 70927023726687) (lf 954846691403137048)) (node (node (lf 99517413499043) (lf 1071934784022298638) (lf 99517413499043) (lf 99517413499043)) (lf 1744981) (lf 3391797) (lf 846775145632071692)) (node (node (lf 130304812884109) (lf 129749620408352) (lf 130304812884109) (lf 130304812884109)) (lf 16040911075) (lf 10604339230) (lf 1062947930162167856))) (node (node (node (lf 147337511141389) (lf 1062946276330831880) (lf 147337511141389) (lf 147337511141389)) (lf 8120705081) (lf 16712114405) (lf 11275206696)) (node (node (lf 33537319477261) (lf 8781496932788888633356) (lf 33537319477261) (lf 33537319477261)) (lf 35738222010401) (lf 14167680482238421467200) (lf 9150449846254446313516)) (node (node (lf 26940786663433) (lf 738675007592628250) (lf 26940786663433) (lf 26940786663433)) (lf 189121772027928) (lf 3227973) (lf 792711603165724686)) (node (node (lf 131403384938639) (lf 90168543969316) (lf 131403384938639) (lf 131403384938639)) (lf 909419) (lf 1135014319756378152) (lf 135805658841158)))) (node (node (node (node (lf 1204357) (lf 1071933684510195720) (lf 1204357) (lf 1204357)) (node (lf 105564995944616) (lf 103360401817660) (lf 105564995944616) (lf 105564995944616)) (lf 1957999) (lf 117657073221718)) (node (node (lf 1728659) (lf 8590704648) (lf 1728659) (lf 1728659)) (lf 1548349) (lf 8389615675) (lf 136351925076026)) (node (node (lf 87421577519247) (lf 693632412638461966) (lf 87421577519247) (lf 87421577519247)) (lf 11953940565910645915652) (lf 3244303) (lf 3422814216)) (node (node (lf 3288703013) (lf 1071941382300352538) (lf 3288703013) (lf 3288703013)) (lf 52232909938719) (lf 3318163) (lf 103358119960608))) (node (node (node (lf 4630618117) (lf 846761396367736840) (lf 4630618117) (lf 4630618117)) (node (lf 12416622757) (lf 130849266450502) (lf 12416622757) (lf 12416622757)) (lf 62129856946225) (lf 1144052856904466556)) (node (node (lf 5838725143) (lf 693631317019148300) (lf 5838725143) (lf 5838725143)) (lf 103916399665325) (lf 114852675792889672658419772) (lf 139654889193596)) (node (node (lf 319523) (lf 792711604440793102) (lf 319523) (lf 319523)) (lf 6375989319) (lf 3309861) (lf 135805524606984)) (node (node (lf 33538124849165) (lf 103358656905248) (lf 33538124849165) (lf 33538124849165)) (lf 13134604257418382426148) (lf 3359091) (lf 98417297096740))) (node (node (node (lf 91269532598407) (lf 792723697592205320) (lf 91269532598407) (lf 91269532598407)) (lf 1564823) (lf 1859763) (lf 95667980976156)) (node (node (lf 10404224882845128286226) (lf 738667313292935180) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228243487) (lf 140204511772862) (lf 9371909843336049639448)) (node (node (lf 8412490009117514285188) (lf 1062927585975828494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 2007253) (lf 3408183) (lf 98415686696972)) (node (node (lf 1062952877763625100) (lf 130849266450464) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2040039) (lf 14362894422) (lf 135802303545404))) (node (node (node (lf 94567463469188) (lf 103358791122952) (lf 94567463469188) (lf 94567463469188)) (lf 12416622745) (lf 16980549845) (lf 102266124582956)) (node (node (lf 1286299) (lf 1062926485121695756) (lf 1286299) (lf 1286299)) (lf 70922862469153) (lf 3318163) (lf 963864885774172204)) (node (node (lf 10920724715757726105608) (lf 846761396904886298) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6376087579) (lf 3211591) (lf 1062947927880466446)) (node (node (lf 8781505959783715618958) (lf 1071946879858491428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16846266603) (lf 878307492533633076) (lf 130849266450483)))) (node (node (node (node (lf 1335431) (lf 738668406630367240) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 1062952874743267388) (lf 417827) (lf 417827)) (lf 69826572574767) (lf 1135032463510175844)) (node (node (lf 14295441555) (lf 639588117464072204) (lf 14295441555) (lf 14295441555)) (lf 68723570860085) (lf 16980599003) (lf 12885819456)) (node (node (lf 104464276209806) (lf 792711602964267022) (lf 104464276209806) (lf 104464276209806)) (lf 12027736550504384708614) (lf 3162395) (lf 90163376324616)) (node (node (lf 4094009381) (lf 90164651393056) (lf 4094009381) (lf 4094009381)) (lf 12913148743045081579550) (lf 3391845) (lf 16576462880))) (node (node (node (lf 1351813) (lf 1062934181702746120) (lf 1351813) (lf 1351813)) (node (lf 466995) (lf 130850474541126) (lf 466995) (lf 466995)) (lf 1657395039200706608) (lf 95667712540696)) (node (node (lf 14429659287) (lf 76970377609228) (lf 14429659287) (lf 14429659287)) (lf 106115557138605) (lf 16980598973) (lf 7895981166252251250712)) (node (node (lf 29140078370853) (lf 846754801579950094) (lf 29140078370853) (lf 29140078370853)) (lf 6375989263) (lf 3162411) (lf 12013535240)) (node (node (lf 97318390243469) (lf 1071960072789655584) (lf 97318390243469) (lf 97318390243469)) (lf 16443613413) (lf 3408249) (lf 135800692932644))) (node (node (node (lf 1188972293469052934) (lf 90166262005768) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 2023575) (lf 8389599349) (lf 136349911810076)) (node (node (lf 6862900449933387776138) (lf 792710506539778060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 17114341567) (lf 70927023841345) (lf 1143997876692451352)) (node (node (lf 3154452519) (lf 84666959003674) (lf 3154452519) (lf 3154452519)) (lf 16510542034) (lf 3277117) (lf 1071933684510515212)) (node (node (lf 7449485359) (lf 130850474541088) (lf 7449485359) (lf 7449485359)) (lf 1876137) (lf 16913031292) (lf 16576659524))) (node (node (node (lf 1216014782356905990) (lf 103362683437064) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 16711688377) (lf 991351) (lf 11543642156)) (node (node (lf 12684861581) (lf 1062926485121712140) (lf 12684861581) (lf 12684861581)) (lf 106115557171377) (lf 3211529) (lf 9298276011418640646208)) (node (node (lf 101716705222821) (lf 84667093516314) (lf 101716705222821) (lf 101716705222821)) (lf 1794203) (lf 3342663) (lf 84670381555738)) (node (node (lf 35737416622121) (lf 96761721421872) (lf 35737416622121) (lf 35737416622121)) (lf 1941613) (lf 107214866874426) (lf 129754385612908))))) (node (node (node (node (node (lf 286725) (lf 738667307118723080) (lf 286725) (lf 286725)) (node (lf 11216124826914795126824) (lf 96765613752368) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 139104127639781) (lf 107215269527616)) (node (node (lf 86871016292486) (lf 8590491656) (lf 86871016292486) (lf 86871016292486)) (lf 4094124059) (lf 2089207) (lf 11677859886)) (node (node (lf 18144022454295) (lf 76974404648972) (lf 18144022454295) (lf 18144022454295)) (lf 106115490054320) (lf 3195149) (lf 1144052852273938544)) (node (node (lf 7181033517) (lf 84668704145434) (lf 7181033517) (lf 7181033517)) (lf 1794205) (lf 3293515) (lf 135800021843994))) (node (node (node (lf 1597603) (lf 78071633920008) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 8590508100) (lf 1466515) (lf 1466515)) (lf 110621361578709332299202606) (lf 136348770959472)) (node (node (lf 810733705035399300) (lf 6051225687487578062860) (lf 810733705035399300) (lf 810733705035399300)) (lf 95509714830349899919622172) (lf 16846250171) (lf 14362214486)) (node (node (lf 1297054836638056472) (lf 1062927584633028622) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1486246157188972610) (lf 3490077) (lf 98418102239240)) (node (node (lf 7315234829) (lf 846773490995822624) (lf 7315234829) (lf 7315234829)) (lf 15369789603) (lf 3244397) (lf 130849266098208))) (node (node (node (lf 4764803079) (lf 103358119804936) (lf 4764803079) (lf 4764803079)) (lf 1515687) (lf 2007267) (lf 125354526933016)) (node (node (lf 14429642887) (lf 76974404141068) (lf 14429642887) (lf 14429642887)) (lf 9298023808194401697948) (lf 1139548161054703804) (lf 864774698855563288)) (node (node (lf 88255274414894044026257412) (lf 78073916063758) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14295916691) (lf 3211569) (lf 135799081533452)) (node (node (lf 103915460010125) (lf 130849266237472) (lf 103915460010125) (lf 103915460010125)) (lf 61029808365639) (lf 3539325) (lf 98418102419504))) (node (node (node (lf 1155085) (lf 96761587040264) (lf 1155085) (lf 1155085)) (lf 3825639449) (lf 7852564533) (lf 95668786282536)) (node (node (lf 18143888236557) (lf 846753700457709580) (lf 18143888236557) (lf 18143888236557)) (lf 17114325167) (lf 70926889590849) (lf 7084387488397454164012)) (node (node (lf 8486285992611741450374) (lf 84670985535514) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5839167513) (lf 3547567) (lf 738668407637180430)) (node (node (lf 105015240155279) (lf 846766898489557028) (lf 105015240155279) (lf 105015240155279)) (lf 893035) (lf 107212987826206) (lf 16576938052)))) (node (node (node (node (lf 548883) (lf 76970511663112) (lf 548883) (lf 548883)) (node (lf 97318457409704) (lf 103360401801276) (lf 97318457409704) (lf 97318457409704)) (lf 138554371817644) (lf 1135014321366990912)) (node (node (lf 10109185075051814371347) (lf 8590508040) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1126004373065261234) (lf 13872528070710259515448) (lf 105565599039546)) (node (node (lf 18144022421519) (lf 693632410088325134) (lf 18144022421519) (lf 18144022421519)) (lf 1859779) (lf 3326221) (lf 135799215603720)) (node (node (lf 1342130966965354530) (lf 84670986043418) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 2072733) (lf 3211615) (lf 96760446189600))) (node (node (node (lf 2483101701) (lf 84664543035400) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 129750962896964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 139654017663150) (lf 139651063988336)) (node (node (lf 954862087519223940) (lf 693631314737446924) (lf 954862087519223940) (lf 954862087519223940)) (lf 106115557187757) (lf 70926889607277) (lf 17046683760)) (node (node (lf 1297071879269613592) (lf 738668410522861582) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 1794187) (lf 3277089) (lf 4698038280)) (node (node (lf 33538393350157) (lf 1062946276330831904) (lf 33538393350157) (lf 33538393350157)) (lf 59930162520133) (lf 3309935) (lf 792723697793630244))) (node (node (node (lf 4765048839) (lf 129749620097032) (lf 4765048839) (lf 4765048839)) (lf 1466535) (lf 2023651) (lf 139648178307096)) (node (node (lf 3825410057) (lf 738667309400621068) (lf 3825410057) (lf 3825410057)) (lf 4362592303) (lf 70927023726655) (lf 9371900836136794882072)) (node (node (lf 125906229502117) (lf 78073916080142) (lf 125906229502117) (lf 125906229502117)) (lf 5704933445) (lf 3473717) (lf 98415686500364)) (node (node (lf 846773498580074636) (lf 130849266253856) (lf 846773498580074636) (lf 846773498580074636)) (lf 16040911015) (lf 11543863340) (lf 103358791122995))) (node (node (node (lf 1206988891270258692) (lf 1071953475719790600) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 3825541145) (lf 16712114389) (lf 138549740404776)) (node (node (lf 1279055281669775386) (lf 846753704350023692) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 35738221944865) (lf 3162371) (lf 9371810775139363586092)) (node (node (lf 26940786647049) (lf 738675009874329626) (lf 26940786647049) (lf 26940786647049)) (lf 189124053745688) (lf 3293509) (lf 846754799298174990)) (node (node (lf 1071961176731410598) (lf 90168543985700) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1007723) (lf 1144021519011135528) (lf 12013535302)))) (node (node (node (node (lf 1335429) (lf 76974403977224) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 1062952873400778812) (lf 1466419) (lf 1466419)) (lf 62129856929895) (lf 117660831318102)) (node (node (lf 10403111059) (lf 1071986461069115400) (lf 10403111059) (lf 10403111059)) (lf 35738222026805) (lf 8523833435) (lf 138550948364346)) (node (node (lf 105014032031887) (lf 693632414249074702) (lf 105014032031887) (lf 105014032031887)) (lf 12027736550504854511682) (lf 3260687) (lf 12012748808)) (node (node (lf 4094042157) (lf 792723697592205344) (lf 4094042157) (lf 4094042157)) (lf 69825364451359) (lf 3342687) (lf 103362079457312))) (node (node (node (lf 4630814725) (lf 84666958954504) (lf 4630814725) (lf 4630814725)) (node (lf 12685058213) (lf 8590704710) (lf 12685058213) (lf 12685058213)) (lf 70926084202545) (lf 86871619387416)) (node (node (lf 10268893331) (lf 738667307118886924) (lf 10268893331) (lf 10268893331)) (lf 139100906021045) (lf 14020102025499227619388) (lf 6862900447727854010392)) (node (node (lf 11208532131) (lf 792711606051405838) (lf 11208532131) (lf 11208532131)) (lf 7449731143) (lf 3375401) (lf 130849266098184)) (node (node (lf 59926403915789) (lf 103358791122976) (lf 59926403915789) (lf 59926403915789)) (lf 15906676963) (lf 3391859) (lf 90164651515940))) (node (node (node (lf 1188963496369373188) (lf 846766893925957640) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 2023615) (lf 1728691) (lf 116558702215196)) (node (node (lf 10404368998033204142098) (lf 6936768482219049484300) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953575611) (lf 140204243271870) (lf 1026904285441196056)) (node (node (lf 8412526037914533249156) (lf 738675003700281370) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5839151175) (lf 3522871) (lf 76973800669196)) (node (node (lf 8707709976289488437388) (lf 8590704672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1892521) (lf 15436636262) (lf 12013060164))) (node (node (node (lf 94568470126730) (lf 103360401735688) (lf 94568470126730) (lf 94568470126730)) (lf 16711622837) (lf 16980549813) (lf 105564659515436)) (node (node (lf 103914386186381) (lf 1071933684510654476) (lf 103914386186381) (lf 103914386186381)) (lf 96716463925156082222497824) (lf 3326211) (lf 9150548925446248644652)) (node (node (lf 10920724719606218145800) (lf 846761398649716762) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8255135771) (lf 3227975) (lf 1112518859862933518)) (node (node (lf 1450033) (lf 846773491667009584) (lf 1450033) (lf 1450033)) (lf 16040943843) (lf 107214464221236) (lf 12013535326)))) (node (node (node (node (lf 1597575) (lf 792711602964119560) (lf 1597575) (lf 1597575)) (node (lf 417811) (lf 1071960073998024764) (lf 417811) (lf 417811)) (lf 61030076833839) (lf 1144039662764933220)) (node (node (lf 12147990675) (lf 639588117598289932) (lf 12147990675) (lf 12147990675)) (lf 68723570860061) (lf 16980598971) (lf 136352327729216)) (node (node (lf 104464276177038) (lf 846754799298019342) (lf 104464276177038) (lf 104464276177038)) (lf 745551) (lf 3195163) (lf 98417296834568)) (node (node (lf 3020201997) (lf 90166262005792) (lf 3020201997) (lf 3020201997)) (lf 12913288357382577569822) (lf 3457381) (lf 12013256736))) (node (node (node (lf 1105927) (lf 1071941381091704840) (lf 1105927) (lf 1105927)) (node (lf 417831) (lf 1071986461069115486) (lf 417831) (lf 417831)) (lf 958515) (lf 98966247473176)) (node (node (lf 10671546515) (lf 76970511826956) (lf 10671546515) (lf 10671546515)) (lf 106115557073053) (lf 16980549869) (lf 9150359763266782461976)) (node (node (lf 55528357437477) (lf 8707709957593427836942) (lf 55528357437477) (lf 55528357437477)) (lf 7449731087) (lf 3195179) (lf 16576937992)) (node (node (lf 130304007577765) (lf 103362683437088) (lf 130304007577765) (lf 130304007577765)) (lf 15906676901) (lf 3187075) (lf 846773490995847216))) (node (node (node (lf 1188972293469052932) (lf 1062939679260966920) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 9076653869361316282518) (lf 8121131061) (lf 94568603549726)) (node (node (lf 8043492070650799079562) (lf 8707655913298387664908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12819325103) (lf 70927023808625) (lf 9372062965723380514840)) (node (node (lf 6912548903) (lf 84667093221402) (lf 6912548903) (lf 6912548903)) (lf 135254360342678) (lf 3309885) (lf 1112519959240359948)) (node (node (lf 61026184060943) (lf 792723699068698660) (lf 61026184060943) (lf 61026184060943)) (lf 2039977) (lf 17047249022) (lf 129754385449028))) (node (node (node (lf 1216014783430647814) (lf 4698177544) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12416524441) (lf 1040503) (lf 136350985551916)) (node (node (lf 1286285) (lf 1071933684510670860) (lf 1286285) (lf 1286285)) (lf 869299194305118384) (lf 3227913) (lf 9371981935014948159574)) (node (node (lf 11879653541) (lf 84668704129050) (lf 11879653541) (lf 11879653541)) (lf 14698569883) (lf 3162443) (lf 135800021057562)) (node (node (lf 62125695688745) (lf 96763332034608) (lf 62125695688745) (lf 62125695688745)) (lf 68727060930661) (lf 1144021520219095098) (lf 135805524770924))))) (node (node (node (node (node (lf 155655) (lf 792710503452475400) (lf 155655) (lf 155655)) (node (lf 11216124835161333678124) (lf 1062946276331208752) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 139104127639725) (lf 1116998270033264704)) (node (node (lf 95667109314694) (lf 6308806664) (lf 95667109314694) (lf 95667109314694)) (lf 94905178124558541550665754) (lf 2023655) (lf 102266661453876)) (node (node (lf 18144022454287) (lf 8781713105571002810380) (lf 18144022454287) (lf 18144022454287)) (lf 565315) (lf 3244301) (lf 98415686025224)) (node (node (lf 1342104577880981538) (lf 1062934181703106586) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 16980336853) (lf 3342667) (lf 90163376324640))) (node (node (node (lf 7158066364012550996100) (lf 1062927584632881160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 129749620604996) (lf 1482805) (lf 1482805)) (lf 140203773452463) (lf 136352529055856)) (node (node (lf 954848893111255172) (lf 6493947545257412608012) (lf 954848893111255172) (lf 954848893111255172)) (lf 95509714816837451367415836) (lf 16846119099) (lf 139652339056726)) (node (node (lf 10625612834976808796184) (lf 1071934784021987342) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1794243) (lf 3178785) (lf 135801497583624)) (node (node (lf 33538393350181) (lf 96761587040288) (lf 33538393350181) (lf 33538393350181)) (lf 15772442787) (lf 3260781) (lf 135805658841120))) (node (node (node (lf 1543626759) (lf 4563664904) (lf 1543626759) (lf 1543626759)) (lf 1515671) (lf 2007251) (lf 10201464856)) (node (node (lf 1253401) (lf 6493992581253686394892) (lf 1253401) (lf 1253401)) (lf 9298010295745849426076) (lf 2089087) (lf 9150449835259330035736)) (node (node (lf 88255274414894044227608580) (lf 78071634378766) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14430134419) (lf 3309873) (lf 806241099718197260)) (node (node (lf 130304812884133) (lf 8590491680) (lf 130304812884133) (lf 130304812884133)) (lf 61029808136231) (lf 3383707) (lf 135801497763888))) (node (node (node (lf 147336437276676) (lf 96761721257992) (lf 147336437276676) (lf 147336437276676)) (lf 8120639541) (lf 7852433461) (lf 102265856147496)) (node (node (lf 33537319477275) (lf 846753702068322316) (lf 33537319477275) (lf 33537319477275)) (lf 17114325151) (lf 70926889525313) (lf 7896071249239915102252)) (node (node (lf 1384489) (lf 738675005847797786) (lf 1384489) (lf 1384489)) (lf 8120885273) (lf 3178821) (lf 806234502782550030)) (node (node (lf 131404458762415) (lf 90166262267940) (lf 131404458762415) (lf 131404458762415)) (lf 7449960547) (lf 878307491728326696) (lf 135805524607046)))) (node (node (node (node (lf 9518817198302440767492) (lf 76972122275848) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105564995961004) (lf 1062952873400762428) (lf 105564995961004) (lf 105564995961004)) (lf 1135037413930598572) (lf 116561319690324)) (node (node (lf 1237139) (lf 129749620604936) (lf 1237139) (lf 1237139)) (lf 1126003273486450842) (lf 136905708437688) (lf 125356808634426)) (node (node (lf 52229017165839) (lf 6051225688587089690638) (lf 52229017165839) (lf 52229017165839)) (lf 1459212463387459588) (lf 3162383) (lf 98416625664008)) (node (node (lf 1342130966965370914) (lf 8781713113267584204826) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 138553096568988) (lf 3244383) (lf 98418102239264))) (node (node (node (lf 4630585349) (lf 738675003700232200) (lf 4630585349) (lf 4630585349)) (node (lf 11363716799950966136882) (lf 130850474541124) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 139654017630382) (lf 1135043454868357240)) (node (node (lf 954862087519273092) (lf 8707556834106585333772) (lf 954862087519273092) (lf 954862087519273092)) (lf 106115557187741) (lf 70926889607229) (lf 138555109113976)) (node (node (lf 1335331) (lf 8707601871202370748430) (lf 1335331) (lf 1335331)) (lf 1925259) (lf 3195173) (lf 16576659464)) (node (node (lf 59927477755949) (lf 1071953475719790624) (lf 59927477755949) (lf 59927477755949)) (lf 64328745918533) (lf 3482023) (lf 806241101328810020))) (node (node (node (lf 10134610055) (lf 130849265942536) (lf 10134610055) (lf 10134610055)) (lf 1466519) (lf 2056371) (lf 86871887822876)) (node (node (lf 12349284502) (lf 738667311011233804) (lf 12349284502) (lf 12349284502)) (lf 4362592287) (lf 140204511772910) (lf 963853890657894424)) (node (node (lf 6641602578041397330052) (lf 1062927584633536526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7852433477) (lf 3506485) (lf 135799081844748)) (node (node (lf 1062946280693858444) (lf 8590508064) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1108016365720846502) (lf 13087637548) (lf 1071960072789655603))) (node (node (node (lf 774704907278172292) (lf 96765613572104) (lf 774704907278172292) (lf 774704907278172292)) (lf 12953526453) (lf 16712114357) (lf 95669054717996)) (node (node (lf 10537361549) (lf 76970512121868) (lf 10537361549) (lf 10537361549)) (lf 70922862567473) (lf 3227907) (lf 7896161321232462676012)) (node (node (lf 31338833158153) (lf 792718201510559770) (lf 31338833158153) (lf 31338833158153)) (lf 1794139) (lf 3342661) (lf 78070023610382)) (node (node (lf 1071953480082833550) (lf 1062939679261442084) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16040960235) (lf 878307491996762156) (lf 16576938054)))) (node (node (node (node (lf 1597573) (lf 693632409685573640) (lf 1597573) (lf 1597573)) (node (lf 434227) (lf 103362683519036) (lf 434227) (lf 434227)) (lf 69826572574823) (lf 1135024766928781398)) (node (node (lf 14161240211) (lf 129750962896904) (lf 14161240211) (lf 14161240211)) (lf 68723839311931) (lf 17114833147) (lf 117660629778496)) (node (node (lf 87421510402190) (lf 8707556835206096961550) (lf 87421510402190) (lf 87421510402190)) (lf 12027664488512300269574) (lf 3326223) (lf 7986216968)) (node (node (lf 3288702989) (lf 846766893925957664) (lf 3288702989) (lf 3288702989)) (lf 69825364418591) (lf 3514795) (lf 12013043744))) (node (node (node (lf 1155205) (lf 84667093172232) (lf 1155205) (lf 1155205)) (node (lf 16443154597) (lf 1071986461069115462) (lf 16443154597) (lf 16443154597)) (lf 70926084186161) (lf 92369177608216)) (node (node (lf 10671562903) (lf 792710503452639244) (lf 10671562903) (lf 10671562903)) (lf 103916399599773) (lf 16980599021) (lf 6420241640352802766872)) (node (node (lf 15235063971) (lf 846754799835119630) (lf 15235063971) (lf 15235063971)) (lf 5302181903) (lf 3408169) (lf 130853897093128)) (node (node (lf 59927477723149) (lf 103360401735712) (lf 59927477723149) (lf 59927477723149)) (lf 15369789605) (lf 3473779) (lf 135800692654116))) (node (node (node (lf 1188972292462395396) (lf 90164517175304) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1368215) (lf 9224480056518695862450) (lf 117658213859356)) (node (node (lf 10404369013426501156891) (lf 792710504794947596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953575599) (lf 70927023841401) (lf 1035911484695953432)) (node (node (lf 8412526040113556504708) (lf 792718200034033690) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6376054855) (lf 3359035) (lf 135799082041356)) (node (node (lf 1433647) (lf 1071986461069115424) (lf 1433647) (lf 1433647)) (lf 2040037) (lf 1597552) (lf 16576462916))) (node (node (node (lf 1171471) (lf 1062952873400696840) (lf 1171471) (lf 1171471)) (lf 12953526441) (lf 16443416757) (lf 116559775957036)) (node (node (lf 10537361549) (lf 76974404435980) (lf 10537361549) (lf 10537361549)) (lf 96718788228421268288241696) (lf 3383707) (lf 864790092018352180)) (node (node (lf 11342766245) (lf 8707709964190497603610) (lf 11342766245) (lf 11342766245)) (lf 1794259) (lf 3260743) (lf 84665818152986)) (node (node (lf 26941189365801) (lf 8707709976285125509168) (lf 26941189365801) (lf 26941189365801)) (lf 16846282987) (lf 1135014320561684532) (lf 16576938078)))) (node (node (node (node (lf 1597579) (lf 846754799297871880) (lf 1597579) (lf 1597579)) (node (lf 1482931) (lf 6308806724) (lf 1482931) (lf 1482931)) (lf 69826438291503) (lf 126456924340326)) (node (node (lf 14295670931) (lf 639588119208902668) (lf 14295670931) (lf 14295670931)) (lf 35738221977629) (lf 17114816747) (lf 138551351017536)) (node (node (lf 35736342749209) (lf 78069889237006) (lf 35736342749209) (lf 35736342749209)) (lf 876623) (lf 3277083) (lf 90167939727368)) (node (node (lf 7315234853) (lf 1062939679260966944) (lf 7315234853) (lf 7315234853)) (lf 12913288357382309134366) (lf 3359079) (lf 16576659488))) (node (node (node (lf 1006706695) (lf 84670985486344) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123072213014) (lf 129750962896990) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 811059) (lf 102264782405656)) (node (node (lf 14429642899) (lf 76972122439692) (lf 14429642899) (lf 14429642899)) (lf 139101174472877) (lf 139104664527037) (lf 783709905562746904)) (node (node (lf 55528894308389) (lf 846754803861651470) (lf 55528894308389) (lf 55528894308389)) (lf 5839167571) (lf 3244331) (lf 806229005090111500)) (node (node (lf 103915728511117) (lf 4698177568) (lf 103915728511117) (lf 103915728511117)) (lf 16443547813) (lf 3219847) (lf 846775148047990832))) (node (node (node (lf 1155211) (lf 1071946878649925640) (lf 1155211) (lf 1155211)) (lf 1515577) (lf 8389566549) (lf 105563719991326)) (node (node (lf 8043618171440365453450) (lf 8781442889593360089100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12819325087) (lf 70927023808577) (lf 9372080980121890029592)) (node (node (lf 6912598055) (lf 84668703834138) (lf 6912598055) (lf 6912598055)) (lf 135254360342678) (lf 3350935) (lf 98415686975500)) (node (node (lf 7449468943) (lf 8707655926492527198244) (lf 7449468943) (lf 7449468943)) (lf 136354878750888) (lf 107212585173016) (lf 130849266237491))) (node (node (node (lf 1216014783430770703) (lf 6308790280) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 16711622825) (lf 974951) (lf 139649520484396)) (node (node (lf 1548445) (lf 76974404452364) (lf 1548445) (lf 1548445)) (lf 106115624304824) (lf 3260681) (lf 1144031961552912470)) (node (node (lf 12416524453) (lf 1062934181703090202) (lf 12416524453) (lf 12416524453)) (lf 16846119067) (lf 3195211) (lf 792718200235491354)) (node (node (lf 62126769446959) (lf 1062946276330995760) (lf 62126769446959) (lf 62126769446959)) (lf 13429734148749317144620) (lf 1026927930309902400) (lf 639588113840177160))))) (node (node (node (node (node (lf 286727) (lf 846753699786227720) (lf 286727) (lf 286727)) (node (lf 97318524526761) (lf 96765613948976) (lf 97318524526761) (lf 97318524526761)) (lf 138554371817700) (lf 1116999922857476160)) (node (node (lf 95668115988618) (lf 129749620408328) (lf 95668115988618) (lf 95668115988618)) (lf 138001394393243) (lf 2023639) (lf 105565196386356)) (node (node (lf 34636831121435) (lf 1062926486464200716) (lf 34636831121435) (lf 34636831121435)) (lf 581699) (lf 3260685) (lf 135799081369608)) (node (node (lf 1342130966160048162) (lf 1062934181703303194) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 2072789) (lf 3277145) (lf 90167939727392))) (node (node (node (lf 1089541) (lf 1071934784021839880) (lf 1089541) (lf 1089541)) (node (lf 64325524299813) (lf 130849266450500) (lf 64325524299813) (lf 64325524299813)) (lf 139654017663206) (lf 138547794247792)) (node (node (lf 954862087519273106) (lf 693631312992616460) (lf 954862087519273106) (lf 954862087519273106)) (lf 95509714830349899516968988) (lf 9372081034554964132026) (lf 16643981424)) (node (node (lf 1297071879269629980) (lf 738668408778031118) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 1925315) (lf 3211553) (lf 12013043720)) (node (node (lf 26941055082509) (lf 96761721258016) (lf 26941055082509) (lf 26941055082509)) (lf 8634112179769926238370) (lf 3309933) (lf 12013535264))) (node (node (node (lf 2617368583) (lf 4697882632) (lf 2617368583) (lf 2617368583)) (lf 2023609) (lf 2007219) (lf 136349643374616)) (node (node (lf 1677910025) (lf 6936714439023520940044) (lf 1677910025) (lf 1677910025)) (lf 9298023808193998979228) (lf 70927023825007) (lf 9371810764144247308312)) (node (node (lf 95119098552483) (lf 1062927584633339918) (lf 95119098552483) (lf 95119098552483)) (lf 8043744303020015894674) (lf 3375413) (lf 1112485874379390988)) (node (node (lf 130303739076749) (lf 6308806688) (lf 130303739076749) (lf 130303739076749)) (lf 13208400242012121219110) (lf 3309953) (lf 98418102616112))) (node (node (node (lf 147337511018500) (lf 96763331870728) (lf 147337511018500) (lf 147337511018500)) (lf 4362543145) (lf 16980582645) (lf 105564391079976)) (node (node (lf 33537051025421) (lf 8707709956493916209164) (lf 33537051025421) (lf 33537051025421)) (lf 1581121) (lf 70926621089857) (lf 864785693971841068)) (node (node (lf 22542605918217) (lf 738675005982015514) (lf 22542605918217) (lf 22542605918217)) (lf 8120868889) (lf 3195205) (lf 1112479277443743758)) (node (node (lf 131403519221903) (lf 1062939679261229092) (lf 131403519221903) (lf 131403519221903)) (lf 8255299691) (lf 107213658914856) (lf 130849266253875)))) (node (node (node (node (lf 1106053) (lf 1062926485121237000) (lf 1106053) (lf 1106053)) (node (lf 105564995961000) (lf 103362683502652) (lf 105564995961000) (lf 105564995961000)) (lf 138554371768492) (lf 1135023667417153620)) (node (node (lf 1269907) (lf 130849266450440) (lf 1269907) (lf 1269907)) (lf 1126004372998078618) (lf 8523849851) (lf 12483166266)) (node (node (lf 52228882915343) (lf 693632412504244238) (lf 52228882915343) (lf 52228882915343)) (lf 1459221259480481796) (lf 3211535) (lf 135800021008392)) (node (node (lf 1417261) (lf 1062934183045595162) (lf 1417261) (lf 1417261)) (lf 69825364451415) (lf 3277151) (lf 135801497583648))) (node (node (node (lf 2483134469) (lf 792718200033984520) (lf 2483134469) (lf 2483134469)) (node (lf 11363716797751741530148) (lf 129749620604998) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 70926084202605) (lf 1135043458626453624)) (node (node (lf 2080579607) (lf 8781343810401557757964) (lf 2080579607) (lf 2080579607)) (lf 139101174472891) (lf 70926889492541) (lf 139654620758136)) (node (node (lf 303139) (lf 792711604306575374) (lf 303139) (lf 303139)) (lf 128657491771530) (lf 3227941) (lf 129754385448968)) (node (node (lf 59926672416781) (lf 96765613572128) (lf 59926672416781) (lf 59926672416781)) (lf 59930162274341) (lf 3539313) (lf 846766893926080548))) (node (node (node (lf 11208351879) (lf 8590196744) (lf 11208351879) (lf 11208351879)) (lf 1564839) (lf 1859795) (lf 94568469331996)) (node (node (lf 1269787) (lf 8707601870102859120652) (lf 1269787) (lf 1269787)) (lf 4228341807) (lf 1148555360443678910) (lf 9150548914451132366872)) (node (node (lf 8412526040113757855906) (lf 1071934784022495246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1745107) (lf 3359031) (lf 76972122595340)) (node (node (lf 1062952877965025420) (lf 129749620604960) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1892581) (lf 13087801408) (lf 103366106546236))) (node (node (node (lf 85771370446980) (lf 103358656905224) (lf 85771370446980) (lf 85771370446980)) (lf 12416622761) (lf 16980549861) (lf 98967589650476)) (node (node (lf 12684861595) (lf 76972122734604) (lf 12684861595) (lf 12684861595)) (lf 70922862567457) (lf 3252619) (lf 9150539918246993887276)) (node (node (lf 10920724719606218145828) (lf 792718203121172506) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8255168603) (lf 3162439) (lf 78073312100366)) (node (node (lf 1071961176731410574) (lf 1062939680603734052) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 15906726115) (lf 107214061568046) (lf 135805524607070)))) (node (node (node (node (lf 1204359) (lf 78067473170440) (lf 1204359) (lf 1204359)) (node (lf 483379) (lf 1062952873400975420) (lf 483379) (lf 483379)) (lf 62129856897071) (lf 125357412712548)) (node (node (lf 12147957907) (lf 639588115048153100) (lf 12147957907) (lf 12147957907)) (lf 33539064504349) (lf 16980599019) (lf 126456722931776)) (node (node (lf 104464276209814) (lf 738668406630514702) (lf 104464276209814) (lf 104464276209814)) (lf 12027736546106338197510) (lf 3391763) (lf 16576151560)) (node (node (lf 7315267629) (lf 90164517175328) (lf 7315267629) (lf 7315267629)) (lf 12913288357382577635406) (lf 3375461) (lf 16576446496))) (node (node (node (lf 11074117765) (lf 84668703784968) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759972) (lf 129750962896966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1657386792662171696) (lf 94568200896536)) (node (node (lf 10268893319) (lf 846753699786391564) (lf 10268893319) (lf 10268893319)) (lf 139100906021037) (lf 139105067180221) (lf 7822194189957278826520)) (node (node (lf 1351717) (lf 846754799969337358) (lf 1351717) (lf 1351717)) (lf 7449862223) (lf 3457321) (lf 135805658841096)) (node (node (lf 103915728511141) (lf 1062952873400696864) (lf 103915728511141) (lf 103915728511141)) (lf 130307497681061) (lf 3252619) (lf 98417297588260))) (node (node (node (lf 9740061028098481635332) (lf 90164651393032) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 2023591) (lf 2007157) (lf 10469900316)) (node (node (lf 10404369013426366930962) (lf 792710504929165324) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12953575583) (lf 70927023841393) (lf 1116976278525575192)) (node (node (lf 8412526040113757855876) (lf 846761396367786010) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5839052823) (lf 3178813) (lf 1062947927746248716)) (node (node (lf 3288719375) (lf 129750962896928) (lf 3288719375) (lf 3288719375)) (lf 16711983273) (lf 16644595832) (lf 12013256772))) (node (node (node (lf 1215997190170861574) (lf 1071960072789655560) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 12953526425) (lf 9298276040562678857908) (lf 117659287601196)) (node (node (lf 12684861595) (lf 76972122750988) (lf 12684861595) (lf 12684861595)) (lf 106115691421873) (lf 3178761) (lf 1116998268758130752)) (node (node (lf 11879653543) (lf 846761400931418138) (lf 11879653543) (lf 11879653543)) (lf 2056411) (lf 3293511) (lf 98416625713178)) (node (node (lf 62125695688749) (lf 846773495559323696) (lf 62125695688749) (lf 62125695688749)) (lf 1126030764565946594) (lf 1144021519816441908) (lf 1112519965682810988)))) (node (node (node (node (lf 1335443) (lf 78069889089544) (lf 1335443) (lf 1335443)) (node (lf 1532083) (lf 129749620408388) (lf 1532083) (lf 1532083)) (lf 110620845065368920025317422) (lf 1135033563021803622)) (node (node (lf 12147957893) (lf 639588121490604044) (lf 12147957893) (lf 12147957893)) (lf 68723839311925) (lf 17114816731) (lf 139650862661696)) (node (node (lf 35736342732825) (lf 78070023454734) (lf 35736342732825) (lf 35736342732825)) (lf 876611) (lf 3293467) (lf 135800692178952)) (node (node (lf 4094009357) (lf 1071946878649925664) (lf 4094009357) (lf 4094009357)) (lf 6913040483) (lf 3408231) (lf 129754385448992))) (node (node (node (lf 1543577607) (lf 90162369658888) (lf 1543577607) (lf 1543577607)) (node (lf 1515699) (lf 1071986462277091436) (lf 1515699) (lf 1515699)) (lf 111830139851395718072385586) (lf 105563317338136)) (node (node (lf 10671546503) (lf 1062926485121400844) (lf 10671546503) (lf 10671546503)) (lf 103915996946589) (lf 16980549821) (lf 810731503327019032)) (node (node (lf 88253503491431971867082756) (lf 78070023749646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14430150867) (lf 3309867) (lf 1112473779751305228)) (node (node (lf 130304812916909) (lf 6308790304) (lf 130304812916909) (lf 130304812916909)) (lf 134706081079461) (lf 3416479) (lf 98418102403120))) (node (node (node (lf 1171595) (lf 90168543707144) (lf 1171595) (lf 1171595)) (lf 4362543157) (lf 8389566517) (lf 10604118046)) (node (node (lf 8043618172539877081226) (lf 792710508821479436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 17114325179) (lf 70927023743041) (lf 6420241642551826022428)) (node (node (lf 11745435815) (lf 1062934181702795290) (lf 11745435815) (lf 11745435815)) (lf 16510541974) (lf 3375425) (lf 135799082319884)) (node (node (lf 61026049777679) (lf 8707709969688055742500) (lf 61026049777679) (lf 61026049777679)) (lf 1925227) (lf 1116999920441557020) (lf 130853897093188))) (node (node (node (lf 9961593105864873598982) (lf 129749620391944) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16711622809) (lf 974935) (lf 105564793733166)) (node (node (lf 12684861581) (lf 1062926485121908748) (lf 12684861581) (lf 12684861581)) (lf 106115624304816) (lf 3326217) (lf 1135043453861691504)) (node (node (lf 12416589993) (lf 1071941381092048922) (lf 12416589993) (lf 12416589993)) (lf 1794261) (lf 3244363) (lf 806241100657721370)) (node (node (lf 62125695672361) (lf 96763332050992) (lf 62125695672361) (lf 62125695672361)) (lf 13429788193594314407980) (lf 1035935129564659776) (lf 693631310173929480))))))
set_option maxRecDepth 524288 in
private def p17346 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13da58bc34906192c565278186962704bc0c34a6f89ee15bc18a45bd83ae29bc2de4b1189e61682579c305075e2bca2a0c1870a821612587c03d14e10e9e09a83a6961b161c2cf4b0b83ba061a584c41f0b5615da583c03d00a52c1604780da960700a40324b0183ce2a1a57fc03106192af61aa85b2953f0f8c2794a9d807a01e2520c1af0c590e9e1da83c9074d182601e85c783ba01ea2dfc03d00f516f61f181d7031116ee25082df051516de0878a9d0b6b001403c45b380920c522d6c03d0a02294403d45a980f6001c0c3459b807a16660eb807a8b2b00a430444ef860a13ba268c47d09a116460c88a90837301740dc448b88fa29021e3c47d078d0c36182830c86230c14188430f860a0c3a23cc47909150c4e183831286330c1c18c4317860e0c5a114c215045108ae10a822a845f08541174315860e0c522aec21f157900362ae800c8a8315742a045218aba148228ac55d0a2915462de85508a5b16f429645238b2a148a2c4c5ad0b35161e2df85b2811716fc04545838b7e16622c0c5910b8d156e2c8855a8aff16a42c344ed8b6e13b22b9c5b70ae513ce2dd84f289d716ec275457d8b76162221fc5b5087d0c8e2c083228af715fc19145518afa0c8a28bc583064513ce2bd8322847b154411e408b8a2e022a006c4f3001913b6276800c89d713ac0064a5b866a296a1a2c481153d0a261a28288951b120c546470180c21c0206cc06101b1037603080dc81bf018406f44cd89061332147c21f051d0a3610f828c899f120c26740db80c2036a1a3c309068d01ce02e807280db017403644d38906134a523c485148d0f3624283cc874f0c2c1d3408780be021a041c05f010501be02e806e9487121c5214359890e0d621afc48706bd163e2d4858e95db05ec0a8437786ee2bb257ec1e104b516ae2c885aa95f713242104af983ce10a2277c03103660ebc2774af78346019a304c62300a609ac3044af5834601aa0f7c1ef02dd2bce1878af18b460ff2533c36300a513fe2ae84fe83d3010c311415780862b720a7c23d087e299c2a8401382ae004c0a7408580be013c0f4808495df044412d4aed86ea1152575c00901ad2b4e01884ee8ac713c428f4553847a158c2a9451b8b7a146a295cad30a552ba600f80a895cf13e4281c5bd0a052b96184832e95c72b7c0324ac9893e292229ccac90a710bee13b82fb01992b86034804300522b7e28185bd09f22b76064805295b71154563830b065d16ce2d9843e95ab2b5406b4ad987820f7256bc22501452b56004818a95a716a427e4ad185e21a62567c0c900b12b3608480c90245016e1a4838c80b3016c000805885f7094417d4a8980ba2a22565c0b5038d2b262dd85648517087c1454ac787ea0fcc22a4ac585d6049a561c1530462096a560c021065d2afe06280a4957b126c1454abb8616115255cc0c902552ade15185390b76155a55aca810b412ace14081888b4b169415185598b521562558c2830545142e2ae850a955f16a42954aad8a8608121aec48706b92aae030808f0e0118b601480668c4700a402a451d8b5214722d3c5a700cd181611182210049169e52683fe8a8b16442a244d182b629021adc5910b4d0ac613d80cc851302f41ad423789060b7c2684149843e0ac411b82890072052404780248b7316e4302862d09ca188a554c079154f014c286c50d0b7613da552c03d1547019c28185bd09f2014a2c2c58506452a8613980a2891b120424644fb8b6e13ea534c48114d12a7e13f8a68850b085c1424a9d86e2043c0694a9b84a20c0254cc50f0acf16f42b34a978a32140254ac30500ce0c342e2c50b0aba15b22e1c5730b6e14422b0c5610ac6170a2aac5c50aa908b608c822c94bf0b5c180462785c610a2304c16f047a297c299422d842a08b2300c483092a13322dcc5b909c6138430045b98c4e139c30445378b5a14da08cc5490b71045608a8251023116c6091859d8a0616f429344f589ea16c421f45498b7e1522268c4a109a1153e27a854f0479157e2e2859c85e7157c17942b9843a0ae411b4a93843e120c25084549523066c0ce88da918b27740d188c4951f04ec0b741ef8b3a171429941ed83da093c0f741638266058a380c37901b51bfe10f849b05190c0e10f828885ff0c0c12082fe8def1bdc37f84d90e012a3616c84d09517017401a806e838f09dc066407180ba071c01b80708b47168c2b4c5b70ad12a2601a80fb00dd06e60dc8070817302e406646cb8db61b441b086ca950f017c0424a85805e069c03382030a0616f42a14a8380ba01c2540c5bb0a7129fe18285010aca0c341a4806b01c20e32277c0670a0a13bc2b4830e94fb09b417e4a7b860a0ebc187453f860a0ebc019830e89e313c429f4a7987da0cba53bc033060a0c3c0a18a758ad614c62c8853094e70fb4204453b8b7a14ea538c1db00f529be03d8a4f949e14ea536c03302d6010c02a4a6b87d207640c34a6988ce1232533c5bf0b6515be2dd856e94cb10c41fe4a6387c60ff2530c23d0a8e297e2e2854e94bb14e42dd850094b7012403d4a5985ca295e24a8a4894ab06ec2044a538a0229462dd850c8a3316ec28c4a4f8b7a143a526c5a70b221422525c5050a5f16dc2974a4989061342212c483084a291e0b083cc948b0e7c1d84a4381720d6a0bbc17f02ee096a520c39f078d) (ReplayFast.packedGroup 6 0xb8c2694aeb950214640c4818506422baa585c33b16d22c2a525c0671496050a60bcbb900cd2c0e014803d160601525a5c33516953056073828300d60a942acc5590a0d304e0ea820e982313042054a438612290a607c5150b250aee15d82fe88db00bc2364c0d897e1152605c0e300c93026097818a97df0ce45f74a8b81f22a2a603c0ed15152a0e01b81c315053016089808f16f9300e01b806e978f0fa45e34b9b8202021a085ca5117350116022810b00f13006478819f14190c5e199831696130ccc58483168b8f13dc52885c697ff06544784bfd89e2062a5fdc233029911c6030837d050e11c21f3c3e107ce10fa5a5c04914a215bc5a5807a8a2f0f8c0d082830646145c28e84f101ae00245e741c9839201ca5d3cabd00922e9c2bc4b1d80860d5458e831497f303a4035426b84d6122a18bc043062d2fde0b5805497eb0eec2074347812a0d1a5f9c0c90c6d2a5e54b806497e307540c64beb85f205e41084b6d8086014a574c03915d205525acc02d16b12b06089828a95470b5c08b824505f92a760718bca8cb309dc17e465584a209040664653827604f4153447195820372044c38b011212fc25d8a1908e2119c2228a9d120e275c52180e90cb2194c1b08654953b0e2c5454951801e2db2321c03d00522a8a237c0390152007c0a94089897602245448906811311c425d8473097e2fd45f5846f014e03c4515898f006201942808a510a32225404480a9007227bc5f886350c7604f4321408993ae286400b8089153a254404181010506034254ec105153a0c6c0694beb951211c425d847317d6241c44a802917ea019428284fb17e516ce19a85b297eb03840534bf397da2fc606489d697df043c54e4bed82ca01625f5c4bb112a12fc50c8165018a016427c8503145600b4544890700ca03a44eb48c7836201aa07fc0fd014d028617284d280db03fc03640998142026401241a5918e06925efcbdf11ad2fa605b80b300492f9e016805296af00c40334aa7807a2a9c03d48c7835e231a2dbc51914a20ce42db49df87660dda4eec03d0092202a473c03116ad02f605e8024918f231c4fa81b113b9231e0d581a713bd069646388e7034a233a463c1af035206b4463447988b611e254ac03115292f962428483084d2f8e01e805497c300e40514bb38072029c052821d17652f7e1aa88d897bb140457b4bdb8b6a034a5ecc049062d2f5e07181af00d12f56264839a97a707545434b8986620d545c44bd1805200f42df80790c46014c16880af03ea05642ca4bcf87c6062a5e6c04306292f2e0188064979305943114a8d89a6133412084410919126624a8a8c892f125c24c832e978f07640c44ad3860a2b4a53dc3ed081507be28285030ad229ec0f7830e836700bc0d98066978b0d1c5a641b9806e06e2135c13102ba061a0f7c04309f215c40298055062e09ac0f74b95972a2c125e1c16f0a6b14d41d845838652102229ac5830a692f0601a8a82977f0de406e4bbd89020f725a6c40f0812125c5a64bbb82f606ec1084bb989da14125dbc10500f1022e045823c828304bc0a04a4d949a019a5daca51175d16f60cb83350b792ece046825a9763001456e4a6d805a29b25d6c02b14dd29d653a814094db2eb45364b1196220ff25d7c049066a01e22bdc5730af52afe016830d00a60d2455f4bad89f20ebc2b3830e9757095408d4ba9821a0ce402483550732164c5d3c51516c52e961f185509747075c0c24ba187c6061a5cfc0dd16b6036a538c33b14e12e7607a806e88f3099423c4b9b83ba296a5ccc25503d514e629c830e96ff2dfc3804b97801a15b41874b9585ba03725c9c1c115052e462bf85748a5714ac0914b8f875e29925c6c0c106bd29961f08a6497170dc419b84f29713038c1b881090732162c2c6851b0ae6034c002831495fb020c57e8a86970f2d4c0354b85869e2d3a57ec2e115f92e0e0788b81811e0372537c15700860cc41aa8a6e96ff044c5bec32f01ba128c1454b0389f2140c5814b7b8ada068c285806696f3090408b4b7782120dc40694b7587d2061a577c11315dd2d760478b5d16092dce06e81130ab92d7606e811316b907be0ad81ef09a12dc60dd815096df00f456f4b6d8032054a5b5cae702ad2da6527807c96cf2abc2894b6589ee29445b1c339021a01e25b0c049066a0414071807914a601925afc4bb06a20e325aec55d07192d6e16e855c96b303245834b5796a60192236c1a700cd09ce236827288eb028c23a80a496ab019c5a9c5c5061d2d46287850300cd2d3e1f88b4d87de11525a5c31703aa0f042144b4986aa0c52585c3e9025e2c2a5a3c50b0b092d161bb845507e20cba5a1c3a9061d2d062a8858a96630ce4598427384e61232056c091068d029e0568011014d2cfe0ca8066967b063c033440388060cba59dc59f0b060ec259cc40715cb12ec25a837715ca115259bc03902a2007c0524b3585b6157252ac3ed14a92cce0d38a6d15ce18b2598c10f00f12cbe0cd862d0a02294430445a98a1214042788a510b512cb6287850300d12cae25484069653140403544a186c60c6216fc2df0942133a21fc3b10b1210fa304c33b0c112c9e52e81868a5f14bc282806a961f0cec5874b25860a010c006856d06192c8e18a830d164315bc2b24b1f8776102258ec3991637163c2ba4b198ade)) (q (ReplayFast.packedGroup 6 0xdc4279421b84662ba400980c517d908661b8810901a9061610e821f0589050e111821f01b902ee05d80b517c10036006821b0ec208ec10d805b031e003410b8219042a00c40a180670ed614240e2853109e21d8c5b28a19031606140fd83a907be07e420382bd05821bd211dc21b00b600343b481bf0ed610ec10d800d0ed2016c0dd8763037e1dac0c7821704320854018806b047614241d484f10ab6062c15283df16550c7e1d48b388437016c0c7821b042e0864018830500ce142428084f109d600ec29a8a86828700c418f405b80b6050c2ac83a90a5d15662ac814380b608e40a1867107be30420a1c4c10752050c1dd87aa82871e2c3588219042a00c44fb8349062215ac298819b02851d6604780ef0eb11df60478759807208cc055452f80620c3c2b6850b0a5d1ac658f877c8a5f14bc033468d8692029a338c217043200c40ca87b3167d156602d8217043200c420483df0f9614be0ca819f0f7510f602f8aab01e2301218fc1ab0eb21564033423b806214ba02dc05b001a08ec3b5831f08120ea4473843b81d21d8218fc03107be067c5c78a1a8477016c006803104720ea41dd86b10ec508e6260840e842712145de405b80b607cc11c823b087610f410b83f9063e016c10987cd0436086401883050f5e067c033850109d600ec5438031033e019c28484f1042e086429ac1d503090c7e09b83bb02f6103c10581e30aba19c4332868d0a6a2a3a02dc21704321304608840f07be0ca41d4805b063e00ec58b47cd83ce0fb45f28b010856082c04380bf05ca05da3d7c217043200c43e687af07d2066c3e54b1f81c6239a57dc33715f52c7617c8210962f2fc45434a75806629d2585c19f18292bc60168b24957b0774585426989c609a23e0c33116391e8e19a8ba68b7b01242de4733805a2b7208cc26502311c8619a8abc8ac300a45fc453d83762c7a1d2c3a50f4513b619a8bd8874f2bc4187428987e60e9a0c6c487051100362b08031060a086c10c800d031e06fc033853d0a0200f4275400d8ac200c4182818d098214f401e84ed14f6003229ec7330e41016e018853d09e215a4284831100b62f2a0c6c7c107da003419483df0ac213040188217043207740c6853d09e215a42848bcb01c22c5c1c6405b81c2016a525c23300251f761f4818a89db0cec0ee84ec8d63086410a86b0863f00c4182821b043213ac18f856501c2016c18847c18ac21cae0df8c108d63066c52545c18d5e1a7c27186b08ac31cac2b087330f8114de29b85c08f97019c3d9ca5d031513b610d821909da144403d47818a120fa45fe472b8f9615843c081bb0e551e063e580310fba1ecc1dd819f171e1e023d9c031060a086c10c8b3d0e311cae01883050436086439587b3007a06c460b4b3d807a13ac280819f00cd29f613983dc8fbb00c40d887dd00ce0ea428484f10f011f7601881b10fba019a2b0c031060a086c10c804909d6140459e87cb00620c1410d8219009213b429e84eb0aca15841ef8a1b842e08640cf818a8ac300c42b047cb8f96286c0c7821900620c1410d8a7c943700c43e583050436086402484ed0a7a1e041d48a1a8f03085c10c840914e60f7c3c0800c957f02d408d4a1b860a086c10c8049172d1fc61d484088e6700c43998a5d167d1f9e26089f68fbb14242988a188f47128c1fb478183ba06322a0c19b0a811d660d58a1a8c4f00e455f431f843608640188bb91795060e3138426801b1f74182831f0eb200c410d8219001a2f2c28087e709d5003618f87590fba00c4182821b04321f9c2768511001a040403c83390fe100363d18781063e1d643ee8031060a086c10c87e709d6140403384ed0a2200340708b0506da1fc419c8585030601ea3d1c31f0eb2038c3d147e780921f9a297c1b10a5e28625d1c03917f5286610c8215005e050a399c19514310c7e5e0831f15121d6218fc733007a063c3168029031e086c10b82190a12140427884eb063e062a555c0f115552e3e278845896cb086410a802f027d286e10b821501d2286a53ec049182d286e17582a09433085c10c8ba2942b010c5f34a0f83522e3a4fbc37901ee0e3243cc35506620e62044c08910f1278e13f848c937700c459f497794ce0c52044c089137524f60d18a94812f025c01248eb87020cba3e8c34915291f3e01e8b62811302245b28a188113022454488eb032a066c4fb87cf13c502263e889e3141e00b454488eb00ce141427d850114a21424278808907d21824097893d030e0754543803b15b91f46507802d151223ac033850509f6142427880890f9e27dc535800715b91f3e1dd81bb02f6004c5dd820b05aa29f2044ca1b141e2a24475802d0fa21f3c5b28a1907da28542b6850b00ca019c071818f12ee29ec25a808900c20de45bfc32f15770c2455d4a1596ca28641f68a0f151223ac016830f075210240c78a1496cb2a244758a0f005a068c50ac0670a0a13ec0ab8a1481eb15b427f815680df00f45b28adc802303d41bc805d00de004400a8b7e983310a421682e507ea29225a4c043096529d653a830e96870ce403c4b3586922bfa2b0cb4308110cfe19f8358856f0adc59a41199832046423c44b386622d22258c49109651166284806685eb08cc0aa426984d2116414a849105ea15842584c1988b608aa2aac27914d10a162aa828496d3) (ReplayFast.packedGroup 6 0x292c35888430c4620aa0b9c055009605ec5c1884301ce20ac0a2c6b115560b742ae87d10795012e0b980310346012c29f856d0a1601ac070853f0ad614c41d78b65010e2a1c00b800f009a0512136c2f915dd012e02a817303460c64018829b010e2a1c42b8101007609b403585010a0a15bc2be8569061e0ffc1d587190e3a012c42c43ff8ade215c199831506aa2162136ca87009a006c00b80870e361c7c02f80e101c620b4089817704d90a6e02a83e302e600c40ea81e710ba0a6c03585090b56217c2178afb10b10a6e02a81d50632038c1ff428582ee082a0b9c05503e600c40d1831907c61db41d7853f025e1ecc200856b0ada298c53b84f10a1605641308bcf00d605cc167829b0922038c14285328edb015418c81a300622064033850114a2215c0248b6310b10ffe1f1803109de019c41685090d6213c4559431980aa2fea15cc04f041e0b5c0a541038426040a0f0ca69091a11ac1c640bb83c607840bd821300be00e40a5808301760e240788117011a02d4012846f148e29f20a5c039143200640268ac2817705ec01c8a191496078c109805f010202ec57e811704620de40478ae916f902ee01c817b048a023405d8025046609cc52382fd07ba052c108426d8416083c16b811706f20cbc06e84a305560a2a0a2c26d02ca0ac456b814484db082c1078acb014611d413682b884370be410741ef95561ac45ad83ca82072e3c0a940558206068c0f78ad3075205ec01880670a0a13ec54a83490072086c5e98ad30752084c54a8349010a00c4033850509f614042b7805507fd02160f380851602021c1078017009a2b2c16b8b8f0151015654a803100ce141427d85010ade14241ad8ad3075213bc18c805487ff272c5a48bb88633299c1ff89b28207068c0f7831915a60ea401880670a0a13ec54a834903e6086c01880670a0a13ec28085190a1213c427780c902ae2b7455280070ede1db449b8ba1179e040c2c0c2810d62244218ccad3075200c4033850509f62a541a4821b0a0215bc28485810a060c1460a8aa506ce0d8c2d989b307c627344e384af06312c2e585895a982b247c5a4892083df068c0f78c1517a700c4033850509f614242788add000e00ec5e98ba0982b00c403385010ade13bc4cc8b49133507be01881a300ce07bc28284fb16b200c4033850509f613bc60a41ef8a02294427781f3122e18240f78998971f08745c74c1582ae24a25fcc3a9061e15b427f8732960f00c4525823317460ea400f830f17c215b406284ff160d16560648aa882072fe414182d102062f3c00381310b29086e0db821a9827292c358834f06a20ed4602c28708a92ff6160856f0a01048e06480e3024616740324b839706292a5fdc4ef107d058e027816297f3039c5f8c283179e002406842a7895e0bbc1534bed8ade0c5a5f3c37101ce145a1ffc4af07fd2f661d78400949b29341fe4bd180a60192554c03d15512f36241842c8f5713e42878bd083df00c40f744e98062169a1ffc42f07fd0e4e21787aa83df0cd40f7431994a200f419c831900f213cc173839309d12d561d48b54949706dc52541df834618b2029c33b007a14042828a5109f601e403d81df00a529360188a4c977b0cec5c0c1dd0b5316a40334ad980ce142428084f114a22b62594c5110ae61c8256ccb8100f5077e05782d103be1652311c28301ce2bac5944319807a13e428786230b7e05946094055869200c44d089cd008607a4029816506c6015418c827315b11da607181090ed11d8e119876296bb03c41bc8b5c92ef010c4bb4bb9911e055c4e843cb81e20f2a5d3c1d51625299e160804314cd2e6619b8398972f06bc5694a5d94ba2f3a025c33100950abe16982af0ab92a5e198823a87cf038c54b83e6804b0c2c09a802487cf038c5bb43e587ca0f9a5c7c26d04b52e0e1d48ad29703001c5d04b7585062f1a5b9c231014d2d960ea87b2967b09e41ee4b3b85aa07aa2d1c2810d61100618785a308012cae0808aaa964b1a6435582d909a501560298055018a05942374b1f89460a3258bc10906e20e6a10cc0e5031b0a0c10c40b9831a02ac052827101712c360b58ace960b05940a945a585da16921ffc3e107fd2b16562815295d3008c0a94ac5803e02aa0aac0ab003e0552076c0ed17010f1e1cf8b3b078d2ad629f87010ad52a3e1b88b41073109461288b9894c70ebc53a4a1b8a762e820d4c033075e06a41d34a19843a08840a9436f84460874054404b90f20d541b7804a941f093c08b404b86260c54000804b061e0c34245846106962c324f0caab11491f361a8845481df03bc06e47cb86aa0e623ddc0b504b509ae586826a8f6714fc2b584f107c6067458947af95de2aaa3d5c3e1074d1e2e16d81ea8f0308cc07f476b81ca2b12380c3af028306a41ad83e30282065c531414189e214c40a081fb162516960d68435095e16941ff4093816a024c380476985e2049a1e5c3790719058e1e581628ec307640cb8760873304241b883988ec7023c0778be08ec310ec55a8a0e8deb03a4093443d86f210f2358c379170505e60f1808705ae0832009c1790462004a04ac14301ba02545a746718652102a2e2c04f15f9156603585c5061914d601880e705061e04035452f8336067c4f044eb837e08e221dc12f16e90b061998bcc857b023c5b98b048477))) (q (q (ReplayFast.packedGroup 6 0x45a153c4b918190a9606f80db055a0ad410842a38986110c1fb4155846600e40aa40d581a203540048321031508f615f80a8831b0cd45544155861e0c341d4834902a905761d4840e826700142594121833e0a9203cc19f0111016e207840914e6084410583ef0aaa291c1ee404580b600c45aa805b00f204840c6800d09d604cc018830500ce2a5428485010a0a141c2788a510a3215bc2b48aaf061e118411e833509da16cc5d78a5b08fa0e7c0ae833d05a20a9c02284f30836122c2cf83eb0b0d011619e839110e6212441b8363008908f61518871106a08f442342a785461c8443980e7106d0a8e43880e71069063603c812100b600c4552862d0a02141454a84fb0ad20c3c528856f05460ea409984eb00622f8c15c81bb03190a8e01882a2831b0ea415383ed080e12a437f80c91366063409e8998857315bc528803114e60a8c153c0c90c12272a151c33512ed08f61418105047a16d4068426b969a02441d5423d86360c7456a413b825e14d2099c6b115560b74275828b0aba0fc4203412180f200c402d80670a0a15a418783a90a0e2abc284855b09e213ac0908133103a03a411e813b104e0fb420384a910520bbc09382a302020a0c5558814847b04b40978819007205ec5b8413b8a6a09ac3ee41338062019c2828569061e0ea427584fb0a12156c2788add02ae2b3c003893701d204cc4a483ed14aa101c49484a90ca60bbc4a541338a6a16043ee412180b600c403385010ade305440b410386520e32042c3e9010901e602d810300b6012c412803100ce141427d80791245040e081804b109622343d188868207012c0188aa50c5a140454a856f01920d8c2d989c880f3055c4a3407796de019202dc19f00f201dc02d818f0062040c0908013807205ec1dd8bf50a7a004c52a815107de04cc53483cd07b90486152803d00622fe40c78a730a5e0cec06481dd154d040e40e893914de24da03cc07700b6012c49d8875006200f457180e312ea2aac08080c9142e0ce4554407780b6063c03b817b0206048415c8078824305ec09d410380ee05ec025823d00b601dc0bd81210096040a03bc05b031e01dc17482a7057a01e603c80e1031e08e4260872b07720614338838d069e2d3c0cd871e857b016c15cc031031e00f415e42a785d204ee15c818f00f3239c1d4823880ef016c0c7804b00f204ec01c823300ee2e8c525801f07460ea41de88e701c2038c58380ab10721cc41a78c050d6104ee025823d0096016c03c8103807a00c409d810301c62b8a09dcaab0202066c01880c915520ce44f64103807a2b7427b8a5116c6261a03cc04b0062209403c88e700ca0ea42828a4b09f624b409d8ace80b7016c081817b054d040e02d818f009600c40f98843123626dc3c88793020603844738b0300ca0ea409d805314e626e2081c04b00b626dc48d87930f22063c01882a7026e0eec53989b90676077455387ab018a159c0814225866a0ce4508405b844a0c6419680e1087a05ec02d443d85d2016e473818f00b607cc1d48a73033600c441f878717a2267a196c319031e08e4260872b07760ecc1dc81850ce20cb4193838d069e2d141ffc19b0f110c66112804b063203844258b0311ce05941d4813b1496267218cc22500960ffc0bd831887ff063c025884b160e0c621d5c583178908960258923031e08e41dd822486e70acc055431983362672174c3bb149501e63b9877101c2038c48a807918261df215ecbf904710ae60c780e303361d9c3b2890d0472130439583b9170a27da153c19b13290a960cd885285371304206423d8336216a112c19b122d04860258079833624b2023c33b06e2043c5ea4045808a04141b9812100f2161c17480470479084e16c842a831b1ac45854103861e0c341d48349166d02ee1a48b5c810b00c45de4077843a08840a64055809a0b5c081404b844a015402580770346063401c817b00620a6c03585050ad20c3c18683a90692084c04280bb010e0ae4543429b81c603a441887d116b90516187830d07520d240a24225809605ec0d18b82831b015403b884710920d54198884f009605ec18281a31706210c2578be710560de40788aab087a0af4088835f0c2905ce52d841709d9051601c81b7046603f40aa4077834605cc025817b00aa00c40a2806b0a12140428284f10ab6294428c856f0ad20c3c18683a90692292c14d818d00ee0a9c0ee82250d620a9441a804916c620da152c10517e1089601c82810b762f3c003812d16c6054c11282a509520f2c146888f094610aa153c3e30312188c2d4828106721ac441b407780ee077443b82a7085a16ec358887116c220c2153c3c109da21c20c6c039103a0a9c3588815031a208a153c81d05022f3c0968153044a0a9c414429b82f6292c0ea80770536296c1f181890c460a04358883485370f8c0c4862304d70a04358881480ef20741f1818917420a0400386b100ee04144184145809605ec02a80e901c62e0c0a2883082e7068c02a881702e6015418c803100d614142b4830f07560eb41d4830d0a0215bc28484f107c61c54388804b02f60c1452588430536077442683ff085a16ec358884710560cd4276834b0a2e0dcc13543ff878213b4423429b83120a0414d4319806201ac2828569061e0ea428484f107c6012c02a81d503120a040bd80310537) (ReplayFast.packedGroup 6 0x25840cd895901160594063820b00b607541d482bc818f20ac05c8953088a242c0cd895912b6010c02f802b038225843bd877712c6257421e84b306da15bc15c8a7e811720ac05c8953033604bc4ac895b008607044b083e900561dd43bc8a75075204fc27c857100ae0c5c16080cb018e0f141a9836308b22bc4278808b16260b3c18c413f825e066c281852d0a7601ac09f8319052e13ac4ab4445905602e44a981c1165e25820e0c42b12b2011445081c100e60e2c53d426b9512228205cc1bb07761dec3bb8535081e11141c3838b007202e41354455832a194c59f4163896e1152009c1bb002501560f3816302f62c04043820f001e006402a46b3842a0b34530836e8b0b08cc01c8ac488d70b843dd436f88be0a7c11540c388d6278a05ec0c301790d762c4854a85a3000c035422383262f1a10fc22306ba05341258249047e093410f80cd06de2a243ab874101921ac4168858505061d240df81848b0b08fc124824d04960b443a0821f022e1d4408486b286df088c54487048447088c007836f01060924126821f0d62045a1b7c0450299088e11f824d043a088c1b780cd01450dbe11f824d071203341b7445387d20ccc2c2435d95120534025874b0e821c142268447049208fc229824d091a1d7452480cd06ba1d4406483550da21b3c391c4db0d991a1e0cd80848b030774017819b0b511576080858084cb0434326422194a61a1a0e1c0e3020a19320a6c7230f1a24b43d6814d0f9201c43a287bf043e1ac43bf80e3153a141427d87c303d2239c0b28264829b1e343e1814d0e8a0d043e3414d847e09340a683db019a24a42ae414d925a1eb401b87bf005a088410e814d1432063c0e183a90f7a0f8c20084af068524e62178342925b1f0c391802b0e461e3453787c692531134124823f070e0d0c5248301039116b62d6862c8d2707ac043461589920d54352426587521852116c26504591a2634482930d25246e1f18af2922f065c0d188d4922b040c608490d85b20c023d0c1970f4117160ca87a084af095c2e2440d864e1032472c861032e1c0a46fc7030326236a469ca890ea9188e0cf862291930b5c08b48c79286011444f48c581d2039c4ac45c186760f842e0487983422382439c04f0105027e04f81ab036a281204fc8d9035a23fa04bc09f012d21864d1887310c121d60188b5116c521ce4398a8911a521ce4f983410021060e0c18a568afb00b45a9862c88570fb40f3857d079e021c2158a59080d127624e84cc90db017c53c4857810601341af48278e422c8429f47dd87860f140a74133866204ca3e8c03317b11eae1e7842c8687281c1a18a0288f3038c23c45b78caa0ab223cc5b70a022a7222dc10901c616c454e434386862a2446f4343935e21b41a0c02914dd03761a1834101b908b622d822d08f11e8654888c48df3090c12a80cc80b3032402c4175833e1be20b1c17502c51e7e1838a968f2706dc5f54269859209a23c8c08f17291df60308b7c8ee71274197477181422da40434703941a1c0c43a471986e210f2381c02d142626dc53780108df3068c0ca89f48a5700ac5fb43b3876614aa142cb01009a079c0bc8284844b109c0c18ac881770bc40444011936a2a244728a0b10e600444b980e31796141427d803102ae2842008c2251272282c00888e5006228444da887300862b7427c856701762bfa112c873044a282c4da802d01922cac55446f78052068c55245c183462e02288c273014512d637f81ea8393170425a86f703921c6225ac4db09be135c37c41c989ce1374271870281f303e40e4437d896a1442077c37d01dd1dbe2598b1b10f11db61b989f68ecf0d241e5476585de04aa39fc1af03ae2b62029c50114a22c3c0294557805201aa150c28315d6155c150473d820a2eba1b9c0fd011e0dcc358471d84f211a424642f580720bd205bc0b5016e020a38cc4d50d391c5650d850e8e23068c04246ff950e0b84041468b81ce06ac0354687807a2d0a338c46b091907f6334866703fa198a253c2d905a6129a329c00314d51856110821d0072054a2f6c195010917460b58a848b770d542e845b585d6173a2c9c2eb0bd9161e343868b05321a720c2c0fd03090366124824d043e088c08d80d88b07067c0424581976a14020c2c4c1030915f60f383ed085115ee08483710f81050e07b81428abb00d41b7454181fa0b0a0a1c379028514e60528271015514d65a684bb081d14ae1dc8b4480b314ac02c40ef811e0a1c07743e781c6002e1b883e7066e01940058b468a6303f41c6452f8772277a290c02f10a9145e0cc8b12803f00e40db817b0466007a25cc02916d62bda00fc0ab003e2e8a174c17b05d103d61d480f5061d12d627d87328877105c21d4491895227da245cb6b0ac110f619983551692132420dc5750b1e0e5a1f5c19907d50fde0cd843a87e3023c07743eb85060c620dec57b169103ce0de80f300e50ef621784c90db10a6e5a7829a87470ccc264835507390e6601788c687230fa40978540865b14842c9431d833a068c464431b83aa10ea18cc12f0fb90c360df8b1c82670d54084839906e203942c5858d0a3615cc09980d285bb06845f840d18ac60342168c73f0e7a096a15fc4c90df90af6019853908750ae625a84bb080a2dfa15ac79f0f42096a0aec0310ace057418742ad816a)) (q (ReplayFast.packedGroup 6 0x18ac26a8628840f245c5ff89fc83230c740c841b1864e0b54109419191e2066c4f341739802068c43c40a9802a008405440f589c6175a063c483092a2aea062c25f06dd02e6193832504f2129c17e4023804618a431284e30c05029605284df09ca18c2052c62b09b218a2011c0230c161384303402389ce1394317401d8036175c27085d880370c9c54480a501ea006c3f087e311ea28ac00e853d13d214d404481b10b990076544801b11ea271407a8a2b0fc61f84052832704d6081a00dc0f5018e029401180c5003a22544eb801b0686081c59989ef05ea0f645d1401b818a03d400e87fb0ff20294185801b008a2a1c14285d502e6020a00ec0c500620294193840907522d4c062801d06860c9c05284090776102c018846d00ce1edc3dc80b9096d00760f9821f064e029420483bb0752102c0628031061600741e7830f008a15ac57c84f1052e064439d8ae4852f006c4d089d9150e066c18d4191818a00c419380a508120ea4187856d09fe055c0634173948e28fc050859081eb05cc06380f5138a12e444140f582e6012c07a417381ea02945448023002a23d40b983a9075e2bb44684173951223d4409802d061e15b427f8a8911ea031c409802d02ae230a07ac0c71512064447a88c3102600b407a8a890322031c1a1881311ea29b44688197014a008c54488c305ea05ca0c8c343035e02942e640c7951223f45118031014a0c9c063834303222d5c282856900960c3c3f88a3683232a2447e8191034628da0c8c0c706861fb454488fd0fd60c9c0c8853d017227ac0d88088818f1fb44e68a8911fa1fac0f98207018e069c0d789eb052e28da063c9cd151223f40f982070fda1fac052832706160c2418f8a37018e102218fca8911fa288c4e681f3040e0294011831f07520ebc17a89ea863f2a2447e8ad3144506460528190830f0cd40c342dd8a3614ec16e42bd85060352103c4b702e70d0c052808905fe164a052c0a5018b0c241ac8a8911fa16ec48140a5831e081c5ab85050ad22cd41038031031e2d5c28284fb063e00540108173014a03145b6832506160c2439d873905790c7e3f687eb031e081c0b9832506160c2454a8349057b0a9c298420782e6081c54488f5138a288c0c78ae11105081e54488f50fc627143f080e3040e260455d852d06a227da103ca8911ea271419380e101c611c44c04173831e02242a785b502e6122c4e241738b6a16640b9818f0062022415e80e900d614142b48aff06920c3c1d4830b09da291c1038a89064e008c00a802107ba09cc0a981d1080e0d1405442bd8b3205cc2da830b09da012c0f9821f03aa063c193801d0f5227644eb81bb13420c7c15e417380362a1c27685b50baa153c044818f0b7e27144418943145a15842808a510ade05ca2dfc5b5008a1662276c5d30b6a16642a78089031e2a2400d85bf150e13b22e1c04910e913b6463804509da271444185710a0615822dfc5990ba616d42a78a8903aa079c4638045066a13b444185c30b7d174e2da85990a9e2a2419383c115f210a40ea8045118e27144418335019217160148aa68b6b2a242cc85d50616006c40985b5113e2a1c0418b01148e02842c889088b6b153c2ea85c509ee16d22e2ca89064e29442b78b4b02e624222daca8911862d6447a459981122a241a182ff0b32175417f83430a9e02240c785b5138a2d5c28284fb0b9e08040f4884e8917220c014848a8b3316d4461454f8baa2734044854f05fe16d41a1454f8616006c2a78a8701062c0452380a1147216462e984150bb5153e5118a89008a23f22a4c3bb03950a5e1dd829689430f1c2504535864e06fc135452d86160c243f087e3054d14361228a9a86d32e441b444bd87020e2c5cf44b7811206ac1a144598cf219840fd866c888b087c3ca439b85ce08040fe42d7832e22d201bc03713550b3616b82d5010d02be05782cd0a9d0d76115835d148908be2a4822e82732d041cd411982720462213c3ed084d0d3e1a7835115b5061e0d781d70e7e0f8c0018001030e293c2cc440d8f4217142c888ce878b0684472432b857221b2081c38d02060c941954375887a0222188c50908d9022e0e2840e803f1c3c38680e100b603a4418808b003e20e40e280b389820f1200fc0b3106600c45cb882f003e0d245bd831081670244419870f0e1a0ea4059834906a208f449e8838853704b4582423d838a0a6a059c3a9046600e43c080ab0b0a02cc158408b906220cc387870d105a0dd411e83af10721304203808b020508f611e883286eb20b44198831075208f6018830f0ada142c1ba870f0e1a012c41c81bf0e56022c11e43c59822022c48a437588da20ba195c2b9080d05760c7815c859f0914120811a847b130448a40a5847a029215cc37506560eca14bc0b9038a1032135c0b90815070626b860283230c9c20540b9896e12f455d402b82d600ac05c416383362af209fc03109823044203818f16a901b6078837915561e4408d4037831e065445f8191133a00dc03640f981ee2efa048c091007203f4119834f0155031e1dc81630815022e1948b5f1709016e063805b12aa06540cb81931142022c4af40cb8dfe045a063c95915122284415802d00ce256c280856f1692257205cc03d17c61434538408b81f2255a02dc05b12be2564025826a80b709ac05c89530382) (ReplayFast.packedGroup 6 0x15d42c788c3008e0e8c595805a804b018401241f58bda205a0c5c0e3003d03560fa80d507ca1544210841f09260e7c21f40d588f611f421140d186f203c410940078506041406a850f176e001c00280d103150e36073801e86df21840d180e913550da60cd812f164e2d5a1aec3710edd0a4e35f86c305261b0203dc71500f50b760728105176e0b742874191832218b21accb4906aa0da21a2c255141d0cbe1f485808517128c19741858516128c0c240d38a4e14a428d84fb1762034a19ec30707c60582197c4a502950c4654f850115e905061d7814106210cae1768308864f0d5415f432583b60cec1f48195027a16a4287832480df00b4037424b81c623144b84025811e009407741cb86f203dc0e58aaa824f00c408681ab05d603a40338507155e049a0e5c791157e1d8a0dec33906e203940e5876a82c30cc40de4051849a092c0288160864b0004538431f95022e9a18ecb8d10ad0c6e0648642861710cc178830983b2065409e8aac857b067c15e43038ed2167454e42f996561bd217bc2190ac60faa17ac49d099a127c0a542d9837e02ca110c58f0739086e110862c83fb0fbc1e641f983fa07e41cd82d883f31a640fc8682830b086c1818061029503be0a180ee81670614059426b877609aa12bc24b04ad0bce1fc83c4816703f405942e587f21e8212bc25504ad0b660fd867e85ab0b544a089bf020a25ea16ac09b123a042448742bb85760b5427284e70d590b5634d84e10d3907de22c81f70cd207d434142cb8d4e1aac26a86a88233135c08c41f783fe07dc33142958d321a3c14a86a8852f0a5c16584e709be1aba169c3670ce90b2e35384dd0d550a360e4828d01110aee35486a709c61a62134c66b0cca09a433342b98d221ab414a869a853f0b9408742998062156214bc6990d36136c34f428d8b0e1a2414a829f0d09086e252828a82bb057431640cb8196020a0e5c5270a4a146c5288bda82a70aec32b41358396103a05ec1bf05f2083203fc5790a2a01fa057c7fd008a207a04dc10d015d0126024809a813b02f41af409b96522cc204bc1350072017c011802502a6025c04d809d043509ae0e28a72818b06540624261832a21a212fc4b5150d022e260808a845f0d445c2422b95562b0435840ef81221d6407787cc84472c64160421b96e62eca06ac51b0a760352051c3ed17ca028a10ac0bb06860bbc4304213811e1e440ac40bb85d602ea0f2c1e50416083c17b81d0802b005420141c1802a23aa05ec015017906c600a8be8812f005404b4193802a21b20c1c015076505be00a8b448133005404c4161802a18120adc015092d056600a877c829700541974149838a2fd209ec5030a76115205cc0b90446168c02d40fb810e0134172811681db129414640bf82fe086a051c01507da21b405182b90792101c0c18426816b12145e640a3802a0fb402f832b167100d607d8bc100ba0de400a808f006a03b406d879102360b3c05a80bf08ea0524051413b87120e1c163411d8fce07ba087c01515921dcc52440f581c62cb439e40c782c21e2a00dc2830b79005600d80f5002a173c2ea810f09ce175c23382f5018d043e00d80f50b9e175426f85da81eb005424c801b002a176c2ea84db0aaa175a062c19f10c1030e0188b86802b00542ec40b983262dd2058c30708a502a619887ca814b00c4187401589520052029c02900a502560188a7e8047013c0a54021833e04ea00ec3290129005600a801b09c2175200ac015003a189200ac02304f2120400a830b004202e417e8249049e0b6416981b1157609cc2fb85fb079a115c234829907b60292010c02304f20054193832500420a441ed83d107aa09cc24684570882029416c890d0636133c2148209054a0a3c07e82c4814b18ac2f586210c3617dc1fd8261027a0d72011c023014a02a42f8845f0036180c1ed83d507a217942fe85ff04c204f40ad83fb073e2f0c21983c6815f043c02d40a984e6008e011801a802b005400d84c50426136c26b862e802b006c0578015016209cc06185f508ca02a2061c01b002a02c422e80af01531c741ed83d1015102c630784d70c1902a600d80a90c3218a42fa85e90c3e098409e841509a208bc2cf40a988f6135c24785f30c2e179c30e821504c204f41cf80a91486184c19e84f50a8e165c11584af076102a61a480a8815f029400d81c10c150296052801b05ce008a052c3d5014a006c30c8629002a183c23083db07a217a4139861f04ce08040ad85f5073e04f40b78bc3052e14ca00ac0150042030c338838915410296057831d01ea02c408e801b09ca0c2c052860d0c2e0b54212845d0c2618741ed847f067a0e7c2f382730be6085409e80c50a8e152c27a858909560ec208ec01b09ca11a44f1860d0bba0b5412f40af81ea006c05780a501420f4460c40b1871209aa057c0f5003613941858309014a17bc2f182d50596184c23f80b1063e185c1eb84690bce278c549826702b207e42ee85f9023a085c14a80af05e50c7e00d84e507b6179c139826702b217cc09e86b2863b006c173802301c20054010831d018609cc055431d81c20054010851086370b9452442b388e6126c15984c285eb08fc53440f581ea006a16ac30906b10a5e2af842f09a109ae00d8325002a00842f0838d09c6177c061851084bf0d8c30942138c4a)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c0a580850b92011416a4085810a0df205dc07f00ea076c0228084816703a4008409f94f61524203407f80ea03c406c800700da0964028407d800200c403d87a30b2a223a03dc001111201bc518405186f201840a5822f023900d61f6802b80c20de40a54007951201440158007006a01ec074819500d2141c557802b05d6014403e80070002006c37a407d80a200ac003803500f603a4175819500d2141c55782f880f70654000831b10ed01460158035000e000440888e905d62404064810d0f9e2d9c09440359516001c0158075006a0454000801b01fa1934028807d038601ec4c8407d921201ee21a865e80a32414071898c806b00ac0f98075155600d41678a5e806b001c01581f300ea07b407e83790f222aac0e5806d157e0b3c20681cd0182078401a8051023e075c36f40518dca0d94374403583e601d40f681d70d69006e082810d1311001e015812d00a2004403d800700ea00d400d80c9144a28bc05981dc8037006c5ac807d09ee04145288983066a166a00dc97b0036287203ec0c916b200b427e8aa9155e0cd43b5898280f700ac096805100220bac0f9809f000e03440158075022a01ec18d83b280f707cc32e82fb00fd0146003802b019204b408687cf0a262abc05d8128800f001c03a805100f6223443e8859006a20dc442873d153214fa03dc051025a00ac03a810d00f61c0c0de8035107101ee086800700a204b4015807500f606f401a88351066209c4164051800e04b401581f3034a074c028880d111a21f4277885880a301d4086865b01a20452003c12d000e1c0c0158051111a21fc603810d037a0572028c12d000e1c0c015888d10fe049c4074007825a00ac0288c07032e0f8c0eb807d0022221441b8335000d01f6086833900fa143c28d807b04321e8c41a407b8f4621c2028c02b025a00e40d681f300ea073c2e580510236045403d865b030e043444241ad834606b4403418d838606320eec15d12f904b6545812c831b007c1328836825b00ac03a80fd028604540ed8085025a06320edc075022a0b54326837d01c620cc0c8c979068225ea096c085035e00c418d812d021a11e400f864c831b01d40a180fd00ea04540e1815d930e01bc41c41438286046a0acc543040502ce0168105031900ae54480b30056054600088f300022404037881081672a24059407b93ba1ffc403807b101502ce059821f005601d408d808587660214064802d00de2aa419a88f6823701841bc80f1011e2aac358879102b2046c1438abf04b20d3c05382b30795042e0d084af080102ce54480b281eb0d5402340b380560df2042c80d10161ffc1b88ba880ff0324319407b866a0b7201ec091054d00ae015803d14021e8c502403d80ea0114015887f143e0d04512402b807a0f94015886710ca068c2e1403d807a01fc03d81a301ea21ea03fc02b106501ee0718077805201da01ec061007a01ec015872906f2034407783f3029501ee000802b110100f601e885510f62aac2ae81b2807b00f40148adf00c60642029c73315ce2a72023c3150aea15fc1b5402b81921bda000c053000201d4023802b108207d442240539512014c03a807f000201ec029802b082201d44028725016621440f681dd010a063c062823901fa0edc32880ef031502ce343805280f701d403d8063076101ee03d805300ea01fe2f6807e80f72a24029802b00020dec402405380f601d403f832500a501ee03183fa80a70004431802b80f601d4059807b0002042c029802b02ba22d203dc39b0055014e029807b02170cec03a81db065e011a03dc05300ea01ec059c063008d01ee0158053000226ac01685c11169014e015803d0e6613e42b3850300de042c0008a89005a01d403f8bcb0c5a03840c7836f140a0554172402b87f6000419d807b07922692000c15100a60fec0158075008a0cec39483e9000221fc0dd80b310de03440cf80071065058e10f872682a30fec03d802a80a70fec015805300f7032419d83d6800703a42d881b480030cec0ee85c10346000c000807a80a70fec0158075008a014a096c88516c220da029c85502c604040828aab106500ae1fd8075005600e4201804502f6014c4e081bb07760ba429e815113620f7c096819f0c12077458a405387f6014c201c3fb00ea011442243fb80ea0ec20aec6090b06143c43084c102b90f9603a804486f71c444344161860e058215ec0e7057906960f981a4844b0ca411242578486095a1a3c37b068d0576281815c812f112c04b43d783ba171215fc81306aa10cc15f43c983b60cbe0ca85ac80a700a42e0402b808e0cbc1e483e500a600ac1eb89a680a7264c3c3878500a626ea1f2c997005626921e4c32f008e211434383c8865f011c19d832f008a265a1ebc19b152a18b4321836317f90f262f6899281370404555809a878f132432541b5836a01aa1d8ca8900fd042e01e810a87370cec01e83b080ff01fc023437d873623b203fc07f0ffa227444c802d14de226a085c37d161d01fe03f880b078e23da03fc9dd00fe1e8c477810b0e6501fe19d807f10190f1e03788ec878b23f45378902836306c406643b3821a0eca03fc10d0966077403f43b3820a22aa1d8c5c70e650e7e0598806800f0394003410b821613da1cdc7a311dd011e54480468427269c02489a8808f225c45d88bd0e42) (ReplayFast.packedGroup 6 0x642608a89100a06a41f68a7b080e063c01783a90316030a0d4c343060a20bc43583e910ce0dc419b84c905660d5443240c5905e0a64544880510c203141c6886302b300c403586230a1214040ea84f10a32089203ec07d038104f60ca81d9027a0562033c0310052019a0d0c02d1645063611181e8826722445448903026628f40c68343009628a20c6ca33026628f454489030052290428284fb02ae274a099c891026628cc4e987f50fe600a40ab84f900a2140c605898a82672a24481401f84b2007c417883d00be20dc41a8133150e021c01d804d0202232414f84b3041e15d41e9858f085a0e8c41d4133803e20bc41b8259106a0d5418e883d03ce2da441d811789921a9200fc0bd107207cc41e82f1086a2a243ff801f0cae03f417f8698817b096438680a3106a20ec12c883d106e0c7421984c903ad006603380191102063439380a280cf019c545802f017a20cc40480e310fe21f41b88067003222040c6811703ce2c04043887b009a23241838331041a0c440db8520822f21fc40483e310fa02f4419886317ae14043cf887a817b019c5458117017a00ba08bc067003222040c687290e4e079c12b8087017e2bba05ec86310fe20240d18067003222040c6805f0e521c9c1bc802b11060fd41f982f1086a1ac4077834f039a27dc15786e680cf00bc437887d10f604cc0688832804b10d4373401980322a244044019834200644318195031a00ac0178729022e21fc05e850900d2019c0d980e9004e2154555886f0ec608cc088802501de0ac41d08950817b045c43f801910c610c401785450032218c0ec820505e2220a04ec255009a097a00cc87b0e52063439380190106095c0d08aef02220fa454381d5020221f4208888309920d7c544835507462024060858b085e14ec43f80bd002606a200cc1b910fe220c217887d110613240c6887b0032003c208805f013a075e1aa80c08373045c0d041a990de145c42a41a1805e20cc544880901c621f4441833709922c5c2c5858d0a3615cc5bb8005096621ea05ec0bd0f2607541fb8854822f1ca4393805081b72a240eb402f909200bc42680db0992213a06dc02f109a212419b81e1108e0d5408b839d072e04041b68371010e020c02d801701be036c16d80f70309045e4248085108e0d540f0831d005e213419b858b0b1a14ec2b984b3062600ec54381d5109e030421984131082004c41f8a891626066c4004085909600bc4268849010a213a01ec4c9085e1aaa017c03d180e00ba01ec84503c22124017802b07e60b3c425803d1082065c1f18717108e0d5418e884f086a06a4378883f01de073a01ec1e103ce2a1c007802f059e212c5ce82bb100100be16781e1007a2a24017884103ce2a1c043804d022e30641e981e4805f0b3c4258a89100200f441f802f0342142457b41a1859e212c5448801007a20fc0178701108900f6422805b007a210c14182cf10960f8c0d088010372300c42080e10b4a213a0d0c2cf1096016c14181a103c20e34018862301b201ac0ea850909e208965cd82bc807b2a0c400803d0062211201ec03d059e212c54188010346016c1f187170e26213c14488451092012c4208435074e0ea4423879f0aca025457f8377044a0d2411a83d108ed00f638b8713051200f2167c1e10e26028a15dc04b10890ace5a08396847310cc2e8421b915a23fc4078907120a1c6447c40b3866202ca0e9c2e3021d072e1f68193044a07041e7840682df097c02681170d25017602e805f015f075c10d81d3005a0acc53781ca813f071404f823901220efc0b74075832e01d2000c001015d0ace000889685470004412429b8002248a14cc00110350a1e000894884cb000448742598002205211ec001122108be00089128437000444d421380022082101c001103907d6000870a83e3000449341ed800220620f0c001102d0776000891883b7000448e41d780021ff20e9c0011131072e000889c838700044a741bd800224920d6c001126d06960008934831b000440f4189800224ba0c3c00112890576000893282b7000449041518002208a0a1c001128104b6000894c825300044984127800224fa08fc001123d046e000894a822b0004414410d800224aa085c0010e11041608286b90de60d9c3764105820a1adc1b286ee820b0d8c1b086ba81db03a41cc40d98a3e1474278850705a22f3a060c61105ea1bf205dc0e9053102ce1aa841b0965027e2278443076e08f204dc2e1175607c2042c42f099201ea03fcab7031101f60ad82a280f72c9435582e70c022a3415d407786e2058203ac1d908620d6c2a284f114ca080c53583a9053501be1f18b1080c30f8c0854049963e03b40a5400787c6068c2d3400195120124003800113a2012400380011386000400380491182213403a809b0436065402289ac809301bc003807500c2016c03b80450092084c0ca89bb152a190c280836314a215bc5f785b3138d012600388470092212203bc007137e01244de406f800e018402d8007117a012445d406180ea006e030837902960fb40a180d0800f2a24000800700fe006c0a8806f00f60cd403e406f8002006c4bf8a21144e2ebc60780a8800f2a2400383ed017601bc1c580fd013d01be003807500fe021408a83ed03b6063409f806f016601da05dc07500fe045400383ed0176)) (q (ReplayFast.packedGroup 6 0x2ac200dca89015e007c094811f050e0c2c08d40098012009c00d8001008a01760ae81dd068204a2013c01b1512062405780010042076c1a081268037002400d81950002019c316850509f600040ed8157024d006e00481950062000431685010a0a15bc27d8069003601b40ab803100ba009c0c3406d82b62d2408f40698012001c0348031060a056c14d89bb032a0cdc1f084310a022a542d3823b069212a41e5805a80d3001c0048001019207cc0348aab0d6203c4036809b05be024c31c864b08321912034c03100d204b40d78a41152a1404282856f09f6299c0c34069819200c4537845b047901761178a6f0479000e00080670192000a017c1c90b72043a013c3030235007e00f8126804301140a1401f951202f200cc04503b5001e0038009951202ba003c1bd038600040148a6f050d000600f800704062a2405780010546008414c81af02a201740f78259071a0dc414180d901ae019c0048a5d0369001e00080850032007c5448021015e0a6400082a302a201740188115086a0c0c003849104b1007e03480b1005e03f4054806f004e030c000801900ce03a406d8b570a0a15a407f818b003e00bc01080c11122216421a82f102a6055207fc05d00560f2c555875907e62e3438f8347054d03a600c806901520f8c017805d004e030c0108867018220bc1e5875909521f4442840b180ba0874126823f019a03fa034c001010a017c02e81ef0092009c061818b003e01a428085070a322abc0588021151200040e780270186085417f86e3050602243b4801081630084433821910c102a60008027018600640178b570a1213c405480b1107102a6000802701860174068802b0d621d641ef82811812216a037c02701860174010800100de21a4446889303b20fa400c830516ae0da4280885b171600e4054883880df009c010800100de21ac0338b3f00de01741f1802110d60064000802700ce036c42e8039015220ec44785010f3e222206dc141004d01be1f18019060a03a4037843101b501be01380c300ba00844338337020601bc1fe83710b4220bc54080d10d621d64140831910a1040e010893881d300641828001004e019c1f1805d00420ebc074886710a200e4054882f17162f72074c019075a0ebc000802700ce030c218802f027a0c245ab800704ce0bac178850909e229ac5e38131096214dc0b840db804e030c52640a98eda0342013ca89004e000440783e300ba202c06d80a90ffe0dcc06840a99512000440783e31016203419883070151036e544880d06620c1c02e800107961ffc054c3710646163c0548084804f2a24000880f00422014013803910062ad400c40c180422e2443283031115017600c80e91512017440880db0002203c218880d10160cfc1aa881309920302076c4c90da1036e1a4802100322a2406d880481d30d2406d405d80ba0d2400c80db952a030e010800103460982058c021000221a444683031129017654480af0e0a1c1c02e837f069e0fd40d4402195120004010880f0546095c398872f005e22344438b8910721ebc05881e7017e0342058c00100420a8c443888d1512203c0178895171220e4358823706aa0c7408b889280432a240588021101902c6058802f04ae07cc0008a890032058c182804b0e0e030c0f3808710160f8c60c833106aa0a141e783d3151e015410787ff04da0742061ca8901620064025881310221324217880b063a075a05ec045015d02c65448021015d01ee145828e8043012c00c400180f600bc0008021037602f40f6871f0e36217c0d9885d10b20cdc26480c304320cb458b402180f6008400082e90e3e0b62010c07b000200840098852804301ec00080210026217a010c07b004200bc0008a8901b606cc3b881790162200c090885d10b203a426486eb0dc20bf432c8389048a09e41af81048163004c03d4021805e0b9c01082ef016202f600081bb037e214a058c02f05ce00841778001016207b442981b309821dc410883db039102c61738bba804300045dd885e8003000403d81f302c606dc39580db00be052c17a81c107060dfc203810307aa091c129873b05fa0722000c07b1512000401780b100420dc400f8019037201ec19483df01a202560cd81bf09d613041ec8095063e082a010c1b9005e01ec00c872d004202ee16c80108043066c0db888f017600841a4811d003d02c600c81b9036e00bc19483df060a02f444788850666066c05884f3012a142c26080ed002102f600c81b9036e00bc03d83df060a07cc0b181cb06620d5405e82b30e76132439b41cb9112222c19b8391099207545cd813883730fbc03d8257036e0f3418e877107be07cc0b18a890e0e20444058813101a0ccc26483550dfa1bec20b81b9072e162c29d843b0a2e063c1cf41b995121c1c1b880510ffd06de06d81b3885601ea0a9c1530d3106a602f814a818f0fb40fe40c380a2007a03dc0c31512036c03d880b0e0a028c4088771063a0afc406407b805e036c085807b0e6a1cdc4478889017b01445c4801e80f7030c06d810b00be0bd4017831d018e02f403d888a818f0c2c44840bd81860d545c486a30d4a02f420c84150d621a0406386a08217017c0e5407b899210cc03d40db805e084c08581f501b605445c4805104b103160c2811305b6021a061c0c3029a1c9402840c3818a) (ReplayFast.packedGroup 6 0x2c0401d842b00aa00f445688f906ba23fa02bca8900ae015401e821a80af00f400980570e9a23dc45488fb119622ec17b82d911c5015e01e80010086015c5a480a90af213fc03088a70e66016a030cb490aea163c1aa8371173210f446140578002010c009803d0eaa22ac48088ef119a22f41f4802d0192018427c85270ae2015c160831702ca05b40b3835306ae0f0c03e81d500fe039405d407f800222f406489030ea61d3c01e88ab01320044177819905060a84092807f044e041c256814e81331d5416c4061807a22ac3aa853b07d602ea02ac00700aa2a2403089010103079c043807d07a63062030c009000e0154544803d117a00040648133082210bc17a808100c2021c03e85b707a61b6435e841d0da90186003800900aa04cc21783e100022a24477802d11ee1d543a8803d03aa078c584807b07820264466817b07ba0ea41da839300c2063c008809101fa08cc15382c4810300240038a8900aa23bc3aa875104ae00f413983db07aa01f40f1807b013223344a88a4b01060044551806f08d60a4a03ec007007a020202aca89017a01f445d810911fa23b4182837101620f8c04c88cb00aa02a419b80b480ab001c0f387ab00a902f603e8371067a000205ac4c9027101f60038009151200f44548001114e00b4198804300b602c41fc831d01922d2407a85710912159c187853f11620ea445180a5028a015432a80b7038e01f401740b1800e02bc0f38b68815f001c01e80fb150d02a601e8001115e23042bd88fa8133001c0ce812f007a1ecc53181d502ca0206543820f010e0134464406f848a2de2036cae703bd019e19b839080bf02a44e7405d86622d241aa82210ae900f6003808500ce00040f9831d007a08fc226821f088a1f4c0668a490fae1f8406480a4807b00f400381e7010a095c05a806704b602fc142808700be2a240e88c19079e0152022c4a90ecd00f60038009007a021402f82b1019a09dc107821100562aac3588081074a0adc04c83ca807b019c269808500be01b412e806f15120d7c04d803d008a0174054c8bd009626fa02ec001019202a4025805d144d02a63a989010e9e10bc36c86cd0996131c1a9835701521b5c13983d107aa1afc36a86d308c61f72054c48906c20b2c1c386c8808b287402588f6807b026c000803d008a03240528a21009623ea052c04306620d5407a86cd09b61b4204dc001012600b404a8069008a18544e440698192026c47c80691209026e0648341078e28d204ac9cf145e28ec064864b02ae191427b841517d9024e4e08a25143e0d044784045808a2302037c13300da017c0008a8900de275c4838341146d01be0378a23009623f2037c001169215c42b3806f138a0d0447a406f809614fc468808f046203c45f0406d800e017c03384d300da021412b825b00de1f8c3fd804b15121d7a037c007010a095c02f806709a601b412d806f090e0ad43cc879d0f4a10bc193406f80de0216003804d0222020a037c00700be019c269806d04ae096c240848700ce134c02f8001019201bc04287ef0fb2012c4694085890e13243f4804306620d5439180f480df1b6436586db09c20e1c36e406d800207cc126823f043e11143ef80cd0fb61f5c3f080c90779017e033805e80d30d540764067800e078c089808680bf001c18e80130856000402f80830222019c1238483019a01a407984eb07b200ac1ef806d0e9a1d0c3aa875b0ebe0d5406480ec80db06fc108837907e20aa42608291000201b45f98797012a1e22036c48309020ffc06486470c961914324863b023218d2034c00700ce112411540678026014400081f300d1017e009800103e6019c02f8069843e1ec422287d3175a1f5a033c24700ce0bf40338481001e2e4c00b8001097a00bc099875f0f520d043f64067800e005c0df84eb07b2082c1bc80810549017e003804d04ae096c0bb800700120c340628017063a095c0158379177e031c06f838901020d1c1078183167901762178644808b270c02589d4806f191431f82010c69009e0ba82f311bd008601b81a305ad00662608148801b006402d8021008a26a402f89cf00ba00c40138133086a246c4cd80e107c6018c1d383a9152a0d24006867880bf001c3cd80a280bb01144d48133086a03f432b4045800e10ac02589ce804f001c0d18195139e10ac4d440218022007e073801b800e067c0ac4019951222f2006c0090072073c2c2823302fa051c0d880a68013017c003c01b00022a24057800700120d0400c4009951202bc01080078002001c006800900362a240578029003e13e40ab81dc8013006c208804300122a2405783f91666007c27c8571142a07a45a48169021a09ac00881ab152a15f41a684a0803f002454480af0a06159c5ab80a5031e0ea4539400d800e0004004818907da006c0158265001a2d240a1400d80122a24057801b008600a42b885790a0613fc345852b034a09ac0f840078002006c54480af000e00340a1834103b5003654480af00ba006c0048a89015e2ccc0068133021a10cc1dd808b06560042006c009151202bc00d8b33001a0ccc021830707f20d5425981a1031a15c42bb834d0696140c2b385ab0c5a02940ff80d480370024093801f02522a24057811b0062006c1f6802b027e08f40d6868b01ce0bb40d5850911ce156c1d484070952))) (q (q (ReplayFast.packedGroup 6 0x16c1a4875901a100be0008249047e093404a8447091a087402e87a7005e0e2c1c3805880bb09242268a4900ba00b411f8095088e123414b813314de1faa02ec23f049a03341248095088e123407a87950fc2032417886c70d86136c3624059819a029a02bc039046601d202ac43515a1014e15580f88017063c5e0800b032a012a005c00b009600040cb88ff020e00b453788f8809b09fc06640418486090404e40278082000a010c08f004d002e010800a8093031402440338f6606741d7812f14ea00cc1f18af303f6012e0018000808f09d404a400380062a2402c80031512011c02b80e500aa010c264805d00960404084404780062a24072805500860204057830501ea028c0268059003e044c06c80c301920cc45a4804706b202942b88489174a0d2405b8655038e0db41b8802f014202b404d83f3054e07ba001c08100a601fc04180a9018213bc0358069018e2aac01580850202035c00180e70ec603bc37c82b10742025a034c08100a6020c0718a9d0a0e2abc566808680a70204021806900da014c040802d14de034a036c06901ea2aac06b806d00a2039400f82470902025414b406d810200b4537815700da02f2034c043010203d406a809f01e2023c02880bb017e2d2427785710af201a42b384ff0c4d027e021805b0162027c05980e4816302c405f83e300b601dc05d40b381760dc426480b2816303d405140a98192020403f80f500a2031c22d8086810302c405480b501020d0400040b5951202d208bc3290a5e03ec20340cb81e60452004c00905850236016862d152a1404282856f09f625da013c017011a032a005c00b004d00860058020800f1dc4003407b801605bc0034009801201ea062c0c5000d0456005825f000d042e085800682270c74003404980120122088c00b1675043e00581348197032c0034097812e001a051c0a3000d043600582148213002c4f041078016081a081c00b0a190056004801481ff0b3400340fb8012070207ac00b029903ce0c9800681db215c00340e990e6001a073c00b10c103960058342816f02dc00340df80161e2a011c023000d036e005825081b3002c5ef40d78226001a06ac00b0f1d034e005896e809f013c00340c7801625b2061c00b11b503060058a00817f002c4d540bd8016281205dc00b135102d600588d48163002c4d240af80161d1a054c00b13f50286004814a813f002c4d6409d801607aa04dc00b1149026600582fe812b002c18040938016073a043c00b13fd020e00589a68103002c4fc407f80161f1203ec00b030101ae00589da80d3002c4c94067810e001a02fca87000d016600588d880af002c46e40558016235a026c00b1169012e1b880b28083069c330403f800e002c04e403d800e013c0af8a868077002c121824f0601007e0048007053e074c043401b80160732009c00b134a065445c400f8012027a005c01b001e26fc003801b0016004c007803d00b600041b8801f03aa021c08087c11379002e007801b00161e5c16c401f80aa0004014803d0036188c02d4013800e00f402d800b0856000400889b913660dc41ba400f800e00f400d805b001610ac00080550052007c009806f02fe021c18681d50c46003c1f489b8803f001c02a803d00b6002c0f18179010e06fc080803f003e003a009c00700aa0c1401e801b00b6004c0f984450016095c21580010076096c0268a8701060754080804106e21f044e580671331010601e801b00b6002c00080550052188c05d403f800e002c2158001064200fc3e083e913a100fe003800b08560fa44e5403b800e00f402d800b085600043ce879900fe1e92009c0130015006e0058013003600ec01f806913c900fe01e8964803700ec0008055007a006c4b4834112cd006e01d800b00aa038c02c801b0f6a02ea01dc009000e00f4005800100aa066c025805703c601ec0ea831d07f200a40f980c915ba2b3c0ab803b008200fc0b680830b6e2fcc31e86450c8206fc104821708fe18fc16485530b5e10dc21c83e905de0da4504404b800201540058029007a13e427b85030ade01ac5ab824b05b200043ec8b490fa9003e01e805b000226cc03b80108017003c02a804b00aa00f4000800b0322016a005c007001e017c080808703ce002c4df807d1385002e02a80010052038c0328b6b0015017e0408055000200a4031812300bd02061b8800100aa00a43e08123137901f600083e100ee26f4000805500520f9a034c05501c600040148371159a0424069406182ae287a007c00f00aa018c0498000801f00f40078985130e015401e80010682016a02cc05500c20002007c0810002003c3f787e50fee0dc421e87fa801f001c0f9821f001e020412b805903c6096c02680830142001c12b81f3043e003c02c81e304b601340418101016e0c74040800100aa00a404a808100aa018c00083710f8227240348a3680b3001c057803d010e16dc080808100020154014807d012a05941b887c11392038c02c40818102001a03fc37107d20582007c009000e01fc120824500aa018c01e806f0196043c42b8087002e003c0f3809b04fe09dc017838b070e14e203fc055007a00044eb898f147a0186064845a801701540008029007a25e450e8a2107c2002a02bc00700aa0004543807d00762f2202aca89000e015c0f380870202) (ReplayFast.packedGroup 5 0x8cc0008003132e010c1a4827302260412013c003026e05ac013803d04de01f200cc00100e600540088003001e0a443378019026e05ac013803d008e01f433982c7048209f433d822d09ba295c33e4019802a003c32780170cde0a4413182290a9a148c07580cf00320b1c25f8035091a19ec09d82d2806b000401a866104fa19ec1b2867700de03b201ac673000600c610086788033017413c867b06ca0d9c33b833f0ce9005e0648000802b003c31b401181920072007c00b000f001c0078a89000223d4461802d0789001e008800700022a24007801d0192042c1ed8003006e00fc0264011800e09e402e400780222a240078001003a032426080070206071c00f864b0c8e13543244007802213040e4810b000d003e01780a3001e005402580110982045400b801901fe011c088807b00a607da00cc01f039200c413980df0a81005600f80110982090c074803b068a072433887e6801f0394000800f002a0654008803516ae141427d810b00322c344f84035805e028c5164015801e00bc05189d8801f003c0ca80110982271409983050f520fa40ec802f16ae0da42848501134213c45c581c501160efc5e3805b08162d3c14087e701ee0372007c19507d2076401a800f002a04ca01ac02f00221f9c1a48051152a1f8a007c02f00221e0c4c0800f06d225aa00ac00100520fa41f34011805e028c0088273002a00d402080db091a19c406683b91512043c1ed846e806b00040018011013200c61ed81f8803b00cc45c4015870203cc1c584bb014200442408a69048609040c2801d00f5004601780a30062044c00884bb07160e041c380fb002a10141ee803d0196005c5cf83ab04a601ea008c02f0146000404c8007039204cc044811300920a54022803500c601e40868010808b02640e4808900060fe414a828d057200d4100810d04d2230c137803d00e201f201ac6970d3e1a5420a838f072a1f0451c4031806200bc0518a47079a013c02f4031890a11441f781170141004646189c513b201a44e6400d826602ec0ca8035139e10d4018800d13a21d841f0899b00d60004257862d0022015c2844031817604cc01a89cf086a0654018806300560f7c0008059008a169a01ac06d13a200d4006406d817604cc0ec806d133601d400c801080eb1e74018802f0c46014402d406d83b208e4000406b817606542744043806606540214069866e023202ec0ff0129011e07f804680b300cc0d78043952a00ce00188bd1176010c02c88c1006622fc25985710af214ec27f805d0a5622ca02ec003003202e445b4059821622fc019c8bd11760f8c01988b30662010c1aa80770342)) (q (ReplayFast.packedGroup 4 0x402580c91512002c04c810d00120384003812b0a4e14a428d84fb0e660014006805511fe03c45bb88ac801b000c00480e1026603c45bb88b08017002407e80030002002c00480e11512032447088f511de1d94292856f169223b2005c00300020024070800700c600a4005800d02e6155c28284fb00c1003607e80088017002407e8081000229042838aaf0a0a13ec01480030012038400582eb1571002e0ab8a088007000c54480130002007431685010ade26f45a489be800700040168003001203840038a8901fa00740ca8065001a14042b7800b001e26cc04c89cd01260bb4012400f8ade2d24000400b8002001c5a489c88013002400780b7019a09ec0e380010006001c005867300621982004c00f016e03341388241048e071c54480070022006c0488039002a002401080aa801300bc1a88ac7014200ac1c28008802b02dc066827b0482090c123809d022a008c03382ad00560e8407740119512001c049400f800e2a240078093003608cc0108be0801f0004001800700e6003c008863702e606540198099021a18fa008c00f0002000c0398011032a193c00b80150cde0264339829d13621a3402140158002000c0398011032a005c04c82730ce6007c33d867d09ba27141b38042801f01cc00a800f003200040088027002e) (ReplayFast.packedGroup 0 0x480fd00060004005800901c204340028bcb0a0e2abc55c40058006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17346 : (runProg 6 (evenMask 217) (s17346,get4 s17346 0) p17346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h74 h85 h102 h103 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u110 (R u104 Z2463 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2475 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2476 104) 110) 112)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have good : Claims4 f s17346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6716 u68 68) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1219,(R Z7657 u99 99),Z1219,Z1219⟩,(R Z2778 u38 38),(R Z4538 u120 120)⟩,⟨⟨Z343,(R (R Z6846 u68 68) u98 98),Z343,Z343⟩,Z1447,(R u121 (R u91 Z3029 91) 121),(R (R Z4818 u8 8) u72 72)⟩,⟨⟨Z724,(R Z7029 u111 111),Z724,Z724⟩,(R (R Z1657 u80 80) u128 128),Z3372,(R Z5870 u120 120)⟩,⟨⟨(R Z1036 u68 68),(R (R Z7361 u98 98) u128 128),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u112 (R u110 Z2358 110) 112),Z3666,Z6285⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6739 u68 68) u99 99),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7739 u98 98) u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2830,Z4708⟩,⟨⟨(R u74 Z500 74),(R Z6917 u80 80),(R u74 Z500 74),(R u74 Z500 74)⟩,Z1521,(R u121 Z3144 121),(R (R Z4878 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),(R (R Z7077 u80 80) u111 111),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u37 Z1885 37),Z3449,(R Z5981 u68 68)⟩,⟨⟨(R u21 Z1104 21),(R (R Z7410 u80 80) u128 128),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u121 Z2519 121),Z3810,(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6781 u68 68) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z1379 91),(R u121 Z2931 121),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R Z6944 u80 80),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1544,(R u110 Z3204 110),(R Z4998 u120 120)⟩,⟨⟨Z906,(R (R Z7132 u98 98) u111 111),Z906,Z906⟩,(R u121 Z2096 121),Z3525,(R Z6042 u80 80)⟩,⟨⟨Z1137,(R (R Z7450 u80 80) u98 98),Z1137,Z1137⟩,Z2594,Z3877,(R Z6457 u99 99)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z6818 u68 68),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u27 Z1396 27),(R u57 Z2954 57),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z671,(R Z6982 u98 98),Z671,Z671⟩,(R u91 Z1596 91),Z3275,Z5101⟩,⟨⟨(R u91 Z980 91),(R Z7305 u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2226 44),Z3619,(R Z6109 u80 80)⟩,⟨⟨Z1180,Z7520,Z1180,Z1180⟩,(R u37 Z2703 37),Z4184,(R (R Z6566 u98 98) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6721 u68 68) u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1229,(R (R Z7688 u98 98) u99 99),Z1229,Z1229⟩,(R (R Z2802 u102 102) u120 120),Z4546⟩,⟨⟨Z406,(R (R Z6854 u68 68) u99 99),Z406,Z406⟩,(R Z1494 u85 85),Z3052,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z728,(R Z7036 u128 128),Z728,Z728⟩,(R u101 (R u65 Z1703 65) 101),Z3378,(R Z5958 u68 68)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z7390 u111 111),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u112 (R u110 Z2368 110) 112),Z3750,(R Z6296 u80 80)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6747 u68 68) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1328 u10 10),(R (R (R Z7762 u98 98) u111 111) u128 128),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R (R Z2855 u103 103) u120 120),(R Z4716 u120 120)⟩,⟨⟨(R u74 Z509 74),(R Z6923 u99 99),(R u74 Z509 74),(R u74 Z509 74)⟩,Z1527,Z3158,(R (R (R Z4899 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z7086 u99 99),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,(R u101 Z1901 101),Z3471,(R (R Z5992 u68 68) u98 98)⟩,⟨⟨Z1108,(R (R Z7429 u80 80) u111 111),Z1108,Z1108⟩,Z2541,Z3823,(R (R Z6348 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6788 u68 68) u80 80) u111 111),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1383 91),(R u121 Z2935 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),(R Z6949 u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u27 Z1554 27),Z3219,(R Z5025 u120 120)⟩,⟨⟨Z914,(R Z7143 u99 99),Z914,Z914⟩,Z2117,Z3564,Z6058⟩,⟨⟨Z1141,(R (R Z7458 u80 80) u99 99),Z1141,Z1141⟩,(R u116 Z2621 116),(R (R Z3982 u8 8) u72 72),Z6482⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z6826 u68 68),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u27 Z1401 27),(R u121 Z2974 121),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨Z685,Z6990,Z685,Z685⟩,Z1618,(R Z3287 u48 48),Z5461⟩,⟨⟨Z995,(R Z7315 u111 111),Z995,Z995⟩,(R (R u44 (R Z2245 u36 36) 44) u48 48),Z3635,Z6121⟩,⟨⟨Z1193,(R (R Z7530 u98 98) u128 128),Z1193,Z1193⟩,(R u37 (R u21 Z2716 21) 37),Z4308,(R Z6596 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6729 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7700 u99 99) u111 111),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2806,(R Z4634 u120 120)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z6877 u68 68) u111 111) u128 128),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1500,(R u57 Z3112 57),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z761,(R Z7059 u99 99),Z761,Z761⟩,(R Z1737 u38 38),Z3385,(R (R Z5969 u68 68) u80 80)⟩,⟨⟨(R u21 Z1096 21),(R Z7397 u128 128),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2395,Z3756,(R Z6305 u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6768 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u74 Z1347 74),(R (R Z7789 u99 99) u111 111),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2863,Z4732⟩,⟨⟨(R u27 Z531 27),(R Z6931 u128 128),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1531,Z3180,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7109 u99 99),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 Z1969 37),Z3495,(R Z6020 u68 68)⟩,⟨⟨Z1112,(R (R Z7434 u80 80) u98 98),Z1112,Z1112⟩,(R Z2563 u52 52),Z3833,(R Z6362 u98 98)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z6794 u68 68),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,(R u91 Z1388 91),(R u121 Z2943 121),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R Z639 u5 5),(R Z6958 u128 128),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u27 Z1570 27),(R (R Z3260 u111 111) u128 128),Z5035⟩,⟨⟨Z932,(R Z7171 u128 128),Z932,Z932⟩,(R u110 (R u74 Z2162 74) 110),Z3574,(R Z6082 u111 111)⟩,⟨⟨(R Z1146 u85 85),(R (R Z7481 u80 80) u111 111),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u116 (R u100 Z2681 100) 116),(R (R Z4020 u8 8) u72 72),(R Z6532 u128 128)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z6830 u68 68) u99 99),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u91 Z1423 91),(R u121 Z2978 121),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R Z6998 u98 98),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,Z1626,Z3326,(R Z5484 u120 120)⟩,⟨⟨(R Z1013 u52 52),(R Z7343 u98 98),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u37 Z2291 37),Z3644,Z6158⟩,⟨⟨Z1199,(R Z7566 u128 128),Z1199,Z1199⟩,(R u101 Z2734 101),Z4428,(R Z6681 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6734 u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7731 u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2815,Z4688⟩,⟨⟨(R u74 Z489 74),(R Z6891 u98 98),(R u74 Z489 74),(R u74 Z489 74)⟩,Z1507,(R u121 Z3137 121),(R (R (R Z4855 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7070 u80 80),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R Z1789 u36 36),Z3441,(R Z5973 u68 68)⟩,⟨⟨(R u21 Z1100 21),(R (R Z7402 u80 80) u99 99),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R Z2404 u48 48),Z3776,(R (R Z6316 u80 80) u99 99)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6776 u68 68),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u27 Z1362 27),(R (R Z7796 u99 99) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R (R Z2885 u40 40) u52 52),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R (R Z6936 u80 80) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1537,(R u110 Z3194 110),Z4958⟩,⟨⟨Z894,(R Z7123 u111 111),Z894,Z894⟩,(R u37 Z1973 37),Z3517,(R (R Z6026 u68 68) u128 128)⟩,⟨⟨Z1133,(R Z7442 u80 80),Z1133,Z1133⟩,(R u116 Z2578 116),Z3859,(R Z6400 u128 128)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z6801 u68 68) u111 111),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u91 Z1392 91),(R u57 Z2947 57),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z665,(R Z6977 u111 111),Z665,Z665⟩,(R u91 Z1586 91),Z3268,(R Z5053 u120 120)⟩,⟨⟨(R u27 Z941 27),(R (R Z7297 u80 80) u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3602,Z6093⟩,⟨⟨(R u21 Z1152 21),(R (R Z7488 u80 80) u128 128),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u116 (R u100 Z2689 100) 116),(R (R Z4044 u8 8) u72 72),(R (R Z6552 u98 98) u111 111)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6838 u68 68) u128 128),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1427 91),(R u57 (R u27 Z3003 27) 57),(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨(R u74 Z714 74),(R Z7006 u99 99),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1643,Z3352,Z5750⟩,⟨⟨Z1026,(R (R Z7353 u98 98) u99 99),Z1026,Z1026⟩,(R u110 (R u101 Z2311 101) 110),Z3651,(R Z6235 u80 80)⟩,⟨⟨Z1206,(R (R Z7643 u98 98) u99 99),Z1206,Z1206⟩,Z2753,(R Z4500 u120 120),(R Z6706 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6717 u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1224 u8 8),(R (R Z7659 u99 99) u128 128),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2784,(R Z4540 u120 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z6847 u68 68) u98 98) u128 128),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u21 Z1455 21),(R u121 (R u91 Z3038 91) 121),(R (R (R Z4822 u8 8) u72 72) u120 120)⟩,⟨⟨Z725,(R (R Z7030 u111 111) u128 128),Z725,Z725⟩,(R (R Z1658 u80 80) u128 128),Z3373,(R Z5871 u120 120)⟩,⟨⟨(R u21 Z1046 21),(R (R Z7365 u99 99) u111 111),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u112 (R u110 Z2359 110) 112),Z3668,(R Z6292 u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6743 u68 68) u111 111),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z7740 u98 98) u99 99) u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2831,(R Z4710 u120 120)⟩,⟨⟨(R u74 Z506 74),Z6918,(R u74 Z506 74),(R u74 Z506 74)⟩,Z1524,(R u121 Z3149 121),(R (R (R Z4879 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z7079 u80 80),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3456,(R Z5982 u68 68)⟩,⟨⟨(R u21 Z1105 21),(R Z7423 u80 80),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u121 Z2523 121),Z3813,(R Z6341 u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6782 u68 68) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1380 91),(R u121 Z2932 121),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u91 Z558 91),(R (R Z6945 u80 80) u128 128),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1549,(R Z3206 u128 128),(R Z5008 u120 120)⟩,⟨⟨Z908,(R (R Z7136 u98 98) u128 128),Z908,Z908⟩,(R u121 Z2100 121),Z3546,(R Z6044 u80 80)⟩,⟨⟨Z1138,(R (R Z7451 u80 80) u98 98),Z1138,Z1138⟩,Z2606,Z3879,(R Z6458 u99 99)⟩⟩,⟨⟨⟨Z247,(R (R Z6819 u68 68) u98 98),Z247,Z247⟩,(R u27 Z1397 27),(R u57 Z2955 57),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z673,(R Z6983 u99 99),Z673,Z673⟩,(R u91 Z1597 91),Z3277,Z5443⟩,⟨⟨Z985,(R (R Z7306 u80 80) u128 128),Z985,Z985⟩,(R u44 Z2227 44),Z3620,Z6113⟩,⟨⟨Z1182,(R Z7521 u128 128),Z1182,Z1182⟩,(R u37 (R u21 Z2710 21) 37),(R Z4240 u120 120),(R (R Z6568 u98 98) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6722 u68 68) u99 99),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7692 u98 98) u111 111),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R (R Z2803 u102 102) u120 120),Z4548⟩,⟨⟨(R Z429 u10 10),(R (R (R Z6855 u68 68) u99 99) u128 128),(R Z429 u10 10),(R Z429 u10 10)⟩,(R Z1495 u85 85),(R Z3074 u52 52),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z729,(R Z7053 u80 80),Z729,Z729⟩,(R u101 (R u65 Z1704 65) 101),Z3380,(R Z5960 u68 68)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7391 u111 111) u128 128),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u112 (R u110 Z2371 110) 112),Z3752,(R Z6301 u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6764 u68 68) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1329,(R (R Z7767 u98 98) u128 128),Z1329,Z1329⟩,(R (R Z2856 u103 103) u120 120),(R Z4720 u120 120)⟩,⟨⟨(R u74 Z510 74),(R Z6927 u111 111),(R u74 Z510 74),(R u74 Z510 74)⟩,Z1528,Z3160,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z7090 u111 111),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,(R u101 Z1902 101),Z3472,(R (R Z5993 u68 68) u99 99)⟩,⟨⟨Z1109,(R Z7431 u80 80),Z1109,Z1109⟩,Z2547,Z3824,Z6353⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6790 u68 68) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1384 91),(R u121 Z2936 121),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u44 Z585 44),(R Z6950 u99 99),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u27 Z1558 27),Z3220,Z5028⟩,⟨⟨Z927,(R (R Z7144 u99 99) u128 128),Z927,Z927⟩,(R u44 Z2119 44),Z3568,(R Z6066 u99 99)⟩,⟨⟨(R Z1142 u85 85),(R (R Z7459 u80 80) u99 99),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u116 Z2627 116),(R (R Z3990 u8 8) u72 72),(R Z6497 u99 99)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z6827 u68 68),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u27 Z1402 27),(R u121 Z2975 121),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z6991 u128 128),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,Z1620,Z3317,Z5463⟩,⟨⟨Z1001,(R Z7319 u128 128),Z1001,Z1001⟩,(R (R u44 (R Z2248 u36 36) 44) u48 48),Z3639,Z6125⟩,⟨⟨(R Z1196 u85 85),(R (R Z7538 u99 99) u128 128),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u37 (R u21 Z2720 21) 37),Z4312,(R (R Z6598 u99 99) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6730 u68 68) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,(R Z7702 u99 99),Z1254,Z1254⟩,Z2807,(R Z4636 u120 120)⟩,⟨⟨(R u65 Z443 65),(R Z6881 u68 68),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1501,(R u57 Z3117 57),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z764,(R Z7063 u111 111),Z764,Z764⟩,(R Z1786 u36 36),Z3386,(R (R Z5970 u68 68) u80 80)⟩,⟨⟨(R u21 Z1097 21),(R Z7399 u80 80),(R u21 Z1097 21),(R u21 Z1097 21)⟩,Z2398,Z3757,(R Z6307 u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6769 u68 68) u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1350 74),(R (R (R Z7790 u99 99) u111 111) u128 128),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2868,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R Z6932 u80 80),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1533,(R Z3181 u46 46),Z4925⟩,⟨⟨(R u65 Z859 65),(R Z7113 u111 111),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1970 37),Z3508,(R Z6021 u68 68)⟩,⟨⟨Z1114,(R (R Z7435 u80 80) u99 99),Z1114,Z1114⟩,(R u116 Z2568 116),Z3835,(R Z6365 u99 99)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z6795 u68 68),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u91 Z1389 91),(R u121 Z2944 121),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R Z640 u5 5),Z6971,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u91 Z1580 91),(R (R Z3262 u111 111) u128 128),(R Z5043 u120 120)⟩,⟨⟨Z933,(R Z7293 u80 80),Z933,Z933⟩,(R u44 Z2172 44),Z3579,(R Z6083 u111 111)⟩,⟨⟨Z1147,(R (R (R Z7482 u80 80) u111 111) u128 128),Z1147,Z1147⟩,(R u116 (R u100 Z2683 100) 116),(R (R Z4032 u8 8) u72 72),(R (R Z6534 u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z6834 u68 68) u111 111),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u91 Z1424 91),(R u121 Z2979 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z705,(R Z6999 u98 98),Z705,Z705⟩,Z1627,Z3327,Z5485⟩,⟨⟨(R Z1014 u52 52),(R Z7348 u111 111),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u37 Z2296 37),Z3645,Z6160⟩,⟨⟨Z1201,(R Z7634 u99 99),Z1201,Z1201⟩,(R u101 Z2738 101),(R Z4456 u120 120),(R (R Z6686 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6736 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7732 u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2819,Z4692⟩,⟨⟨(R u74 Z491 74),(R Z6892 u99 99),(R u74 Z491 74),(R u74 Z491 74)⟩,Z1510,(R u121 Z3138 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7071 u80 80),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u37 Z1879 37),Z3443,(R Z5974 u68 68)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7406 u80 80) u111 111),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2406 u48 48),Z3780,(R (R Z6330 u80 80) u111 111)⟩⟩,⟨⟨⟨Z88,(R Z6777 u68 68),Z88,Z88⟩,⟨(R u27 Z1368 27),(R Z7846 u111 111),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u57 Z2918 57),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R (R Z6937 u80 80) u99 99),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1540,(R u110 Z3201 110),Z4963⟩,⟨⟨Z896,Z7125,Z896,Z896⟩,(R u37 Z1974 37),Z3519,(R (R Z6028 u68 68) u128 128)⟩,⟨⟨Z1134,(R (R Z7443 u80 80) u128 128),Z1134,Z1134⟩,(R u116 Z2580 116),Z3866,Z6449⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z6803 u68 68),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u91 Z1393 91),(R u57 Z2950 57),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z666,Z6979,Z666,Z666⟩,(R u91 Z1590 91),Z3269,Z5055⟩,⟨⟨(R u27 Z945 27),(R (R Z7298 u80 80) u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2219 u108 108) u111 111),Z3603,Z6096⟩,⟨⟨Z1158,(R Z7503 u99 99),Z1158,Z1158⟩,(R u116 (R u100 Z2693 100) 116),(R (R Z4048 u8 8) u72 72),(R Z6558 u98 98)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z6839 u68 68) u98 98) u99 99),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 Z1428 91),(R u57 (R u27 Z3012 27) 57),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R Z7007 u99 99),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,(R Z1653 u80 80),Z3353,Z5831⟩,⟨⟨(R u116 Z1028 116),(R (R Z7357 u98 98) u111 111),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z2320 101),Z3661,(R Z6236 u80 80)⟩,⟨⟨Z1208,(R (R Z7647 u98 98) u111 111),Z1208,Z1208⟩,Z2764,Z4512,(R Z6708 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6719 u68 68),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1225 u8 8),(R Z7679 u111 111),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2788,Z4542⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z6851 u68 68) u99 99) u111 111),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1470,(R u121 (R u91 Z3040 91) 121),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z726,Z7034,Z726,Z726⟩,(R u37 (R u1 Z1666 1) 37),Z3375,(R Z5954 u68 68)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7367 u99 99),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u110 Z2361 110),Z3670,(R Z6293 u80 80)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6745 u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1307,(R (R Z7760 u98 98) u111 111),Z1307,Z1307⟩,Z2850,(R Z4712 u120 120)⟩,⟨⟨(R u74 Z507 74),Z6920,(R u74 Z507 74),(R u74 Z507 74)⟩,Z1525,(R u121 Z3150 121),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R Z800 u48 48),(R Z7080 u80 80),(R Z800 u48 48),(R Z800 u48 48)⟩,(R u101 Z1898 101),Z3469,(R Z5984 u68 68)⟩,⟨⟨Z1106,(R (R Z7424 u80 80) u98 98),Z1106,Z1106⟩,(R u121 Z2532 121),Z3814,(R Z6344 u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z6783 u68 68) u80 80) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1381 91),(R u121 Z2933 121),(R (R (R Z4747 u8 8) u72 72) u120 120)⟩,⟨⟨Z565,Z6947,Z565,Z565⟩,Z1551,Z3211,Z5009⟩,⟨⟨Z909,(R (R Z7140 u99 99) u111 111),Z909,Z909⟩,(R u121 Z2106 121),Z3550,Z6054⟩,⟨⟨Z1139,(R (R (R Z7452 u80 80) u98 98) u128 128),Z1139,Z1139⟩,Z2613,Z3881,(R Z6460 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z6820 u68 68) u99 99),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u27 Z1398 27),(R u57 Z2956 57),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z674,(R Z6987 u111 111),Z674,Z674⟩,(R u91 Z1598 91),Z3279,Z5456⟩,⟨⟨Z989,(R Z7310 u98 98),Z989,Z989⟩,(R u44 Z2233 44),Z3632,Z6114⟩,⟨⟨Z1183,(R (R Z7526 u98 98) u111 111),Z1183,Z1183⟩,(R u37 Z2712 37),Z4272,(R Z6592 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z6726 u68 68) u111 111),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7694 u98 98),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R Z2804 u102 102),(R Z4608 u120 120)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6875 u68 68) u111 111),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R Z1498 u85 85),(R (R Z3101 u108 108) u128 128),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨Z733,Z7054,Z733,Z733⟩,(R (R Z1734 u36 36) u38 38),Z3382,(R Z5966 u68 68)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z7395,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u110 (R Z2380 u102 102) 110),Z3753,(R Z6302 u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6765 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1330 u10 10),(R (R Z7768 u98 98) u128 128),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R (R Z2857 u103 103) u120 120),Z4722⟩,⟨⟨(R u74 Z511 74),Z6929,(R u74 Z511 74),(R u74 Z511 74)⟩,Z1529,Z3162,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z830,Z7092,Z830,Z830⟩,(R u101 Z1903 101),Z3489,(R (R Z6012 u68 68) u111 111)⟩,⟨⟨Z1110,(R Z7432 u80 80),Z1110,Z1110⟩,Z2558,Z3830,Z6354⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6791 u68 68) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1385 91),(R u121 Z2941 121),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z6954 u111 111),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,(R u27 Z1559 27),(R (R Z3258 u111 111) u128 128),(R Z5032 u120 120)⟩,⟨⟨Z930,(R Z7164 u111 111),Z930,Z930⟩,(R u44 Z2131 44),Z3569,(R Z6068 u99 99)⟩,⟨⟨(R Z1144 u85 85),(R (R (R Z7460 u80 80) u99 99) u128 128),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2646 u99 99),(R (R Z3992 u8 8) u72 72),Z6525⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z6828 u68 68) u128 128),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u91 Z1421 91),(R u121 Z2976 121),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u74 Z702 74),(R (R Z6992 u98 98) u99 99),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1621,Z3321,Z5473⟩,⟨⟨Z1003,(R Z7334 u99 99),Z1003,Z1003⟩,Z2276,Z3641,(R Z6133 u99 99)⟩,⟨⟨(R Z1197 u85 85),(R Z7558 u111 111),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2729 101),Z4328,(R (R Z6600 u99 99) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6732 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7704 u99 99) u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2811,Z4644⟩,⟨⟨(R u65 Z450 65),(R (R Z6882 u68 68) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1504,(R u121 Z3132 121),(R (R Z4851 u8 8) u72 72)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7065,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R Z1787 u36 36),Z3390,(R (R Z5971 u68 68) u80 80)⟩,⟨⟨(R u21 Z1098 21),(R Z7400 u80 80),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2401,Z3763,(R (R Z6310 u80 80) u98 98)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z6770 u68 68) u99 99),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z1353 74),(R Z7794 u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2874,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R Z6934 u80 80),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1534,(R u110 Z3192 110),Z4952⟩,⟨⟨(R u65 Z866 65),(R Z7118 u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1971 37),Z3509,(R Z6022 u68 68)⟩,⟨⟨Z1115,(R (R Z7439 u80 80) u111 111),Z1115,Z1115⟩,(R u116 Z2571 116),Z3839,(R Z6384 u111 111)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6796 u68 68) u98 98),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u91 Z1390 91),(R u121 Z2945 121),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R Z642 u5 5),(R Z6972 u98 98),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u91 Z1584 91),Z3265,(R Z5047 u120 120)⟩,⟨⟨Z934,(R Z7295 u80 80),Z934,Z934⟩,(R u44 Z2175 44),Z3589,(R Z6084 u111 111)⟩,⟨⟨Z1148,(R Z7486 u80 80),Z1148,Z1148⟩,(R u116 (R u100 Z2687 100) 116),(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z6536 u98 98) u99 99)⟩⟩,⟨⟨⟨Z300,(R Z6836 u68 68),Z300,Z300⟩,(R u91 Z1425 91),(R u121 Z2982 121),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u110 Z706 110),(R (R Z7000 u98 98) u128 128),(R u110 Z706 110),(R u110 Z706 110)⟩,Z1629,Z3341,(R Z5604 u120 120)⟩,⟨⟨(R u116 Z1019 116),Z7350,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u110 (R u101 Z2307 101) 110),Z3647,(R Z6233 u80 80)⟩,⟨⟨Z1202,Z7640,Z1202,Z1202⟩,(R u101 Z2740 101),Z4464,(R (R Z6688 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6737 u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7736 u98 98) u99 99) u111 111),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2824,(R Z4696 u120 120)⟩,⟨⟨(R u74 Z495 74),(R Z6896 u111 111),(R u74 Z495 74),(R u74 Z495 74)⟩,Z1512,(R u121 Z3142 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z783,(R (R Z7072 u80 80) u98 98),Z783,Z783⟩,(R u37 Z1880 37),Z3446,(R Z5975 u68 68)⟩,⟨⟨(R u21 Z1102 21),(R Z7408 u80 80),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2407 u48 48),Z3784,(R (R Z6332 u80 80) u111 111)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6778 u68 68) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1377 27),(R (R Z7847 u111 111) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2927 57),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R (R Z6941 u80 80) u111 111),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1541,Z3202,(R Z4975 u120 120)⟩,⟨⟨Z898,(R Z7127 u128 128),Z898,Z898⟩,(R u57 Z2067 57),Z3521,Z6038⟩,⟨⟨Z1135,(R (R (R Z7444 u80 80) u98 98) u99 99),Z1135,Z1135⟩,(R u116 Z2582 116),Z3868,Z6450⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z6804 u68 68),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1394,(R u57 Z2952 57),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z669,Z6980,Z669,Z669⟩,(R u91 Z1591 91),Z3271,Z5056⟩,⟨⟨(R u27 Z954 27),(R (R Z7302 u80 80) u111 111),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2220 u99 99) u108 108),Z3613,(R Z6098 u128 128)⟩,⟨⟨(R u21 Z1164 21),Z7509,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R u116 Z2695 116) u120 120),(R Z4108 u120 120),(R Z6561 u98 98)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z6843 u68 68) u98 98) u111 111),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1429 91),(R u57 (R u27 Z3014 27) 57),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R (R Z7008 u99 99) u128 128),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,(R (R Z1655 u80 80) u128 128),Z3355,(R Z5834 u120 120)⟩,⟨⟨(R u116 Z1030 116),(R Z7359 u98 98),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z2322 101),Z3663,Z6245⟩,⟨⟨Z1210,(R Z7649 u98 98),Z1210,Z1210⟩,(R Z2776 u38 38),Z4532,(R Z6713 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6720 u68 68),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1228,(R (R Z7681 u111 111) u128 128),Z1228,Z1228⟩,(R (R Z2800 u102 102) u120 120),Z4544⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z6853 u68 68) u99 99),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1483,(R u121 (R u91 Z3041 91) 121),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z727,(R Z7035 u128 128),Z727,Z727⟩,(R u37 (R u1 Z1672 1) 37),Z3376,(R Z5956 u68 68)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z7389 u111 111),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u112 (R u110 Z2367 110) 112),Z3729,(R Z6295 u80 80)⟩⟩,⟨⟨⟨Z35,(R Z6746 u68 68),Z35,Z35⟩,⟨Z1325,(R (R Z7761 u98 98) u111 111),Z1325,Z1325⟩,(R (R Z2853 u103 103) u120 120),(R Z4714 u120 120)⟩,⟨⟨(R u74 Z508 74),(R Z6922 u98 98),(R u74 Z508 74),(R u74 Z508 74)⟩,Z1526,Z3155,(R (R (R Z4898 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z7085 u98 98),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,(R u101 Z1899 101),Z3470,(R (R Z5990 u68 68) u98 98)⟩,⟨⟨Z1107,(R (R Z7425 u80 80) u99 99),Z1107,Z1107⟩,Z2537,Z3816,(R (R Z6346 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z6784 u68 68) u80 80) u99 99),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1382 91),(R u121 Z2934 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u44 Z574 44),Z6948,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1552,Z3213,Z5011⟩,⟨⟨Z910,(R Z7142 u99 99),Z910,Z910⟩,Z2112,Z3563,Z6056⟩,⟨⟨Z1140,(R (R (R Z7456 u80 80) u99 99) u111 111),Z1140,Z1140⟩,(R Z2616 u52 52),Z3891,(R Z6474 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z6824 u68 68) u111 111),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u27 Z1399 27),(R u121 Z2973 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z679,Z6989,Z679,Z679⟩,Z1606,Z3282,(R Z5460 u120 120)⟩,⟨⟨Z992,(R Z7311 u99 99),Z992,Z992⟩,(R u44 Z2239 44),Z3633,Z6116⟩,⟨⟨Z1184,(R Z7528 u98 98),Z1184,Z1184⟩,(R u37 Z2714 37),(R Z4300 u120 120),(R Z6593 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6728 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7696 u98 98) u128 128),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R (R Z2805 u102 102) u120 120),Z4616⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z6876 u68 68) u111 111),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R Z1499 u85 85),(R u57 Z3106 57),(R (R (R Z4845 u8 8) u72 72) u120 120)⟩,⟨⟨Z739,(R Z7058 u98 98),Z739,Z739⟩,(R (R Z1735 u36 36) u38 38),Z3384,(R Z5968 u68 68)⟩,⟨⟨Z1095,(R Z7396 u128 128),Z1095,Z1095⟩,Z2394,Z3754,(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6767 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1331 u10 10),(R (R Z7788 u99 99) u111 111),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2861,Z4724⟩,⟨⟨(R u27 Z518 27),Z6930,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1530,Z3173,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7108 u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R (R u101 Z1904 101) u102 102) u103 103),Z3491,(R Z6018 u68 68)⟩,⟨⟨Z1111,(R (R Z7433 u80 80) u128 128),Z1111,Z1111⟩,Z2560,Z3832,Z6357⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6792 u68 68) u80 80) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1387 91),(R u121 Z2942 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z618,Z6956,Z618,Z618⟩,(R u27 Z1564 27),(R Z3259 u128 128),Z5033⟩,⟨⟨Z931,(R Z7165 u111 111),Z931,Z931⟩,(R u110 (R u74 Z2150 74) 110),Z3572,(R Z6081 u111 111)⟩,⟨⟨(R Z1145 u85 85),(R (R Z7480 u80 80) u111 111),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u116 (R u100 Z2676 100) 116),(R (R Z4008 u8 8) u72 72),(R Z6530 u128 128)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z6829 u68 68) u98 98),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u91 Z1422 91),(R u121 Z2977 121),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u74 Z703 74),(R (R Z6996 u98 98) u111 111),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1622,Z3322,Z5478⟩,⟨⟨(R Z1011 u52 52),(R Z7338 u111 111),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u37 Z2290 37),Z3642,(R Z6135 u99 99)⟩,⟨⟨(R Z1198 u85 85),(R Z7565 u128 128),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2732 101),(R Z4408 u120 120),(R Z6680 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6733 u68 68) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7724 u111 111),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2813,(R Z4680 u120 120)⟩,⟨⟨(R u74 Z488 74),(R Z6886 u80 80),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1506,(R u121 Z3136 121),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7068 u80 80),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R Z1788 u36 36),Z3403,(R (R Z5972 u68 68) u80 80)⟩,⟨⟨(R u21 Z1099 21),(R (R Z7401 u80 80) u98 98),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R Z2403 u48 48),Z3775,(R (R Z6312 u80 80) u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6774 u68 68) u111 111),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1355,(R (R Z7795 u99 99) u128 128),Z1355,Z1355⟩,(R (R Z2882 u40 40) u52 52),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R Z6935 u80 80),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1535,Z3193,Z4957⟩,⟨⟨Z883,(R Z7119 u99 99),Z883,Z883⟩,(R u37 Z1972 37),Z3512,(R Z6024 u68 68)⟩,⟨⟨Z1132,(R Z7441 u80 80),Z1132,Z1132⟩,Z2574,Z3854,(R Z6398 u128 128)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6797 u68 68) u99 99),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u91 Z1391 91),Z2946,(R (R (R Z4764 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z643 u5 5),(R Z6973 u99 99),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1585 91),Z3266,(R Z5051 u120 120)⟩,⟨⟨Z935,(R Z7296 u80 80),Z935,Z935⟩,(R u44 Z2179 44),Z3598,Z6090⟩,⟨⟨(R u21 Z1151 21),(R (R Z7487 u80 80) u128 128),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u116 Z2688 116),(R (R Z4040 u8 8) u72 72),(R (R Z6550 u98 98) u111 111)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z6837 u68 68),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R u91 Z1426 91),Z2998,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨(R u110 Z707 110),(R (R Z7004 u99 99) u111 111),(R u110 Z707 110),(R u110 Z707 110)⟩,Z1634,Z3351,(R Z5747 u120 120)⟩,⟨⟨(R u116 Z1022 116),(R Z7352 u128 128),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u110 (R u101 Z2310 101) 110),Z3649,(R Z6234 u80 80)⟩,⟨⟨Z1205,(R Z7642 u128 128),Z1205,Z1205⟩,(R Z2748 u85 85),Z4468,Z6704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6738 u68 68) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7738 u98 98) u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2829,Z4704⟩,⟨⟨(R u74 Z499 74),(R Z6900 u128 128),(R u74 Z499 74),(R u74 Z499 74)⟩,Z1513,(R u121 Z3143 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z789,(R (R Z7073 u80 80) u99 99),Z789,Z789⟩,(R u37 Z1883 37),Z3447,(R Z5976 u68 68)⟩,⟨⟨(R u21 Z1103 21),(R Z7409 u80 80),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u57 Z2490 57),Z3786,(R Z6338 u80 80)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6779 u68 68) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1378 91),(R Z7852 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2929 57),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R Z6943 u80 80),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1543,(R u110 Z3203 110),(R Z4987 u120 120)⟩,⟨⟨Z904,(R (R Z7128 u98 98) u99 99),Z904,Z904⟩,(R u121 Z2093 121),Z3524,Z6040⟩,⟨⟨Z1136,(R (R (R Z7448 u80 80) u98 98) u111 111),Z1136,Z1136⟩,Z2585,Z3875,(R Z6454 u98 98)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6805 u68 68) u128 128),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u27 Z1395 27),(R u57 Z2953 57),(R (R (R Z4780 u8 8) u72 72) u120 120)⟩,⟨⟨Z670,(R Z6981 u128 128),Z670,Z670⟩,(R u91 Z1592 91),Z3273,Z5088⟩,⟨⟨(R u91 Z967 91),(R Z7304 u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3614,(R Z6100 u128 128)⟩,⟨⟨Z1167,Z7519,Z1167,Z1167⟩,Z2700,Z4180,(R Z6562 u98 98)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z6845 u68 68) u98 98),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u91 Z1430 91),(R u57 (R u27 Z3015 27) 57),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u110 Z717 110),(R Z7028 u111 111),(R u110 Z717 110),(R u110 Z717 110)⟩,(R (R Z1656 u80 80) u128 128),Z3359,(R Z5869 u120 120)⟩,⟨⟨(R u116 Z1033 116),(R Z7360 u98 98),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u112 (R u110 Z2356 110) 112),Z3665,Z6246⟩,⟨⟨Z1214,(R (R Z7655 u99 99) u111 111),Z1214,Z1214⟩,(R Z2777 u38 38),Z4536,(R Z6715 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17346 ok17346)
