import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s17676 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123158187999296) (lf 155655) (lf 155655)) (node (lf 401453) (lf 8559955861018387841038) (lf 401453) (lf 401453)) (lf 140202699612375) (lf 70926621089857)) (node (node (lf 95668115988618) (lf 1062947927477813256) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564857) (lf 8781713109969049321492) (lf 1564857) (lf 1564857)) (lf 66528037642341) (lf 3424567)) (node (node (lf 87421711769747) (lf 1062958375723958342) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575583) (lf 120959567364166) (lf 12953575583) (lf 12953575583)) (lf 62129722695761) (lf 13087637548)) (node (node (lf 53328528793625) (lf 9445723832432693313544) (lf 53328528793625) (lf 53328528793625)) (lf 778311) (lf 1153058410315186360) (lf 1135014320561684532))) (node (node (node (lf 10000343173) (lf 139654620758136) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 8191246159524894654478) (lf 7449485359) (lf 7449485359)) (lf 70925010214945) (lf 1157564758855778496)) (node (node (lf 10182981059645553156114) (lf 1071933685114978316) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4362543129) (lf 129752707727386) (lf 4362543129) (lf 4362543129)) (lf 1117020816129425608) (lf 3342663)) (node (node (lf 51129237020685) (lf 15570722920) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575601) (lf 8781713137456840015942) (lf 12953575601) (lf 12953575601)) (lf 2007219) (lf 15436636262)) (node (node (lf 1008911880453079196) (lf 7305604284502109274124) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 134705007206549) (lf 141304224768237) (lf 963886881576763476))) (node (node (node (lf 13356032135) (lf 837764096207568940) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688745) (lf 8707908115977032499214) (lf 62125695688745) (lf 62125695688745)) (lf 7315726437) (lf 3293453)) (node (node (lf 5838725143) (lf 792714901700608020) (lf 5838725143) (lf 5838725143)) (node (lf 12953542829) (lf 8781641058972081029152) (lf 12953542829) (lf 12953542829)) (lf 1639371844329701420) (lf 3244397)) (node (node (lf 10537312397) (lf 1153049059969204328) (lf 10537312397) (lf 10537312397)) (node (lf 2654292) (lf 127558113624156) (lf 2654292) (lf 2654292)) (lf 8389566549) (lf 878300893853155356)) (node (node (lf 15503532199) (lf 8707655913298387664908) (lf 15503532199) (lf 15503532199)) (lf 14832853147) (lf 115457138711701987074490430) (lf 1144039662764933220))) (node (node (node (lf 1171595) (lf 1117018065336205412) (lf 1171595) (lf 1171595)) (node (lf 434227) (lf 8781541973183208931348) (lf 434227) (lf 434227)) (lf 131407277777095) (lf 3227941)) (node (node (lf 88520954929301) (lf 87968916832288) (lf 88520954929301) (lf 88520954929301)) (node (lf 1135012671697354924) (lf 122057602613296) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 69826572574767) (lf 3391869)) (node (node (lf 105014166282383) (lf 720650712538939400) (lf 105014166282383) (lf 105014166282383)) (node (lf 1794253) (lf 8781713149551467921500) (lf 1794253) (lf 1794253)) (lf 974951) (lf 107213658914856)) (node (node (lf 128105521225897) (lf 127552744914956) (lf 128105521225897) (lf 128105521225897)) (lf 123709890928797) (lf 70927023841393) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 14228717652) (lf 1204357) (lf 1204357)) (node (lf 892973) (lf 84671925010446) (lf 892973) (lf 892973)) (lf 1008928926708973726) (lf 141304359002337)) (node (node (lf 1812127763) (lf 891811141905858572) (lf 1812127763) (lf 1812127763)) (node (lf 1466535) (lf 7305703371390492999706) (lf 1466535) (lf 1466535)) (lf 13282196226605860044900) (lf 3375425)) (node (node (lf 8043618171440365453450) (lf 1466448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 130855172161606) (lf 17114325179) (lf 17114325179)) (lf 62129722499121) (lf 13087703092)) (node (node (lf 10625756950164884652056) (lf 639588118269378572) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 778255) (lf 8523833403) (lf 954870336271843392))) (node (node (node (lf 1006706695) (lf 8264898036627138740254) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 1044913185855504398) (lf 131403519221927) (lf 131403519221927)) (lf 141302345474209) (lf 3318163)) (node (node (lf 99516339658901) (lf 806241099852414990) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 96767761055776) (lf 12953526453) (lf 12953526453)) (lf 1117020815994978472) (lf 3359063)) (node (node (lf 86322065875085) (lf 15972884590) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526449) (lf 15838576720) (lf 12953526449) (lf 12953526449)) (lf 2056419) (lf 16644595832)) (node (node (lf 3557138473) (lf 720652911562194956) (lf 3557138473) (lf 3557138473)) (lf 1098999269653364884) (lf 141304224719085) (lf 1035945575126450262))) (node (node (node (lf 145138219294726) (lf 109962706419756) (lf 145138219294726) (lf 145138219294726)) (node (lf 62126769446953) (lf 8117261028144852451348) (lf 62126769446953) (lf 62126769446953)) (lf 134706081112293) (lf 3277077)) (node (node (lf 14429659287) (lf 12013699092) (lf 14429659287) (lf 14429659287)) (node (lf 16980074677) (lf 8781695102167609573408) (lf 16980074677) (lf 16980074677)) (lf 130307900350637) (lf 3457393)) (node (node (lf 8117288054694580748428) (lf 76974940848136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229559387742214) (lf 127558247841886) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16980582645) (lf 107212853608476)) (node (node (lf 1384489) (lf 8117459182130410602508) (lf 1384489) (lf 1384489)) (lf 14698569883) (lf 141304358887647) (lf 138551552344176))) (node (node (node (lf 17985536013) (lf 1144040757645934694) (lf 17985536013) (lf 17985536013)) (node (lf 1532083) (lf 1044916484390387732) (lf 1532083) (lf 1532083)) (lf 131407143297191) (lf 3195179)) (node (node (lf 101715631349909) (lf 891811144321777712) (lf 101715631349909) (lf 101715631349909)) (node (lf 1135012671294636188) (lf 140749300564016) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 140203773452463) (lf 3383707)) (node (node (lf 105014032031887) (lf 8117459179931387346952) (lf 105014032031887) (lf 105014032031887)) (node (lf 1925315) (lf 8781713156148537688168) (lf 1925315) (lf 1925315)) (lf 2023655) (lf 878300894926897196)) (node (node (lf 1044936280432255142) (lf 8191345237617185357836) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 8265136760400524181660) (lf 70927023808609) (lf 123156577386536)))) (node (node (node (node (lf 1597575) (lf 125358553464916) (lf 1597575) (lf 1597575)) (node (lf 7315234829) (lf 87970459942926) (lf 7315234829) (lf 7315234829)) (lf 53332690051153) (lf 141304358772929)) (node (node (lf 7748434236364146507923) (lf 135799081926668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1368215) (lf 8560081968405024210970) (lf 1368215) (lf 1368215)) (lf 128108608659625) (lf 3547567)) (node (node (lf 18143888236557) (lf 127550328799283) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 8707854103567829532742) (lf 1581121) (lf 1581121)) (lf 70926083956785) (lf 13087801408)) (node (node (lf 123705863954589) (lf 5682263784414951669772) (lf 123705863954589) (lf 123705863954589)) (lf 5839167571) (lf 16980598971) (lf 1116998270033264704))) (node (node (node (lf 9597689991) (lf 1008916278968844328) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 122055320911886) (lf 131403384938639) (lf 131403384938639)) (lf 140752589668512) (lf 3211529)) (node (node (lf 7822122132367603810436) (lf 12013649934) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 10738073632) (lf 12953526425) (lf 12953526425)) (lf 16040943843) (lf 3318163)) (node (node (lf 121506572230797) (lf 1153042459476590643) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559265) (lf 1044956066809086032) (lf 17248559265) (lf 17248559265)) (lf 1859763) (lf 17047249022)) (node (node (lf 160532187676712) (lf 8560009903114404757516) (lf 160532187676712) (lf 160532187676712)) (lf 122609976533143) (lf 17249050845) (lf 1117015862219309152))) (node (node (node (lf 110512261243017) (lf 954858786031042606) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524526761) (lf 792714903646765076) (lf 97318524526761) (lf 97318524526761)) (lf 134156258156770) (lf 3162395)) (node (node (lf 14429708439) (lf 792718200235491354) (lf 14429708439) (lf 14429708439)) (node (lf 16980123829) (lf 8191246178216592326704) (lf 16980123829) (lf 16980123829)) (lf 1135037413930598572) (lf 3408249)) (node (node (lf 52229017165839) (lf 78074452492296) (lf 52229017165839) (lf 52229017165839)) (node (lf 1035945575395639430) (lf 129757942218856) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549861) (lf 954870333990141982)) (node (node (lf 3825541129) (lf 9395896332) (lf 3825541129) (lf 3825541129)) (lf 68725987057749) (lf 140203773386943) (lf 1144050654123114616))) (node (node (node (lf 918820095354028164) (lf 806221308240166920) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11363716797751741530132) (lf 122055723565076) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 9076870068535266164902) (lf 3178801)) (node (node (lf 720660063086346376) (lf 990888681219186736) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592287) (lf 8781650074967428808752) (lf 4362592287) (lf 4362592287)) (lf 139654017630382) (lf 13087473688)) (node (node (lf 7010483411371519295630) (lf 990866690986868744) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1053962173263921290) (lf 113643749955258445950943288) (lf 1135014320024813612)) (node (node (lf 1044936280432255112) (lf 8560289126291302236172) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 9298167940976408625308) (lf 70927023611969) (lf 13423181868)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 8191147080333092323342) (lf 15906218125) (lf 15906218125)) (lf 53332689952801) (lf 141303956119745)) (node (node (lf 46731190542357) (lf 1112516660705427468) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 1062934181703188506) (lf 4362543157) (lf 4362543157)) (lf 136904835899593) (lf 3260741)) (node (node (lf 51129237069837) (lf 135805658841168) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568816) (lf 8707863110767084290118) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 2023669) (lf 14362894422)) (node (node (lf 123708011454621) (lf 81373255860236) (lf 123708011454621) (lf 123708011454621)) (lf 14430134419) (lf 2072701) (lf 1144019867797536832))) (node (node (node (lf 10134610055) (lf 8412724196293774934056) (lf 10134610055) (lf 10134610055)) (node (lf 1071953480082833550) (lf 140747018862606) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 15772475619) (lf 3178765)) (node (node (lf 7822230220957885309060) (lf 1062947927880466446) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622809) (lf 127554087092256) (lf 16711622809) (lf 16711622809)) (lf 62129722662957) (lf 3506535)) (node (node (lf 121506840682645) (lf 1071978769118249054) (lf 121506840682645) (lf 121506840682645)) (node (lf 9445602264933327044768) (lf 1071978764487606352) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8389599349) (lf 954870333587488792)) (node (node (lf 3154452519) (lf 96766418878476) (lf 3154452519) (lf 3154452519)) (lf 9076798001593970114710) (lf 16980484317) (lf 1035953271707844708))) (node (node (node (lf 7379454317793297612932) (lf 1008922878186094676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318457409704) (lf 8117459186528457113620) (lf 97318457409704) (lf 97318457409704)) (lf 108203214782563847118798918) (lf 3326235)) (node (node (lf 18143619751945) (lf 1153006175592538138) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148121757) (lf 1044931877553176624) (lf 12148121757) (lf 12148121757)) (lf 1135037413527748780) (lf 3506553)) (node (node (lf 105014166282395) (lf 8781316786604770230280) (lf 105014166282395) (lf 105014166282395)) (node (lf 127556839325832) (lf 140753327095916) (lf 127556839325832) (lf 127556839325832)) (lf 16443547829) (lf 1144001176099864606)) (node (node (lf 97318121824393) (lf 1071933684510752780) (lf 97318121824393) (lf 97318121824393)) (lf 1567320846489067604) (lf 9445881518900173848766) (lf 116558433779736))) (node (node (node (lf 1171471) (lf 891811141637423112) (lf 1171471) (lf 1171471)) (node (lf 516153) (lf 8560280123490093989908) (lf 516153) (lf 516153)) (lf 66527500755045) (lf 3391797)) (node (node (lf 32437673631771) (lf 13289021510) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 13288210502) (lf 8523341883) (lf 8523341883)) (lf 62129856913489) (lf 13087522846)) (node (node (lf 8191210140077751713934) (lf 129751499767816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 663623) (lf 141303956185273) (lf 1026927929504596020)) (node (node (lf 163831125229612) (lf 8781713105571002810380) (lf 163831125229612) (lf 163831125229612)) (lf 140202833862875) (lf 70926889525345) (lf 11677859886))))) (node (node (node (node (node (lf 17314234374) (lf 125357211287616) (lf 17314234374) (lf 17314234374)) (node (lf 3288702989) (lf 6493947546356924235790) (lf 3288702989) (lf 3288702989)) (lf 122610245099679) (lf 70926620958785)) (node (node (lf 783713206178758790) (lf 806222408020246540) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515687) (lf 87971265249306) (lf 1515687) (lf 1515687)) (lf 62129454227497) (lf 3359035)) (node (node (lf 120407194837147) (lf 1112519963132674118) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114341567) (lf 122059079008326) (lf 17114341567) (lf 17114341567)) (lf 62129722695729) (lf 11678081070)) (node (node (lf 53330676293663) (lf 8781650052977196253192) (lf 53330676293663) (lf 53330676293663)) (lf 909383) (lf 2056315) (lf 1144021519816441908))) (node (node (node (lf 10000375941) (lf 139654889193596) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 9530114062) (lf 7449468943) (lf 7449468943)) (lf 141302345490653) (lf 1157563659344150720)) (node (node (lf 86321931657363) (lf 1112519959240359948) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120705081) (lf 130852219371546) (lf 8120705081) (lf 8120705081)) (lf 1117020816129425576) (lf 3211601)) (node (node (lf 88521223397525) (lf 15839158380) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575585) (lf 14764703824) (lf 12953575585) (lf 12953575585)) (lf 2023651) (lf 1138800)) (node (node (lf 1008911880453079192) (lf 693631313797922828) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 134155184283858) (lf 141304224768221) (lf 1008922877850550356))) (node (node (node (lf 1122313) (lf 864785693971841068) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 8781695092272004923406) (lf 62126769446959) (lf 62126769446959)) (lf 860261) (lf 3326221)) (node (node (lf 10268893331) (lf 891811142442729492) (lf 10268893331) (lf 10268893331)) (node (lf 12953542813) (lf 8781650066171335786528) (lf 12953542813) (lf 12953542813)) (lf 1639378441600868396) (lf 3309933)) (node (node (lf 121506572181645) (lf 1153052358504087662) (lf 121506572181645) (lf 121506572181645)) (node (lf 2654308) (lf 129757136912476) (lf 2654308) (lf 2654308)) (lf 8389566517) (lf 954870333855924252)) (node (node (lf 11745419427) (lf 8781442889593360089100) (lf 11745419427) (lf 11745419427)) (lf 14967070931) (lf 141304358985967) (lf 126456924340326))) (node (node (node (lf 1269899) (lf 1117019164847833190) (lf 1269899) (lf 1269899)) (node (lf 483379) (lf 9932767252) (lf 483379) (lf 483379)) (lf 131407277777063) (lf 3309861)) (node (node (lf 84122774184073) (lf 12013797408) (lf 84122774184073) (lf 84122774184073)) (node (lf 1135012671697354908) (lf 127555160834096) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 7584210991) (lf 3416479)) (node (node (lf 122606352326799) (lf 792708306576998408) (lf 122606352326799) (lf 122606352326799)) (node (lf 1925325) (lf 8781695136252470034526) (lf 1925325) (lf 1925325)) (lf 974935) (lf 1116999921246863400)) (node (node (lf 128104984289417) (lf 129751768203276) (lf 128104984289417) (lf 128104984289417)) (lf 139103322218653) (lf 70927023841377) (lf 94569274638376)))) (node (node (node (node (lf 1597573) (lf 15034024032) (lf 1597573) (lf 1597573)) (node (lf 3288702989) (lf 8559982882616152113166) (lf 3288702989) (lf 3288702989)) (lf 1144037465621479582) (lf 141304359002305)) (node (node (lf 10134659219) (lf 891789700019830796) (lf 10134659219) (lf 10134659219)) (node (lf 1466519) (lf 96767358402586) (lf 1466519) (lf 1466519)) (lf 13282160193960349040680) (lf 3408193)) (node (node (lf 8043618172539877081226) (lf 2023504) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 140750776959046) (lf 12819226783) (lf 12819226783)) (lf 70926084153425) (lf 12483387450)) (node (node (lf 10625756967207516225564) (lf 78074720927756) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 909327) (lf 17114833147) (lf 963877535526600768))) (node (node (node (lf 1543577607) (lf 900814494748737576) (lf 1543577607) (lf 1543577607)) (node (lf 105015240155279) (lf 1062927584633421838) (lf 105015240155279) (lf 105015240155279)) (lf 140752589668572) (lf 3514795)) (node (node (lf 117108525703317) (lf 891811142040076302) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622761) (lf 8117360113933724549152) (lf 12416622761) (lf 12416622761)) (lf 16040960235) (lf 3178845)) (node (node (lf 10537361557) (lf 999920075568562268) (lf 10537361557) (lf 10537361557)) (node (lf 12953526433) (lf 15972810832) (lf 12953526433) (lf 12953526433)) (lf 2056403) (lf 16912572540)) (node (node (lf 6778363945) (lf 87970325725196) (lf 6778363945) (lf 6778363945)) (lf 134155184283796) (lf 17249050869) (lf 117660831318102))) (node (node (node (lf 145138219417609) (lf 1117002670294368300) (lf 145138219417609) (lf 145138219417609)) (node (lf 11215908654132681343016) (lf 87970862596116) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1099008067021611234) (lf 3326229)) (node (node (lf 10671546515) (lf 1153002877057654804) (lf 10671546515) (lf 10671546515)) (node (lf 12550774941) (lf 8781713116566119088160) (lf 12550774941) (lf 12550774941)) (lf 130307497500845) (lf 3482023)) (node (node (lf 1302559) (lf 8707493781512778776584) (lf 1302559) (lf 1302559)) (node (lf 1035945575462789314) (lf 129757271130206) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16712114405) (lf 1116999920441557020)) (node (node (lf 2751782921) (lf 8191246158425383026700) (lf 2751782921) (lf 2751782921)) (lf 16846119067) (lf 141304358887615) (lf 139651063988336))) (node (node (node (lf 147337511141389) (lf 1135043453861691504) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466531) (lf 1062930883168305172) (lf 1466531) (lf 1466531)) (lf 9076870068535266394310) (lf 3244331)) (node (node (lf 101715094446217) (lf 1112497971423395888) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 8191345257408394657840) (lf 1564735) (lf 1564735)) (lf 139654017663206) (lf 3408255)) (node (node (lf 122606218076303) (lf 8781541966586139164680) (lf 122606218076303) (lf 122606218076303)) (node (lf 1925339) (lf 9445804950002544263272) (lf 1925339) (lf 1925339)) (lf 2023639) (lf 1008913530458210348)) (node (node (lf 1044931881915957384) (lf 8560280119092047478796) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 9298167940976811344028) (lf 70927023808577) (lf 125355600674856)))) (node (node (node (node (lf 1204363) (lf 14227996756) (lf 1204363) (lf 1204363)) (node (lf 11879686285) (lf 8560009904213916385294) (lf 11879686285) (lf 11879686285)) (lf 70925010329693) (lf 141304224751841)) (node (node (lf 1220629) (lf 12013633548) (lf 1220629) (lf 1220629)) (node (lf 2023591) (lf 8117459189826991996954) (lf 2023591) (lf 2023591)) (lf 136904835915977) (lf 3178821)) (node (node (lf 51129505521691) (lf 127551335628880) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356162593) (lf 8781641079862801956934) (lf 35738356162593) (lf 35738356162593)) (lf 111225898279995991999184976) (lf 1638595)) (node (node (lf 106113677910169) (lf 5903624713299868942348) (lf 106113677910169) (lf 106113677910169)) (lf 14430150867) (lf 17114816731) (lf 1116999922857476160))) (node (node (node (lf 10134560903) (lf 1026930677478359080) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 127552879132686) (lf 131404458745999) (lf 131404458745999)) (lf 140752589652128) (lf 3227913)) (node (node (lf 7822230220957885309074) (lf 990890333842407438) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711688377) (lf 1044923081460154400) (lf 16711688377) (lf 16711688377)) (lf 16846282987) (lf 3514795)) (node (node (lf 14832345243) (lf 1153042462899437660) (lf 14832345243) (lf 14832345243)) (node (lf 106115288670369) (lf 1062970465587003472) (lf 106115288670369) (lf 106115288670369)) (lf 1728691) (lf 878287699444989976)) (node (node (lf 160535408902184) (lf 8781370831999322030092) (lf 160535408902184) (lf 160535408902184)) (lf 1108007568553951430) (lf 139104664527069) (lf 1117015865977405536))) (node (node (node (lf 756688309476966532) (lf 1008911877164236864) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783085) (lf 96766955749396) (lf 106114751783085) (lf 106114751783085)) (lf 134156258181349) (lf 3195163)) (node (node (lf 7895918115861830975622) (lf 891811142845382682) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953428125) (lf 8781541988576371720240) (lf 12953428125) (lf 12953428125)) (lf 1067481769849749676) (lf 3424633)) (node (node (lf 86441664369572614550765582) (lf 8781289765007005958152) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128106595147913) (lf 130857453863016) (lf 128106595147913) (lf 128106595147913)) (lf 16980549845) (lf 107212987826206)) (node (node (lf 7046766601) (lf 990868890010124300) (lf 7046766601) (lf 7046766601)) (lf 53332555767837) (lf 9445881521099734106334) (lf 1144052853146370172))) (node (node (node (lf 918828891447050372) (lf 806222407751811080) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416622741) (lf 127553281785876) (lf 12416622741) (lf 12416622741)) (lf 9076870067985174806694) (lf 3211569)) (node (node (lf 828750302635278484) (lf 1071955129416925232) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8523358271) (lf 8707908134668730171440) (lf 8523358271) (lf 8523358271)) (lf 62129856946257) (lf 10470121500)) (node (node (lf 8191075032088930599054) (lf 999873890375827464) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 15906611405) (lf 13872528070710259515448) (lf 878307492533633076)) (node (node (lf 3959808045) (lf 8781650055176219508748) (lf 3959808045) (lf 3959808045)) (lf 1826911) (lf 70926889590897) (lf 116559775957036)))) (node (node (node (node (lf 1597603) (lf 15301738596) (lf 1597603) (lf 1597603)) (node (lf 129754184654988) (lf 8560081961807954444302) (lf 129754184654988) (lf 129754184654988)) (lf 70925010313297) (lf 1157564759124410592)) (node (node (lf 46732801155093) (lf 1062947927746248716) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 120956614574106) (lf 3825639449) (lf 3825639449)) (lf 136904835899561) (lf 3293509)) (node (node (lf 18143888187405) (lf 140746078945331) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705503264) (lf 8781650087062056714310) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 2056437) (lf 15033524320)) (node (node (lf 123708011454617) (lf 8117234002149041668108) (lf 123708011454617) (lf 123708011454617)) (lf 1744981) (lf 70926889492573) (lf 123158725681248))) (node (node (node (lf 11208351879) (lf 8486511172588747358248) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410574) (lf 8560280120191559106574) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 15504007331) (lf 3195149)) (node (node (lf 2080579607) (lf 1071955127135223822) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 129753110380576) (lf 1531963) (lf 1531963)) (lf 68727060930605) (lf 3309929)) (node (node (lf 10805813389) (lf 1062977067421630568) (lf 10805813389) (lf 10805813389)) (node (lf 1630403) (lf 1062977062656868432) (lf 1630403) (lf 1630403)) (lf 8121131093) (lf 1035935126880305176)) (node (node (lf 6912548903) (lf 8117360102938608271372) (lf 6912548903) (lf 6912548903)) (lf 14967087323) (lf 70927023726687) (lf 125357412712548))) (node (node (node (lf 900812294652502150) (lf 1026937276695609428) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105564995961004) (lf 8191246162823429537812) (lf 105564995961004) (lf 105564995961004)) (lf 108203214782563847118798886) (lf 3490079)) (node (node (lf 31338296188937) (lf 1153019921233346586) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980025517) (lf 1062946276331094064) (lf 16980025517) (lf 16980025517)) (lf 1957999) (lf 3187075)) (node (node (lf 122606352326811) (lf 7305604282303086018568) (lf 122606352326811) (lf 122606352326811)) (node (lf 127556839325832) (lf 140753461313646) (lf 127556839325832) (lf 127556839325832)) (lf 16443416757) (lf 878296496611885096)) (node (node (lf 128104984289447) (lf 1152998479011381260) (lf 128104984289447) (lf 128104984289447)) (lf 1567305453124878364) (lf 9408965512754617893054) (lf 123155503644696))) (node (node (node (lf 1215997190170861574) (lf 98415418146824) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516135) (lf 8707854076080038838292) (lf 516135) (lf 516135)) (lf 57731273498665) (lf 3473717)) (node (node (lf 1270031589472165906) (lf 990900781685899334) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8523341871) (lf 999907975236288582) (lf 8523341871) (lf 8523341871)) (lf 70926084202577) (lf 11275427880)) (node (node (lf 1318945) (lf 130851011411976) (lf 1318945) (lf 1318945)) (lf 778321) (lf 9445854497302812360888) (lf 1035935128759353396)) (node (node (lf 19998916652) (lf 6493920524759159963662) (lf 19998916652) (lf 19998916652)) (lf 140202833862871) (lf 70926889525313) (lf 102266661453876))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (node (lf 7315267629) (lf 7305604285601620901902) (lf 7315267629) (lf 7315267629)) (lf 140202699579551) (lf 70926084087873)) (node (node (lf 1204243) (lf 806241099718197260) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 8117288053041151606810) (lf 1515671) (lf 1515671)) (lf 66527500738601) (lf 3391803)) (node (node (lf 8043492070650799079562) (lf 1153030368271532102) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 127556637229126) (lf 12819325103) (lf 12819325103)) (lf 70926084186193) (lf 13087653934)) (node (node (lf 53330676293661) (lf 9445732839631948070920) (lf 53330676293661) (lf 53330676293661)) (lf 581647) (lf 8523849851) (lf 107214866874426))) (node (node (node (lf 81373256810629) (lf 8264898033328603856920) (lf 81373256810629) (lf 81373256810629)) (node (lf 91277957943850287122137102) (lf 990869989521752078) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 123710025212065) (lf 3162371)) (node (node (lf 117108525670547) (lf 1153019920293822476) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 8707854079378573721626) (lf 8120639529) (lf 8120639529)) (lf 9150634525732254580904) (lf 3244369)) (node (node (lf 88521223397517) (lf 16577822828) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 14898937936) (lf 106115691323553) (lf 106115691323553)) (lf 2023635) (lf 1597552)) (node (node (lf 1008911880453062808) (lf 8117261023746805940236) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 120960574963860) (lf 17249050875) (lf 1035944475614822484))) (node (node (node (lf 22541666164743) (lf 1026930677746794540) (lf 22541666164743) (lf 22541666164743)) (node (lf 62125695672361) (lf 5903651739295679725588) (lf 62125695672361) (lf 62125695672361)) (lf 893029) (lf 3211535)) (node (node (lf 10671562903) (lf 81369229582356) (lf 10671562903) (lf 10671562903)) (node (lf 16980123835) (lf 9445732852826087604256) (lf 16980123835) (lf 16980123835)) (lf 1639378441399468076) (lf 3285391)) (node (node (lf 14832345237) (lf 6493884492663606050824) (lf 14832345237) (lf 14832345237)) (node (lf 21744091220) (lf 130856648556636) (lf 21744091220) (lf 21744091220)) (lf 7852564533) (lf 963877533110681628)) (node (node (lf 15503515811) (lf 891789697402585100) (lf 15503515811) (lf 15503515811)) (lf 16846151899) (lf 141304358985951) (lf 1117019164512288870))) (node (node (node (lf 1155085) (lf 1117015860944175200) (lf 1155085) (lf 1155085)) (node (lf 417811) (lf 990873288056635412) (lf 417811) (lf 417811)) (lf 128108608413863) (lf 3457321)) (node (node (lf 88520954929289) (lf 990879885126164512) (lf 88520954929289) (lf 88520954929289)) (node (lf 1135012671697289372) (lf 129754184122416) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 69826438291503) (lf 3539325)) (node (node (lf 122608365609119) (lf 96766150443016) (lf 122608365609119) (lf 122608365609119)) (node (lf 1679499) (lf 8781713150650979549278) (lf 1679499) (lf 1679499)) (lf 2040055) (lf 1135014319756378152)) (node (node (lf 128105521160329) (lf 130851279847436) (lf 128105521160329) (lf 128105521160329)) (lf 139103053717661) (lf 70927023841345) (lf 95668786282536)))) (node (node (node (node (lf 1138823) (lf 15302459492) (lf 1138823) (lf 1138823)) (node (lf 7315267629) (lf 6493974567954688507918) (lf 7315267629) (lf 7315267629)) (lf 1144036915530088606) (lf 141304358969569)) (node (node (lf 10403094675) (lf 1112497969007476748) (lf 10403094675) (lf 10403094675)) (node (lf 1564839) (lf 8117360110635189665818) (lf 1564839) (lf 1564839)) (lf 136904835916005) (lf 3440961)) (node (node (lf 1286173) (lf 120952453726259) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 8191345269503022563398) (lf 17114325167) (lf 17114325167)) (lf 70926084153393) (lf 13087752250)) (node (node (lf 10625756967207516225560) (lf 8190993956846249820172) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 7584096337) (lf 16980599019) (lf 1008911878976176192))) (node (node (node (lf 2617319431) (lf 810740299420041256) (lf 2617319431) (lf 2617319431)) (node (lf 131404458762415) (lf 1152999578523009038) (lf 131404458762415) (lf 131404458762415)) (lf 123709958095008) (lf 3383707)) (node (node (lf 117110136316053) (lf 1112497969141694478) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 8191147090228696973344) (lf 16711622837) (lf 16711622837)) (lf 15906726115) (lf 3277149)) (node (node (lf 121506572230805) (lf 1044956071842349148) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953460897) (lf 17180917840) (lf 12953460897) (lf 12953460897)) (lf 2056371) (lf 16913031292)) (node (node (lf 6778429481) (lf 8117288045344570212364) (lf 6778429481) (lf 6778429481)) (lf 12618104422856248672278) (lf 141304224653533) (lf 1026943873429831776))) (node (node (node (lf 110511187370117) (lf 8412670155297269645356) (lf 110511187370117) (lf 110511187370117)) (node (lf 11216124826914795126824) (lf 8117288049742616723476) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 129757943210210) (lf 3375385)) (node (node (lf 14429642899) (lf 1153019920830693396) (lf 14429642899) (lf 14429642899)) (node (lf 16980074669) (lf 108863462883376) (lf 16980074669) (lf 16980074669)) (lf 139104127393965) (lf 3252619)) (node (node (lf 18144022454287) (lf 7305550239107557474312) (lf 18144022454287) (lf 18144022454287)) (node (lf 963880284776317062) (lf 130856782774366) (lf 963880284776317062) (lf 963880284776317062)) (lf 16712114389) (lf 1135014318951071772)) (node (node (lf 3288670217) (lf 8560181039900245147660) (lf 3288670217) (lf 3288670217)) (lf 9224371956933029675162) (lf 141304358756543) (lf 1135043454868357240))) (node (node (node (lf 147337511141389) (lf 1144050653250650224) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466515) (lf 1071938082557263892) (lf 1466515) (lf 1466515)) (lf 9076870068535266394278) (lf 3309867)) (node (node (lf 101715631349897) (lf 11811577904) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362592315) (lf 8560280138883256778800) (lf 4362592315) (lf 4362592315)) (lf 131407344877742) (lf 3441023)) (node (node (lf 122606218043535) (lf 9445624753240890982408) (lf 122606218043535) (lf 122606218043535)) (lf 1794187) (lf 2039929) (lf 1026927928967725100)) (node (node (lf 1044936279962468488) (lf 8707854071681992327180) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9298167940976811278492) (lf 70927023743073) (lf 95669054717996)))) (node (node (node (node (lf 1335435) (lf 125359358771296) (lf 1335435) (lf 1335435)) (node (lf 15906250925) (lf 792711605111881742) (lf 15906250925) (lf 15906250925)) (lf 53332690051105) (lf 141304224751809)) (node (node (lf 46732801122323) (lf 16577036300) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361316282518) (lf 10335420442) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 136904835915945) (lf 3195205)) (node (node (lf 15944730714125) (lf 129754385449040) (lf 15944730714125) (lf 15944730714125)) (node (lf 70922862583857) (lf 9445723866517553774662) (lf 70922862583857) (lf 70922862583857)) (lf 111225898279995991999184944) (lf 14228217940)) (node (node (lf 123705863954585) (lf 7305577262904345001996) (lf 123705863954585) (lf 123705863954585)) (lf 14295916691) (lf 17114816699) (lf 1135012668542779456))) (node (node (node (lf 11208302727) (lf 1035937876733116456) (lf 11208302727) (lf 11208302727)) (node (lf 855780697969049742) (lf 129751902421006) (lf 855780697969049742) (lf 855780697969049742)) (lf 6913040483) (lf 3260681)) (node (node (lf 7822230218758660702340) (lf 999897533097164814) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416524441) (lf 120957017227296) (lf 12416524441) (lf 12416524441)) (lf 1941613) (lf 3359079)) (node (node (lf 88521223348365) (lf 1044957171353976926) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695649) (lf 1071977664975962192) (lf 141300197695649) (lf 141300197695649)) (lf 9224480056518695862450) (lf 878300893584719896)) (node (node (lf 160535408967724) (lf 7305703363693911605260) (lf 160535408967724) (lf 160535408967724)) (lf 1108007568553951382) (lf 16980549869) (lf 1135030264486920288))) (node (node (node (lf 900803497552822404) (lf 1116998268758130752) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783081) (lf 8117360107336654782484) (lf 106114751783081) (lf 106114751783081)) (lf 1892455) (lf 3244315)) (node (node (lf 1253401) (lf 84667764465690) (lf 1253401) (lf 1253401)) (node (lf 16980123821) (lf 11811815472) (lf 16980123821) (lf 16980123821)) (lf 1135037413930401964) (lf 3449251)) (node (node (lf 88521357615255) (lf 7305577260705321746440) (lf 88521357615255) (lf 88521357615255)) (node (lf 15570903238) (lf 140753058660456) (lf 15570903238) (lf 15570903238)) (lf 16980549813) (lf 1116979578335592478)) (node (node (lf 57727649128457) (lf 999876089399083020) (lf 57727649128457) (lf 57727649128457)) (lf 68725987057693) (lf 9445881521099734106302) (lf 1144052856904466556))) (node (node (node (lf 918828892453707914) (lf 806225706286743560) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16443187381) (lf 129752305074196) (lf 16443187381) (lf 16443187381)) (lf 1908841) (lf 3309873)) (node (node (lf 828750302635262088) (lf 1153019922709741616) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341807) (lf 8781695110963702595632) (lf 4228341807) (lf 4228341807)) (lf 62129856946225) (lf 13087506460)) (node (node (lf 8191210140627843104918) (lf 1044909887320621064) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14832738445) (lf 13872496543863466164280) (lf 954870335466537012)) (node (node (lf 163831125229612) (lf 8707908114877520871436) (lf 163831125229612) (lf 163831125229612)) (lf 69825498701911) (lf 70926889590881) (lf 123156845821996)))) (node (node (node (node (lf 7158066364012550996100) (lf 16912449648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 108861181181966) (lf 1433647) (lf 1433647)) (lf 53332555735073) (lf 1157564759124410560)) (node (node (lf 46732801187861) (lf 1071933684510515212) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 122056126218266) (lf 8120639541) (lf 8120639541)) (lf 128108474212521) (lf 3342661)) (node (node (lf 51129505521685) (lf 14765416540) (lf 51129505521685) (lf 51129505521685)) (node (lf 96718788228421268019740704) (lf 8781695123058330501190) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2007267) (lf 15033983072)) (node (node (lf 864779649745649816) (lf 5903651734897633214476) (lf 864779649745649816) (lf 864779649745649816)) (lf 6241820693) (lf 14020102025499227619436) (lf 13423370352))) (node (node (node (lf 13355835527) (lf 900815594528817196) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 8707854072781503954958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1876069) (lf 3244301)) (node (node (lf 5838675991) (lf 1153019920428040206) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 130852622024736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 68726792429613) (lf 3178861)) (node (node (lf 121506840682637) (lf 1071984266676387944) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 1153051255569743952) (lf 1728707) (lf 1728707)) (lf 8121131061) (lf 107212585173016)) (node (node (lf 6912598055) (lf 8191147079233580695564) (lf 6912598055) (lf 6912598055)) (lf 14832853203) (lf 115457138711704186634747966) (lf 1117018065000661092))) (node (node (node (lf 900812294652502148) (lf 116561655234644) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105564995961000) (lf 8560181044298291658772) (lf 105564995961000) (lf 105564995961000)) (lf 108203214782563847118569510) (lf 3277089)) (node (node (lf 10330428900450345598996) (lf 792721498770374688) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16979959965) (lf 1071953475720052784) (lf 16979959965) (lf 16979959965)) (lf 69826572574823) (lf 3219847)) (node (node (lf 88521357582479) (lf 693629114774667272) (lf 88521357582479) (lf 88521357582479)) (node (lf 15570903176) (lf 9445732885811436437596) (lf 15570903176) (lf 15570903176)) (lf 991351) (lf 878300894658461736)) (node (node (lf 128104447402121) (lf 120955675049996) (lf 128104447402121) (lf 128104447402121)) (lf 1567320846489067548) (lf 2105473) (lf 125354526933016))) (node (node (node (lf 86871016292486) (lf 12013600776) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123072213014) (lf 8781641052375011262484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 66528037642343) (lf 3359031)) (node (node (lf 1270046982769180699) (lf 1112510067527876678) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12953575611) (lf 1062958370958999622) (lf 12953575611) (lf 12953575611)) (lf 70926084202545) (lf 13087604776)) (node (node (lf 35736342749213) (lf 8191345235418162102280) (lf 35736342749213) (lf 35736342749213)) (lf 909393) (lf 1153058410315284664) (lf 107214464221236)) (node (node (lf 19998916654) (lf 666610815545278478) (lf 19998916654) (lf 19998916654)) (lf 123710025162911) (lf 70926889394241) (lf 12080513076))))) (node (node (node (node (node (lf 1138821) (lf 139650862661696) (lf 1138821) (lf 1138821)) (node (lf 368653) (lf 693632413309550606) (lf 368653) (lf 368653)) (lf 1144037465621479638) (lf 141304359002361)) (node (node (lf 1812111379) (lf 891789696731340812) (lf 1812111379) (lf 1812111379)) (node (lf 1564851) (lf 8707583863400931000346) (lf 1564851) (lf 1564851)) (lf 66528037642281) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 655411) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 129755660517446) (lf 12819325087) (lf 12819325087)) (lf 70926084186161) (lf 12080734260)) (node (node (lf 53330676293657) (lf 6493893502061884063756) (lf 53330676293657) (lf 53330676293657)) (lf 909407) (lf 8389615675) (lf 1144021520219095098))) (node (node (node (lf 1105927) (lf 7822194192156302082076) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 999877188910710798) (lf 97318524477583) (lf 97318524477583)) (lf 141302345490593) (lf 3252619)) (node (node (lf 86321931657349) (lf 806229005224329230) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639513) (lf 792721500716531744) (lf 8120639513) (lf 8120639513)) (lf 1117020816129196200) (lf 3342673)) (node (node (lf 10805813403) (lf 15973376110) (lf 10805813403) (lf 10805813403)) (node (lf 141300197744801) (lf 15570108496) (lf 141300197744801) (lf 141300197744801)) (lf 2023603) (lf 16644137080)) (node (node (lf 124256760676515) (lf 6493974566855176880140) (lf 124256760676515) (lf 124256760676515)) (lf 134154714497172) (lf 139105067180253) (lf 116561319690324))) (node (node (node (lf 145137145552902) (lf 1035937877001551916) (lf 145137145552902) (lf 145137145552902)) (node (lf 62126769446957) (lf 6493947549655459119124) (lf 62126769446957) (lf 62126769446957)) (lf 130307766132963) (lf 3227925)) (node (node (lf 10268893319) (lf 98416223453204) (lf 10268893319) (lf 10268893319)) (node (lf 12550840493) (lf 8707908125872637149216) (lf 12550840493) (lf 12550840493)) (lf 13429788193594314358828) (lf 3441009)) (node (node (lf 14832345229) (lf 630578719991365640) (lf 14832345229) (lf 14832345229)) (node (lf 1630279) (lf 140752253354076) (lf 1630279) (lf 1630279)) (lf 7852433461) (lf 1008913529384468508)) (node (node (lf 15503581351) (lf 108861046964236) (lf 15503581351) (lf 15503581351)) (lf 14967070875) (lf 141304358985919) (lf 136352529055856))) (node (node (node (lf 17985404941) (lf 1135030259722092640) (lf 17985404941) (lf 17985404941)) (node (lf 1482931) (lf 999880487445594132) (lf 1482931) (lf 1482931)) (lf 131407143526599) (lf 3162411)) (node (node (lf 88520954912905) (lf 1153009474127421472) (lf 88520954912905) (lf 88520954912905)) (node (lf 1135009372759752860) (lf 130853695766576) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 131407411994799) (lf 3359103)) (node (node (lf 87421577519247) (lf 108860778528776) (lf 87421577519247) (lf 87421577519247)) (node (lf 1794243) (lf 9445795937305731367006) (lf 1794243) (lf 1794243)) (lf 2089207) (lf 1144021519011135528)) (node (node (lf 828759099802173576) (lf 140746884644876) (lf 828759099802173576) (lf 828759099802173576)) (lf 9298167940976811344076) (lf 70927023808625) (lf 13423149096)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 720654011073822734) (lf 59926672416781) (lf 59926672416781)) (lf 1843297) (lf 141304358969537)) (node (node (lf 10403111059) (lf 98415686582284) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 8191147086930162090010) (lf 1564823) (lf 1564823)) (lf 128108608659657) (lf 3522881)) (node (node (lf 18143888236565) (lf 122052099571763) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325151) (lf 8560280150977884684358) (lf 17114325151) (lf 17114325151)) (lf 62129454063665) (lf 12886040640)) (node (node (lf 88521357631641) (lf 8559928838321111941132) (lf 88521357631641) (lf 88521357631641)) (lf 184725470445649) (lf 16980599003) (lf 107215269527616))) (node (node (node (lf 4764803079) (lf 8265006128515753967656) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 120955809267726) (lf 131403519221903) (lf 131403519221903)) (lf 1153045214564941984) (lf 3178761)) (node (node (lf 6641530511650192507012) (lf 9529876494) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526441) (lf 108862389141536) (lf 12953526441) (lf 12953526441)) (lf 16846266603) (lf 3342685)) (node (node (lf 10537361549) (lf 1071977669606621276) (lf 10537361549) (lf 10537361549)) (node (lf 17248559281) (lf 999920069864292432) (lf 17248559281) (lf 17248559281)) (lf 1859795) (lf 17046790270)) (node (node (lf 6778429485) (lf 8191075021639542636556) (lf 6778429485) (lf 6778429485)) (lf 122609976631495) (lf 17249050861) (lf 123158389456992))) (node (node (node (lf 110512261111941) (lf 1008900882047959084) (lf 110512261111941) (lf 110512261111941)) (node (lf 11216124835161333678124) (lf 7305703368091958116372) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 134155989721314) (lf 3490073)) (node (node (lf 10671546503) (lf 720660606197432346) (lf 10671546503) (lf 10671546503)) (node (lf 12953493677) (lf 8117459201921619902512) (lf 12953493677) (lf 12953493677)) (lf 1135037413930598604) (lf 3375481)) (node (node (lf 52229017165851) (lf 639585919246123016) (lf 52229017165851) (lf 52229017165851)) (node (lf 1035937878814244998) (lf 140752387571806) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16712114357) (lf 878300893987373086)) (node (node (lf 7046832169) (lf 8781541968785162420236) (lf 7046832169) (lf 7046832169)) (lf 1810525) (lf 140204578824415) (lf 1135043458626453624))) (node (node (node (lf 774704907278172292) (lf 1144052852273938544) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 120956211920916) (lf 1482805) (lf 1482805)) (lf 9076843046387410583718) (lf 3440943)) (node (node (lf 6789122479188201341064) (lf 12013928496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362592303) (lf 8781641067768174051376) (lf 4362592303) (lf 4362592303)) (lf 139654017663150) (lf 10201686040)) (node (node (lf 122608365592719) (lf 9127460872) (lf 122608365592719) (lf 122608365592719)) (lf 1925259) (lf 13872528070710259515496) (lf 107213927350316)) (node (node (lf 8560118009301034123400) (lf 9445723834631716569100) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9298154428528259072156) (lf 70927023743041) (lf 98967589650476)))) (node (node (node (node (lf 1597579) (lf 15033303136) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 96766553096206) (lf 130304007577741) (lf 130304007577741)) (lf 70925010329681) (lf 141304224555201)) (node (node (lf 29139004497941) (lf 1044933529236733964) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 1044919782925271066) (lf 1515577) (lf 1515577)) (lf 128108608430249) (lf 3227973)) (node (node (lf 51129237069845) (lf 135805524607056) (lf 51129237069845) (lf 51129237069845)) (node (lf 70922862469153) (lf 8560289158177139441734) (lf 70922862469153) (lf 70922862469153)) (lf 1007733) (lf 14228676692)) (node (node (lf 123708011454623) (lf 666609716033650700) (lf 123708011454623) (lf 123708011454623)) (lf 14698602707) (lf 9372081034554964132026) (lf 1135014321366990912))) (node (node (node (lf 13355786375) (lf 1117002670025932840) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410598) (lf 130851414065166) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 15504023779) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 1044933529370951694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622825) (lf 122056528871456) (lf 16711622825) (lf 16711622825)) (lf 68727060930661) (lf 3424615)) (node (node (lf 10805813397) (lf 1112516666208354398) (lf 10805813397) (lf 10805813397)) (node (lf 141300197630113) (lf 1044957166320730192) (lf 141300197630113) (lf 141300197630113)) (lf 2007157) (lf 878307490654584856)) (node (node (lf 1368103) (lf 792710505600253964) (lf 1368103) (lf 1368103)) (lf 1108003719927611542) (lf 16980549853) (lf 1144037459983581280))) (node (node (node (lf 900812293645844612) (lf 9298276011418640646208) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864788446912544936) (lf 891794095449096212) (lf 864788446912544936) (lf 864788446912544936)) (lf 61029942616135) (lf 3277083)) (node (node (lf 18143619768329) (lf 12013748250) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980123805) (lf 990888681219424304) (lf 16980123805) (lf 16980123805)) (lf 9298226494919463764140) (lf 3473785)) (node (node (lf 88521357615247) (lf 666607517010395144) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490503816) (lf 130857722298476) (lf 13490503816) (lf 13490503816)) (lf 16443547861) (lf 1134993976845107230)) (node (node (lf 89464347826477860678582280) (lf 1044912086343876620) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 68725718556701) (lf 9445881521099733975230) (lf 13423018008))) (node (node (node (lf 7527046286980775231620) (lf 806241099449761800) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098979476296319124) (lf 130851816718356) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 62129454243941) (lf 3375413)) (node (node (lf 1269787) (lf 135802974240838) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 8781713125362212110384) (lf 4228341791) (lf 4228341791)) (lf 70926084202601) (lf 10604339230)) (node (node (lf 8191210140627843104910) (lf 120955406614536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 15906480269) (lf 141303956283625) (lf 1008913530995081268)) (node (node (lf 19998818348) (lf 8781695091172493295628) (lf 19998818348) (lf 19998818348)) (lf 69825498701855) (lf 70926889590849) (lf 125355869110316)))) (node (node (node (node (lf 9463472261) (lf 17046683760) (lf 9463472261) (lf 9463472261)) (node (lf 3288719375) (lf 8117459183229922230286) (lf 3288719375) (lf 3288719375)) (lf 70925010313249) (lf 1157564759124213952)) (node (node (lf 10182981046451145187346) (lf 1071955127001006092) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4362543145) (lf 127553684439066) (lf 4362543145) (lf 4362543145)) (lf 136904835670185) (lf 3211591)) (node (node (lf 51129505521677) (lf 16577708126) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664302850080) (lf 9445777909713082318918) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 2007251) (lf 15302418532)) (node (node (lf 8265006124671624773784) (lf 6493947545257412608012) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 121510330785941) (lf 14020102025499227619420) (lf 138551888470140))) (node (node (node (lf 13355901063) (lf 810742498443296812) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 8781641049076476379150) (lf 1450033) (lf 1450033)) (lf 7315726437) (lf 3260685)) (node (node (lf 5838659603) (lf 720657307662549012) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078618) (lf 8707854082677108604960) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1639378441600868452) (lf 3195245)) (node (node (lf 14832378013) (lf 1112519965414375528) (lf 14832378013) (lf 14832378013)) (node (lf 1859779) (lf 122060555403356) (lf 1859779) (lf 1859779)) (lf 8389566565) (lf 878288799225069596)) (node (node (lf 11745435815) (lf 8560081960708442816524) (lf 11745435815) (lf 11745435815)) (lf 16846135515) (lf 115457138711704186634616894) (lf 1135032463510175844))) (node (node (node (lf 1155211) (lf 1035953272043389028) (lf 1155211) (lf 1155211)) (node (lf 105564995944616) (lf 8707754996888236507156) (lf 105564995944616) (lf 105564995944616)) (lf 128108608643271) (lf 3195173)) (node (node (lf 10330428896601853558792) (lf 87966299349024) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864793395117523100) (lf 120958090969136) (lf 864793395117523100) (lf 864793395117523100)) (lf 62129856897071) (lf 3375485)) (node (node (lf 122606352326807) (lf 8781343808202534502408) (lf 122606352326807) (lf 122606352326807)) (node (lf 1679555) (lf 8781695135152958406748) (lf 1679555) (lf 1679555)) (lf 1040503) (lf 1026927928699289640)) (node (node (lf 101716705222793) (lf 122055186694156) (lf 101716705222793) (lf 101716705222793)) (lf 139103322218709) (lf 70927023841401) (lf 94568469331996))) (node (node (node (lf 95667109314694) (lf 990890333439754248) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515699) (lf 8781650059574266019860) (lf 1515699) (lf 1515699)) (lf 66527500754985) (lf 3408183)) (node (node (lf 1270046982634954770) (lf 999907980940656710) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12953575599) (lf 1071965570347958342) (lf 12953575599) (lf 12953575599)) (lf 62129856716849) (lf 11543863340)) (node (node (lf 35736342749209) (lf 8781641045777941495816) (lf 35736342749209) (lf 35736342749209)) (lf 663567) (lf 1121531563521933496) (lf 1116999922052169780)) (node (node (lf 1417261) (lf 81373390077966) (lf 1417261) (lf 1417261)) (lf 140202833862815) (lf 70926621089889) (lf 12483166266))))))
set_option maxRecDepth 524288 in
private def p17676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ac2fb87d2830b269c08c8aaa830710941f6417f8d2a1a8a0bec6430d0e1a9a0b9c5650af903262b285f0818701a431e8049002b1b34319400d8aca1602003c0070e56003416b8014801b1c8c00a817b001a05cc0be801502f6182c06180c8801b00340bec0070e561c8c00a817b0c2e05ce17586f681870db420580c3080d05c65e786e681571b7435f40a98bba05441d54015815205ec055801506de13bc0b8870282a315945c940ab80c6018434840a9802a02a43878ae9000e0db40558151081a1cbc2f5856b02fe1c9c0c1872a81571d643ab85eb0eaa15940c1817e815300541b681730e1e05fc2ee800702f6018c02f80c90dee05f4395842305e205243098093015602a439387150e0e0a8c29d868a802b001c0bd80150f6e1cac304817b07c610ca0c1c2b9172505c6030817082e7102c0644171942e088c57340c380c6018418080d102e10056187870e800f0a6438d8183002a001c06186ee800f032400a8183053205ec0038184819305ec031806102e62862061c06102f6018c0c086f7060205c416982c305221bfc385823503e61c0a003c2b1000e02ac079401585321664006c36d06ca1bcc1f686e8800f005c00a8007001a0324061418585321c6c2cc836d06ca0f9c38a83d115bd060e14c817b0e361c3c2fe830f0306061c0c283070dde1bcc0628b6d01e50a6614c872380c6018450b814d15150a6614c86f68dd3018c02f8be5133e1a1608f8a8c857b098c15e4299853205ec1b7806300c21edc397870f060205c43918291046a1c0c27784e115cd0c1e0318061050a0a040b842eb80c601845ee429982f60bac57485e505321edc397429985321bda175c5dd05322f8c0bd806300c21bdc3db817307e61cbc2af858505d60bcc2df86ef0dce0a84374868906310bae39785850abe018c0bd806102e60fcc02f80c502e20a04175830701e61c2c5b685bf04c61bcc37586e30d0a0af45f2c111022626ea5b6c06300c203140b882eb02e60fcc3978b6d0abe16142df86890a8f1ba4373429997c60c440bd806300be052c1788be50bba05fc0be8149012602a405587070e2a0a642a3868b84e21a2c18c4be397c6108c5f2cae90bf61c8a5f1cbe314331bdc0a8c06300c20544547814d143105460318061029e05445014be382f6018c03087b702e6108c57485e50e5d2f8604380fa96db018c03080c5015205c4383830116da1c3a34ac6dd0d292f7e34b834297bb0c0419c828502e12f6e07d8bd9970618e25ebcbd500cd17c624f85f097ab0d04372c6430d0e1a72348c30b046a0a440b8468f8d1e1a44372430f82f6018c00b8015000e0034030818302e61014187817101861c6c0c386ee83071bdc0c1871a82ff1bdc0bf86ee97a7026c13846838dd21a0a1f1c3e302fb1bcc0be86f697a3070423746cb85fe1b2a522c4470a6905de0bb82708db3159415b8a448d9706fc12a82348d53159424d857a8c5715945224575861a13b21d5c62b07550e462ae853b072215d45e786a88c571b2c36c427184c209c22e9c5670b16174a0bec17d0e1d037e31580de979f1ba436747b780c601841ff81728f1b09a42ca82be87a702741e980f914911b663cc86030f6d1b5e34686d38daa1b4a315c62b0db11b2e2f485eb0f19199633286cb0dad05de33c86d082e705cc1478176933b045c4ce4bcd8aca152c52682830af519362b2854f055a15ea06ec64d01b9293621b846e8d171a2c33cc6e30cf119f62ca85d68c5b18b433e827c8d6b1ba435a4a458a9215ea364c6cb0d911f4608f8a448f9b156413b464f82320444526462b8c56193a3c8c2690ace165429a427784ce09da146c7cd0fa217943c8423b8b16175211cc239051a08ea5e2c09f0d321926362864890db0f04082486b8aca152c5e444538aca2f12226c569038a10ec23640f5889a147422940f181ea0a14078485590aa21ac2f2886c8c23184418185d68d8304d435dc05f004601c2245c69b091618a631486ba8d2f1b04340c6cd0d2d19be1ba8023028601c2112c22504fa19bc36a8680869f0cec1a747b18aca17c615b858087571f443d885f10f210e961d2851f07552f2e28d852b074507c60e0847083d707ac14181f097930adc2bf40c3818a030c204836d00392f1e15c8580978b0ae42bf4bc380c201fa5e0c1c7086e11b25dfc0d1080a0c3c1da852b0bad2ef61058069049a2eee31d86dd0ce52ee6030807d00fe015c02a80d106160ad45bc4bb78a060eb25dac6db0ccd2ece21f8342976318fc5d7c6c50d592eb622283429757074c024466d8c5219b25d4c4ab06e12e9e1a186278c4e1a5a5d2c343036a2e8e34d86638d62198a5d0c3c30a692e7e2d98534973b12ac26946458c8a07da334c6dd0cd11916322866897370f1c1b84b99839a2e5e0178048972b08840fb4b938a9215f25c8c1cf088606ca5c7c1e300ad19860d986610c4f189c31e8068971b197c36e8630971713d42604b8984fa19dc374867c970f199c36d8638814f0c3c2c580a6970b039414a4b838db61942322c6dd0c892e0611181f696ff1b0c358864096fb18f45bdc6cd0cc10eb622084c087230e441d640a78ace0ffc30485d68147028c053801c96f315a40e0829496ef159c2748b75838e11ca5b9c1c108d92dc606483b496df07840ed829496db0a6418c445b886a116a2b7c55d0add) (ReplayFast.packedGroup 6 0x315a63ac3ed07d2154c2c68534800300040234c5798ae2fec6124c7382d61c9a638c6250b39318610b807297e700a462b86310ca63182366c6cd00a9069e0e2843b034d2e2e2228b8a8d5700c43ca868701d62f8a20ac1dd17e5053e0a7841517061aaa3cac07d0f2a2f0a624cc4900d931be1188233052931b61cf8c4697f305b40b782948f2b0c2c5fc439987321e52635c41507b504b6096808d021131a60a58082829f053c07d4bf5807200ec14a416982d22fd2633c33b17513196071829498c7010414a4c61829a2f8262fc087013d31761b985b307420fba5cdc4ab00c62e6a62dc1d3172d3166624806698af03640234c55803e01c232ac377042e01d2323c6470ca930be2a78c2e8ab702bc2ad80b098a7058c3aa4c5180fe0eac3aa4c4f88520fb2626c20b1897110c5d34c498dca0d0a623c4af188b12b429a4b81840e2e02059c0b30361310e1018068973f0dcc1b883ed095e2e7a620cb390a6a12bc1b84c3f88da14bc1da4c3d949a13b261dc4ab0ded30be1568172817330bc5cb40b384de002605c8009016530e610581cd018530de0e98c19186b2fec02447238dc608bc03f816102ba0eac5b7833304b9169e2d985a716721c8c29a4c3382ae300a618c20b173230be5f78068985b04841ce8bd6982b30540344c2b873a027a614c5a90a69309e1b985ad099d30961ce834097ff000c5ff4bb5976a2ffa2cac6230c42162c2ed4309861216542ed4a4588922912611c43708d930865c381f6983f01f401c8294970b03b45c24c1d8762034a60dc64300cd30662218342982b2e5c0d58342980b305460b46a78b921a9a1cac4450d7a1312048c39501211afe35f85c91809101e2e48406982f021c08b80fa982b19445e84c13806e0072608c59b0a0e130a607c21f03ed30365fd83429817111431b46ab8d560f6a34bc69700a530262e48c0788c208742784c0586d613aa601c123177130060f1825c97ff18e40354bfd824201b236ec1230db92f461ce8344977302340824b1b845e2f0a57dc20f00d1038607080e905291b8e11780808dc300f404146dd811a02c20fcc21f03f11b6e230834e8d0f07640ef82948c9f00f403e45bf80622ee202cc02100b115ce08a864e88b7158422d445d8ac2117222cc56108b115762ae85728ae315742b8455f8abe16fa2e0c55f0b8116f62af85bc8cff2bec1bc8b1a8cb31a1c32c464b8d0e192a32fc6dd0cbd189637186e080071b6c001427d8cfe09f2001c62500052f36092807106c20412146c2fb05192f262b48bd085d70e64175423b8ace08ea354c2b70d5112362468bcc949b15a452646118ace1842436c06310d92efe2b38bbe978f15945e34bc18aca2f225bac569178107c62b481f0820f018c083410980c60422085c06302150d4619d835086970cec1a5408380c2020a15fc269057d176e2b385da8bab159c2ea410580c6041203ac05f00e901de02f807680df017c037457f8aca15fa2bdc5650af517662b385d8812309b4048446f8ad211ba5b9c56916e911ce2b4847288d715a42354b718ad22dca236c56908d911c62b48470869b0cec1a641a784d6069a03ec06100f901ce02f807280e3017c03847038ad62dc21d9c56b07650ee62b583b8876b15ac1da45278a4e1c0a435c49b10d519be02f866e97b704540438bdb00d92fee34a863096730efc59c4bf9844e0a522c0c3bb084a16025fbc22f09d92db61088445174d1a5e0198035052918de1a18697098104f602f8375027a2db202ec6870c6d016e02d800500b901fe030803b046201fa5fac16705292ce61de853495f72bec1c0838316712fce0f282948ca71b743294bf18952129c21b84728d6701841e3816b0d652fbe318863b8dba18ea391c33d06e11b1603187228d5b1ab4362869897d30e744ff46b38d6604122c9c5930531199e5f4866697c700c401080528dab14d45f1833f06e11ade36a86b697db109c2e4861e97d70e4c29a46b3801e01f232dc6b30cb52f7e21f8ba68d9b03141f146bd8d7a1b6c33381f6875b0eb421f8bde876f15ac06883b681430284323c6cd0c8d19463288be98db61a4a5f3c1bf046d060e1dd818297cb0dc45f1c4b3096214d2040c06101012f7619a82950af2188a57fc14b03152bee58d8aff070e2bea58dc37d06f62c6a35fc4270d7d2f3e2e484ee97270cfc29a4b6d803e01c255bc41307b92a365da86bc9433039c02a467d841e19f23e9c21d03ed1ede0188bc28c871a1c321479988420e3a32ec6c50cb919c633386db0ce11e562b583b68eb30eec205475787761724211840a8e4f017c393475580c21c9e018807c8e4702341e381048e2b15ac2b3840c8e1715ac2b384068e070a24298846c8def118427646ef8886074c245c48b06851ba603386390c761b6c36e86510c6203ec00080488dcf04fc0d246578d8a195a361c41d16891afe2e4840a8b4b16942d585348d63073c5de46a786c61184275467d8cfa01a219ac327066a0a52348c35f06ca1a2e136826b003919f65bf84c28ceb07340d84633967e107455b45f18d6219d22ebc5c90c3516060b184088afb1abc1ed405983ca03ac02c43e380ae015415a80f2875705740b08294861f10741c743078d621b0a175c0cd07690b0e2b383090cf90a662b385d6851b16142af85e109c216f20f9c28d03e61e542ef879883e7)) (q (ReplayFast.packedGroup 6 0x47c46a88c50c7e04ac5d786c5156e243a421c5af0b7216640fe884301fe028446788be91bb080c41f48cf993e047c20e863f175e0f7245fc8dd11ce233c45f85110836082c095884f0d8a10ba421c5af0b72098447888e51262144418b820310860b4441f4d2d86ba0d3a695c1630101307e046810a97ef0b8409382be9043146c294844e8ff700f43278d2506a10c861d58c1e83fb2084268832103fa096a190c26304c21fea067c22f09562fdc58d825904b6020406782af06422de2694c4ad08d934962b580d1052932762d78ca898cb15a464e40e1826e03840ce41fd843a07f2434c46117ed07f613181fc83db096412d82af03d91a5e632869683070dcc2dc813f030516ee22b84f70b7621a2662c03100c21a1c0278cc49a2f15442274d1581c62f8a687c11f18b121b62cc84d08ff70b1416887fa8caf048c436439584120e522e9c5d31a2d110608c865684230844220414f8226053a205c427081530762f98d0e976f08145db403f807e30720fcc20503f134261bb8d248abf11dc68a42f985f2157a666c429199932d61ba8cb49a0f05bc186808299430dd465042eb8ad60baa354c54b0d5107f60fe866d0c82325a5bec5b906e63422411c5b909a1208621e8261040e2df2403c821100e17dc4114cdb86e6341a630c32d04bd2e1e1e08cda83f72e1c0fd4b81970219b46304d27862e093a5ecc5b91a4d2dfe0aa819c81ff04644318bd901fd241e1bf89068dbb008407386dc81ff099413180fe8aeb15d42754437886e12445b840a184ca09845bf839d014106d621e82610369028609080a10c7919d61308674971708345c54d27878204cc1f74c6b823a31aa692c21900e5348e0a08c5497fb110c62c4a1980422862372c6e517f9348615c81729a3f058420a4d1d821e2f8264acb7b0cd52fbe5f7804a97bf2dbc12f4b9388863252325c20f17bd15f619e8b9283ab075461a8bb2800310741ce80d9023a15f402e864b0001317e0878c5e97730f1c5dc4d1b839a080401480490c6219a46074d1980622c6a03bc37700ed345e2ec82c306060b922cfc5870b3d151629f8587096e1672138c54504e134560de84df08b5344e152857099af1b4c1538cd682f303440bc4d11857e0c1412b4d0f8a72121c2b84d0d8a8609c20a8c61505660542678c20913c52df60348b7d0369195e32b8cf09a0b16c41f6455f8b12157a18ecd05063915fe15587cc8a9f153c156857e9a17342c54181191569342e088811f1535342610a84d49a0f16e426a4d058dae157238dc71d0e360072303c60702a12f360ab8bcd001e01f2366c30b00aa015c65c86cd01d606fc14a4d0380ae32e420a4d018a9a114a205c5cd02ca102a5e3c0c9178e014a07dc11f00d5022604480bb01f51aee01e801c825304a435d4cff81b2339a67ec03700ad33ee1b4801c980708bc41a486d811a300c1e4886d0ab60e8c0584cf9800a01ba67bc037069d33d606a840f0345076601881df03b20eac04146e7865a1b9a679c13b042601ba098c37502623152047c08f02aa0412678c11901f533be0c8864e994b0d846524ced8a1e0e3a5d2c4ab06e6329c2c98370898b2eb434d866d060e11141048ba503f6131413782bb0b320b9a675c377043201d2674c029186d0f6635683d8983703441da46af87ba306c3574ce7839a012a672c1630c9d338e194825699c316bc2684c938776108c6494225844a07ea631c03f18c5337e0b5810a99bb14441c74cdb86760dc266cc03d0699335e29d855c9483110c2228a4099ab0dd40a3807699a711842768235007a33461da8350981b04fc1724047981a011a667c3310341333609f8ccb8b620faa664c4471671331e23383508caf195c31f806c998b032c00e46eb888a27d203dc02900f516162c2847f0b3e18943754cc3989a280a63dc53d18f51b1e36986c68d071a0c36f4cc18c4e0d0265fc5690ace13aa65ec029009113d610784f509850fc60908b7f17620f6a1f5c3eb06c20fc265dc30b046d2fce0878bf28313043420781889973033c0628054996f007c26c4cb5828e084c03a4cb3865a096a658c3310349196632c86ae995f0d0435683da995b0ddc35d4c618c8201a25bfc12100cd218e08c806689b30ddc63044d189a20d8c26c4611838e11b22c7c58b07f618422c6c58d0b1e0dc217dc2fb0b79218623c845a90bf08cc0b080808db70d4c01b86da906f188430f8549178111062208b7e906b00f45e1447f8b0a16f223dc47b106e20d423c883288f711ec242847f10bd11ee431847b10c132ae25584d49953162c14c4ca787760dc2652c36b09a5328e1b583e89943008c0a18076993f047c0334bb98246056c5dc4c9d8aca128a622c4d909a616346224bff840e2ffa64dc16300f932660b181a0992f081c0344c9583a6081c3304c938b5a0f9a61ec4ab045e01fc61e84d296ff13045bf80689923058c3714c8f88460fb25f2c33b17c932362328294991712ac27746c582d61b12644c66b16f606ca643c3430ccf199c0fb4ba397460d0a634c21d18d12ede28183ac97472e8c0d942f5840a2eda112c2f5044932163ca816d82da01f2641c5c909d53206393830b0f6d31fe0b7872698fb08140fb45bf806e0d3c2df834c98d70e7461286ad18d531ee14e857098f30a4411b4c778d321a74324805d0003000404f4c57805e) (ReplayFast.packedGroup 6 0x19b4352838f0a021414317438d91da01845d68693170618c42828ae90eae052c0b588ef15160e3468e8a528c63111410486368c5f2b8c5748c0917a916de20e8ade898f0de4566438d86ea0eec1c683a117c9101e04a8ae4871b0dd41dd8be50b6e131a137c34d06a211841ae418d88d20d4204acc1f0129061e1ce8ab4812b2aec0c38803012a307c1bd8b4b0c5e32941be818d0d3619b42588b570a22143c5a88b5908c2172465d84f0831b32941be8b5709620e346468a75039a0d041cd8201080e18c431a865f0cd219740d881f704de087412186e1029606340c580d5021a0022203c2010a22323460c81cd009603545a88b5908c21724278821d03ee19ac5bd84068c5f1a8c352865f0d2a00540e6804b01aa0364203c1cd06820e6c10081b104de29d40a08008812b307c04a40b386ba20ca04ac80306ea0184059837d06f602543178b4b07762d5c203892314ea0e841cf8be4880f0eec4918407124a3372317c65306820e6c317465381b21a7402e8ce68c5f03641be81cd009618c43298b57028e0dec1ba862f0a222d2c5e78b588c5f0dec1c7840f08420fac47985b116cd025604a869d00ba2e645834095812a0dec1a0839b14be18c4317865f039a08040d8826f028e29d401180b7010a2b4a5e7c5b11035297e52f83bb17322c6204ac0d919ce18c4317865f0d2a0d040e6820103620254569c003005e2c1a52fcce701aa036452f8ca10286131c16d800881671a8c34a834107362b4c53a8ca1028e07fc35280150d46197c0e6804b01aa02ca52fcb9914bd2b4e352801519fd130e10284c2924b0dd420783e9028629d2258c30f1685101e5ac842306760dd41dd8ca7096229d45ac8143080e0ebc63a48f396b21d5c0a5816b179d206e1dd8c8e9007307c4bc44c786ea050c1f742419372307c4f1407f80fe242c03f88ed030e0de44754187983e249203fc07f15aa061c118cbad0d36070e2228240830f2ca403fc1871006331403f8c1f155105a61478c7882631a6c071c307098d028e2228ba280ff307c40d80a309e6070c09880eb01c623bc573872700fe05a46924131983e206c0e187271902031409841c3814613cc40d8c1f18fe05b43db81c301d623bc14a823106f22b4a0e1c727029631cc47940a3983e028c698413182ea04c45708a5318d62b7a051cc1f1036007c018806118e631fc0b687270f6e052c69188f3046e070c60581ff00de01cc1af80a291e731f44794d23803e00c403f8c7d11e603ac14a86911a4523ce5458adf0ca2294a40dcc1f003e00c4029805506aa125c40d850509e623cc47ac37b15c123ce00f803100c234cc34588f511e60da4641481b8062007c02a8053093a111440d4d3398fe05b420a4d3186f234be1bd8ad09a4b32040ba8726998b061c6524cbb843a08040fb4b2186fa0de45904ca586f22c1a646cc25168531f61ba814718a9022e01080e3011602c2620c5111a4d05fe0bf8c18937b0dec4de480386f2200a4fcc0c50529200e4e3818793f21edc619818715c91f760a0806e830f1edc018833b00c2007c34585bf06a630cc55d80f516a2073c22187eb068601440df81e9055e1a043ee88030d4a061c6764c33843a30ae5d6869b0cda2f5610481f693f3278c4dc8bd50db627e25eac9e1087e14245ea4c1f8a1211145eac20d0c6d2bd628084f315e92f3e68e8aa097630dec5a542f585ea2a365468c7c971f106431944c186a60164646834e84830834183824109812e1e08980d9010e30aa120c66d0cc606cc12081f68d7b083435e8b5c815702ac3394b79878e307a5aec445098308342604a858c9e32ec41a49f9950a0df44fc4a85841a27945c58a8d172921a61ba8b868fa312ac434412d878204b2180c22b01020c0412d45738ae61f4408d812115091f462b987d114912b1608c8ab7176201b20b6c03902d92ade08c83dc943305ac041800f021526162b3856b02c61032498c33b06b21c4a48dc32d05d1243e1b0836b09a9243601d8794920f08ac04048f1807a193c0ae879491db15a42b5803d06a1239e1c983a291cb2f5403648df8456058404148dd917e016a328cc250ca2305a46cc4110836261246ac33303c2097a468c91d073a232219bc0e717c5033e1178d2b10be12ac27780cf04b614b419b82989047085441146e58dca3092467c41108362b12465c4431745231645f88350456089c327833b006201840108d1517c61a2c07586ab1a4a23062b48350917f20d4115864f1a3200c40f181df117e013c1a7834d0a4e03445bc48bf83be078c41a822b044e193c19d8d190062018434585bf1a4a0d442b4844d198922be018802110870d5402b484186e6310241fc4ab179d1b160188c84859300c40108b8e84c3099c13482e683fb09b4134810883f70df453b4167883210845ae410780fa059c3ca40a1820e02820dac16b00f90286050821511d9028648380a1115d05f60188a18814302840fe88ed188619043318203036904ae0bf838e820f098c10181fb188503fe0be8c428143134465285b90256041c48680ff0142235461988c4820f13442d78ca503fa20fc07f80a1020e236436288d0820f16bc130812702ae30cc08388c111960b2428888dc907f13442d785b911e224c4362c5110406098c130883f05922102095c5af0b721664421891b121a237c07f80a1193e))) (q (q (ReplayFast.packedGroup 6 0x10c40ec825902ce1fd2079c7b7045600c40f180f300fa05ac10a80ad04be0ca40a48ba705a10526032857302921f7a12cc4a919f907c6103805b03e222fc07241d986aa10c40ec41f18f6e087401881f100fa05ac0568259115e07dc2b98bb484b30854018807d02d608ac10e825f06520964168825d887a321a12cc065074a15cc0a480ed104d02b6018807d02d61edc115822700b634640308373077616e433e83fd015a0d5419d83511a520dc2056c5b906e608541a9825904be2df421e8449065212bc1a182bf0d3a190c036810d05ce0fbc13b80ad17c507c63db80f3043a11ec55c41d98c9e0dcc2dc825d0cfa05d41b582850516135c5ba87fa830f085463b40f380b634641a9867e81db061c52540e583c60d5202dc20701e6129446e8d1900b607c407282511092211c076847d08ee212c435884481db077c018807d02ba114a072c1c91196314c68c84b10996076202dc0f3094a237401888df1a32016c3db822708e20b2407280ed08a7314c0188d190962132c3ca42c9894e2e14290853108a60b22291c387165d132e49b8387127d12c649e83871269129e28c85230aca0b22252c2070f6e0ac43db821d01e62db445784c9042a1fc223dc66718310b26227847a856309443f8425d8b7212c2079cb6d0062078c02d80f311be09741138ce7094a248c5c2425d81e6078c02d8031180103ce1648b6d04ba087411384c903c6129c01880570016016c1648d1900c201f406282b101e633645f844c99576081c53a811b19f909760f1805b05920972252c5650ad2146429184a482cf10740b344a98236047c53242b1818a03cc15882b904be12a426484cb06e20e5c20183b484bb00c412e4cfd984201b212ec08304ba031415880f299eb155c1d1852f089d331616b8c8f840e312a55fc39d1685027e6128699175e19241ce8651010e297c0a58cf5013d26066478c5891b32db459442d791b20b5c1bf8b2692fb0e141bf8af884b313442698b9d04be0964256815116e6128a46ccabf05ae081c46c897d070a2be24bec06907162cac25586f7043a308246cc37f05ad1a5e46c897d082e260216bcabf040e331451942d18042319426885b505a2054416b84a3038e33f41d185330d2d33f6010808b016e09b414a4ce783c608546304cc5944633146654c45842a13442da8c4499bb04dc19681a499970de450e4cc580d21904336837d146e12ac23087d309d932ee1bc8a1e99430dec5184c8f887a208a456c8ab115a14d2646c21519c132261b583ee957f2afc5b68c88954b04445524abf96da28d2091c08d024602ba543cabf02322a1a644c37f165132061a9834c825704ac1a1486d90da0f7263fc5a10a69135e2dc837309ad149629283a298f30c0c27740b584da02d2253c5690aca129a63bc32f04bd31d615f82e0915f23144574b6f96de0962631c1d303652f96194825c9783099c5f24837865e095a2edc44519122f522cac595106e2f0428d85da97e30ae45f843958b360e5246ec03111be3464476883511ba0d3c1138527170930066008193010530c609f82e281c7038c32044a588a21292603cc6307620d425f7c56709e12ade20d8ab6826311140988bac974f10f45d34b5d8aca159c3104b598d162e1259ac1a5018a068250ccb2311fb0e7453148f3966a1b94536408f811e2dba472cc2100d11afe1a98cfc8cfb0f9c1f6839b021a2392258c3c102660fb20e1c8ed11f901fe0e18ae516da01fa1c7c1cd17de310a0e1c07f071e070c594438f98ea12c41c7807e87d7058c35f438f87d6082c1c743eb983e0fac2888b591762314c0b186bf12f211846188b0687d70de41bd8b0711e62d2c01e8979179e073410e8bbc871f0e3c27f850916ad0e3e0348cc10c760df41cd86a316ae0e3c33e840f07a216641f58b4491e7314c36d8b02896301fc2588afb0c820c1c2848b5c8eaf0f1c50c44b180fe080c55d8c750eae01fc034863b0d460dec660837d0c8219b41cd8b57169629d4258851116b217241bc81f7180e2c1a258c4b1071d1d5e03f806906f618f4340837d191a2d5c5a588f30a222d643ab814b02d62f6c55048f380d218ec351837b16960df45ab8639170623cc1c74c7580fe31d40e1cafb0386190263ac07f040601fc034863d0d020d0c5a8c44316a112c62078abb096210840a28ccb16b123ce21088f2816b099c05a4c738a0e349a605c1710b790fae09f83ea97cb0aa414a4bcd8d0230625b2c37b16c90eb628083ac95a720d40e38a8484632b4c5e6407f80fe2f941188ad497cb01fc5944bcf82c6020a32cc4e90945131e52f8659182d01fe263807e91eb0dec5e744f389e6302a263cbe511ea33942634be5983e0dec5f24c0986fa2d5a5f2cb4b19ca32925e7c37d15e12d9e2088aeb984a1ab452f4ad3800a06760ab807c801f01f400780af0552067252fc39d022e0f6a492c37b10670df45a64803888608045d14161869e193c232816102ba08ee20a8b8500b50256305823a80ff01fc04a880315a91c0e1c98703015d200e4b7863716511bbe1a6865f891e0d42329c0d914c518de222820d039a2e8a1c6c0d9184a0e7408e8c76812b01fc1208095071a18d61be8ae6871b02541c688f48c631a8c187440786f62baa1c6c407012a131c1c68aa88c5f140422a86ee871b00f413783af071a16dc5d6869b0d02) (ReplayFast.packedGroup 6 0x16e4171810d0ed201ac1bf88bc80d71b9c33e861f01de08fc143827f067209a413385b905c604340358769028a233409988db0c722e0c359808102962f823b4c61f0cfa01ac31d86a30d7a1e6447146e78dce238c35e86730c761a8c25586b301de13b423087690f2a0c3c49947958c761a8c2108cec8dcf238c33e867306f20dfc31f865d0d6603bc48288fb0dce22aa3b4c8e30cfa19cc1bf863f0cba1acc0778941125a22dc373c421062e047c57f80808d7b1acc077851109fe143c35e8943128212ac37b837912091b16143828b010213bc2e481748d7b03bc27f892701de143c35984ab06f60de427785c9126a1bdc47f46738cfa310c07745d98bb219ca359c67d01de310c10e861f18411ac61bc88f88d2b0a24143853305161a52355c50f0d611a562308c8319a5187e30f867d8b3e224a334c41d073a32ba30fc20301dd167e2cf861e8ccf007c039459f8b3e191e00f8d088c3f167c25880ef047e01fc60f8901070a22e22ecc66903ed167e077823f0bb208642cf888100fe142443985db843e1af22cfc0ef0bb208640ff827f051208fc0f381cd047e0a24143807f014608d42cf88b88bb309fc14480ef047e079c29885210a66099c2ec82010fc61fbc0d687f708a23424254802310fe21d41d4839d0fe5176613f828901de08fc0f381cd04021f8a2ddc1cd10f1167e10f87e48963017c00f84b082cf05140b345798b5e0b82077c0ef0a4f0dfc45844cb8a6214b4290853306fe22b2137cb9305ad098667482d6825b18ec34a805d182903be47180ef06f623bc096826106f209a41368889118623fc61688fb0776337c2654261809a0cec030826b04da00f4012801c82cf16e4130412d81de23bc1348167025a09bc44984cb96da132c1bc88d30222260227dc4ab16f9132e1bc890084df09a40b3812d009a0184143828b007a224c5b684cb09f608bc3708175077609d45c9893b08c209bc20284f084eb0dcc63341679126059c48e841d023e0de464f8c590c7e0df421e865d175e0f742cc82751202148e10a84d084eb1664493822f0dc2052c0c5831104d2099c17082151245059e5b6889281df23bc27d822f163620d400280ef02ce0de446140ef91de0134145827f012603bc27d822f106a09d41bc887884eb036413a44fb86fa249a27bc22f095613b2265c04d10f912c6135826d0676304a099c133096113262a1859e80ef086403b44b1878207f2254c1470b72086413044a79212249c27f88ee894b1124420443186fa10c2245c5a508e111ee01e81b488e3188c30f85790b9a0a5222bc1d3009510e621c846c88a7156429a443196da2742199cc170c8e2e1a168c44919910b2609786b28563265c1c689d284ef05ac5bc427586ae1f5a12ec02302cd096608a8a9483e30dec5a441878ed206b43b6416784261f720abc2090365052600f8cf2809b055c0a4804d1a322d5a0a4c14902af30cc3db4149809a0df459441078412176a079c031033903ae1bd89de809b03ac6298cb7009a346407980e513b103ce0758c53196e013413b40eb81e6231465b80eb03c60d54010803100fa013465c814906fa055a075ccb701e603ac0268d150292061c44a81ff04be34540ab80210f6e08ac113803100c21aac5e088a50d1613ec3b081a90ef903ce018807d0f6e08ac0758cb7009a34640f880f302da05ac08382590392077c45f816704ba110c13a8457091613dc4f342759146227c343425d911a22243624259996e01344e880f302da03ac0ff8cb7009a00c468c825f06fa228c44f83290f29041e0ff818704aa0972079c0f3117e09640f887b70456089c65b804d1a32041c2ec827513c9041e07982590f6e09540ef81f1045603ac0ff8cb7009a00c4448888f020d03ce65b804d1a3227943db822b1a32061c2ec825903e2089c07581ff009a097c13a81f10f6e08ac1138cb7009a346444780f310460ca461187fa84eb11c465b827484ef0e1c4ef427593ae27544e285bb13b5041e083825d991a16bc2bf882118e9096665b804d1a3203920f8c1e301d607fc12f8cb7009a34640f889d91122223c19486c5070e27520f8c04d1a3232dc0ecc37d13c9059e018889711321e52075c0eb0f6e23140b388af06aa0ac20b3c7b70456087465b804d03c63454643843d18ca224c35541578f6e08ac68c88a3113e1aaa0a4c7b70456224444786aa81e726a44cb89d518d6274a075c04d196e03ac3db821d0cce266461289dc81d71edc10e825d104503961be80ad86f627ca02dc11f1549013602d804d11b1016e0568c53009a2db45d8404d815a016c02688c501ca0cda026c207015a314c68c8149009a29b41c38a66809b052468c8031015a314c075805b06aa193c0ae80f3117e018446f833b11da20d4113804d02ae1b940c381670dce148c4794149815a016c07583551a32193c41a821d02ae05240fd4167842a23b4478833306760184677842b0b72303448d82bf04ea14ac29488408293052408a8cfc829311ec54f40f38a66149c668404d809a2d62075cce7015b03ac05687b7043a2db426440eb918a02b43db822b044e016c5b6835503c634545f180eb01e6245448b829481e702b45b68d19164102b61038167006201f40b580f300b60d5445f88c5042a02b40a44167842a03cc0f887b70456089c10e805b1a320d5445f88c5030e)) (q (ReplayFast.packedGroup 6 0x9b40ba40298052075217ac21f05e903be07786908d9b1b3403e47df86ba33623eec2b30af50c2e18589f88477153469041dd83c61afa01ac14719d500ce0ee8035006608ea0eec05500ae07745c2479988ea0b5a1efc3df074519c633887988faf081c5c047b7840e232a338c06b16da19c4449479980ce2422338c67111dd01ae03589088f2b00f46964759884a058c3ac47698c8219b434843b5876a0d42313c33f06d21d8a1a2c62706890ea619e835f07da0ea23b1c35f09aa114230dc61b19b5138610384e08ae70c0c3078338821f15cc3b189a51336043c4d647638ec626744c94763823a044c4c846f7822e267a375c01f00dd016e02d8a8686df0dbc67d469f840e33c21b6c44310190d961b2836d07dd0a4e149890c8bd325140e989be89c308044dd42fb8fd21fd40d58814807700ec03e42f989c20bea0b8c5e90ade05c417c418d8d3e2ad2080c07d0469029608080a4808301040c6461b86c63222242c5650ace186a241c43d09061214240876089071d8c3e384830f790f561eb83d50f450e4615283908dcf12cc1b846df83a6232a36bc373077616b420983ed073604345eb43f1873a0fc211ec1bf04791b1608c8a028d7b01845d4409f822e027a29ec363194514a629e8c7b18e21b42224c529188e16a422484d08a53134c26a8449088e31fa1adc33b06b50f36297852907991aee2228443158d1476297851d07451a3e24a8bc88d07136c5b9459d828232b22a2c5fb06321a3c2a242bd8b0e167434182bc863f099c15582948637123c6114279863e09e418d41778a7a05dc63d46b386321b5c63d46b18a122bd2350c06310d11a7e0bd8b8e8d2b107446745bf91da23c209cc1390b7d1a461008b948ce304ec338441786ee105a2bcc32f0af10e661528c1c819b03341cc467380ce2452260c037098119662878655888604aa024c1cd0091129622384a48c33107408f886c895316b448784a88bd72c6c01c822f06022dba2ddcb1b007a30f22c9c575046914ce27585750b2514c65c68c628a5b30bc0574527985a29d2292c44516a10b7e403852710aa149416f45278bce17bc2f088568a4b18042f585f710dd146656f839d14a50ed614585330769139e22186ea8997139c0e38438895316b462744a7841e087c472443b8432335220bc2190b5e32aa055c205043e30440558c7288270dcc64941c5838a10ec23743f98566152c30c8172818f146429240c5818a031c03e410182022d1c2088b2c85bf177c40241018826105c59140a5969e2c9420d8b3e8123032c08080a501210a665fd8c18825b1a7c09686a084db2f0c185807c84230fe41b841ef826a31520cec54d02e506562808210826700f41a740b38a4214cc133826d074602da033c92301660654035819d021a019c31f8baf026e08541348267065a0b842cc81330af207bc1be837f125e033c33941ef80ce18fc5d78c2d07ba106c466419d84d2099c196821505bd04ce10a8132832b01ac44980b582761952059c923016a02cc477887d033a09fc14481e70a2207bc1ae81cd094e01ac2968521050e09fc2558c3b08c213ac0ca81730532196421e83430d3a017465e8ce5117907be0e687e6833b0d5c1bc827f0512079c2dd87e6832b12ac34a40b3816a248c0ca80b303de01ac0ce820706f20dfc64b837d06f6190433681f7043a132c29388b7095224d2265c06b099623fc2dd8879179e009c0614527987622ec49c84a982c61b820cec06b10e2221444b819d039a0804254837f043a088444186e1113e058c29341ef8d2201aa059c4750a621484227828904fe11d40f784430166074c0e788768d230ddc3604195816a14c4290828904fe065423a81ef089e176443b844303a61faa2ecc1cf100512a62ec824c832b06543588289150a0df41bf88ba87d3080c5c04195816a248c0ca83e9112612ac0358289050e12a411a86f706fe22da254c05f06ee319c29685330462339425483cc8a4f12ac14482870a660a2c66943e9816a248c0ca806b033a09ae09d8cea833b0de4444419580ca12ac103802512420dfc1bc81950dee04e410e88a910e607345de419584fe0a240f3826710f223a446185bb105a330404d838e82730184135826d06761aea05ac923016a001401081390a4d063e2558373194d04e63238893119201ac0ce88d7040e1d540a58bda816b01ac1bf88b10a4214cc133826d00c200c434580b50e2e063c1d383a3027202ba0c7c5210a66039c1d340b580c200c4345875506ce1a441cd80b50d66063c0ca83e911a11ace13387090de2026c46440b581ce02d2351c04d00fd19c61348267042619c233ec02903a6081c061457984d2099c10a85788b7716ec474467380d609a41338215065a04cc17082df116616642d78127117a2adc4534671865a0b7a30fc2151965167e10388e4826709a413385b9027e0b9a077c671049901ae077823f00d601fc45880ef043e01ac2cf80ef02660814101889a8267167c077823f00d60a24143823504361fb2035c6b30d7a1fe403580ef0442249a035c6bd0d66238c255806b0c3e0204362813302d619cc31d86a306f60c3c495461f81de12d435986bd00d617742d7861f09b609a413387ff0ffa1fe440e85870a86167436f854705f60dec40f85c91169187e10f87f880d703bc11f828704fe09a413383390dce) (ReplayFast.packedGroup 6 0x128425b847309b614520cdc93106760cfc0b98bc90e421c940cd847d08ee1ca4315871e833701340b9833b067e2f24396872506d20d7c005819b04a21c0403984d509760b5c4fa419b8e421c941b4800b0e0a13b426f82d713ee136407a8b69033312dc38f4173847e1bf43968199020b1ca43928399090e1b3c2a38173020a010c40f417380a6177419f833b04f606e40dd81730e0a1c843988b7309b611fa0ccc23f030e065e392881f0dfa002c008805709321c7c0d581ad0e021c2416782c70e221c3414f819385da15120c3c00b00220cec0d44173867e0cec0dc81bb0e0a2ddc390411d867e14dc29f853908a21ef2082c2a503ae19941cc40b1851602c207cc13f0fe503a61cb8402812b0c0c04a40538b32014a064cb5d08e1003e074800e81630a1460340af86e612a204ec11d0cd1026619f833b0d1d014e373879b017a0acc029823b06d21c4c1ad80c90926126461781730a36026418185730fca13b412981870ebe1d740d7875a81331d9c3e081ad0f05014e05e82ad06ce0d7c1598053033a06641f780af013a0262057c23b0e6102661918199003206740cd8367032e0414159856500220ecc0698295036e1e343868c2f0032002c0588367020a02bc3a787350e821dd407c80990ff502be1318019001602c41af807106ce04140c987f9074e0f5c39c87510f420a6c05d87fd05ee02ba1d3c80301f21be20c9c2630e861cfc399874505ee0a6c05d8807015f158c5c4405386460ab41598053013b14840b9405380a6211c373809d06d20d7c26a869e813b1dac2fc876e80a70cb415686e706ce0d7c16082d3059e0fb405783a9013a0e9c02983f900320d9c08487af0efa1e141e9874880a7159400580110326340c24f8052813b0acc37387dd0af6152c04e85f90e921ee43dd83d514f210fc53d409d8f5e1d1c04e87ad07aa12dc53d43d38f4e0f4c3a943f98bf21d1c04e83d514ca144452a43a78dce0cec1ab85ee817b02f438842ad8e521b9c2f98724847708ec39685df0dcd08ee373823b055a30bc24683f9074e1e7a246c6e7055a178411d83f90f3a0e9e06486e70eca17842ae42ad855a17842f187ae855b1f242f687b4847702f437387970bc21e3a05ec0bd0e590676005833d003208ec2a6819d0a5a0ab43bc40bd8dce17f41d3874b0bea02f437385fb0bee1eea05ec6e70bf60c4419f833d06761aa42a5848d1a4217943d387610e7a1f0c1d987910a820a7c2b081bb0f561e1405e826305da18b433b8bd30efa1f5432645f5867a153429685f5074517de3ce80c90ec230bc3e5452d867a0f842fb43a78dce0c441d387b3021a002c00c852d047630bc05b452d821a002c00c852c874f1b9c18883a70f6515763e787ba86b715741ad43a78eee04341d383a50dce17ec3d183d70f4d1e8e08683a714dd1dde3bb8c2f0e951dde08686e706221ddc1d387b28eef1b9c2fd83a50f7102763bb809d0f451fe63fc8775012e1ce23dcc7a7013a1df21d3c36706be0cf41f7854d074d17f62fe87c90c0a1ed22fec5fb0bfa1eba3a6c33d0745180e30286030f8d1d2e3dc86e687670cf419d83b28bef15341d145f58dce0d9c1af800b067a00643a683ef0bee1d2c11d8c2f0a9a1de21d4c3670a9a0ea2057c6e70016006405780b7033608ec2fa478186d20bfc63c476d896e1db23b2c7650f7e06b43c044bd8f7612f43e44483890621123bcc0af074d06a64218930830f061c0d481ab0ef11f563d984990f390f7e3d3855307bd1f161b4835f0936133a3dcc5f70e510ece1fd83b289031f1424087b88afb159c2c5857c8bbf177c394462b867e214a2bdc36906be18ac2bd854b099d1f3e3b087cb835a1df23d9c8670f921f1c2fb878e8f37219439245f58bea1ecc3da85f30f5d17d62fa87c90bfe1f3a2fac5f90bea1f1a2f7c79b0f3e17e43ce45e58bca17bc2fd87d48bcb1f2c2f287c890d317bc398486790ce1e5c2f9879290cf18042fd87ce90cb1ca42f9872c90af00bc61b485594be317c0c08c1690a7152c227484b838211ca424c72109ba1cc2423c35f001601ca422c7bb0ebe121c3de482d86be002c03982d300e1209e384871f035a1bf240fc33b06ae1c4a373cb2d06760de458544ff8a1e13fc5b5455d801600445e342a780c20f1437340df817a0a9c06f855c903b00dc64048159346265c08b89d280c7018c1e082748a17142c57446f78fee293427543d9873a0f645e8430b856a0c2a090c1210dee26ea403c09b0ff9201605d82f10c591f8e12a87e29007292412c89a48fff2fd404147fd853634323fdc3d714911fe604e80990e691fde27581c709dd07160e2846f067e007236ac4ab09d50e7e1cf83a10da90eb610483ac8c372f6c52c430b837e0c2a1b5c5b919b60dac30d47f590ca219c2fb88528fe710a468247ef82ba347a08ac115151509663f782588fe3087c5de47ef8242046c08a8a830fde060c1bd8a9c8fdf1fbc08a807f06fe28223f7c11b022a2a0c049810d0fde2db455047ef865a08542dc891b181a08545be8823095e15fc6884121822a048454d429d8b72186a0bbc29d02ed16a62d085a90af913962dc8cdb099e07fc5d344038806306a22dc1bd09ca116a3f6c3c7020918ee03c8cc48c6318ec31847eb986620d23f2c60f0ba91f8e15781bf03cd0dae1b58c5d18d91b5e21186d683ab)))) (q (q (q (ReplayFast.packedGroup 6 0x14419f801b00160cf4008801900d61b9c04985670b16025c38d8725012a17fc29a85490e51025e39280510126029c37c858f0e320304181806b19520fcc2c5856700aa072419f833d012a14d42a8854909060e44394409580a219c412282d50e01024e03586e700a21cc439285e702a21ca2035c05500a2006c00580110032182c30b86150e4a1cc438d8729090e14ec0298171058a1c32029c05300d50156028833f0036002c00880190dfa015404a80d30e621c8439288490126177430b86150e361ca429d847d0ade1b3c35a8547012e1c7c2a88713093a24f449f85a90895025e069872100a20254398801108b62184382827b04aa0bfc11e85c100a601f2049c0510dce179c39486d9093e1c4a02ac6fd06d2015400b81d709d501563c08055055e01441b4833f00220cec3058ca90672326c36581e280ab0da419f833b04aa078a029c3f307ea06ec38c40518126014c2a7805500a2065c39640938132015602886fd00a6014402b8725048a0b3c3804053817a1cb402985dd00aa06dc0288057012e11d41b380190dfa1c9439487091a26091436887010c4a05dc049882d06620b4c16086f502121c3408783cf099102f602a809980a21bf4082872c812f01440c3406b87ee1be200bc3690016005c008801906761fdc0e284ea80af1bf439282490e210156028800b00220cec40f805706aa12644134051812e12d4396833f00a21484228824280a3014404c87e3037e05cc15781e905fe002c008806b093a094c02a406b8e5a090c04b4051812e1cb402880bd0485014606f872d00a602640df81730c3a188c186805104d20b8c035801101ed0146062872d00a6188c02880990c3a0c3406f81bf02e6004417180f783220402028c051050a031406f82e101321cb4029861d061a188c04b84b5037e05cc008823500fa0ffc14640c58e5a025c25a8173051603dc392405181321cb4029861d061a025c25a811d04c6037c0df817303d2079c14a80c50516014417440f789761c02062c72d00a6026430e830d01be06fc0b982e300a308d4021872d00a6188c13180df012e177404c800b002201f436680c50352127402883e1033208ea06fc09701be0b6425a817306be002c14340df86d20cfc0cd85590ec50146396805301321874311830d00a210b204bc0990e5a014c0d5836906be06b426780bd0c3a0c3419d833f16ee188c26a82630bba06fc0b9833d002204045f381a90b86037c07b81b705c609a43c88a4504a6155c0f5804304761ca438486f10dea094404b817681ef0cfc19e826708a5037e1ff821903fe10f40e4833d0596037c0f48a4500ce198444740df85b206dc0c880530bba0cfc19e828504fe0ad40ba8a450a6a03dc0f585570086037c38682ed0579037e39b87730f261e2c06f8788835b06ac3968053013206fc0b9835f001600440d6828505020adc155861d0c4604041ff828d00e606bc174428d82e60a2c10d82e3025e04ec0ba41af821a06ac0d682ab02e61c4439287010e12091c0d78c59138106b61af800b035a02640df817303ce07a433981ab06be002c008821b00e2051c0a0813b051a127c02a83e3051e094a146c72d00a6098c04c81bf02e6004430e8623061a08d40808bf908590a2e1af800b05960a1e038821a835702640df8173055e07a423a872d00a617741b4835f035613543e28729059e1c2416085290b0e1c320d5c82d043606aa131c5650ace1872129c1bf06d200440808be7197e0c2a128c47d0f521dec3d280df0e7508ee3e387ab0e7a1df406f87a6837b06f411d87c684871c7c25b8724847706f43e184790f7506f6240847708fa1ef20cec58901f3302c63d409986d2026427780d30e5a1cc438287250e42014c2f0828d0dda1adc369855f0e3e02f430e872908fa31ec3848559059e189a05ec49b0c55026604c8303017a173407c860d0e5a067438840f98ace0264143833f067a0c0c05e85c70a6a172c39680f90e09026639680530132183c0de42238442088c50a41bd80a617740088bc30e0a1c9439485390476034c39084df037a11f42b786cf0d6a157c22e871f0e2612741c28a4284770da419f833b03c713b40e0846f03af125c38940d3867e0cec42540998e5a014c0b983690036002c00880190e221c14392824301a6075c0ce80990c1a13b4390871b09be2b7420c8af0833b1c14392824305de014c2ee8369067e0cec39485390546078c27681c108de11d424b84910ae21b1c0ce41e3854614e402985dd06121c342a283190e3e1a3421b86d30e4211f42b841d78e221c94121867100a6014438940d382e61c143888725048619c439680530ace0cfc19e80d30b92171429a80f9084e2aa207cc7110e4a090c029817306ce0d7c00d800b00220064311871b0132153439083e70e2e137c1e88aee81a71c14388872504860bbc029801102e60da41b3835f0036002c00c80d303ae188c38d809909da1c8426f8add15e2104407c8aee83af014c2ee860d0e5214e4151831c81a705cc55440518ace004400c833b06aa0d5c0eb841500a20ffc1fd80d283af0cec311849f06a9037e04d80de83770cf419d80d1077106de2a185390efd06b603981ab8d3e1c020d4c33d06760eda0cdc19b0ee21db43b7419b897a12ec25c87be82e705cc0cd81e3103d067623a872500a6177419f833b0e3e) (ReplayFast.packedGroup 6 0xde405f828700ae04b41188a22825b0de4511837700ba12ac0b88cbf07920f2c1bc812d154e078c4b0412d86ee0de462b887b01a72914067c21909a5015e1bc898900ae0de44a38c57135102fe1bc80bf1312004600f8010817f0de406989d080bb017405cc379164501c64318c9f150501761c284b500e209fc1bc834700ba2b64514804d06b20de45148ad909ee01344ba802f08aa08bc489891109b608540678ab3025a081c08f8c9f069202e441e8bff0c82072c0e880bf0cda089202ec4b500e209fc146825904ca085406783790886306462c869d023e017462d896084b3085425a807106f20134221825918c207243db428d86f22b52145c379185a298a143c37914c509fe1bc85d9164d03ee08f80fb0c8218fc2f8865d04f70c5c1278c690315099e20f8ab084b328946878a0e837b0f3406f40738b2613b2038c073146a09640de83770956085c269843d196e01cc038425980e628cc03985d9142d07966128699175e19243498b83073a31ac42a8a2702a2281a0dec98b00e701cc1bc8b2880e701cc0f281bd06ee085c2dd41bd809a0de44a381bd13ad079603981e504a5074e0e989750bb2258a0f2c37706f20d1c10c866706b207ac41581d303ca17644ba425386f22742039c25300e6096412e826684cb110c0384259809a096412e826484b3013411f83790ce202cc4eb8857128d01ce129837900e628ac129859d04a601cc100898680e701fc0ff825906ee008c03941d3839a074c56c4269839a17a212cc379040226da129c1ff04a60de412c8a2b03fe099c65b8377173a10f4038c379145201c44a7426786f2262212cc379068e013412c80f506b20db459d4265929627d40e9802f09ce098a12cc04d047e0de406786710166251c15889a884a70de412c825284c730d41a1425980860de41a383590402010c0f58ad903a61f9a12ac98f0bb2261a129c1ff04020792128ca51071a2a9a123ca69071a2aca0f2cadb12c607944db41d783ae2bca122c1a106160692121c07f143508f61aa817c84770dcc5ec4221874231b20dbc4af036d08461168295170a2dfa0f0c1e1145d07f60268a36835306a451f41e1809a25da0edc1db03c202620fac22f01821c8a0f4c5a10c39079e2558c2683cb0ddc33341e3984a2fec5cc40a7803e029a0dec4430379075e28084f915ed071620e809280ef04ec03b41c1865a027a07bc42501ed06f60178531175506ee62881e5066d06de1e280de835f0dfc51a41ad9a3628da0d5c3c50966037a0d4c04d12fd05de1b984ab02e232fc0bb419d80c2043c351417785a205da0a1c04d137103de1dd870b06ea017c07b84b302860e7c29e419b80fe28d20ccc42116b5042e2e481f5081a0aec066810a832f084c09786ea8007000c04b4191888a03d41ac880c831f08bc06040f981f20612059c377042e02cc2dd418786fa2d120c2ccbf1742037a0bbc5b9099d05ce197832901320b0a005c00b054d05c600586bc82a3002c5cd411d80160842087c00b031d042600584a4820b002c420410380162e92080c00b0d1503e6005858c81ef002c65340ef80162e7a06fc00b06e10076005801c81bb0e741ed40d380161c9c1bb86bd02063152062c1e117c903062b48bee817b084c059cb1b000a17ac0398363197d029e1098cd480e301c41a1409997f21ffa04bc209044a2f5204ac37b1559024e1bc8aae80e32fec62d406b8442073410080ee80af08c44e8400384ca000a02ac1c109222932029c55717d50146150880501b9006e00d81110d09006e0c28a8280330cc43114017957e29d2008c12f00ed002e00586e700aa014438887250022180439485490afa09fc303401180161b9c02a871110d21c92005c00b00a2177430986090032004400b82a300361554029806b0e620bcc02b831880d7115419f8475089e06f202bc6890a8e1a34369801905e6005c151801100a2002c2ee85710a2e14ec2de84dd0125014e00d801900a6014200dc00b00a2182439880170022115400c800b00a218242ee82f300ae006c04c85890e4a1c24424847d01f1015e00c82f3002e004422a800b00a2184c2ee870905460cfc35984751a2e06f200bc00b00a2184c39440118016014430987290e4a0044390801700ae15a4028833f067a025202bc0190016014430485dd00aa015c00d80d301321cc438484db05da0672029c2db0035005e00580510c1200642b48555067e0cf413385350b2201ac2c185dd0676005c36785470e620be42de86830e09005e02885690aaa0cfc19e82670a6a168c00c82a30bba15c429d8bcb0e2d004600580510c1211d400b87208017002c02880530b621b9a005c05100160d7c008807305ba01c2008c0550e22004402882dd012d026602882cd0e19025e02a80530dce2d74028833f067a006c04ac6710b4901ae17982ed0f0d014e04a871c80371c04123872480330154388401180a20d9c00d800b0022006437a871b012a1b9c2d780530ce207f439286730166142440a8259118d014e00d80190016004438d806b012a1b9c0288367067e0cf42d2857d0e161cc4029891e812b015438886050e4901ae02a871100a216ac2a486030dcd015602880550e2e154c1af800b00d601c416a87010e9a16e434f4093867a0f7a035c05100aa0cf438b855307ca0e8a00bc33f0676005c235405580aa)) (q (ReplayFast.packedGroup 6 0x20e60c869b0cc6110c0268207036603e40e48337148d020600880070db6050c2ec89e0806b09d41de83730956331c08285a7099e15641958c308023001c0058083033a2c04031800b000e00d4041801118861904336820b012600c4027820b161601763e9883e809f107428880fa806b003425a8067000e00c4026800b09561d545e1808b02960874027805d0d5602045828177006a186c549408198a612ac0408035185a0dec52d408198a60dec58b405d8eaa052c0268a8911d62f6c52781bb0479013e0058007001a314c25a8067009a22344e589b51342013c0bb81bb13922d9c4ca404f8bb22732006c007009a002c02e800d012a05ac040821d01521b6c06580dd09c2013a06ecc9f0c8218f4336868118322b8c10581f68197017406589eb0bb226ea065c41d137219644f040a9843a01340458011138e310c32085f10cda310410e816b078e042c5854095801a001c02e8083012a026636d81f0812b306434e86810c861a9404a850f189a0dec18789e8812b01342038c9f009a26f2041c00b06f62c0a031c00b138d00460268acc801b001c079804d01261b6c008816b010208745548ab90d560032008c0f301261b6c02680991572306434e864318860252006c5d9134d001e003801f08760042003c00d0422004403180a90db6020c08684fb0b720374087800706ca0e6c4e8811104162a5c22183448107003400880a90196043c1e784db13a213ec2dc80070de61cac10586ff05b20b4c383870f0a860c4c18b858501061cba065c0a901b900460548b23042202a436d8b2708860044065800d0152288c54a814d180a167453140118022032a091c11f17f9037659283891445032e0548b230152084436d8b27001a02a4065811f13a1032e2218c5901522742006c00d156202a6054801f08760dfc10886db14660034054837f142232dc50b8659083a28ba054c2110db60034054806306fe030406584fb1466330c0888bfc8197284c60c869d0c86310c27d8a0c818f0dcc27240a984221b6c1bf80a90182031c6478a3a818f327c31e8bcd146503061bf898a81530dfc0068a1081330dec4d7408d887a21b2045c207040226d2017c00b1599003605f800c803b0dfc517401397a21ab406e400d801a084400989d109f6060c36d808d14520e2459b4013801a288c0068211005e004c4e886db164e2b540458b2c80270844006802f0db612ac11f82150c3e31843388cbf024208a40e481df0d0e2e1404c8013003a1edc593402f8db612ac65f802f13a21b6c593808d88862b540e7820b0cc100be2bc802e8117073c0a7402f842a318404581210d0d003610886db001a0dfc0c184fb005e28cc6268a16805f0dec4c6400d896a019c108802f06fe003451786db146630b4054808d088631343628c58815331344fd400d801a0842046c1270042039c32b81230dba02342ad815902aa09cc06388e700820a52006c6db0956085430f8c61197e04841148b850d0e004c10a8c6103be0cb411f817b01160294215800d19ba20643ed8801102e0e943008279101e335c346404f98962d0201fc50f0a1500be01782110db60dfc12a402f896a019c10884ab197e085430f8c61024208a40ef8687170a026400982150242318430f82110db6022c00e4013895632fc058815f0762119c274803f081a004c1b0890f0b6a00ba00ec6db0f62077c19680370856068c0bc80cb069a0d4402781a709d2279c00e80a903e5022e10a812118c233840608cf50afe04dc045421182e6002c0f1c37f14390266196809882e7002c57c414f8a1a1fc2090c22d064a096a08ac9b70f6e2b6207cca91133e110c1038115189103061968215191a16bc4108bf7123502660938229042101761b983c102e1015e2708a55137604840364035804201840188755197e04043f783368017002c255803516fa017201ac03506ee002c10b8cab00be2e742a8823f0ce212ac22380f9196e0de41a3835716fa167420b80b5085a0e940528a1910b100d61bc89d1001612ac5be805d08ea085411f867106f2026402b8035045e13dc0608c8b08c605cc3ab85d1029d05ce1bc81e280af002c2558b7d00ad053e0b981db04ad026600584ab16fa017423a8215047e19c41bc8225070a00d411784f7009a030464584630132002c2558b7d0462053a04cc5d103b6338c04c4231842a0de4038863d002a1a041188b9703920d0c12b843d060632742684231870225ca112c00b09562df402e823f0ce204b43cc41e387022c920a7c37907022cba02bc05700b904b665f872280af01e43cc403585ae2622005c0350016167402b825281a706ac5228b9c819f0dcc2dc8219195500d602b803504a5021610c8cda80af021402b80b986e612ac272408586f22b541bc8c430c7a00545cc896e80af0de456a805706f20e1451140578016015c05c40838b922cb202bc0210062080c03084ab06f2015c2768083034e052c00e8085011a110454a4057843a080c6108c4280170de4591828b001500be0d5818480170e14255837900162b5c4e98647005e25c2005c057025a094c0678379001628540f1894e8017017413583790016078c128400b895632fc1bb8171073a21ec4ae8961010e053c4b9800b0786034a067c4ab06f229444ab802f839a00bc1bb8263087a033a096c64704a502fe00f807680af) (ReplayFast.packedGroup 6 0xdfc50b40b981720dec06740e395c61b6c57340dd826e069206ac07f12a1034e5c58a36819f01fc51183890171032e1bc89c680ab13d42cc8054803310a409f83310032333468081a4816f0bac38180b6803310a42d880188187194c4b740bb86f206544e540b995c22d2c60f8b248167007c1a981388163083c0718afa8153130c10f8a8c807700ec190409b800e2d4a04cc38700c5025647689028117022c592808b000e20ca045c387011502362df821511a9022e003837b1655020e0038a3680e71da46214063800e2caa02fc6b103ad01260b3804880bb106c13340538ad6014a020c289008101562428bdc809305141b5404185220a4a006c56b1181002e0f48c290c39001e0058173001a001c02f837718ce0efc25586a10b3a08640a385b909ae010415f804105020bf43e682e880830b9c17282a90f99001e006805f06ee319c00580070432105c024890900a9006e10081b2800f001c005896f001a002c00d826b0b3a01041288ad680831764020401b801a08fc33880b30016167405a801b19d201061238b30804f001426c401b801600341bb8a2513fa0794507400b801a033c0068377000e002c2ce841700360544020802712d225544b6895b08362baa013c041001a12d403382190036015420b800b00ba018c58a8b0f159e1964210802680c716740138063007e05fc18740638002297202ec041001a12d40338219003601541bb84ab00be05442ce8007001602d40598b9d0dee024c1ac811d00ba29645498bf3143d017620e880a808312d4033801b001a0864020805586ee12ac02f80df078632fc0694041801a0ddc255805f0036037c0d58219096a019c0038cab0b6a061423384eb08020d741a5401b801a105c10c859d06ee001c005801b0d2e01044b48955173a32ac21e859907b1006e00580410036012e1bd8b0c804f09ac049401b80820034005804b003601541bd802680ab002c10c801b06ee2e7420b84ab02e209ac299842f0d2a01542478acd039a20c2025c041001a105c003800b06b2006c0f58d2f039a09ac21786951061006e2ce80b501260dec00d404180820032024c4ab08c214ca020c05f06ee319c20b821909562e7465585330b6a1184233844e804f288468d8ad08037000452d40158c6610440c6400d802a00340b94015801a274425580c70092006c0068007004e081c25584610aea1b5461d821d096a08d423a84db002a0102024c01b08c21b5461d821d08ea003400384b509b600f43e8805d06a2081c00ac96f00d2190431e85f10cc600543408ad5039a01241c78675049a092c015802d054219840d8806304e219ec33c86c90a26177418a8317177e09f4470896f00d2190431e85f10cc60054340804b01aa19840d8829b15aa2ef4125831100c6298c13881370cf6067c36483fb0a261774215406381360d0202ec46100c200f40bb810f0769006e006801b13ae01742ec89b680bb0034003801b128e275c6018ce91311006e00d8007001a323c4ba401b800e017400681d3164e306434e864318860452006c08b001a006a013c475004d003604580630116003425a80670956023461d817708c21b542ba808309f612ac03981bf0df607341bf8986811b0dec046808b001a001c27d81eb04d21bec087837f13190236045800d00c2043c4ef408b81720032041c4ab197e0dcc06f810305a2079a02ecc0304dd009e3e882d6801b009c006800706fe2542013c05d001a0b5c013402f880a0d42006c00d004e00bc41a405d9726009a01ac1190dd100be10e859e804f27741bd802f01820034013841b006a277c4f089e708c20faa013c00d018200bc00d800700ba020c00680c1005e12d4033801b000e0174013817b11da00f403c800b09b6278461d846104661b541a889df02c60fac05885cf07f610041d78c6f02e2291404588291076128c41c82b3057210d4417882508b20bc405d86b90cb6054a045c7e3056e26e44f382010a221fd4266884e804f009c041c1cd1371009e003864f007a009c3f387e906ba10b423083ff0da9009e00381eb08c21b54013835080bb12ac11787d109de1b844f884050fbd00be003800d005e030201ac41d135500be01785d9137100be255822f06f61b84277847506ba3364013c40513bd006e0038948801b00340058b00801b001c031801b006a003401781cd1886082c0618641004e19b43e98bc2806b12d4033800b09560dec02e8035025a0206049841d010100d61178b17006a324420d80930103327c08f863f18b22ebc10a808c80bb2e4c0064035962e20fc58f401b800e002c4e382d7001a002c33e8a1c801b002c4b340078c8e0174003800d003600d462186410cc61b6c593820b1721017600689d0806b013456a401b801a05ca008c631193d00363238007001a004404080350db60134030801b188618f43408c1903e2043c5a08c430c7a1a0460c86410cda082c018804f00ba2d5200dc01b08862b8a00dc17b18b20dec00d8111021e2a3a01ac08100221b6c003804d006a314c5548c430c7a1a0460c8ab8806b02040088035188618f43408c190131015e0ea807c806b02040038011001a013455488ed0db612d40338031009a018442f875518a200d457184431832020c34d869d0cc6190c4318056806b09d41df80e9057e00d202bc04d09c2015c0d981c9066d))) (q (q (ReplayFast.packedGroup 6 0x18c01b808d08361414222812a811b027c51c406580ca016a040c0f506ba2032032c21302821312031ca11013a27fa02dc081011a2db402d80071761016e0408007011a0de45b68b070ce202040468091000e331403280bb045e2db447686e10f2a052c0b5846900b601c45fc8c590c7218fc14b8b830cba2ebc35d841d0022062c1ee819301fa018a05dc007198a0de45b6802f160d02465b68090811b0204060808d18060de41bd89ca811b001c4f1808d017632444f089ab0197140421f841d025502ee065802f845e00f401786e0811b32441bc822f000e27b44d689c9007a1b8401789eb0f2a2ecc280843f08aa1a6c09583070c52103c21084bf091227bc2cc856d0bad020607180d30ce207640c38c0901020df404680e50176039c08f8b931591039e62c837b08862d8a072c3790126048c58e40bb88f601c431e863f0d022ebc1a1843d042a186460c8ac8811b0df41bc8b09017602061be808d01020df4019837d011a11ec038863d0d020d0c21e8abd1a16107435785990a4502361bc808d1611038e1be81d904c228da06ec37906fa273a069cb6d03b100963ca835d089a009466c40bb99ca02ea067c0cf104502460038b42804b0dcc01e806107760ebc06f84ad09961b841fe80a901de0244110802506dd02ee1ae80ba819f00f40308109075e033632f8cd8817716fc0998cd9050a0a0c61f40b9865a085409f88230b72235417480490f9902de09f832d084a3262058c37d16c902a61dd83af07fa04142d983e6812f074404b40a58612174c2d782e4801b0fbc0068b38811f0de44b34087800e25e203bc64f007a018402b829101a20d4423684390379017e601837900bd01960fa8c91180601dc1bc8065160a0dec05d407786f23244601800706f62c62031c0071541017e0038b0680ab001c51a403782b60f1c38a8125065a084c03a825f02420d84047402f88c200bc2784013810e044c0098bd1180a06045e2403386f62d32004c0090066022c05c8ad5001300240198007019a022a004c0330116060c004803709fa00cc0458c53000e01541bb81ef0472088c1d28a1910a10156019808b18a600dc4e883e9144500de03180338d46017c3518037035e00ca01bc03300120154288813d0d4601dc1068ccb006e1b6c2798a36806f00dc2cd813080ef14442ed405580aa1a8c02fc0cf0065015602a80330d4606ba02ac0550d46262c1bf803280ab1a8c019805501ca1b6c10780690c820c1c1bf80d280ab192c35180e680672b5459480090a0e00cc09e8055074a286440940558d4600242838033027a007c09a806f03fe01542cd85db14490156283813080672ca401986a3144500ce4e880090066166c2cc8b230012083c28380690c8217c4336821f03f2093c15d831104363032019c0090a0e02a2004c00918a600cc07c8a388067015400f8077006500de2ec8a3a806700242138055003e017c05284b1006e0d4c35f834f001a00ca052c0f90012314c02a8427016e02c409e80a5013e32ea02fc0f900aa04f400480b118a60374071805f013e28f45db8a3a813f282404f89fe81c7109c092815b199d037607c8055027a00240588427014a314c05b8355142e0e9451780f30a1e2fa442e403381ba00ca02fc055027a00240588519074a0294409805f09b6038c2808ae481f30dfc05240f39416280404fc331013d01560048055014a001c066cc53017f0dfc1be8a368033001c1be801880ab015405280090173314c0674055814a002402a8c53035d0156052800918a602fc00480a500aa314c0604055814a0024066820f18a6192c0348641060e02e41dd80e50816129c01b842718a622c45198353103a1b6c1a783b1146e119402a40b98172008436d8186819b0334079852713c503ce052800918a602fc00480a518a603041988009084e029462980e501e60d4c40e86db19ee0ec41d7846508be03e4458838b124d03e65ae848a81e7192c073c4a7146503961bc84a714390336052800918a602fc21380cc817f0dfc51c40b98c962d02052c0a515a902c621380e7026a32c2052c0b1017e00240528c53145a2cf410f8c2a814b002421380b1027a314c09d833116ba02e40528b3503420594591813d074a23f407287e101e6007c25884150d7d03ce0798117152903ce52b838513f9039647e80f50a4a204206ec5cd064e125431040b7824a0f1c0ad80b70fd902c656a89d1001202c462980f881632b5405889d0819b0cc405240b1965a00246298a23016203ca05cc15b024e068205bc0cd081102c600480b70db60cc45f6859916522c9c281843f016102de62980b714560e1457e40b7894e314c51140a581ce0372004c0b9017e0022010c379160100661bc8b08801302e40048019000e039200cc9d10013008405c8007096a019c05b80090cfe00c41a988ed02c1002600480a500322ba2052c0210172001c1be837b189a2d8a004c0b7004202e40038635000e0294004837b02010296052842b09fe205a05bc0b9016e001c57387d7142d02de05c8007016e03ea080cb3f185a29c207dca3107d22d3205bc37b004102661bf8a3680432c9404c80b8801300c4030802101ce05f45f1810106aa23b441a864f04da06fc0ae831f066a16546778009016e14745b8835081f3288c00380f387d22caa036c06d1776092a074c07f019f) (ReplayFast.packedGroup 6 0x2b52005c0011561000e4e8800186fa000c00380330056004c00b801900020074018801106a6009c02c813308ca117c66c802106fa000c0038379012a007c00a84b500ce0ec41d78bf909821b841018d07060a0bfc027827716b62a8c00580251589009e0158013003e0df400a8003000e005c1f88a76802f007c1be8016804b15dc2cc8535188e009a00fc01f06fa0094001401f803200440008353003a04cc22f8cd906fa000c0038379012a018425a806707760ebc082801f028a317200fc003000e0df40098011003e066400e8001005600c40108a770406310c08d86410c7e17c432e8b5b0a2209ea00fc003003a0df40038379012a00640008353026633641d783b108ca007a009c021000208fc004837d002500ae1be801d0006001c0008019002202cc4f2401186fa0042010c00306fa001c573837d06fe000c0038020804f0f142cb401f80060dcc00c84b500ce16b4211844901920b4c40d401986fa00641be801f003a00ac001800700020134013801515ce03fc676402b803a0df400f8001009a000c003802b189a23d2015c001009a009c00180070dae066401f8654804f00040048012804307f4000401f86fa00742ec8001009a000c0038647138500761be837f0106000a00cc09b0005005e0168002802b000c00386c280230de4008800280270054001c37f00021a8c51a8b6d0026000c03f8001002e1b6c05f401786f2078a001c013002e000c00c8c1f06fe090a00cc07f01960004004837f1421000e0018c1f15d9000e2808c1f00061952009c0010032007c00981dd002e007401081c504ba2eb41bf8699175e0004026802b032e009a015ca5f13fd009e000801f03ba01341bc8a048043000400f81dd0041004e07a84450002006400f8017003a009c109806f0056032c0a0800114e6065c1ce8013153d00ae000801f00de05041d280ed04122132013c00100860dfc0f0401d8002052400c4017802e090400080a70033000402680c0802f31f40004003800200242db8aaa80030dfc0008003002e0064001801d004e00bc0158951006b084c58d86e3000a00e4037812f060205d2015c0190006011200cc01d005e32d4001801d005e0de40138019129a25a416481c504ba256c57589548033000c00e837d005e0de400c8c030006254200cc96b12a600f4164807d04ba32d44af814b12b219440d4400386fe000c60f8001000608fc0cd4017847e0352007c6ef10450006003802b0032005c00084b500ce003c0a382190b720214268829d095a155c227803d11da0184084839301990006003837d168a0df4003800f0b3a09ac0008a76801f0df4007401786fa000c00381ac801f003c00b400180022af2016c007168900560038abc801f003c00c4011800e2c22007c02d0006080c0018011001e193c41a8cc1073600f4476806106e608fc25a8067000e08ec063816915a612b400a8056801f000c1be88ed002208fc25a8067000e003c0194011802200b61be8007013100461be8025007a000c003802d0c9e06d40a5837d168a0df4038863f0cba2a8c6858abd006a10740088249031500b61be8003106a08740038b45040630b40bd80a1000e01a431c804712522e0c5dc8aa3023207341c78c39011201b401a802d00a1011e5a28c2d14ed01161bd837d130500ee0848822805f000c015894916da021a013c003011e00740018027042604ec05a84c512f1009e00e8003005e300c013402f800600ae1be897a804f33144a4401d80062592007c759001e160200ac0a906a1003e1dd837300c2037c25681b7000e20d41d7830d188e17545f382370826071c2a6805309461e52001c00f000e000c31a400f81d2000e0078cb5003a003c3388015000500960038032802b022c00c800711da033c0124003803a000c00a8ca516da03aa00ac015180602c200acb6d007a0df458d80ac8007009c1bc801d002a2c1c1bc807916da10c444588870005005600e801506fa300c5ab4015803a009c03c8b6d086200ac450889d000708245d6801501461a6c34980d701b601140e5866d000500ae01783ad13c1009e00e802700562aea013c379192233940138b068057024c5b68027005e1e5431789b0804f2db406e8ce506fa26ca00ec00f196a33140604017800e279200ac445175a082461580470d362e8c0dc802b0cda025a007c01d00c6017c031805b003a19c401d8015001e005c26c802306fa0dec0324017801e02c200ac00f06f2012c41a8227007a09b43278017001e084c5a1837719d604bc0ba807701a20d341a8842d002a125c18d82fa802f02d41be8b60801f009c00780170126027412e81fa802f20d4113803d11da3214013800f04260974194837d002e1e5461186110a5e02045408001159502061bb8c44802f00f413688ed02da2f7a007cce51936003c1ab83a5000a202426c8016804f0de4013837d1625009e1bc81c3007a3214136802702da084c12e832906fa2b0453e8bdf01b22d7c14c8456804f339464d80271621018e02d801d0ce2018c60180bd096a0642032cac3013a29fa031c03b00b600740c3825d06fa1fac1bc8093013a298201dc05b003a249464d800519e5003e64d80051a5608ac0b186c1026a0d840078985007501561ae83a510b5007605f837f00aa19c402d80bf003a0dfc0328063000e290404040639942)) (q (ReplayFast.packedGroup 5 0xc5b6800880070034001800b19e6003c005823f0ce2004c0028023196a0cb409d821304b6097c03e814b002a012c0108033002200ba00ac1c9043a041a008c245081e131a005c00f0022002c33f800f001600d2008cc030001002e000800f0082002c11f8671002205b414a822f001e0134062821303d9004e007800100262c6c097821319f1004e0008007009e00c2005c00f00160e0c0c7803e80130024000401182de241a005c8ed00310006000800a801f000400a400d8002001c005400187160004013400b802a009c0088013001600c465a84308017004c008802700360e0c00e8059001600e4103804d002e16e410a803d06e6018402280691726167c31f801f043a197401d8823001e1b8428f852b0a5e0ef40248053029600341f380510311006e0098011007202dc05c832d042a16e409f82e9015e02942a782df0049004e00880270036004c01883830fd60072009c013009a005c1bb84d9042e008c03a802b04d6002c1c1801d0c9e052c0978333008d006e0138003003610c4018401b8022009c00d800b009a005c1c1801d0026327c10386410cda07dc10e86e1042a011401c86df070e007c016816f03b620dc271802508660174427401b80260044103804d002e011401c86df003e0cb410a861f11aa08ac11383ab01c21b94015401180fe009c01480030c8e004400b81cd0d2201ac33584fd16f6009400d843d04323382014c02700e60042000c0010013001c018400196da25f40218037047e002400b8029003e0004001804500aa03dc0098057004a1a9c3604057843e0e5201bc0430006002c02b80170052015400f80010cde004c4be821f040a02ac01286a7025200dc023405792fa1b6c17a801e8087010c001404f96da000a021c01104ba000201bc14d0c8a01ea000c007006200ac5b6803700ae010c001801f005210fc0088cb5000100de5b6803700ae18dc008403780b608fc338805500ae013c00180370382011a027c39d079e010c00583a501e2013c3ec405b80b2004a02ac3890059000600080f500a9015e02b897c80b332d400140578c76005c36d8031003e00ac001852500ae00440e7805880af029c0098bd10d261a645c18649175e05240cb800b00ae011a02cc20d02ae325460740418506010202bc39d10a900060008a1880a30004061404f8002194a025c001122d011e0008a94808b0004484403f8002246201cc001121500ce0008a6a80630004594402f80022cca016c001164900ae0008a62804f0004595402580022cb2010c0011531007e0008b26803b000457c4019800223da00bc00112dd00560008a228027000459140118002) (ReplayFast.packedGroup 0 0x4003800f00fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17676 : (runProg 6 (evenMask 217) (s17676,get4 s17676 0) p17676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h36 h38 h39 h44 h72 h82 h85 h94 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17676 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4852 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z7049,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,Z2420,Z3282⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6018,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1379 91),Z7290,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2658,Z3575⟩,⟨⟨Z645,Z6590,Z645,Z645⟩,⟨(R u91 Z1585 91),(R (R Z7776 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2871,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z784,Z6873,Z784,Z784⟩,(R u39 (R u37 Z1969 37) 39),(R Z3103 u108 108),Z4464⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4902 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1152 21),Z7140,(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2455,(R Z3315 u120 120)⟩,⟨⟨(R Z484 u2 2),Z6095,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u27 Z1400 27),(R (R Z7380 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2694 u120 120),Z3651⟩,⟨⟨Z689,(R (R Z6638 u44 44) u108 108),Z689,Z689⟩,⟨(R u94 Z1634 94),Z7794,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2934 121),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z6923,(R Z827 u72 72),(R Z827 u72 72)⟩,Z2162,Z3186,Z4592⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5450 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1208,Z7167,Z1208,Z1208⟩,(R u18 Z2554 18),Z3378⟩,⟨⟨(R u27 Z531 27),Z6185,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1528 94),Z7477,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R (R Z2776 u38 38) u53 53),Z3813⟩,⟨⟨(R u94 Z714 94),Z6698,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R Z7819 u44 44) u108 108),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,(R u57 Z2952 57),Z4140⟩,⟨⟨(R u91 Z971 91),Z6979,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z2311 101),Z3236,Z4692⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7263,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2626,Z3491⟩,⟨⟨Z592,(R Z6319 u104 104),Z592,Z592⟩,⟨(R u94 Z1548 94),(R (R Z7668 u44 44) u108 108),(R u94 Z1548 94),(R u94 Z1548 94)⟩,Z2815,Z3874⟩,⟨⟨Z758,(R Z6785 u104 104),Z758,Z758⟩,⟨(R u101 Z1891 101),Z7840,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4300 u120 120)⟩,⟨⟨Z1033,(R (R Z7018 u44 44) u108 108),Z1033,Z1033⟩,Z2368,Z3266,(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R Z7061 u44 44) u108 108),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,(R Z2430 u103 103),Z3293⟩,⟨⟨(R u1 Z417 1),Z6066,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1384 91),Z7334,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2668 u36 36),Z3614⟩,⟨⟨Z669,(R (R (R Z6602 u44 44) u104 104) u108 108),Z669,Z669⟩,⟨(R u91 Z1592 91),(R (R Z7780 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2875,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R Z6893 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u39 (R u37 Z1973 37) 39),(R u57 Z3118 57),Z4520⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5201,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,(R Z7148 u104 104),Z1181,Z1181⟩,Z2477,Z3326⟩,⟨⟨Z497,Z6122,Z497,Z497⟩,⟨(R u91 Z1421 91),(R (R Z7427 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2699 u120 120),Z3716⟩,⟨⟨Z702,(R (R Z6647 u44 44) u108 108),Z702,Z702⟩,⟨(R u94 Z1643 94),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u121 Z2939 121),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u18 Z894 18),(R Z6938 u104 104),(R u18 Z894 18),(R u18 Z894 18)⟩,(R Z2168 u98 98),Z3195,Z4632⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R (R Z5469 u36 36) u120 120),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1219,Z7182,Z1219,Z1219⟩,Z2578,Z3417⟩,⟨⟨(R u91 Z548 91),(R (R Z6206 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1533 94),Z7484,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2786,Z3829⟩,⟨⟨Z719,(R (R Z6724 u44 44) u108 108),Z719,Z719⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7823 u44 44) u108 108),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u121 Z2973 121),(R Z4176 u120 120)⟩,⟨⟨Z989,Z7003,Z989,Z989⟩,(R u101 Z2320 101),Z3245,(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z5865 u120 120),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7268 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2639,Z3519⟩,⟨⟨Z603,Z6458,Z603,Z603⟩,⟨(R u94 Z1552 94),(R (R Z7672 u44 44) u108 108),(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z2850,Z3881⟩,⟨⟨Z764,Z6850,Z764,Z764⟩,⟨(R u101 Z1899 101),Z7849,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4320⟩,⟨⟨(R Z1037 u82 82),Z7022,(R Z1037 u82 82),(R Z1037 u82 82)⟩,Z2377,Z3270,(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4870 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1114 18),(R (R Z7075 u44 44) u108 108),(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2437,Z3300⟩,⟨⟨Z455,(R Z6072 u104 104),Z455,Z455⟩,⟨(R u91 Z1390 91),Z7339,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2677,Z3620⟩,⟨⟨Z673,(R Z6613 u104 104),Z673,Z673⟩,⟨Z1606,Z7784,Z1606,Z1606⟩,Z2879,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z807,Z6901,Z807,Z807⟩,(R u57 Z2067 57),(R u121 Z3138 121),Z4542⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5375 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R (R Z7153 u44 44) u108 108),Z1193,Z1193⟩,(R (R Z2486 u104 104) u108 108),Z3352⟩,⟨⟨Z507,(R (R Z6142 u44 44) u108 108),Z507,Z507⟩,⟨(R u91 Z1426 91),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2738 101),Z3756⟩,⟨⟨Z706,Z6669,Z706,Z706⟩,⟨(R u94 Z1648 94),(R Z7804 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u121 Z2943 121),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),Z6942,(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,Z2214,(R u94 Z3200 94),Z4662⟩⟩,⟨⟨⟨Z187,(R Z5555 u120 120),Z187,Z187⟩,⟨Z1228,(R Z7230 u104 104),Z1228,Z1228⟩,(R (R Z2592 u82 82) u98 98),Z3441⟩,⟨⟨(R u91 Z557 91),Z6245,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1539 94),Z7655,(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R Z2801 u120 120),Z3859⟩,⟨⟨Z733,(R (R Z6741 u44 44) u108 108),Z733,Z733⟩,⟨(R Z1817 u103 103),(R (R Z7827 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2977 121),Z4220⟩,⟨⟨(R u18 Z1003 18),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u18 Z1003 18),(R u18 Z1003 18)⟩,Z2341,Z3257,Z4726⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5954,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1330 u30 30),(R (R Z7273 u44 44) u108 108),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2645,Z3545⟩,⟨⟨(R Z613 u108 108),Z6469,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1559 27),Z7680,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2857 u103 103) u120 120),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z771,(R Z6857 u104 104),Z771,Z771⟩,(R (R u101 Z1904 101) u103 103),Z3074,Z4364⟩,⟨⟨(R Z1041 u82 82),Z7027,(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2381,Z3274,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4886 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1141 94),Z7113,(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2444,Z3309⟩,⟨⟨Z472,Z6088,Z472,Z472⟩,⟨(R u27 Z1395 27),(R Z7374 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2687,Z3637⟩,⟨⟨Z680,(R Z6624 u104 104),Z680,Z680⟩,⟨(R Z1628 u30 30),Z7788,(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u121 Z2930 121),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z819,(R (R Z6910 u44 44) u108 108),Z819,Z819⟩,(R u121 Z2106 121),Z3158,Z4550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5397,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u85 85),(R (R Z7157 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u121 Z2525 121),Z3372⟩,⟨⟨Z511,Z6158,Z511,Z511⟩,⟨(R u91 Z1430 91),(R (R Z7470 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2766,Z3791⟩,⟨⟨Z710,Z6682,Z710,Z710⟩,⟨Z1657,(R Z7810 u104 104),Z1657,Z1657⟩,(R u57 Z2947 57),Z4088⟩,⟨⟨(R u27 Z941 27),(R (R Z6975 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2222,(R u94 Z3204 94),Z4676⟩⟩,⟨⟨⟨Z191,(R Z5754 u36 36),Z191,Z191⟩,⟨(R (R Z1250 u72 72) u120 120),Z7259,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2615,Z3449⟩,⟨⟨Z576,Z6289,Z576,Z576⟩,⟨(R u94 Z1543 94),(R Z7663 u104 104),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R Z2805 u120 120),Z3863⟩,⟨⟨Z753,Z6762,Z753,Z753⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7831 u44 44) u108 108),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u121 Z2981 121),Z4250⟩,⟨⟨Z1021,(R Z7014 u104 104),Z1021,Z1021⟩,(R (R Z2350 u38 38) u45 45),Z3262,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z5994,Z300,Z300⟩,⟨(R u27 Z1363 27),Z7279,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2649,Z3564⟩,⟨⟨Z621,(R (R Z6574 u44 44) u108 108),Z621,Z621⟩,⟨(R u27 Z1566 27),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2865,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z776,(R (R Z6866 u44 44) u108 108),Z776,Z776⟩,(R u39 (R u37 Z1959 37) 39),Z3096,Z4448⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z7034,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,Z2411,Z3278,(R (R (R Z4822 u8 8) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z4853 u8 8) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u21 Z1098 21),Z7056,(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2421,Z3283⟩,⟨⟨(R Z352 u103 103),Z6030,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1380 91),(R (R Z7300 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2660,Z3589⟩,⟨⟨Z648,Z6596,Z648,Z648⟩,⟨(R u91 Z1586 91),(R (R Z7777 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2872,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z787,Z6876,Z787,Z787⟩,(R u39 (R u37 Z1970 37) 39),Z3105,Z4468⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4903 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1164 21),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2464,(R Z3316 u120 120)⟩,⟨⟨Z486,Z6096,Z486,Z486⟩,⟨(R u27 Z1401 27),(R (R Z7381 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2695 u120 120),Z3690⟩,⟨⟨Z698,(R (R Z6642 u44 44) u108 108),Z698,Z698⟩,⟨(R u94 Z1635 94),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u121 Z2936 121),(R (R (R Z4034 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z828 u72 72),(R Z6924 u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z2164 u98 98) u108 108),Z3187,Z4596⟩⟩,⟨⟨⟨Z141,(R Z5460 u120 120),Z141,Z141⟩,⟨Z1210,Z7168,Z1210,Z1210⟩,(R u34 (R u18 Z2557 18) 34),Z3380⟩,⟨⟨(R u91 Z541 91),Z6198,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1529 94),Z7481,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R (R Z2777 u38 38) u53 53),Z3816⟩,⟨⟨Z715,Z6710,Z715,Z715⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R Z7820 u44 44) u108 108),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,(R u57 Z2953 57),Z4156⟩,⟨⟨(R u91 Z973 91),Z6980,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z2313 101),Z3239,(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5780 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2627,Z3495⟩,⟨⟨Z593,(R (R Z6322 u44 44) u108 108),Z593,Z593⟩,⟨(R u94 Z1549 94),(R (R Z7669 u44 44) u108 108),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u39 Z2816 39),Z3875⟩,⟨⟨Z759,(R Z6821 u104 104),Z759,Z759⟩,⟨(R u101 Z1892 101),Z7844,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4304⟩,⟨⟨Z1034,(R (R Z7019 u44 44) u108 108),Z1034,Z1034⟩,Z2371,Z3267,(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1107 18),Z7064,(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R Z2432 u103 103),Z3294⟩,⟨⟨(R u65 Z434 65),Z6067,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1385 91),(R (R Z7336 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2670 u36 36),Z3615⟩,⟨⟨Z670,(R (R (R Z6604 u44 44) u104 104) u108 108),Z670,Z670⟩,⟨(R u91 Z1596 91),(R (R Z7781 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2876,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),(R (R Z6894 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u39 (R u37 Z1974 37) 39),(R u121 Z3132 121),Z4524⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5317 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1182,(R Z7149 u104 104),Z1182,Z1182⟩,(R (R Z2482 u104 104) u108 108),Z3337⟩,⟨⟨Z498,Z6134,Z498,Z498⟩,⟨(R u91 Z1422 91),Z7428,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 Z2729 101),Z3742⟩,⟨⟨(R u94 Z703 94),Z6654,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1644 94),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u121 Z2940 121),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u18 Z896 18),(R (R Z6939 u44 44) u108 108),(R u18 Z896 18),(R u18 Z896 18)⟩,(R (R Z2169 u98 98) u108 108),(R u94 Z3197 94),(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z5470 u36 36),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R Z1222 u8 8),(R (R Z7195 u44 44) u108 108),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R Z2588 u98 98),Z3420⟩,⟨⟨(R u91 Z550 91),Z6229,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1534 94),Z7486,(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2798,Z3830⟩,⟨⟨Z724,Z6728,Z724,Z724⟩,⟨(R Z1812 u103 103),(R (R Z7824 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u121 Z2974 121),Z4180⟩,⟨⟨(R u18 Z992 18),Z7004,(R u18 Z992 18),(R u18 Z992 18)⟩,(R u101 Z2322 101),Z3246,(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5869 u120 120),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7269 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2641,Z3521⟩,⟨⟨Z605,Z6460,Z605,Z605⟩,⟨Z1553,Z7673,Z1553,Z1553⟩,(R (R Z2853 u103 103) u120 120),Z3882⟩,⟨⟨Z765,Z6854,Z765,Z765⟩,⟨(R u101 Z1901 101),Z7851,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4344⟩,⟨⟨(R Z1038 u82 82),Z7023,(R Z1038 u82 82),(R Z1038 u82 82)⟩,Z2378,Z3271,(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1135 94),Z7078,(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z2438,Z3302⟩,⟨⟨Z459,(R (R Z6074 u44 44) u108 108),Z459,Z459⟩,⟨(R u91 Z1391 91),Z7364,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2681,Z3632⟩,⟨⟨Z675,(R Z6615 u104 104),Z675,Z675⟩,⟨Z1614,Z7785,Z1614,Z1614⟩,Z2880,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z809,Z6902,Z809,Z809⟩,(R u121 Z2093 121),(R u121 Z3143 121),Z4544⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5376 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,(R (R Z7154 u44 44) u108 108),Z1194,Z1194⟩,(R (R Z2487 u104 104) u108 108),Z3353⟩,⟨⟨Z508,Z6146,Z508,Z508⟩,⟨(R u91 Z1427 91),(R Z7464 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 Z2740 101),Z3763⟩,⟨⟨(R u94 Z707 94),Z6670,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1649,(R Z7805 u104 104),Z1649,Z1649⟩,(R u121 Z2944 121),Z4052⟩,⟨⟨(R u18 (R (R Z906 u2 2) u17 17) 18),Z6944,(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,(R Z2217 u108 108),Z3201,Z4664⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5734 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1229,(R (R Z7231 u44 44) u108 108),Z1229,Z1229⟩,(R (R Z2593 u82 82) u98 98),Z3443⟩,⟨⟨Z560,Z6258,Z560,Z560⟩,⟨(R u94 Z1540 94),Z7658,(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R Z2802 u120 120),Z3860⟩,⟨⟨Z749,Z6746,Z749,Z749⟩,⟨Z1854,(R (R Z7828 u44 44) u108 108),Z1854,Z1854⟩,(R u121 Z2978 121),(R Z4240 u120 120)⟩,⟨⟨(R u18 Z1005 18),(R Z7010 u104 104),(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2342,Z3258,Z4730⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5958,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u94 Z1345 94),(R (R Z7274 u44 44) u108 108),(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2646,Z3546⟩,⟨⟨(R Z614 u108 108),Z6486,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1560 27),Z7682,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2862,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z772,(R Z6858 u104 104),Z772,Z772⟩,(R u101 Z1939 101),(R Z3075 u44 44),Z4428⟩,⟨⟨(R u21 Z1044 21),Z7029,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2382,Z3275,(R (R Z4804 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z7114,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2449,(R Z3311 u120 120)⟩,⟨⟨Z475,Z6090,Z475,Z475⟩,⟨(R u27 Z1397 27),(R (R Z7377 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2688,Z3639⟩,⟨⟨Z682,(R Z6625 u104 104),Z682,Z682⟩,⟨(R Z1630 u30 30),Z7789,(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u121 Z2931 121),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z822,Z6911,Z822,Z822⟩,Z2117,Z3172,(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5398,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u85 85),Z7159,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u121 Z2529 121),Z3373⟩,⟨⟨(R u27 Z518 27),Z6162,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,(R (R Z7471 u44 44) u108 108),Z1447,Z1447⟩,Z2768,Z3799⟩,⟨⟨(R u94 Z711 94),Z6690,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7812 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2949 57),Z4104⟩,⟨⟨(R u27 Z945 27),Z6976,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z2304 101),Z3219,(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5755 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7260,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2616,Z3465⟩,⟨⟨Z582,Z6290,Z582,Z582⟩,⟨(R u94 Z1544 94),(R Z7664 u104 104),(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2806,Z3866⟩,⟨⟨Z754,Z6770,Z754,Z754⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7832 u44 44) u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u121 Z2982 121),Z4256⟩,⟨⟨Z1022,(R Z7015 u104 104),Z1022,Z1022⟩,(R (R Z2351 u38 38) u45 45),Z3263,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z5998 u104 104),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1371 27),Z7280,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2651,Z3568⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z6578,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1571 27),(R Z7771 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2867,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z777,(R (R Z6867 u44 44) u108 108),Z777,Z777⟩,(R u39 (R u37 Z1960 37) 39),Z3100,Z4452⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z7041,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2414,Z3279,(R (R Z4826 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4857 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1099 21),Z7059,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2427,Z3284⟩,⟨⟨Z406,Z6054,Z406,Z406⟩,⟨(R u91 Z1381 91),Z7301,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2662,Z3591⟩,⟨⟨Z666,Z6598,Z666,Z666⟩,⟨(R u91 Z1590 91),(R (R Z7778 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2873,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z793,Z6877,Z793,Z793⟩,(R u39 (R u37 Z1971 37) 39),(R u57 Z3106 57),(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4945,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1173,(R Z7146 u104 104),Z1173,Z1173⟩,Z2465,Z3317⟩,⟨⟨Z492,Z6098,Z492,Z492⟩,⟨(R u27 Z1403 27),Z7385,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2697,Z3691⟩,⟨⟨Z699,(R (R Z6644 u44 44) u108 108),Z699,Z699⟩,⟨Z1640,(R (R (R Z7798 u44 44) u104 104) u108 108),Z1640,Z1640⟩,(R u121 Z2937 121),(R (R (R Z4036 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z829 u72 72),Z6926,(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R Z2165 u98 98) u108 108),(R u94 Z3188 94),Z4604⟩⟩,⟨⟨⟨Z149,(R Z5467 u36 36),Z149,Z149⟩,⟨Z1214,Z7173,Z1214,Z1214⟩,(R u34 (R u18 Z2560 18) 34),Z3384⟩,⟨⟨(R u91 Z544 91),(R Z6201 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1530 94),Z7482,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R (R Z2778 u38 38) u53 53),Z3823⟩,⟨⟨(R u94 Z716 94),Z6719,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R Z7821 u44 44) u108 108),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,(R u57 Z2955 57),Z4160⟩,⟨⟨(R u91 Z977 91),(R Z7001 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z2316 101),Z3240,Z4700⟩⟩,⟨⟨⟨Z247,(R Z5847 u120 120),Z247,Z247⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7266 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2630,Z3512⟩,⟨⟨Z596,Z6325,Z596,Z596⟩,⟨(R u94 Z1550 94),(R (R Z7670 u44 44) u108 108),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2824,Z3879⟩,⟨⟨Z760,(R (R Z6822 u44 44) u108 108),Z760,Z760⟩,⟨(R u101 Z1893 101),Z7846,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4308⟩,⟨⟨Z1035,(R (R Z7020 u44 44) u108 108),Z1035,Z1035⟩,Z2374,Z3268,(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z1108 18),Z7070,(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R Z2434 u103 103),Z3296⟩,⟨⟨(R u65 Z437 65),Z6068,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1387 91),Z7337,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2675,Z3616⟩,⟨⟨Z671,(R Z6605 u104 104),Z671,Z671⟩,⟨(R u91 Z1597 91),Z7782,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2877,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),Z6896,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u39 Z2019 39),(R u121 Z3136 121),Z4526⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5348 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1183,(R Z7151 u104 104),Z1183,Z1183⟩,(R (R Z2483 u104 104) u108 108),Z3341⟩,⟨⟨Z501,Z6136,Z501,Z501⟩,⟨(R u91 Z1424 91),Z7429,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2732 101),Z3746⟩,⟨⟨Z704,Z6658,Z704,Z704⟩,⟨(R u94 Z1646 94),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u121 Z2941 121),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u18 Z898 18),Z6940,(R u18 Z898 18),(R u18 Z898 18)⟩,(R Z2193 u44 44),Z3198,Z4652⟩⟩,⟨⟨⟨Z182,Z5475,Z182,Z182⟩,⟨(R Z1224 u8 8),Z7196,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2590 u82 82) u98 98),Z3432⟩,⟨⟨(R u91 Z554 91),Z6230,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1535 94),(R (R Z7653 u44 44) u108 108),(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2799,Z3854⟩,⟨⟨Z726,Z6739,Z726,Z726⟩,⟨(R Z1813 u103 103),(R (R Z7825 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2975 121),Z4184⟩,⟨⟨(R u18 Z1001 18),Z7005,(R u18 Z1001 18),(R u18 Z1001 18)⟩,Z2325,Z3247,Z4722⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R Z5870 u120 120),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7270 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2642,Z3524⟩,⟨⟨Z608,(R (R Z6465 u44 44) u108 108),Z608,Z608⟩,⟨(R u27 Z1554 27),Z7674,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2855 u103 103) u120 120),Z3883⟩,⟨⟨Z768,Z6855,Z768,Z768⟩,(R u101 Z1902 101),Z3052,Z4348⟩,⟨⟨(R Z1039 u82 82),Z7024,(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2379,Z3272,(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4883 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1136 94),(R Z7110 u104 104),(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2439,Z3303⟩,⟨⟨Z469,(R (R Z6076 u44 44) u108 108),Z469,Z469⟩,⟨(R u91 Z1393 91),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2682,Z3633⟩,⟨⟨Z676,(R Z6618 u104 104),Z676,Z676⟩,⟨Z1615,Z7786,Z1615,Z1615⟩,Z2881,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z810,Z6908,Z810,Z810⟩,(R u121 Z2100 121),(R u121 Z3144 121),Z4546⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5377 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u85 85),(R (R Z7155 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u57 Z2490 57),Z3355⟩,⟨⟨Z509,Z6150,Z509,Z509⟩,⟨(R u91 Z1428 91),(R (R Z7468 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2753,Z3784⟩,⟨⟨Z708,Z6674,Z708,Z708⟩,⟨Z1651,(R Z7806 u104 104),Z1651,Z1651⟩,(R u121 Z2945 121),Z4072⟩,⟨⟨(R u18 (R (R Z908 u2 2) u17 17) 18),Z6973,(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,(R Z2219 u108 108),(R u94 Z3202 94),Z4668⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5747 u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1232,Z7232,Z1232,Z1232⟩,Z2594,Z3445⟩,⟨⟨Z565,(R Z6261 u104 104),Z565,Z565⟩,⟨(R u94 Z1541 94),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R Z2803 u120 120),Z3861⟩,⟨⟨Z751,Z6755,Z751,Z751⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7829 u44 44) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u121 Z2979 121),Z4242⟩,⟨⟨Z1008,(R Z7011 u104 104),Z1008,Z1008⟩,Z2345,Z3259,Z4732⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5962,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u94 Z1346 94),(R (R Z7275 u44 44) u108 108),(R u94 Z1346 94),(R u94 Z1346 94)⟩,Z2647,Z3550⟩,⟨⟨(R Z617 u108 108),Z6490,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1564 27),Z7683,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2863,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z773,(R Z6859 u104 104),Z773,Z773⟩,(R u101 Z1940 101),(R Z3076 u44 44),Z4436⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z7031,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,Z2388,Z3276,(R (R Z4806 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R (R Z7138 u44 44) u108 108),Z1148,Z1148⟩,Z2450,(R Z3312 u120 120)⟩,⟨⟨Z478,Z6093,Z478,Z478⟩,⟨(R u27 Z1398 27),(R (R Z7378 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2689,Z3641⟩,⟨⟨Z684,(R (R Z6630 u44 44) u108 108),Z684,Z684⟩,⟨Z1631,Z7792,Z1631,Z1631⟩,(R u121 Z2932 121),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z6917,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u34 Z2135 34),(R Z3180 u30 30),(R (R Z4576 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5421 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1199,Z7160,Z1199,Z1199⟩,Z2541,Z3375⟩,⟨⟨(R u27 Z522 27),Z6166,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1470 u30 30),(R (R Z7472 u44 44) u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2771,Z3810⟩,⟨⟨Z712,Z6694,Z712,Z712⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7816 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2950 57),(R Z4108 u120 120)⟩,⟨⟨(R u27 Z954 27),Z6977,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z2307 101),Z3233,Z4684⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5757 u36 36) u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7261,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2619,Z3472⟩,⟨⟨(R Z588 u44 44),Z6301,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1546 94),(R Z7665 u104 104),(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2811,Z3868⟩,⟨⟨Z755,(R Z6771 u104 104),Z755,Z755⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z7836,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u57 (R u27 Z3003 27) 57),Z4264⟩,⟨⟨Z1025,(R (R Z7016 u44 44) u108 108),Z1025,Z1025⟩,(R (R Z2353 u38 38) u45 45),Z3264,(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z6002 u44 44) u108 108),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1377 27),Z7281,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2652,Z3572⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z6580,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1580 91),(R Z7773 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2868,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z780,Z6869,Z780,Z780⟩,(R u39 (R u37 Z1961 37) 39),(R Z3101 u108 108),(R Z4456 u120 120)⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z7045 u104 104),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2415,Z3280,(R (R (R Z4834 u8 8) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4858 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R Z7060 u104 104),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,(R Z2429 u103 103),Z3291⟩,⟨⟨(R u1 Z411 1),Z6065,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1383 91),Z7304,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2665,Z3613⟩,⟨⟨Z668,(R (R (R Z6601 u44 44) u104 104) u108 108),Z668,Z668⟩,⟨(R u91 Z1591 91),(R (R Z7779 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2874,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z796,Z6889,Z796,Z796⟩,(R u39 (R u37 Z1972 37) 39),(R u57 Z3112 57),Z4512⟩⟩,⟨⟨⟨Z88,Z5093,Z88,Z88⟩,⟨Z1180,(R Z7147 u104 104),Z1180,Z1180⟩,Z2471,Z3322⟩,⟨⟨Z496,Z6106,Z496,Z496⟩,⟨(R u27 Z1404 27),(R Z7426 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2698 u120 120),Z3696⟩,⟨⟨(R u94 Z700 94),(R (R Z6646 u44 44) u108 108),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1642,(R (R (R Z7799 u44 44) u104 104) u108 108),Z1642,Z1642⟩,(R u121 Z2938 121),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z6934,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,(R (R Z2167 u98 98) u108 108),Z3192,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z5468 u36 36),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1216,Z7176,Z1216,Z1216⟩,Z2568,Z3415⟩,⟨⟨(R u91 Z546 91),(R Z6202 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1531 94),Z7483,(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R Z2779 u38 38),Z3828⟩,⟨⟨(R u94 Z717 94),(R Z6723 u104 104),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1765,(R (R Z7822 u44 44) u108 108),Z1765,Z1765⟩,(R u57 Z2956 57),Z4164⟩,⟨⟨(R u91 Z980 91),(R (R Z7002 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2317 101),Z3241,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z5848 u120 120),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7267 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2632,Z3517⟩,⟨⟨Z602,Z6345,Z602,Z602⟩,⟨(R u94 Z1551 94),(R (R Z7671 u44 44) u108 108),(R u94 Z1551 94),(R u94 Z1551 94)⟩,Z2845,Z3880⟩,⟨⟨Z761,(R (R Z6849 u44 44) u108 108),Z761,Z761⟩,⟨(R u101 Z1898 101),Z7847,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4312⟩,⟨⟨(R Z1036 u82 82),(R (R Z7021 u44 44) u108 108),(R Z1036 u82 82),(R Z1036 u82 82)⟩,Z2376,Z3269,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4869 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,(R Z7074 u104 104),Z1111,Z1111⟩,Z2435,Z3297⟩,⟨⟨(R u65 Z443 65),(R Z6070 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z7338,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2676,Z3619⟩,⟨⟨Z672,(R Z6609 u104 104),Z672,Z672⟩,⟨(R u91 Z1598 91),Z7783,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2878,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z804,Z6897,Z804,Z804⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R u121 Z3137 121),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5366,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R (R Z7152 u44 44) u108 108),Z1184,Z1184⟩,(R Z2485 u104 104),Z3351⟩,⟨⟨Z506,(R (R Z6141 u44 44) u108 108),Z506,Z506⟩,⟨(R u91 Z1425 91),(R (R Z7454 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2734 101),Z3749⟩,⟨⟨(R u94 Z705 94),Z6666,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1647 94),(R Z7803 u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u121 Z2942 121),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u18 Z901 18),Z6941,(R u18 Z901 18),(R u18 Z901 18)⟩,Z2207,(R u94 Z3199 94),(R Z4660 u120 120)⟩⟩,⟨⟨⟨Z183,(R Z5490 u120 120),Z183,Z183⟩,⟨(R Z1225 u8 8),Z7229,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R (R Z2591 u82 82) u98 98),Z3437⟩,⟨⟨(R u91 Z555 91),Z6233,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1537 94),Z7654,(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R Z2800 u120 120),Z3858⟩,⟨⟨Z728,(R Z6740 u104 104),Z728,Z728⟩,⟨(R Z1814 u103 103),(R (R Z7826 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2976 121),Z4204⟩,⟨⟨(R u18 Z1002 18),Z7007,(R u18 Z1002 18),(R u18 Z1002 18)⟩,Z2329,Z3251,Z4724⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5871 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,(R (R Z7272 u44 44) u108 108),Z1307,Z1307⟩,Z2644,Z3539⟩,⟨⟨Z612,(R (R Z6466 u44 44) u108 108),Z612,Z612⟩,⟨(R u27 Z1558 27),Z7676,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2856 u103 103) u120 120),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z770,(R (R (R Z6856 u44 44) u104 104) u108 108),Z770,Z770⟩,(R u101 Z1903 101),(R Z3073 u44 44),(R Z4356 u120 120)⟩,⟨⟨Z1040,Z7026,Z1040,Z1040⟩,Z2380,Z3273,(R (R Z4800 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,(R (R Z7111 u44 44) u108 108),Z1137,Z1137⟩,Z2443,Z3306⟩,⟨⟨Z471,Z6086,Z471,Z471⟩,⟨Z1394,(R Z7373 u104 104),Z1394,Z1394⟩,Z2683,Z3635⟩,⟨⟨Z678,(R Z6620 u104 104),Z678,Z678⟩,⟨Z1626,Z7787,Z1626,Z1626⟩,(R u57 Z2915 57),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z813,(R Z6909 u104 104),Z813,Z813⟩,(R u121 Z2102 121),Z3155,Z4548⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5379 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u85 85),(R (R Z7156 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u121 Z2516 121),Z3359⟩,⟨⟨Z510,Z6154,Z510,Z510⟩,⟨(R u91 Z1429 91),(R (R Z7469 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2764,Z3787⟩,⟨⟨(R u94 Z709 94),Z6676,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1652,(R Z7808 u104 104),Z1652,Z1652⟩,Z2946,Z4080⟩,⟨⟨Z936,(R Z6974 u104 104),Z936,Z936⟩,(R Z2220 u108 108),(R u94 Z3203 94),Z4670⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5750,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1249 u120 120),(R Z7257 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2600,Z3446⟩,⟨⟨Z570,(R (R Z6266 u44 44) u108 108),Z570,Z570⟩,⟨(R u94 Z1542 94),(R Z7661 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2804,Z3862⟩,⟨⟨Z752,(R Z6756 u104 104),Z752,Z752⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z7830 u44 44) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u121 Z2980 121),Z4246⟩,⟨⟨Z1014,(R Z7012 u104 104),Z1014,Z1014⟩,Z2348,Z3260,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z298,Z5982,Z298,Z298⟩,⟨(R Z1357 u82 82),(R (R Z7276 u44 44) u108 108),(R Z1357 u82 82),(R Z1357 u82 82)⟩,Z2648,Z3563⟩,⟨⟨Z618,(R Z6572 u104 104),Z618,Z618⟩,⟨(R u27 Z1565 27),Z7685,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2864,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z774,(R (R Z6863 u44 44) u108 108),Z774,Z774⟩,(R u101 Z1941 101),Z3089,Z4444⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7032,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2392,Z3277,(R (R Z4807 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1151 21),Z7139,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2451,(R Z3314 u120 120)⟩,⟨⟨(R Z481 u2 2),Z6094,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u27 Z1399 27),(R (R Z7379 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2693,Z3644⟩,⟨⟨Z686,(R (R Z6636 u44 44) u108 108),Z686,Z686⟩,⟨(R Z1632 u30 30),Z7793,(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R u121 Z2933 121),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z826,Z6920,Z826,Z826⟩,Z2150,(R Z3181 u30 30),(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5439 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,Z7161,Z1201,Z1201⟩,(R u34 Z2553 34),Z3376⟩,⟨⟨(R u27 Z528 27),Z6173,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1499 u85 85),Z7476,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R Z2774 u38 38) u53 53),Z3811⟩,⟨⟨(R u94 Z713 94),Z6696,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7818 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2951 57),Z4124⟩,⟨⟨(R u91 Z967 91),Z6978,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z2310 101),Z3234,Z4688⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5774 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7262,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2623,Z3489⟩,⟨⟨(R Z589 u44 44),(R Z6317 u104 104),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1547 94),(R (R Z7667 u44 44) u108 108),(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2813,Z3873⟩,⟨⟨Z757,Z6777,Z757,Z757⟩,⟨(R u101 Z1890 101),Z7838,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4292⟩,⟨⟨Z1032,(R (R Z7017 u44 44) u108 108),Z1032,Z1032⟩,Z2367,Z3265,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z6006,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1378 91),Z7285,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2656,Z3574⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z6582,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1584 91),(R Z7774 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2869,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z783,Z6872,Z783,Z783⟩,(R u39 (R u37 Z1962 37) 39),(R Z3102 u108 108),Z4460⟩,⟨⟨Z1095,(R (R Z7046 u44 44) u108 108),Z1095,Z1095⟩,Z2418,Z3281,(R (R (R Z4845 u8 8) u72 72) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17676 ok17676)
