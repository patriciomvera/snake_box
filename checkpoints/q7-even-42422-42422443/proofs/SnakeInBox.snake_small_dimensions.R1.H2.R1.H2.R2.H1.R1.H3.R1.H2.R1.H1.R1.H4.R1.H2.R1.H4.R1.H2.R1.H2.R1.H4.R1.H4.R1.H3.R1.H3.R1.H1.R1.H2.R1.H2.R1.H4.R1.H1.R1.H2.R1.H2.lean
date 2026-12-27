import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s37133 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 118759604551736) (lf 90117)) (node (lf 95119098552483) (lf 1008923973201428566) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848774) (lf 9150620987438333214772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 8117306059743079727116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1384593) (lf 3539301) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 927837185984806940) (lf 1417261) (lf 1417261)) (node (lf 61029271347279) (lf 8412679181188222074958) (lf 61029271347279) (lf 61029271347279)) (node (lf 893029) (lf 78071634313230) (lf 893029) (lf 893029))) (node (node (lf 14026940557) (lf 117653515763719) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 8264925065921484406828) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 15234859020) (lf 1761367) (lf 1761367)) (node (lf 135256306630834) (lf 936831191234363414) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 12550627467) (lf 1026919680013271092) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 1008901980485681198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 1022431476434206768) (lf 69825364418639) (lf 69825364418639)) (node (lf 17114775790) (lf 96768029491236) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1138823) (lf 3522875) (lf 13960183888) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1026943869403299936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 8855364999165921312826) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 12617613324) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 1116991671687872540) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 9150666037728258162766) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 84672327663636) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 139646432673799) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 9371783753541599313964) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 1022405086409916438) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 96767358402586) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164982626875817996) (lf 963872583899070522) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 103916399648923) (lf 8486511175887282241582) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600517664) (lf 1022435875957178438) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326217) (lf 792724798043455526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3457357) (lf 15570108478) (lf 1220741)) (node (lf 3825541157) (lf 1035953267547095140) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 8855473085556978401338) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579048063176) (lf 6124985643284297842702) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79174300680324) (lf 3416479) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941189349415) (lf 131948912148508) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901283135817486237712) (lf 8486529217773582450784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 12617678868) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 1035922481355735084) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741415444) (lf 8486511174787770613804) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691900407449987383320) (lf 1022413883174158368) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2039929) (lf 6789194540624220913696) (lf 2039929) (lf 2039929))) (node (node (lf 1297054836503805968) (lf 1144016568994218042) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685090993) (lf 8264979113515059462196) (lf 12685090993) (lf 12685090993)) (node (lf 811043) (lf 15571116136) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 91265773846566) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3342681) (lf 13288325190) (lf 204817)) (node (lf 1400875) (lf 1144046255673950320) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 1144031961552699468) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 7674593210272011567118) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 94566925828124) (lf 1140973581) (lf 1140973581)) (node (lf 1071953480082866342) (lf 1035951066443415580) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5839151171) (lf 9372063014101892137072) (lf 5839151171) (lf 5839151171)) (node (lf 1085497268139327664) (lf 84672461881366) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563877015) (lf 1035923580733145134) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424645268) (lf 8264952088618760306734) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930329) (lf 1022424878559035428) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 108862389141536) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 87650737709102135901454371) (lf 1008919572671741957) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 8855364995867386429492) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 81373255860236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326241) (lf 114361021104176) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 107764756545598) (lf 155655)) (node (lf 125906229436579) (lf 1035945568885194757) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 9372062981116543303732) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 8560036924712169029644) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646761) (lf 3457383) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 1035923578652311580) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 9371909873022863589454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 892973) (lf 7674728318260832927758) (lf 892973) (lf 892973))) (node (node (lf 7674638256168252850316) (lf 123151744991239) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 9371729710346070769708) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 1022425976594284558) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 108861718052886) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627467) (lf 1080962875541815348) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280873) (lf 1144009971320061998) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690051161) (lf 11811971120) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162371) (lf 12617809956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1540190) (lf 1335435)) (node (lf 127005338427555) (lf 1080987063388209157) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 8486466146488078221370) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803303) (lf 9395748876) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3391859) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 963872580610506780) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 8855446079352376918102) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 87970862596116) (lf 7449731119) (lf 7449731119))) (node (node (lf 29139004497941) (lf 810742499852582956) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 1080958476085723180) (lf 12550840499) (lf 12550840499)) (node (lf 135254427492502) (lf 1022425977131155478) (lf 135254427492502) (lf 135254427492502)) (node (lf 8523800663) (lf 12617728026) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797007) (lf 1008908580172857402) (lf 10805797007) (lf 10805797007)) (node (lf 103366643761306) (lf 8486529190285791756334) (lf 103366643761306) (lf 103366643761306)) (node (lf 123709890961569) (lf 972891875365814352) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260685) (lf 828753595062485030) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3440975) (lf 7969930296323065118788) (lf 188423)) (node (lf 7046897705) (lf 1144039658604183652) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 9372026955618059157562) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 675618015739559950) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 1008919572671741980) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 8855473106447699329120) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 7305793440084505690132) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 1144008872412823596) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995749) (lf 8486529189186280128556) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384921) (lf 1022425977802244128) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466033208) (lf 101165807632416) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1297089471455625232) (lf 117656804573260) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103366442483872) (lf 9371783757939645825076) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859747) (lf 6789041407241773760524) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 118758396592166) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3318163) (lf 118761215164496) (lf 598057)) (node (lf 3959775267) (lf 837764092583575580) (lf 3959775267) (lf 3959775267)) (node (lf 51132458639373) (lf 1117015860944044108) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 846773496498749454) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 95666571690012) (lf 2214731789) (lf 2214731789)) (node (lf 1071952929991475342) (lf 1035953265466703900) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836757) (lf 1022401787203895308) (lf 14832836757) (lf 14832836757)) (node (lf 958515) (lf 90170020102166) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 1116988373152940039) (lf 12416458905) (lf 12416458905)) (node (lf 4228325415) (lf 9371756733043346669614) (lf 4228325415) (lf 4228325415)) (node (lf 1802394) (lf 15235055652) (lf 1802394) (lf 1802394)) (node (lf 25502318700) (lf 120957017227296) (lf 25502318700) (lf 25502318700))) (node (node (lf 11476983971) (lf 1035941170838618117) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 8855401024664405458996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 6493974566855176880140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 11811930160) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3473719) (lf 1540158) (lf 548875)) (node (lf 6641602578041397330052) (lf 1117010364258517078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 1026922976333365306) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 8117360102938608271372) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3359083) (lf 5033271307) (lf 5033271307)) (node (lf 11068532857727317475340) (lf 837768490630152220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858300615) (lf 9150593980134220103758) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676909) (lf 114358739402766) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 126452897726492) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 9371756731943835041836) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 1044959917650018318) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712114405) (lf 120956346138646) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 1144013270459334708) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424494424216) (lf 9150512897748741242926) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690018337) (lf 15235219512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3416479) (lf 107763145932836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3162439) (lf 108857959956542) (lf 1597603)) (node (lf 1035923583082487942) (lf 1117015861816655968) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 8412724206189379584058) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 936825694615896076) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217674763) (lf 3408249) (lf 42334217674763) (lf 42334217674763)) (node (lf 130304812884109) (lf 1080966172666970140) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523155985) (lf 9150611998930776129622) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194287) (lf 7231871355800711905300) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931263069331460) (lf 963864887183458348) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12550824083) (lf 8855364991469339918380) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 15234940950) (lf 53332287348809) (lf 53332287348809)) (node (lf 974935) (lf 120956614574106) (lf 974935) (lf 974935))) (node (node (lf 87971266216078) (lf 1035930175722176519) (lf 87971266216078) (lf 87971266216078)) (node (lf 12685107373) (lf 9150620984139798331438) (lf 12685107373) (lf 12685107373)) (node (lf 1013430876934635680) (lf 13959454800) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244303) (lf 8560118003799113007142) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3244369) (lf 8560262135479863541828) (lf 1237127)) (node (lf 15637749927) (lf 1080990363466727526) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1026933971449659468) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 6493974567954688507918) (lf 893003) (lf 893003))) (node (node (lf 11745239183) (lf 3441023) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 1144027563506122780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353737) (lf 9372026976508780085344) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 108861583835156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825410069) (lf 837765192095219719) (lf 3825410069) (lf 3825410069)) (node (lf 101716973625493) (lf 8855473077860397006892) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043081) (lf 1022438072430329888) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 1044938478381236256) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319057) (lf 126450682920965) (lf 1319057) (lf 1319057)) (node (lf 12349472928) (lf 1026919677798481972) (lf 12349472928) (lf 12349472928)) (node (lf 107598678076773038304280612) (lf 639588119208902668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244315) (lf 8560118009296671146032) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253511) (lf 3440993) (lf 127557308317776) (lf 1253511)) (node (lf 12550774955) (lf 1026915279751708700) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 1144039658134208588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 96766553096206) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 102263507337244) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688745) (lf 1080990361923141660) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832672917) (lf 1022418279878557708) (lf 14832672917) (lf 14832672917)) (node (lf 679987) (lf 91269531746326) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 837768495663366196) (lf 1269787) (lf 1269787)) (node (lf 11437512784544570687526) (lf 8264979110216524578862) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 6510321741) (lf 1022425978204897318) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 846768000416923684) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1080977169327194190) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 8486511179185817124916) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777063) (lf 8117288045344570212364) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375405) (lf 972880885953790008) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 108864268386374) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1144031961552699399) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093574) (lf 1144016568389828666) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 103363488759820) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722763) (lf 3539307) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 1008905279020367900) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 9371972923417646891086) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 9530228750) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 136347495137287) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 8412553061706957799468) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 124807187431444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 87971265249306) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521685) (lf 102263641702458) (lf 51129505521685) (lf 51129505521685)) (node (lf 1414164371814629402) (lf 8855401021365870575662) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332555735073) (lf 124809066807384) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 11006623780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3342663) (lf 13959299134) (lf 172037)) (node (lf 3288670247) (lf 1144037459580928096) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 9371954898024021098554) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 990868890144440332) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 117653516156956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 9371981935014948159574) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 96766955749396) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 1026915281966759980) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 8855401020266358947884) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769369) (lf 1022438072027676698) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 6493992592248802672672) (lf 17114783975) (lf 17114783975))) (node (node (lf 10335993998) (lf 1116994971095728186) (lf 10335993998) (lf 10335993998)) (node (lf 4228341807) (lf 9372062977818008420398) (lf 4228341807) (lf 4228341807)) (node (lf 1013430876934635680) (lf 1044959922616074328) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195157) (lf 12617826342) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204807) (lf 3178841) (lf 114362497499206) (lf 204807)) (node (lf 12416589993) (lf 1144040758115811430) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 1026938369496236108) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 8560027918612425900046) (lf 909355) (lf 909355))) (node (node (lf 13892706443) (lf 95666437472263) (lf 13892706443) (lf 13892706443)) (node (lf 97318524510351) (lf 1080981565829988380) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823360086160) (lf 9372063007504822370404) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587504) (lf 990873288190951444) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5973155865) (lf 1008901982968873006) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759972) (lf 9372062976718496792620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272217) (lf 1022408385884373028) (lf 15101272217) (lf 15101272217)) (node (lf 136904835801273) (lf 10737926176) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813457) (lf 139646903238732) (lf 15100813457) (lf 15100813457)) (node (lf 5033746499) (lf 1144013269854945332) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 666609714825691148) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178785) (lf 11811668016) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253509) (lf 3375461) (lf 14764720220) (lf 1253509)) (node (lf 11745452171) (lf 1144008871808172060) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784587) (lf 1117024657037197388) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584194661) (lf 891816089842401294) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 8926101532) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 1144046255204073500) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120960776175764) (lf 1022431474018287628) (lf 120960776175764) (lf 120960776175764)) (node (lf 2007219) (lf 101165136543766) (lf 2007219) (lf 2007219))) (node (node (lf 1270046982634954762) (lf 927840484519739399) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 1515577) (lf 9150422825756193669166) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 1022418282294476848) (lf 1843421) (lf 1843421)) (node (lf 1720444884563509310) (lf 6789194542823244169252) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 55528894308389) (lf 1144027563506122757) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 8855464075059188760628) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 6789140486433576091660) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 12348538936) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 120958627840056) (lf 155653)) (node (lf 99517145063587) (lf 1008923973335646294) (lf 99517145063587) (lf 99517145063587)) (node (lf 113812943986883) (lf 9371981916323250487348) (lf 113812943986883) (lf 113812943986883)) (node (lf 1908841) (lf 6494001588452941152268) (lf 1908841) (lf 1908841))) (node (node (lf 1646737) (lf 3359079) (lf 1646737) (lf 1646737)) (node (lf 26941055131685) (lf 963865983540641820) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232238784527) (lf 8486466157483194499150) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 1044913185855356942) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 117656804573212) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 8412499018511429255212) (lf 11879702697) (lf 11879702697)) (node (lf 52232775721043) (lf 1022405085873045518) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007157) (lf 82469680824342) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 1026919677798285319) (lf 1269899) (lf 1269899)) (node (lf 12416622761) (lf 1035923578652557358) (lf 12416622761) (lf 12416622761)) (node (lf 1576312652513853518) (lf 1022435874480783408) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 2089206) (lf 8117396144929766834212) (lf 2089206) (lf 2089206)))) (node (node (node (lf 1204359) (lf 3350935) (lf 14497054808) (lf 1204359)) (node (lf 96218610196643) (lf 1035951066443415557) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 9150512904345811009594) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205353373736) (lf 936825693676224524) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 1144013269854748700) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656526) (lf 9372026966613175435342) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449927727) (lf 846764700808249364) (lf 7449927727) (lf 7449927727))) (node (node (lf 801725406134829203) (lf 139647037456412) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3557187619) (lf 963864884029259820) (lf 3557187619) (lf 3557187619)) (node (lf 135804116066455) (lf 1022408384944848918) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 101165404979226) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164980977407000588) (lf 1008908577555300357) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399583387) (lf 8855446057362144362542) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600452128) (lf 1022438074980466758) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178765) (lf 792724800190939174) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3490125) (lf 7674737355146901635140) (lf 1351813)) (node (lf 7046766629) (lf 1080989263820882020) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 9150620990736868098106) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063144) (lf 666610814337318926) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 94567463469188) (lf 3441021) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637904994347) (lf 136347495530524) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901350691461298454544) (lf 8855464099248444571744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 936830091722735636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963853893275631750) (lf 1080958477495304236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447603) (lf 8855446056262632734764) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272279) (lf 1022418281220735008) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 7674638256163890004000) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10625756950164750401552) (lf 113258623778892) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090977) (lf 8486340042399976734772) (lf 12685090977) (lf 12685090977)) (node (lf 1876195) (lf 5903597691702104670220) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 1044926379994890278) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3162463) (lf 127556637229126) (lf 598033)) (node (lf 3154485291) (lf 1144046255808168048) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140421) (lf 1026943867054456908) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 747675609777618958) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 94560953008135) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 1080987063388209180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151123) (lf 1022395190134030348) (lf 5839151123) (lf 5839151123)) (node (lf 974965) (lf 6125039690877872898070) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 1080959577006932014) (lf 10805780629) (lf 10805780629)) (node (lf 4228325427) (lf 8486313017503677579310) (lf 4228325427) (lf 4228325427)) (node (lf 9150593986187843141784) (lf 936838889090973732) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531562716496056) (lf 114359947362336) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11208532131) (lf 1008919575154917454) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 9150512901047276126260) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 82472767504396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424547) (lf 118759067680816) (lf 3424547) (lf 3424547))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 108864268189758) (lf 286727)) (node (lf 125905692598437) (lf 1035945568885194759) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393151171) (lf 927843783054819386) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243913) (lf 91268860657676) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7379454317793767374980) (lf 3228009) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068262641749675245580) (lf 1080959575597105180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364581849158054887438) (lf 8412724217184495861838) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 882783598598979598) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 123154362794012) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 7600869300864496861228) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775720983) (lf 936826794463068174) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 936831192174034966) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 1116991672560844852) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614280857) (lf 7896134300734210031662) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690051153) (lf 15235153968) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195139) (lf 936838887815757860) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3227973) (lf 15570796648) (lf 1597579)) (node (lf 783718705347707014) (lf 1080987064797626464) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 8855401027962940342330) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 7969876222341210996748) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1008908577555300380) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523156041) (lf 9150593984532266614870) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 6125057704176870785044) (lf 16175194343) (lf 16175194343))) (node (node (lf 83417800140907063963435012) (lf 837764097616855084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 1116987273641558060) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270018969750) (lf 1022431474689376278) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1040503) (lf 10335272986) (lf 1040503) (lf 1040503))) (node (node (lf 10805764239) (lf 1026922978548154426) (lf 10805764239) (lf 10805764239)) (node (lf 846779546229620890) (lf 9150611976940543574062) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890896033) (lf 1022435876628267088) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326221) (lf 7231952430489609371686) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3457359) (lf 936856480941473860) (lf 319495)) (node (lf 11342766245) (lf 1144039658738401380) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 9372062984415078187066) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 82472901722126) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961593089371192508422) (lf 3359103) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637904994319) (lf 1035941170838618140) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353743) (lf 9150621011627589025888) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 882786897133862932) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410071) (lf 810743599364210734) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995733) (lf 8855464070661142249516) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509769) (lf 936836690067718176) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643491687329514818043960) (lf 936852087324147744) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756950164750401552) (lf 123151745384453) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12617973936) (lf 927840484519936052) (lf 12617973936) (lf 12617973936)) (node (lf 1876069) (lf 639588117061419020) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 11140841510) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3342687) (lf 990906273539784784) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 94563100622876) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947140) (lf 1144037459110920268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 7674638246268285353998) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 98964972404764) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1080989262411497500) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 1022405085738827788) (lf 16443449541) (lf 16443449541)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 1116988374160179246) (lf 14563942553) (lf 14563942553)) (node (lf 4228325399) (lf 837765193303277614) (lf 4228325399) (lf 4228325399)) (node (lf 14765605018) (lf 1022418281623388198) (lf 14765605018) (lf 14765605018)) (node (lf 25502318684) (lf 10738188320) (lf 25502318684) (lf 25502318684))) (node (node (lf 12013854883) (lf 1035941172919189582) (lf 12013854883) (lf 12013854883)) (node (lf 11953940559313576148996) (lf 9150548929844295155764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 846764700271378444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 127555160834096) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3227961) (lf 990899682778251332) (lf 548883)) (node (lf 8412490009117514285188) (lf 1117010364392734806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 1035930175722324026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 96766418878476) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812062219) (lf 3391851) (lf 1812062219) (lf 1812062219)) (node (lf 11068532859376786243596) (lf 98961147199516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858300559) (lf 9371954909019137376334) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957302001836) (lf 972855591146553358) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 5570207763) (lf 131950455947292) (lf 5570207763) (lf 5570207763)) (node (lf 16174686381) (lf 837764093791649836) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 15234875406) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040053) (lf 10067099670) (lf 2040053) (lf 2040053))) (node (node (lf 51129237069845) (lf 102259682131973) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 9371873826633658515502) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 124807724630084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3514795) (lf 114360215797796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 13288128574) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1117015860944044039) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 8486511182484352008250) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 8560226075896518934540) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 1116994970222805020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412361) (lf 9371972927815693402198) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 91269397528596) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 963864887317676076) (lf 12147925139) (lf 12147925139)) (node (lf 837768498751226002) (lf 9150512896649229615148) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769431) (lf 1022405086678351898) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 10335535130) (lf 17114800375) (lf 17114800375))) (node (node (lf 10738679958) (lf 1035930177937129530) (lf 10738679958) (lf 10738679958)) (node (lf 103916399665325) (lf 9371981913024715604014) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709823844512) (lf 15235416144) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260687) (lf 101166210285606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3260753) (lf 120959433146436) (lf 1368199)) (node (lf 11879653541) (lf 1117019159478976517) (lf 11879653541) (lf 11879653541)) (node (lf 1695947) (lf 1117005965339246668) (lf 1695947) (lf 1695947)) (node (lf 892971) (lf 7674566188674247294990) (lf 892971) (lf 892971))) (node (node (lf 13892722831) (lf 3473791) (lf 13892722831) (lf 13892722831)) (node (lf 91277957943850287122169870) (lf 1008923970718318620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353681) (lf 9372063005305799114848) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 936830092662407188) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893717) (lf 837765197262700590) (lf 5972893717) (lf 5972893717)) (node (lf 134702591025317) (lf 9150620983040286703660) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043033) (lf 124805307940896) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 12617777184) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15100813457) (lf 126452763508812) (lf 15100813457) (lf 15100813457)) (node (lf 103366442483872) (lf 1035926877187440692) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076771388835266596) (lf 78074720927756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277083) (lf 101166881374256) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384583) (lf 3473761) (lf 120960775323736) (lf 1384583)) (node (lf 11611234443) (lf 1035922479140667420) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 1080990361923141708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 8560117990604973473806) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 102258473926663) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688721) (lf 1117019159478976540) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482261) (lf 124807187365900) (lf 16443482261) (lf 16443482261)) (node (lf 13651122103079349665842) (lf 96767089967126) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 32437539397643) (lf 98964972601396) (lf 32437539397643) (lf 32437539397643)) (node (lf 11437512784544570687510) (lf 8412553062806469427246) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332555702301) (lf 936839988602601510) (lf 53332555702301) (lf 53332555702301)) (node (lf 69826438225983) (lf 747687702258040868) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29140078338083) (lf 1117005966212005966) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 8855446060660679245876) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805324288167) (lf 720652912501719052) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457325) (lf 12617973816) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 13289095238) (lf 1204357)) (node (lf 1368103) (lf 1144031962157006934) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 7896134307331279798330) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 936852085981970444) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 1026919677798285340) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 8855473096552094679118) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 127552879132686) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 136348502523932) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 8486340038001930223660) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215052822) (lf 1022438071625023508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007221) (lf 6125057707475405668378) (lf 2007221) (lf 2007221))) (node (node (lf 51129505521677) (lf 927843786745823290) (lf 51129505521677) (lf 51129505521677)) (node (lf 1414164371814563866) (lf 9150548926545760272430) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287299617) (lf 1859772) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 127554355527716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3244363) (lf 14496235582) (lf 303109)) (node (lf 3825541159) (lf 1144037459110920199) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 8486529196882861523002) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899561) (lf 120955675049996) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 123151745384476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395921) (lf 9150666042126304673878) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 101165002326036) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838675991) (lf 1026915282100977708) (lf 5838675991) (lf 5838675991)) (node (lf 11363716797751741530148) (lf 9150548925446248644652) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691792317210438467608) (lf 15234973722) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 6789140497428692369440) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 1116994970222804999) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 837768491838160948) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 15235481688) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 882796790993633318) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335879) (lf 3211609) (lf 972886377472131142) (lf 335879)) (node (lf 15637815465) (lf 1144040758250029158) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140427) (lf 1035945568885194828) (lf 51132727140427) (lf 51132727140427)) (node (lf 811051) (lf 90169483231246) (lf 811051) (lf 811051))) (node (node (lf 13892968591) (lf 136348368306183) (lf 13892968591) (lf 13892968591)) (node (lf 97318524477583) (lf 1117010363385823260) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069898670224) (lf 9150666050922397696102) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8892402629997261095088) (lf 120956211920916) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893333) (lf 1008901983103090734) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 6862999539014284247086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885001) (lf 1022413883442593828) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 107762877497376) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1335331) (lf 139646433067015) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 7896134304032744914996) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 7231790286609372577804) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 107763951239216) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384581) (lf 3391845) (lf 127558113624156) (lf 1384581)) (node (lf 12550758563) (lf 810743593928343580) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139599) (lf 1144046255204073548) (lf 44535523139599) (lf 44535523139599)) (node (lf 925805) (lf 1044938477173276686) (lf 925805) (lf 925805))) (node (node (lf 14026940559) (lf 9060319260) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 1144050653250650140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134155184308372) (lf 1022438071088152588) (lf 134155184308372) (lf 134155184308372)) (node (lf 2023651) (lf 103364159848470) (lf 2023651) (lf 2023651))) (node (node (lf 1270046982567772170) (lf 927840488345157684) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8120639541) (lf 9371783754641110941742) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001999) (lf 124807187660848) (lf 53332690001999) (lf 53332690001999)) (node (lf 1720444884026638398) (lf 7674638258362913259556) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 55528894341157) (lf 1144027563976278094) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 9150611980239078457396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 7231862344203410636812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 107764488110136) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 12348801080) (lf 548869)) (node (lf 99517413499043) (lf 1026938371710943318) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393167559) (lf 9150666023434607001652) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 747674508118507532) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1384601) (lf 3408231) (lf 1384601) (lf 1384601)) (node (lf 26941055131661) (lf 1008901980485435420) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232104534087) (lf 8855401038958056620110) (lf 52232104534087) (lf 52232104534087)) (node (lf 7315693613) (lf 9529966606) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 123151744991237) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849705) (lf 8855220876281263800364) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106587207) (lf 1022413881966198798) (lf 48934106587207) (lf 48934106587207)) (node (lf 991349) (lf 10066837526) (lf 991349) (lf 991349))) (node (node (lf 1532059) (lf 1035926877187244037) (lf 1532059) (lf 1532059)) (node (lf 12416622745) (lf 1080959575597350958) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357932668993614) (lf 1022438073504071728) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 2089198) (lf 8560118002699601379364) (lf 2089198) (lf 2089198)))) (node (node (node (lf 1335431) (lf 3547567) (lf 120958896291932) (lf 1335431)) (node (lf 127004935774371) (lf 1035951068523839584) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028807) (lf 9371873833230728282170) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 990868890009976844) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 102259682131996) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 9372062995410194464846) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735119) (lf 720657308400746516) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 783720902088310828) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 1008900880974053420) (lf 3557187603) (lf 3557187603)) (node (lf 135254427492550) (lf 1022413882503069718) (lf 135254427492550) (lf 135254427492550)) (node (lf 991351) (lf 990895282450038810) (lf 991351) (lf 991351))) (node (node (lf 10478164982626875768844) (lf 1008908580038639674) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 103366643826858) (lf 9150593962542034059310) (lf 103366643826858) (lf 103366643826858)) (node (lf 12986944727638820388896) (lf 124807858077766) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195149) (lf 8560081975002093977638) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3359055) (lf 891820484667686980) (lf 1613957)) (node (lf 3825606697) (lf 1117018060839911524) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 9371981919621785370682) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 8559955861018387841038) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 94567664820356) (lf 3473789) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941189349391) (lf 139646433067036) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461164236816) (lf 9150612004428334268512) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 990873288056487956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 1116987274514333740) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 9150593961442522431532) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 124807187529760) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466164312) (lf 7969786161343779700768) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1297089471455658008) (lf 113258757996620) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12685025441) (lf 8855274923874838855732) (lf 12685025441) (lf 12685025441)) (node (lf 1892579) (lf 6124958620587021942796) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 11140579366) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3244383) (lf 972891875030270032) (lf 335897)) (node (lf 3959791659) (lf 1144050653720461432) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 1035951066443415628) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 8560036925811680657422) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 94567060045852) (lf 3288473615) (lf 3288473615)) (node (lf 1071953480082866318) (lf 1117015860944044060) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14832836805) (lf 1022398488668962828) (lf 14832836805) (lf 14832836805)) (node (lf 958563) (lf 87970996813846) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 1116988373152940037) (lf 12416393365) (lf 12416393365)) (node (lf 3825623079) (lf 8855247898978539700270) (lf 3825623079) (lf 3825623079)) (node (lf 14832722075) (lf 1022431475628900388) (lf 14832722075) (lf 14832722075)) (node (lf 1121530463204868280) (lf 118757993938976) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11476967587) (lf 1008919575289135182) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 9371873829932193398836) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 846761401736445964) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 120958090969136) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 114361826410558) (lf 155659)) (node (lf 125906229469349) (lf 1035945571099918422) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486173379) (lf 963872580610654266) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243881) (lf 792710504392294412) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292772) (lf 1116988373152940060) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465358) (lf 8486511193479468286030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 107761669537806) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 125353251864604) (lf 1543675923) (lf 1543675923)) (node (lf 11879686313) (lf 7896017206044386557996) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 1022431474152505358) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 114359276273686) (lf 958517) (lf 958517))) (node (node (lf 18143888236557) (lf 1116991671687872519) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 8265069182209072152622) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 124807187726392) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227907) (lf 11006361636) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3260741) (lf 107758448312382) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1080987063388209159) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9150548933142830039098) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 107761535320076) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 1026922976333217820) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 9371954913417183887446) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 90169885884436) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182728842672787832836) (lf 94566926090284) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 1144008871808434220) (lf 12148170899) (lf 12148170899)) (node (lf 135254360244374) (lf 1022435872735952918) (lf 135254360244374) (lf 135254360244374)) (node (lf 7986798679) (lf 936833391197290522) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111055) (lf 1035930175722176517) (lf 10403111055) (lf 10403111055)) (node (lf 102816283967642) (lf 9371972905825460846638) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622460577) (lf 124808529166416) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 7674674288259443916838) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3178833) (lf 8560226106682844512324) (lf 581639)) (node (lf 11879653543) (lf 1080990361923141637) (lf 11879653543) (lf 11879653543)) (node (lf 5302214667) (lf 963883575726948428) (lf 5302214667) (lf 5302214667)) (node (lf 909421) (lf 6125012664882062114830) (lf 909421) (lf 909421))) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743823) (lf 1080977167783411740) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573265) (lf 9371981940512506298464) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074417) (lf 8560172037099036901396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893719) (lf 837765192095219717) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447589) (lf 9150611975841031946284) (lf 103916265447589) (lf 103916265447589)) (node (lf 136904298930391) (lf 1022431475360464928) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456473) (lf 990895282852692000) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319065) (lf 123154228576332) (lf 1319065) (lf 1319065)) (node (lf 12617973920) (lf 963869282075770932) (lf 12617973920) (lf 12617973920)) (node (lf 57731139018789) (lf 7305550241306580729868) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 127554489745446) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1106053) (lf 3375457) (lf 120960238452816) (lf 1106053)) (node (lf 11745468587) (lf 963864884028997660) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 1035953265466703948) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958059) (lf 792711606051405838) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 98965106622492) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365777) (lf 1117018059967332380) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564237461) (lf 1022407284762116108) (lf 14564237461) (lf 14564237461)) (node (lf 974899) (lf 747680007824130070) (lf 974899) (lf 974899))) (node (node (lf 14564139161) (lf 1144009971790233646) (lf 14564139161) (lf 14564139161)) (node (lf 3825524759) (lf 7600896323561772761134) (lf 3825524759) (lf 3825524759)) (node (lf 1654938) (lf 124807187578918) (lf 1654938) (lf 1654938)) (node (lf 25502253148) (lf 127554087092256) (lf 25502253148) (lf 25502253148))) (node (node (lf 12013887651) (lf 1035941173053407310) (lf 12013887651) (lf 12013887651)) (node (lf 11953940561512800755716) (lf 9371909858729212428340) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563297027211302) (lf 720652910354235404) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 103366441549880) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 13154877508) (lf 548899)) (node (lf 8412526037914533249156) (lf 1144031961552699397) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 1080966172667117626) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 7674674273965792755724) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033287691) (lf 3457387) (lf 5033287691) (lf 5033287691)) (node (lf 97318390292645) (lf 927840484519739420) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 8855464089352839921742) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 118756785979406) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 136347495137285) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 7896044227642150830124) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 1022405086275698708) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114357) (lf 127553416003606) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069837) (lf 102263507484730) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576050203) (lf 8265105211006091182126) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332555800657) (lf 124807858847814) (lf 53332555800657) (lf 53332555800657)) (node (lf 3383707) (lf 118758262374436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3227975) (lf 972891874627551294) (lf 1089541)) (node (lf 1384489) (lf 1117015861950873696) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8855446063959214129210) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 114358605185036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 1144016568389681180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 8855473100950141190230) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 792714902438805524) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147957909) (lf 1008900883457245228) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 9371873825534146887724) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 124807187480602) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 127553684439066) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738679950) (lf 1080966174076698682) (lf 10738679950) (lf 10738679950)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 123709823778976) (lf 1022438076188426328) (lf 123709823778976) (lf 123709823778976)) (node (lf 3326223) (lf 103365233590310) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3342673) (lf 127556503011396) (lf 1630343)) (node (lf 12416524453) (lf 1117019159478976519) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1144027563506122828) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 87970459942926) (lf 909411) (lf 909411))) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 1026938369496236060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898670280) (lf 9371981942711529554020) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 114359142055956) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825475609) (lf 95666437718062) (lf 3825475609) (lf 3825475609)) (node (lf 103915996881045) (lf 9371981911925203976236) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272265) (lf 1044959918857977888) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 936836688792502304) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1843361) (lf 131950321729612) (lf 1843361) (lf 1843361)) (node (lf 1597507) (lf 1080962874132234292) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 6051198665889813790732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490077) (lf 12617908272) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646727) (lf 3490145) (lf 14496284760) (lf 1646727)) (node (lf 11745452195) (lf 1080958476085461020) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114897932) (lf 1117019159478976588) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986468854513834) (lf 101164599672846) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 9731956877) (lf 102263641554972) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1144040757645852700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443285653) (lf 124803965501452) (lf 16443285653) (lf 16443285653)) (node (lf 2023669) (lf 7674674279463350894614) (lf 2023669) (lf 2023669))) (node (node (lf 1270030489893355530) (lf 927840484519739397) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 11437512781245633052694) (lf 8486340039101441851438) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 6510321693) (lf 1022435873809694758) (lf 6510321693) (lf 6510321693)) (node (lf 1720444884563640414) (lf 8560036937906308562980) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 55528357404707) (lf 1117005965339246599) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 87970325725196) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 936849882932035640) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 990906279848018000) (lf 1335429)) (node (lf 3154436131) (lf 1026943867054456837) (lf 3154436131) (lf 3154436131)) (node (lf 1646665) (lf 8265069188806141919290) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 990895281510514700) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 1035926877187244060) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656582) (lf 9150621001731984375886) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584210991) (lf 82473304375316) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 139646432673797) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 8855274919476792344620) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 124804502634516) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 747682204699901978) (lf 2023543) (lf 2023543))) (node (node (lf 51129237020685) (lf 927843786880041018) (lf 51129237020685) (lf 51129237020685)) (node (lf 1414162721943142426) (lf 9371909855430677545006) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12986944728738600517712) (lf 1859646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260681) (lf 6789194543922755797030) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3375437) (lf 14764703806) (lf 565253)) (node (lf 7046766631) (lf 1144037459715145824) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 9150611983537613340730) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 9396011020) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 125351037075484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418129) (lf 9372026971011221946454) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 990895282047385620) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777027746147745798) (lf 1035922479140667397) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11363716797751741530132) (lf 9371909854331165917228) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691900403601495359512) (lf 1022407286104293408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781975) (lf 90170691190816) (lf 16577781975) (lf 16577781975))) (node (node (lf 53328528777241) (lf 1116994971229945914) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216705583) (lf 7600896326860307644468) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 127558583386206) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 891803990382592038) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598023) (lf 3227993) (lf 118760544075846) (lf 598023)) (node (lf 15637881001) (lf 1117024657909678192) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688581) (lf 1080981565829988428) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 846767998940528654) (lf 614443) (lf 614443))) (node (node (lf 7600842263877932630150) (lf 139646903238663) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 1144031961552699420) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609906933904) (lf 9372026979807314968678) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919390896) (lf 9932881940) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805780631) (lf 1026916381478387758) (lf 10805780631) (lf 10805780631)) (node (lf 9002839869819446395028) (lf 810743595539005486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711884953) (lf 1022418281489170468) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933496) (lf 8117459193125526880288) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2617548835) (lf 963883578881130574) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8265069185507607035956) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 7674512144379207122956) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 8117459201921619902512) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646725) (lf 3424613) (lf 15570108510) (lf 1646725)) (node (lf 12550758539) (lf 837765192095219740) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784583) (lf 1144050653250650188) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194637) (lf 12617629710) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 113258757996572) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 6862972516317008347180) (lf 11879702701) (lf 11879702701)) (node (lf 134154915709076) (lf 124803965763596) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023603) (lf 936852086653059094) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 963869285229969460) (lf 12550627475) (lf 12550627475)) (node (lf 8120639529) (lf 927837185985052718) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 1022425978875985968) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884494345342271550) (lf 8117360116132747804708) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88253503491431971867082756) (lf 1144027563506122759) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 9371972909123995729972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 7674584201973245181964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178801) (lf 8117459206319666413624) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 127555697705016) (lf 90119)) (node (lf 125905692565667) (lf 1026938371845161046) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 9372026952319524274228) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 7674593209172499939340) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646745) (lf 3424615) (lf 1646745) (lf 1646745)) (node (lf 24741897609229) (lf 1026916379263352860) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104501263) (lf 9150548944137946316878) (lf 52232104501263) (lf 52232104501263)) (node (lf 893005) (lf 7305793436785970806798) (lf 893005) (lf 893005))) (node (node (lf 14027202705) (lf 123154228576284) (lf 14027202705) (lf 14027202705)) (node (lf 11879702673) (lf 9150368781461153497132) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 124807187382286) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131109) (lf 891795195900248086) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627475) (lf 1035926879268028468) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 1116988373153185838) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 124806381682736) (lf 1843297) (lf 1843297)) (node (lf 17114775790) (lf 101166076067876) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1204363) (lf 3178821) (lf 14765490268) (lf 1204363)) (node (lf 127005338443943) (lf 1035951068658057312) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 8265105217603160948794) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 76972122685452) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476885643) (lf 3359091) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 927843783054671900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071970524325265550) (lf 8412724221582542372950) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735087) (lf 720657310548230164) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004465171) (lf 783720902222528556) (lf 29139004465171) (lf 29139004465171)) (node (lf 483379) (lf 1026915279751970860) (lf 483379) (lf 483379)) (node (lf 118761685827734) (lf 1022418280549646358) (lf 118761685827734) (lf 118761685827734)) (node (lf 8523800679) (lf 103364428546074) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797015) (lf 1008908577555300359) (lf 10805797015) (lf 10805797015)) (node (lf 103366643826842) (lf 9371954891426951331886) (lf 103366643826842) (lf 103366643826842)) (node (lf 123709890961617) (lf 15235334214) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244301) (lf 96768163708966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3408207) (lf 108864805060676) (lf 122887)) (node (lf 7046832169) (lf 1117018059967332359) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 9150666026733141884986) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 81373390077966) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 963883575726948380) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573321) (lf 9371972933313251541088) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992432) (lf 9932619796) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 1144008872278605868) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 9371954890327439704108) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885015) (lf 124805307678752) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164280) (lf 96767761055776) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297089471455658000) (lf 117656670355532) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12416589985) (lf 9150422829054728552500) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 6493893502061884063756) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 891803991993270310) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3277151) (lf 8560262142076933308496) (lf 598041)) (node (lf 3959808043) (lf 1144050653250650119) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 1080987063388209228) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 91268994875406) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 95666437472284) (lf 5435957263) (lf 5435957263)) (node (lf 1071953480082833550) (lf 1144037459110920220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443482329) (lf 1022399588180606988) (lf 16443482329) (lf 16443482329)) (node (lf 958547) (lf 6125057705276382412822) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 1116988374025961518) (lf 14563877013) (lf 14563877013)) (node (lf 3825623063) (lf 9150395804158429397038) (lf 3825623063) (lf 3825623063)) (node (lf 1802442) (lf 1022435873675477028) (lf 1802442) (lf 1802442)) (node (lf 208914994790492) (lf 990879885260718112) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12013838499) (lf 1026933973664432206) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 8486466143189543338036) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 84671790792716) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 1044931877553291312) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 12617236542) (lf 286731)) (node (lf 125906229502117) (lf 1080981567239487574) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 1008908577555447866) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 7674638245168773726220) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812045835) (lf 3309929) (lf 1812045835) (lf 1812045835)) (node (lf 11068532859376786292748) (lf 1144009971319816220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929432590) (lf 8855446074954330406990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177901) (lf 108861181181966) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 126450682527749) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 8412526040109193527340) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641470535) (lf 1022435872199081998) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 118757322850326) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521691) (lf 1144013270325116980) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 8855364992568851546158) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018385) (lf 124806918291512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260675) (lf 7674728330355460833316) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3342661) (lf 13153894462) (lf 1597587)) (node (lf 1035920284480454790) (lf 1080987064931844192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 9371909862027747311674) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 108861046964236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143932939) (lf 3375481) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 1035930175722176540) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 8855464093750886432854) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 747678906165018644) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836929063844724740) (lf 927836090164428844) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 8265069181109560524844) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 124804636852246) (lf 1777753) (lf 1777753)) (node (lf 974951) (lf 114359544709146) (lf 974951) (lf 974951))) (node (node (lf 87971266216078) (lf 1035930177802911802) (lf 87971266216078) (lf 87971266216078)) (node (lf 12685107381) (lf 8855473078959908634670) (lf 12685107381) (lf 12685107381)) (node (lf 123709823844560) (lf 1044959922079203408) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211535) (lf 828753597209968678) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171591) (lf 3211601) (lf 114362363281476) (lf 1171591)) (node (lf 12416524455) (lf 1080990363332509798) (lf 12416524455) (lf 12416524455)) (node (lf 12175202411205714526218) (lf 1008919572671742028) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 893027) (lf 693632412101591054) (lf 893027) (lf 893027))) (node (node (lf 9961593105863934074886) (lf 3408255) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637770711055) (lf 1117005965339246620) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595473) (lf 9150666047623862812768) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 107762072190996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797333) (lf 837765197128482862) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447573) (lf 9371972904725949218860) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509721) (lf 1022435873407041568) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456441) (lf 103364831199264) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813465) (lf 125353251864652) (lf 15100813465) (lf 15100813465)) (node (lf 12617908384) (lf 1008905279020564532) (lf 12617908384) (lf 12617908384)) (node (lf 107598678076773038304280644) (lf 7674485122781442850828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195163) (lf 8117396151526836600880) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1187975) (lf 3408225) (lf 13959413840) (lf 1187975)) (node (lf 11611234467) (lf 1008900880973791260) (lf 11611234467) (lf 11611234467)) (node (lf 100344827885064449117683724) (lf 1117018059967332428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 8560081961807954444302) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 102258473926661) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 1144039658134208540) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449493) (lf 1022408384273760268) (lf 16443449493) (lf 16443449493)) (node (lf 811059) (lf 8560036930209727168534) (lf 811059) (lf 811059))) (node (node (lf 7969822190145161576596) (lf 1144009971924451374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228177943) (lf 7896044228741662457902) (lf 4228177943) (lf 4228177943)) (node (lf 1810525) (lf 124805710331942) (lf 1810525) (lf 1810525)) (node (lf 208914994790492) (lf 6789149506826970382372) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 8338730055520019054755) (lf 1080977169192976462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 8412724202890844700724) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777095) (lf 7674566187574735667212) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326247) (lf 936852088934760504) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 936857586761334854) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1144031962022789206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1116994970222952506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 101164465455116) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5033385995) (lf 3506539) (lf 5033385995) (lf 5033385995)) (node (lf 103915728511147) (lf 963869282075574300) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 9150611994532729618510) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 120955809267726) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570224147) (lf 136348368306204) (lf 5570224147) (lf 5570224147)) (node (lf 16174686377) (lf 8264979109117012951084) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151174) (lf 1022413882368851988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 846764701210902554) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 102259682131975) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 8486466139891008454702) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332555800609) (lf 124808529936464) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 120957285662756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3260743) (lf 114355518177342) (lf 106501)) (node (lf 2751782949) (lf 1144037459110920197) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 9150593969139103825978) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 118756651761676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 113254932774940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 9150621006130030886998) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 7674638249566820237332) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 1008900883591462956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 1022431474957811738) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 6125057710773940551712) (lf 16712130775) (lf 16712130775))) (node (node (lf 10738647182) (lf 1080966174210916410) (lf 10738647182) (lf 10738647182)) (node (lf 103916332548268) (lf 9372026949020989390894) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709555343520) (lf 124809066037336) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178773) (lf 936852087726800934) (lf 3178773) (lf 3178773)))) (node (node (node (lf 139271) (lf 3424599) (lf 936857580453101638) (lf 139271)) (node (lf 15637749925) (lf 1144040757645852677) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 1008923970718318668) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 7674584203072756809742) (lf 909387) (lf 909387))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510375) (lf 1035945568885194780) (lf 97318524510375) (lf 97318524510375)) (node (lf 1008921229322158224) (lf 9372026978707803340900) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1085498367919587536) (lf 118757188632596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972959257) (lf 963865986695086126) (lf 5972959257) (lf 5972959257)) (node (lf 6936804533563976614036) (lf 9372026947921477763116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950553) (lf 15235022880) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 990879885126254624) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813465) (lf 136348368306252) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1116991671688069172) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 846758103201513484) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522845) (lf 96763331985456) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187973) (lf 3514795) (lf 127557845188696) (lf 1187973)) (node (lf 12550791339) (lf 1116987273641295900) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 1144040757645852748) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 103363622977550) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 5100503045) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795126824) (lf 1117024657037197340) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134155184308420) (lf 1022425976460066828) (lf 134155184308420) (lf 134155184308420)) (node (lf 2007267) (lf 828744801116946454) (lf 2007267) (lf 2007267))) (node (node (lf 1270046982634954770) (lf 927840488210939956) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 11437512784544167936022) (lf 8855274920576303972398) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 6241755165) (lf 15235072038) (lf 6241755165) (lf 6241755165)) (node (lf 1720444884563640382) (lf 91270471270436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 55528357437477) (lf 1117005966346223694) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834058006599) (lf 8486529193584326639668) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805189808295) (lf 6125057699778824273932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408175) (lf 101161378496568) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 114361826525264) (lf 1597573)) (node (lf 6912598055) (lf 1026943869269082208) (lf 6912598055) (lf 6912598055)) (node (lf 4899528773) (lf 8486430117691059191866) (lf 4899528773) (lf 4899528773)) (node (lf 108807456308923179341512744) (lf 1044938477039058956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 1080962874132037660) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 9371981930616901648462) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523735143) (lf 846761402273316884) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 139646903238684) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 9150422824656682041388) (lf 434227) (lf 434227)) (node (lf 119311441649815) (lf 15234924564) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 792718200973688858) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164982626875818004) (lf 963872583764852794) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11584834533905444192282) (lf 8412724199592309817390) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106389051217826615441096736) (lf 15235317828) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293449) (lf 846773498109362214) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3391821) (lf 770110) (lf 1155205)) (node (lf 3288670245) (lf 1035953265466703877) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 9371972912422530613306) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 127552744914956) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 774698310208405636) (lf 3391869) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 126450682920988) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 9372062999808240975958) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762097385646) (lf 1044938477575929876) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429659287) (lf 1035922481221517356) (lf 14429659287) (lf 14429659287)) (node (lf 11363716796102272647188) (lf 8412724198492798189612) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103972048137830297584074776) (lf 1022408385615937568) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1144050661371723990) (lf 91270202834976) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 53328528777233) (lf 1144016568860000314) (lf 53328528777233) (lf 53328528777233)) (node (lf 8523341871) (lf 7896044232040197341236) (lf 8523341871) (lf 8523341871)) (node (lf 811075) (lf 1859678) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 936839987327385638) (lf 3293461) (lf 3293461)))) (node (node (node (lf 139269) (lf 3277145) (lf 120959567364166) (lf 139269)) (node (lf 8560118009301034123428) (lf 1117024658043895920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 1117010363385823308) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164704931299370) (lf 747675607630135310) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1187857) (lf 94560953008133) (lf 1187857) (lf 1187857)) (node (lf 792729753094504590) (lf 1026943867054456860) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1080987069898621072) (lf 9372063008604333998182) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367650955440) (lf 127553281785876) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416393367) (lf 1035923578652311557) (lf 12416393367) (lf 12416393367)) (node (lf 9002857884217955877012) (lf 7896017207143898185774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 124807187562532) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 8560181050895361425440) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2885984291) (lf 963883579015348302) (lf 2885984291) (lf 2885984291)) (node (lf 1017924579749298371) (lf 8486430114392524308532) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 8707908163813707907236) (lf 666609716973174796) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277089) (lf 108863462883376) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253521) (lf 3457381) (lf 1253521) (lf 1253521)) (node (lf 6862972516324592599178) (lf 95662612267036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523106831) (lf 8265105228598277226574) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 882783596854099982) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 117653515763717) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 7895990184446622285868) (lf 97318524526737) (lf 97318524526737)) (node (lf 134155184144532) (lf 1044959917515800588) (lf 134155184144532) (lf 134155184144532)) (node (lf 1859763) (lf 12617695254) (lf 1859763) (lf 1859763))) (node (node (lf 1269907) (lf 1008905281503756340) (lf 1269907) (lf 1269907)) (node (lf 8120639513) (lf 963865983540887598) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701903) (lf 936845486160740400) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114775790) (lf 8560081973902582349860) (lf 17114775790) (lf 17114775790))) (node (node (lf 88255274378863047984037892) (lf 1144027564110495822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 8855473082258443518004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 7969732107153134878732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211569) (lf 114361557975096) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p37133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13fc297856f0b39480e35883090db1221e2e192029093221c45a8848a4071c4431985daa4030e1c1ae51ff8a8e14928fec8a510fd47ee2ab84fc8f5b011c45c87ad019547e63ef81c8a3ef1a7c2f4479b915a1e6c03551f5898646ee8dd806aa3e721f445a88c2a3e3057c04551ef8a3e06da8f6d1c7238a1d7a8f5c8590f8722e43e151e98ac2022a8e2c169238922a646088a90de5473e0e191cf0f8d479e42d87b991761ee28f2c4290a81478e8e48798a3c31f740e547a5821a04f20bcc1790f49477e2b091dd89a6022a8edc8d123b322d440751d78e1e22ae45a88ab0de52176456885ca3ab1f648e9c8b90f59474642e91cf915a1f728e6d19d103d472e1c791b2909f213c8e4c8bb0f49471e0b591c58206022a8e1c4410eb54706082808a9443287c510808a901b428440651bf8a821e76035879d10bd46ee8dd879aa37b21748ddc8ad10a146e61e086d88fd322b43f44a4b9492292c04551b781f6022a8dac16d011546ce18c8317011546c618091af8d620b9228cc14b02b214628d6c23f03f946ae39c86b30f0146a61dd8874a34f099413481fc90af22d442b51a5a09e17347c951a382da09648d0c107011520864128820a33f0bf4170519d914a2222889c65f2226207a8cdc3bb2221466620885f8a32f232c40c87770dda0e5a8cac81b1179464e17582e0a3231994841918f82e215b28c6c8c110dd462e1fc8da6908b233442251158b7a44528c4c7270d3e1dd28c3c3f90bd146162b9868b016e431a8c1c43f011546063ec87cd91721f328bfc7df22fb1e740354813915a204a8bdc2570c9145e6222808a902f21a440b51778a8614a28bac6990ee945ce35886dc912b225432f51718d5a1dfa8b7c68f08a645428b6c6b105c145ae39d877ea2d30fe4830513b865e0cc489d856c8f231e4445f5167895e1b228b2c2770751458e13b8674a2c3036c251515f84fa06241d5515d8d4a1dea8adc6ad0f0941ae8358844a1e71abc87948758e561de23c9c79310e942de34c90b6a2b31a248a48774a2af1cec3c15155830a15b28a9c6a70e560efc3bb51518d5e19d222ac45508a200ca3b3c767229f446c8a6c7270d3e1dda8a5c5bd0bd9452688d876ca28f094412585dca28b17142e4822c8f2b1e54448865ea2871dbc8a0c65f117a2334448513f88b244ea89ec0a9030e44ee22b8032a273061489bc5790ad144d630285eaa267445c46851318b8e1724019512f8e5216043ba4841914a2102896c185075144ae33f84af089602dc23851298d8e449e45f88c1113d4496840889ca217171488551238d321dda885c665221544867ac8ec7032e38a288fc0db04ee0b9288ec2ef0d91446e88488ca8fef16f432f88930f221fdc44288cf05aa17b4243877ca2331e5445e87688ff31fe488bc8b5110d421e843865ea22b0fe42f65113914a2252888c327072d443e329865d0d920b14246439f84ce0c9c1cf510d8cf61da2885c7170bb9442646688bc8ff722943fd510784561adc117510580a608ac35b90de8f3b226c3ce510387b610522f8c0530be20b7411643618086092c0f1821486af0d5c37c8360817f00fc15280bea2031ee40bcc8bb0fb505de0bc800d02ed047608e8700a1ff0ca41d250fd886a125426c50fb8dfa149287cc04102ca022a87bc5f5087243aa87ac1e3042543ce1388674a1d7014c87550f180a6093c04550ef823604da876c11b02ca04da875c22f0062105a874c0550872022a873cf6d0d863d8a872c2ab21c1438e08d8351026d438601f80be8fcf22ec3f350dd80a6437286fc24b00a6078c11750dd845e0074045400780a6093411840018022001c000806b07f61e5c418c8b91061436e39990d98d761e0286bc38d071e022a86ac443011542ee0c290baa1a715e42ab85b2a17b15e48534897a13a197423948439086197c3c9889699371af42534c7382fe060c0194bafa11615b4528c4570829206e466881889b72bc42c38cdd14a2293c85e817102fe060c0c28c4109b631cc40d857d196a326c5d790d1877a1a9c13390cf864e1cac1cf90cda1461dda64dc0db0d7a128c2538435081600cc13a82e5060e137a40dcaf1217a06146208171103531ce64d858709aa31cc865c4ad0afe41ba861d0a90b3941ae466886c89b7161c229856518e6326c2b9857f095a41ac26ac4d50106136a85ed0c30f2a232c85e856d08a6326c864c6a5216d430e45e90c2a18f12b4862c44b08e1430e2ba876d0d0e31ca860c6730ad9402620580329c33402470c8465201942fe25685a2a17b15fc8458c9aa17709c41d883a8a13b1a2c84e481b8776206a85cc3bd0d4e099c3bd90a3073542662dd870f0d0a426285bc72b0ee942d6194835ea167170c2ed50b18f8e22b43d850af83e20bac14650ad870e0d6a855c43d0eb542a6840886ca14f114c2b350a58ade15aa84fc70d212b1a243b4481ba13e1e5445e909510361e4446787790ef61b8c3268768a12b0e643749094a147233c850c8c11035427e40c88cb07321bb43bc509d816e0a4284dc321072d42660fd85d2a12f12b42ce50958736194c3b45093887e1922848c37b0e91423e3d688b9109942360c2908b88a615b2844c6a704c61ddc32f88cf210f230444950858e0a1a1c3b45083864e0e72840c8cd119541fe1ee841a8c8715ec22583f90911190632080890c85) (ReplayFast.packedGroup 6 0x31601f80c48bbb170c2ee45e18b8617822ffc5c50bfd17f62e285fc8bf717142fd45f98b8a17e2108c043042108660218218842b010c10a42178086085a1f9c04507e5177e2e185de8bc7170c2f1489180862242443c68d110d483e347920ea28b014c8a2523b8aae16e291cc4530ce91e263c48016a46f1c4c3ae5233814a19d2915c21f0c123f32906c6710e01482e7a990210b36408a8fdc69f0bd547a613680fb02020b8c86f82b6a3331244528518d8dee1bec3ad514f809e014c17151138e2242ae319875aa06f1a140fd828c9f771cdc35785c50c5246627d4c0550a4d3e862e48671042a0ada7b8c44b095a12327abc7130aba1d7a3f8c3150fe13b6674282c91f89176e38890ab0bb53b16790818d1c253a9639b87131c73151c3af4e258e6e14a23b2c71323f51d8e3b186f50ec937b67128ec5032e3d5a6efc437087a0f7a4b8c55f23d1232e38987009127224c0cc819b1bbd224e76c81971c7122460398025042922266f68ea5033a3d5a43fc55f0b6d2066740903708fe40c2404c7130ab61d6a3f8c6af099e1b72242c6af0c7a132436b406d80da480c3148485070e01dc03d807900fa43743f847f78082011479b47f186121ac417382e107a219cc2f6c1a90ad9121603e807b00ee01e403692030c5217b486d8045110e1fdc3448485135626045208a4904ca1c341dd8f70890b01dc03d8079240618a403e90dd06121ac42f6860321b60b9c17082610ce612143f883bb11111fc638585bb0d12263c0fd85d10fe221f446688b51032230c841876f02e24292242c70b0b761a243588971135e26fc0fd87270d3e0c7c06d85d10fe2266c43f88cd114a220c44888cb101247dc2f5865f067612141b4877c91131a24385888904ca224c4c789871ee31a7c884489384ca07ec190920b0fe122260218f7112e11fde03e807b00ee01e403692030c5217b486d920f125224fc49589470e1a0eec8a78045110e48cc49c45ed86121ac413b90dd05c101b60228887008201b400e804300f617b43fb8715070e48041ab831d0dfa08ac1da875d244a180c444922f1d62224c1dc83bb12d93ac649283b91255222602080451d621a244498265072e206440f88cd114a22f44448fa91f4225727d4cfa914823c6e2de8f1a9f5301040228fa18e161dbc79bc56f09fd3c6e351872f1e6d224e34489ab129e26bc2dd870b04c6087c351872f0bd6220c44288cd118221e445e88931f52173a758c93f124a24ac2de86a30e5e087c133920c8fef17b40228887245e1fdc4a5898112e2263c340880f8e16099c75847f7a45e17b402288870e1a1fdc344880f12ba26ac52482631d630ef4758480f8bda1fdc91781fb1e36253c4b683bb101d3c6e78d8fa09f531dbc32f845d13293e860218f7183f63e323fbd22f0bda011444387f712ba26ac49c8a49062648241de86a72436180c84d8a41103e16f439388a511123cda3fbc70d245e17b401f806d003a010c03d8681045648943fb8925129e25b44b08313056e0eec34f826122111fde2f687f71e370ee41df89be8fef01b403d801d04564894340870d0bda00fc02187f691c3169445fd18d117d1fe60ea83d08fef1fe44708313056e098433686dd1e36132c3fb909b1032233445e876f1edf15bc75547f78d4e1cac4d789951336087c22587f69e371a9c340870d22123c6a79bc21f0bd53c6e4d789a511e215d43b34ee786260af2758c6a722113aae0208045245523863868045110e2494495893921361a0488c47f9808a221c52489470626482490d8603222629622f6c5ed0e2a0ca490045ed80da01ec00e822b244a010c01f9231008a221c917806d00f60074115803f008601142f688e10e563aac4a58981130e1a9c13183bf0b76087c7dd8f731c0a173414485eb0ff20b42755c06d00f600741158041007e010c755895d14820efc10f8f731f6a38147578289066e3e841e08fa89d571a240fd831f0e1a01b403d801d0456010c4078eab06760da47bb4eab80820114405882511921dbc2b78df78e2613fa470c041007e010c4b6898f149229640fd821f1ee63dc47558df7123e06440cb8f1b1e6e069c1e18ee706d63dba2f6c041007e010c4928947125224e449f86a7077e1cac3868681043e3dcc7028eaf0bda1dbc0ce88e0901f010c7c645ed863e16ec46288c3114a22d4444880f0bda17ac1b883f50c06173419b8eb0a46b1c2c919c6810ed148962e29224a4630c4c13882b6a45f1ccc8b847f18b7621e43f885d1051a180c17586d88fe722943f9522d83f63e1a915c55709f148a61fc8da4a44f1abc26584a4a137099c84d52258c521cd49035223852e19d2910cea91bea064478c521f83f63e2290ec6af09961b7290dc629232f1aac36c51098ed244248cb484b914a212a90cd2191bd6064478b52198316065c6f251138d0216ec38689bf222625b41338321072e20644668879117a173c3b7845d13b1446688c8818a22726fc4b6826706420e5c3519112a40301040219200a42f0ccc380521584ce0ee41cb521384ca466a908c33b10fe2294404520f807e010c180826d056d48362f591cd072d478e33686dc9d9b1fec40f4ec9a3c601aa758c041008a3ac476485e71d99482e4668819072d482601f80430db219b415b4fab808601147b78fb10b9a3eaa903c6ab0bf54816020804509fa)) (q (ReplayFast.packedGroup 6 0x4cfe07e80c4a67b1ee43e2533b83e2427299cc0f501894cde353877ca66b201c19e5333895a3172998c24322f94cbe37e83aca65b1c143b5532b94ea427c54f47a98f521ef2906d17d24194ca68f5853ca64f1a9c5d1520d90be14f2427d20d074902f642780bca64b1a1c3b65323984212b460a53218a5e4a8298fc1f107c2178a98ec71f260d4c6e38d8700a6331ad439e84110bf14c5e0fd870f0ba14c561d892bea6271c8445553118ca61dba987c26d05c94c360fd833a96531a1c594529b8e664a6a985c20f06bd43fe194920d21fd4c2622a8674a4a71c6492953078ede446c3bc53058a9a4bba965c7830f0a1bf496553038e7a1c02980c71921654a7e388929ea5ff1c3497b52fd8d0e319a97dc7330f054be604c8032a5ef1a243b752f5875e1e1433690fea5e71cd438a52f185fa0f3a977c7370e294bb6386876ea5d71cac3928ce0a5d31ccc38ac715070e1d7a973c20f0bb92ca63448b28a5cb44cc78d52e38e7a17ea970c5bd0e5e22aa13ec27d07514b7e13b92aca5bb1c343b552db90c21d22379c6f311794b66078917fa2fe070296bc79b0f614b5610f8fc4a5a70fd428d52d18e0a490a856c71521594b3e1938398a59b093c11852cb8cda0e92964c07f09bd4b1e194835a855b0ab433a52c5841e4b0e34885e2a5830c841ce52bf84e20e9295ec3290e0146ee8dd84c0a577233c95cc7910edd4ade340870b0edd4ad613892aca567081415a529f8e6a4a7a958c465118e1f540d052afa5461682956c3af21fd4aae313875aa553180c2fc52a7a2361dd2952c3870eb94a8e437886d0f2242043b7864d0ee94a86301875aa53f189c2fc85ff0cc21adc949d147252608aa94ec7352537155c3ad5299a2361da294bc6b70bf14a560f38210a527078c2ee529187b6104a947c571248612b48f4d1e9118d4a363b4919507314a2e3598739086e11142fc52899cea3a6c3a18e94a50f0944115528583d608aa941c11d068e04da940c3e7105e01aa93fc84b0c8549f621b84390eb549ee45392798e8a49de43b88aea4eb0e1c3b145db8c72176a939d19d114d49c6389855b0ebd49be3c888b0a4db19ac8ef51438896450a935c4cd0b6d49a60178414a4cf05b42b1526589521222931c25d0c89498638386070e8d497e12e8648a4bb0b941738275045d1fae3f58798a4b7059409b5259823a04da92bcf6d1eca1d0c7a452558f321fac17c5253841e0d625d7cbaf20f94946124823b1135493e3e1878ea49b1c5c859510f8e6e02142a98763221e1d7a925c7330efd49262ab876291331cb4469889911a1491e1838303011522668ce88571132145c301852f0ec5491635d8784a48715c4920c6870edd48fe39d90d88c8712b4321523d84ce1dbc918d195073547ee35c916aa3ef14cc83a51e98f2616728efc5790acd450e1339142a38b06ec1e8421984a608628d6c25b0c89469e188830d01150bee3cc87eb05f5461e34385710ecd443e3888644a1c714cc3a250cf84b619227d0c7331181127e335849e9dcf3f242f3905c975f40143a19074919b421c44248c18d721dfa45dc6070e8922e63c4878e916b1aa488742ff85fe47a2459c5c31f4122b626891de8bb7170c2ed48a78e5a461a452c055175d228e1dd90ce8c871a84321489b8b7a47ea3d2c0490f4922662de91f6912b1a3c773488f8d1e48c2446c2592389222e01d91a6910700ec8d6439f87720e7a43ec16521c5173e2dd85ce825700e409545e98b7a17a20ffc03b03fd07f601d81fc87d300f41f443e7807a0f9a1f5c03d07d502f601b80bc817300dc05c40bb806e02ea09ec049027904be01c812e8193011c06440cd808e0332065c0470195033e02380ce8443012c1104131807204c21f6c03d07d904b601c812c87fb01341fe43ff809a0ffa1fdc04d07f5100602684008bd716f42f5483f918220fa43dc8c110f51bce46686f290ef233444140179136005a416c89b10591ea644d87a890d7226c44648039136200a3d9c89b0f65214e44d8852906f226c41b478d915a1e3241ac8ad111520ae456882a8fdb22b43f647c7915a1f1a3ddc8ad0f75209645688349017209440547f5904a1fd23ebc8250fad1f5643b87d490d3229444a4863914a228a0f0c8b503c1218645a88b2900f22d44034855916a21f2411c82310d520be411882e9077208c430483990462152414c82310712016434888e8fd721a4402478b91761e2a3f1c8bb10511f3e45d87ce8f1322e43c447a19172218a3cfc8b90fd51bce45386f28cbf226432f444f9076113a0f0c7e303c101ae3d0806a8f331e7c03547978f3201aa3c7c79700d5005e3c780168f1b1e3400b478b8f16005a89ac6970b7a44d22e8c5bb0ba1174e2dd85d294a30154528519980aa46623f8c68f0fe1377e2e38ddea4031c5490052078b8a481a8d8c26d236117c612685f0a20b092c882510780a6441a05fc0ff017d451e2e19146a2070154881511f8d7a447a897c6a5225d43d612590f4a1db010487650f784a243da877c04121dd08ae029822a845b014c116422f80a608ba119c0530465105e02a84168837015420d441580aa1052209c0550825106602a8418a0ff015483f423180a608c2109c0430425030e01f80c2818300fc06041ef8b9207ba1efc5c707bd04de020813681bb013c06e46018b8a18020a1c0510285) (q (ReplayFast.packedGroup 6 0x20ee02c805d02ba058472a8e95287615023e0d3570e360cd40258e67009a3a3c00480591a261d04a268e47025e1f0441d944f21ee512c0af81610ec5513e0268e8f00b20174280851f0a7a3a52a26c11902b6050ca1ec71b0a7e0d1c7525357a87a0134747843708664d5aa1ec0870e3601347478d130232513473a8347287951360268e8f086e022404380830e36236a523c7430b9a291a416c82d10bd260e19b85cd1305512e0a1802f278217dc20b5449878639f2a23c4530945236e0258e67009a3a3c68988db045e00b40f5943d8a7e050a46dce950096399c0268e8f00a2344c2fa85f7287a3a6c9e087430286236c204808a8a7f148c3804057809a3a3c68985230e02140474a943b0096399c2fa943d1d36015c3a18e7527620d0c73e405780ae016402e853f288b2174a21c7dd039143ae043808521d55106127822ea87f04640ad8142a87b17d42fb875aa877164474c543980fe135aa1bc15b02be391c19b8e74a86b078c108543381fe43827cfc2cf1f3d0e96197827b074950c60b18136a85f180494385f8a85b178c12b90b2a85712e425a8b7ca853059c8775427820a041c1e754258da61b3c33a527380a2013c0dc4a7fa4e62a2c8ad8a7f151d501e0c28fbba276504253fd4091f762a0c44c8579150a29fc92188bd210244bca03541d8dbe0f1c3b15413a1ae022c31f8762a81306142b453e58e561dda7ddd413283a2a3c9398a8b28124f9446188bd10c242048c48a89284a22647dd931928322a34301852f0e3e1d12a12d0c91501508e2a392eea843171439e931aa83f1ecc3e9541d8e7649cc8b88a8aa7cb22649f246e1a3661b7e37086610dbd229e2de88a6a4df1dbc9378744a4f71a6c2de860924f549cea0e8a8324e629fa9e8c877117949ce9e88a8f25f646ac3c28a8d15121a5435c90850c1216f45409273118950769e89157151d506e46288630d8944ee2b6845922755066208873d0a4947863cd91e0a82f112c24454158c061b129e8d3d1282744e45425411a2aa061433983aca81f4a643ba540d8f221da2a05c6110e894f4639594090d321dd4467879127a150262bf9407a11a2a02a02c8d110c21d12a01d081231121ee43d85d0a8031d1493b85e8a7ff1ddc32c8396a7fb1d1c9fdc861114149ae39e85f8839f073c2a785b69f431ab48b54a8783a649aa44cc8990e162a1a53dc43f07e522662e18fa1150a1c0c3828a8d0aae15e485e84f715020fc453d8898a7f3189c3b0529387f244bc2c088d31096122244ccfa1150a1c1454685570dce1c0c3b18ea50ebe189c541873315120fe45478581113244ba53dca810e063e845428705151a155c27b84fb0e1a29ec1a3834f0e021cdc39a8a8325222a241fc901aa2d30f842354fa18e162a1c9498a8f0e0a2a34399870d14f61c0c1c3875d24e23a943138a8915063e8454084190af645a29fbc6990cfa12e4362529394fe15c4343914925254fd63c8876ca5271c2c54385c30e1a29ec3828a8d0dc61c0c9fa918922ea2a2454586270d1a4a4c91253f591ce23a42be857f15062a0439b85472116060c465832b26b94fce30182eb0d8d4fc615a82bb062203029f7c45707e54fb63398566a7d71bf41ac4b83a7a219ec3b687690aee1b9c382870d16ba2e045c390bd0aae0e1c5be930525e62dfc5c1912f07f2160444c53e98cf61db29f3c20f0d220ad29acd35911a14f969218a7e90f721ec45853e3a1021dda9e8d3d10cf64f862b8876ca7bf13c41ab53dd857a0ae4102827300654f6e2ba876ca7a319ec9e853d9a1021dd29ebc70d0ed14f469e8876ca7ab44943ba53d3830a0e9a9e8c57514fd4b9e34892e6a79f15bc85344db89b63322942c631250a18029e6c63f00da022a9e5c4d509be03ec25353c982424f1e3a9874d0e014f160af87570ea24f0e0a193c182421c029dfc3fb277b20a43da53bb84ea4ee611486b705c14ede086812e8f7f205c3df517984ba45e29dac5e704414ece34885dca763057c12783908fdf179c110840110521fba9d7c5d507e54eb612e816d0eb24e128bcc025003a05b48bc53ab832e04b29d4c10f031604b2034c759088a191c9d485e280cb1f8c3dc806900ca04b4098801303f20faa9d4c759271a1a3432353a78e32178a252c8290f95127e24f84a4a74b166c83a53a387ce20bc3d553a18c924e7e0428562a73b041c26f539b80fe158a773cee720ed4e6621c8418a72f1bd427d53958a2a3c3a9c9c16b0ac54e46361907ca71f022404084dca71b1d6432447ad81261eb2894c67b22514e2e12e84450eb2192a9c4c5630e261cd438044eb89d61c029c3c49701b94e161958390a70704340965381825a4cf43d2537f83ce08529bec24b04554dee28f8142a6f31d641c853778a9a050a9bac7a902594dce04d80c08f3f1e7c3f25371811a032c05d87afa3921eba9b7c12b267a04f29b6c08d01994dae08a8175027a1f1c3e85369811e02e49b3c1750f9a1e8a9b2c77726c7428c1cb5361813a4d7e08080c0a6bb14a42929009828240229adc253042944a6894876ea30701148c1535990c21d1a9abc71b09f94d563268776a6a747cc2e7535181ca038c7a1534f8126032a9a6c0f101ce39429a5cda11aea179c6dc53498f32201431142d384ce0b4a9a3c86111a14d161508212a6871c2c3b350a9a152168a9a0c6890ed9) (ReplayFast.packedGroup 6 0xc248d754e581364382a71c67b27ad416e382940e9d273a4c832847f20b5538635585f8a9bf21b4840912ea9bb05d43e687b6a953109c1eb847d29514e0e0a39382a9b7508409b51c38d1a1772310d1c30c415366233819d011a038405d429d853a19d2a5dc3d72975535e2c58582a9ab00f4213917c82f305e405d54d3886e022aa42c09329095346a2484daa3cf10d424b84128a7b04b48f3853ca9831b0426a42bd811e5302159c2b30cce0af2a67c4a507fd53362f9822e905b20b429d537982da4de2a65c5f5045d532610889690429531e07e80c0a98b44040e054c381fa4382a60c0ed08ca02eaa5fc08f017551c60a79470a97b118ca3f54bb88420fea8e7c149239e04f2a5cc25d011552de04680e1019552d631994b38d1a1b62a58c437082552be3ed81caa8e30434a3854ad823e050aa55c09901ea0302a54c51507f5529e12b90e8a94b046446d54a3897e2144426882b23a60f9c00880caa9431ae43c2549f888216b42b1549d83ce0cca1a9c0190042022a1a2c353068a1c023dfc7bf02614e8e009800d08d24e8c05d549b88d202eaa4cc441020a135aa4bc00d0175525609b87130239524e39b8735082d4a0602683d7250152461a28214a91f1ad42fd53a9829e4ea2a46c34f21d9027604e809f0ce9002601c81cb0fb61f743dc879b001204b2a45c5d707e5522624180caa90f0b3c0645435849650d2a42c47f0195520e16480c8a8d700e4a35548187ae179c1fe44c1807e03f404540bd884e039c232808d017a130224cc493093219d2a3fc41f07ae0fec1f387e3106551f6286813ca8f7043c19b812a8527021404385f50c910a2e14586530525294621c85f514a147460e191d10a754cc601d814d009210c4998547982a604b48f3853aa8ef00ac06e547584ba09542ee54738a8e1c4c27e42d9828e04340c99380800b20dc8be800507f5028e05182d901b951c60cc946f8386440409650d5820e4352a36c03d085245f26dec093019136e66dc85911b79363605091309a3334646c64bfb81c634325fcc60518e92fde2e185c517ee2fec3048bf8a8d745f4a34c7bd0259519e021803f057520568be8743102a0e029adc5c30b924d6aa32c0f301ca3432602cc051801346668c83371abd518e07d80990181518601e803b1ac133e607480f119f1517e010806f018151761a889f4a8b7026406e5459a7f61b1aa2bc7c90279515636a9262a8a721a440f839ca3d704f48f5853aa8a318243088ae8980b1814602544f81c245f202cc15b00b151368e980c882f305e40e149f58b8617244fa544ba89233043088cc8a893181c3048cc2a877009c0605437829204f29e2c04d009234a29e0c0c1004e04da9bdc6fb0a514d5e578860715d54b9e06984a2a4fb17142e4822ea453170c2e482570429476e03b80810202041c45951c3900a1e62475c8eb11da022a875cdbb1b66166c6ab4e5b88760fca69cc30f04ba1b6241dc041107520be5768af70c0a2bca1f6c06b105e0fb268dc43b1b6d345685083988fff1e2c3ff4cfb9a2a354467d8197031a346ca148d389a2b3454675818f033233a4a148ce49a2b066c0ca819d1a6650a468a4db78202137a3f5c7eb05e9369608084d69a5f1bec37b84432385291e37d86f724f928ce0c1817f22611f0637d86690cde1714028804f00aa289c29684a714061f044f249f584aa08524c6c70f0b9a0cea435cda51b6e1434697483b8236026c89847c18b0248a23cec6990e3e1dda27ac71925cd015e02480571c9513ae3ce853a80bb198433382e480b720dc42f40579a2601340258e8f1cce1f042fa85f709d6015c3ad875d0a3e4f1202bcd130096399c0268e8f0f8217dc27593c100ae236c74a405789ea172c02b804b1cce4ec473a8d13009a3a3c3e085f709d64f042fa8e9b0bca017402d87430c4221ac42f944f1076050a27ac0570096399c9d88e751a26013474787c10bee13ac9e085f51d360d8472d84f51d2a1d0c4c69437066e04dc723498383d60cca27ac04b1cce344c0268e8f0f8217dc27593c111b513ae0268e8f0096399c3e085f51d3617dc02b8d130df21c4c38b93b106c239d472d84f51d2a13ac2778e8d1306391a4ddc361286a25a634890b28f83012c733804d1d1e344c3e0822f005a07ac4b4853f21d6050a4b4c04d1d1e012c73387c1045e00b446d8e9521be396c02b87130e2e4ec473a84f51d3610e432344f58e2e1c4c52387431d1a263427a83371c8d236e0b0937a8f83012c73390df1cb601347478089010a1f0474a851f082e00bc0a147c18096399c1278e7504a23a6c04280570a5e1d0c3b1898d066e391c02cc119026d015e0258e67009a3a3c09c8d130e361f0402c851f0a7e3a5418e81eb0652015c117823304a2093c91f8e9b1cea1d0c4dd8a6714aa1cac1dd837723b6453202bcd13009a3a3c38d80590a7e0ca40258e670a3e3a5474c87c10bea10448d58e9b00ae093c1138e750e8626ec4fa8a6712d2099c2bf86a5114628cc42dc171226d015e0268e8f00b21c6c42d851f00ae3954a248e7503a2236a42dc04b1cce344c0268e8f0e36016429f81eb0a3e02140ae822f00ae395202cc04b1cce0134747805926ae057c0b090eb1cea3a542fa87431d35016619a800900b24d5c09a883b1c8e216c3dc812ea6af4d5c38d804b1cce01347478d132895)))) (q (q (ReplayFast.packedGroup 6 0x3302afbc7192bee0d72b07c3210de64f5ab06c67910d1582e06882dea8a716f4a295609849a0c6a5eecbdd179d581e2b396058cd645aab01d02320561d0c7f95601816e384a5eecbf3095e2f72affc73b0e0157f62de86a1228157ee1a48700abf3010c020835eabef0834104822cabeb036c16f55838602560aaf9c1852af157c610f914aabdf1a9c3bb555da1021e729f1d3e3117902ae06b80aaaa7b06dc0d980a101b9458ea9e909aa2631ac48b141898d6255720c3c189030e44c2af6cf691db6065c71d55eb874619d2927d24f027957a6ac7942eabcf1acc2fc4843908653f2af2c86310e5578e02280430bc557860f182b6a62716f498950af8d1a1b6c85785dcabbf180c36d480b90162322aecc6032bb157763378700a27f0cac89f55dbaa0a1c02aecc4f515dd1bbe32d86ef072d575e2a68e24a6ef15849bb55d58e2255eaae9c42f0f35574639a85f8ab9f1be437e8760ab9b112c43451438d0e1aa48a155cb80a6015430055c98ce60adaacbc6972b2d571e30184f51879571634b86090e4217aaae1c3290766494aae0c73b0a49195e32b8470ab7f14bc3a451d5a3aa070a0bcc08f01d206340bc55bd987613d45e155bb8c121c843a347e190461f82ad2c5bd2b49485e0178031242d56e625794fcab6f114c8b0420588b2115ca828033040a0d62adac5bd0d4221a2ad9d33b06b956c63508794ab5f1a6cad552398d7a48e2ad6c6790c221b12ad5c4af0d8956a612782deab4f09b4ac29583220a0ad2ad2c72d1155516633c861128b25562ab2c32b2ac9568e35987390bf555961379564ab43010c01f82b2a6171c64985559f8e7a481aaced33903693c7e05b868b051d3ad622584729c1b3ad478f81911c193af675e8e1d032e3d32acdc68b10d156660ce8f4c875709c419483b30755459e34d9166a4ef087c93b55978c121b1a89dd0c122760eaaacac09d01814fc69f8809b0575564e07f80c49bdb1cd42fd4dd9885a01ac41c84be911337b4444819903363762ac8c60303e21772ac7c055081e00caac6c66b0ad9562e08094e490ef21dc44e55898cd60b92ac3c60919a9561615c94ab05bd560e15c94ab261d5606028804f036d50b6a168649216549de39086970c1217ac93b8746aaff451c2ee90930bc555f606d81b4aaf7178ca168210a2c31af48b0557984ee0eb2abbc09b018555d63ca889caae70c4cab8c68f0db920461338327043e0dc416887fb10214fae37a93eaa56709bc959556f8c0607c4ab6c6810e16174289fc32d227e15b2ab5c40d093955a622c8032aacf115c2b35565840a07baab1c68f04e20ad29acd3590f39514e13386a328a5558612e864aaabf181c78d555d84da1a3c33a555b8872104aaacc70f0c225532879c68f08a643caaabc6610dea1e029fec3cf079a0bac1bc93fd0d8d5556014826f27e14a6694c8776a3bb13448ee5553a7ae465484d55518c0a3c6aaa7c1d5079d55361bd87250e8d00260a78008a79b18f49e653898b8a4e2295dc67b2575552e33d953e905b10a4416546f829e51ba29ec1530a794a0620f9280800b013400247ef884a1fba942c6fd250949ee396927aa19b1cac86655278862549aa8bc0e12a2d473e08a91cea0b71c7c82d54718b1a51c2aa4c09329054a4e352929280d3097403453a1888a4e82887c087221d22ce33188b2aa8f1a649f251c180a24702a78c25929e151ee0a8947aa90b039ca42548981ce5222a40c42b290151f60a6947c9a731a3c69c53ab829e4eaa9b8c0e126e155160a693b6a76b08f49da538d84ba4e32930c3b125e11706390926083c317040f0553382c254ca10ac25704294ebe22193ae8bdf10e42f7549f82d6527aa48c25529214de612e9378a91710fca4554cb84a2532aa4cc5ad2931476e33191da914f1a84453536d81c24db29a2c25326894d460739350a69b03cc9a652518e4e4942594c67b1651226e393889a8f4b051c3d2487d808221f2aa1c0e505f251343fe4a7d94fe29f2051c0f90145015e0238056a8b703d4a2d52c58e324b12948c4332521466621a9198a20b078c88251038866440a87ac04321e9550635e80db05d143361dd90cd23354aee95d93e4aa0b0cb4a82553fa5324f92a9ec82111921daaa9dc64d0ca64d928dac259236954e635b85fcaa6f0fcc01590e0aa6b094c10855338a42050aa98c101018954be38b85e080b7016c29d552d809205343cd530184224c0410941ff847a17340ee81feaa571c442ee523381f203740519232819b004406655298cca128a10ac5d70429549e124952582b21e6aa91c68f0db5548607f94e4aa3f038404684830b26522484784beaa3b19b433984a6aa371b549ce551982024dcaa8bc46926e15456330866d0569544e40187deaa231cdc296550f81f6037286ac25b21a902a605480a70ce9543638b91c2aa17041c12d86d50635542608284de8bdf17bc24a8414aa0f451c1175505865600caa81c03104254df60f1937caa0303ec26b51c182ba4702406c32706ee20341cb482d905a0f9aa7fc32b065a1152a7ec44b08d553ee89386c8a9f34bb418f86f2a9ef1cdc29254f58b8e171437d852529e710d420a544381c6510aa78c25507860aca9cdc4f909ee1c6c87742e781064e6a16fc2e70cda0b7aa77c8cf21424b3aa76c70d281d53ae10381eea9d323148fe85d2a9cf) (ReplayFast.packedGroup 6 0x19cc335919905d60b940d68526ae6b455c62281d52e6a310c982854d0b662f0c2b7870d0ede5ce645e908122a55cd68ab8c4522a61c1446787910ede40266098577155d20fe2b8883f0f2253f48c292dd256e0f8480456a58a8e14a2804cb1b18764b145e14305860a310434c869d188a48fc5ba43058d2a0c145ba86a722d63112182c695135e26cc91f8c450d4a307c06d9009060a114cadb8a33193609d4a12925c860b402491f8c450d4a307c4d789b3060a5cd4b5297378446326e06d845318e6102c64d5735a47e31143528c1f01b626bc4d982752a3a102c6395009a47e31143528c1f0d2a26bc4d9827981b60c2417282df037207a413c90092a395cce12681e905ae08aab98c08d01915cbe1529520ae5b5644aa6572b8af215a42d8972982c643bab93c51d093d02ae13b80aa919b233478d4e098c0e087c70457258a664a3ab3dd2ff03f659ec46146578cae1b12b91c65d08e11c6605b868d0e32189485985dd07c207c444b5721aada47cc95b4117822e4c4ab49c6b104da0c04b4982b8ae3f218c40f569ba20204c2b32c30f2cc959062e19640ab33065cacc554981ca5522b36c3b52cd9585e394969aa9231c9cb0b53178d0a4c5a9c6c44527194a6e389929a83cf079ca48571da1d2022c027849ea9f31c34a7c571587065c52908c84709113d9e342931703f64842753c60719ad22a645492ce9be754f407c81b69127224c7b38ea7033a37cab8dd215239a4d52b31c3272cc64852b5ec3d30dba0e0cb5e57198286009c06e57178882135aaf3c7392bcd5c5612b8356ae1b021cb8653e7a39a0e7a9b0c20f27ce54549b08894a4d71a6c9355713aaee030c22c856cae23036c64d48438896210ab87c4ad29f94fee33c861128164fecb84570d80fe1362b85d19524295c2634d84b50d895c1e34b86c4ae0b1844577536b81264daa90ac32724294dbe086936eae07099c1cb51678cfa459aad6c69b096a56b2b4fc73d2d3d5c068f9876eadff0c04a9156fd8c0612a4a9156fb84de08aab7cc3db07e55bde38b8968a23b12e488e56f5896a1b22b79c4b90cfa1b22b78c6990d895bbe352959aaddb05c4b75c4490ad95ba62c384d520415b9e2b78470adcb05c484550bf8afe42faa0bc4ad282d5b8e343868115794c263579308adc31c14aa551eb829a47aab6fc04b00920dda9f9c4f527e64f9ab6ed4ab0945560e136868f2b05573634395ccadb70c9c9b256d987e613fab6bc3132dab1a3c90e554d8e1255329efc20f27be4b1298fd31f21390dfe1bf837d22fd5b4e132867f10d15b462999090a8171c1ca054c51896a12e462856cf89722f2ab66c0ef22fd5b2e26585b4ad9352ac0d856c7887a13fab62c3610caa437ab61c051027e4772b60c3e109fd5afe38386830ba15af61c291dc856b1a3c18982b32a2a0ad49b0d3612ae55a9635e96a48ae712b42b956bb81b60bf4b5cc6bd261d5a8e299859c8ae715ccb5190c6ad6f10c43cd56b586121fe2b59c26d0d620c0417050c5816e1a2c86256b18a525abe39e9102ad5b034426b56aba20613f2b54c7250e0a5a1ab53c609114d5a9606d82e2ad4706342d156a182e215a284bc57f212d0bde11c82f6ad3f1044296569d8d1e480ab4bc2652d2d5a6e35285810ef95a66ab986d90c5a4772b43c32707765a16a9d87692d0a5a1ab4bc69921995a56332866b0db15a4ea5582e2ad231cf435b85faad1f020403f839085471cf42048524852b0a541518674ad1b1aac2fe568ba52217f20e7c1cf0b6e152c8d945f98c561cf435584090bf1553e184954eab1319ccac4544d8e7a14a2935c44b095e44ac8b386c508e2091c30180b3015e49ac17a83f50ffa513424556698e7a4c0cb348524ad13098c1778f1ead0f54ec94c5685917a196440d919aad07099c9f153038b8a4c0a935c6b724d55a06254848eacff1f640e256338d1e1b629f1c397115346543b746558d5658ca327c8a90c9e19549f1876eacfb2e9caa98bf4aa971a64aa5567b900e0ceab3ccb17213e2f02b3bc67b0edd59d603f831a8de716ec37992b6ace7102c1ef56718d321a94647566f80a2013c0d75335a66a230ab36c2fd2c9559ae1bd9276acd30cac89f840f18e5569e17e95a6accf0994866566584aa545469c5663843e20748ec8370acc31824392911710c257141b48746acbb036cb2e41c78102034492e41c5838a01840e3565f918a230c8ce88612cb5597635e93190822547424f82e508860c249ce565bab760da4ae25659a9560ada988d0a10f224c441cb561fac3e22f2b2bd2032cab0b7c128925caca7057c0a156338d1a58cab28c44309ad4aee34c92baac9f099cb18564da1be0b82b25c26d27cd5926132959b8896566aac1c6b12b05591e1288230a6ab087cae248a9915222ac46788c326a9591630485e8ac871c7c8ba56418b8a19046e0563f8136531ab1ec321067d58ee190871f26cb0ef4353826726c958e617786c6ac6f036c35e91610ce60b92b1ac66b0acd58ce31286d8ac631aa42258794ac5f0ed45a3562d86260f3ab15c30905bd58a606d81b6ac4f1a3485956258d1e0adab11c6a50d12416a9aad3550edd5886a2d81b4aad3559cab48566ac3f420440d93feac3b181c44d561ba1420e72b0cc68f057156c62de95b0ac2f1a7c8a55231a4621daab0ac3212c27099c1ce56118c22)) (q (ReplayFast.packedGroup 6 0x180c4534c418e5a3102667ccd315ca466c63485770eda23148ce978b174a09b486c8739233e437c667868f23620c04b2c4ccfa33e086c86c8739199648fc655871d199e5e1cb5d911519215e2e5728a31186e466c63485772e161db2aedc71b0cde1164aed55ddabba15b2b31c72f2cc55e261779166ac1b16ecb0657878d2e46ac66551418b761a048a09234a23322f43b64475a2320e72236c4750ca211b2bc2c5c50b86191a669ccd323371a1c6344cd399a628c461b83bb23354d8e8fe9316a337334c5188c3726c619643528c9123364f9641088c9279e1db29b1ccd32f0a22f484093e4a2134424bc386e926c55e1e3bb86e32211310eb888c432a815e16abd8ae4af070eecaa357818e564ffaabdc76d0aee31a2aadc6e907390f7630085fb07ba556a108c3ef0e2e0844abd952f0cca1a34324843907bd5dfe0b890829d9b0ee490a821f1d9a0b428cfc26d233d5df612b8212aef704cc091427b865e09ec1d6577987de13fa620c6a1222928d61948c40946328d45189406aeef115c1ef57758aee1a1c976519f8d76467abb9c09b00654d0e3409342aee30c9c81ac453214e15b42b78171206a1dbabb7c1b3014206dabb6c71b008601041ae5035a32a0e720fec5932069002e11f82f510021fa43cd800b03f95daeac68786aed315d49f15767a32a48d2a00c72307f21a84a0050e38e46438aad5c69b2b550a0e21c841483bf08fc14181df03f907960f2827eaecb0ebc1e657639fb617347c057618dea153c09f8528aebf15ec568575d8c221a741779128aeb71ad4208969f035a129abacd6a9038d587646288c3233a2184b0e83690b8150063039400aeaf1a24baac3bf25315d4e2bb92b6ab571844ad557518d5e1272ba7c29101d60a32ba6c6a50d4e2db2ba5c6f50a495a66355868f2b425a62ba4c72915b55d1e1329082ae8b0eec5bc574384c6421aba0d15315195af63478313076a5af2b9fc57d205122a61dd88a8ac3316ecb6988c524691dee34c877aa28715dc8a155c5820e1362adec40d285d56ce39596868da31b4433a54b9877e4b529e9d19d0bd1472e1d783a6a3470c2436d50098e4219ec304926e988b19ecae293d10edd310e1fa821b292131061d793d298771a6c34e8b929867155c614c7130ebd1ab638886ac983f0c4c609c6330dbd1ab6356873313592f0eb218b758972430a58dc437082d2abe39b876093670c4cb0c49b1a4aa09141238746935b1a3431994b52226176c36b91a30eb920fe22194b88c43114cb8842798afa1ca48ba41c7a01220fc6198aaf188a09e461487290afa26c44d6973f0a5e14cc2988535188656f48e581c7188245d446988cf11aa218c3c88793256e18842d141c7ab7a20fc6198aaf188a09e461487290afa26bc4d98b1b0b4606ec5e18c3b0e161a0495b9307117a0efc8408b75225e1ac418481c7183e0f4426490d6978718cc34687631826480c1c3868716ea2f0c1df870d260d472e62195bd107e30cc5578c4504f230a42be89b1135e26b44d995b310da227445e85a3256e30ec3108c41110e18cc36f876307e2472a310c6990cf61b24362824701de1882adec83f186612a4ad988bd256e30ecade974118815cfe41f8c33155e311413c8c290e5215f4b9f8c4122ea23543c9859d2e8312e4609573f907e30cc5578c4504f230a4394857d1636167425495b3117a4adc61d973f2b7b1a3425486330dae1abc60f84ad182556ce41f8c33155e311413c8c290e5215f4840912f0eea307c35395b716e92c6e43692a321021c143858775188630ec34a86a7296a0c245ba4aaf955e19ecba04aafa5f6310c382827918521c8c41f8c330a6640243b788c51186231c42087f310c21f543a287490c060de41bd8bc32e8615ec60f88c122b61bd437e8c412116502c0b895bd155e2c6c60980b70972068c23881250cba56caba1d2fb188609e4614883f186614cc463879320121674ba194a1183d5d0e25a9741a2b63102982c57b254f12d433d859d117e1dba41fc83f188a49b69368784907f15e441f90bd183d20fe13c8c290b02304c557857720f10c1638f877484f30c146198579060a30cc13c84770ad220fc2a184f72206149c0d385b2a423451c849483f907e1c5c61d483f860a30cc13c84770a8620fc37a85250a52440c09f8579273615a241fc305186615e41828c330a86172c13c847709ee440c29385670ad24fbc0d3843b0b610c16609830522ae3112182c279060a15fc41f8c430e3e4a9c968483f8e6e09e42bf84ad08961a1c1828547155e149441f83f5242109e618289af1366307c13c8c4122ae4c146228c332e82310c39b85470a4a102c609908b030631ccba18a33119622f40f681eb210255048a98b74ae8715c44d789b324864adc3868c3b1786170ca8288caae83304c382867b09724b442b888c52576218c1df86c90d8a2dd417586030c22036c16f805d1876437cb9bc7170bb909e660f827923f6311213ccc1f0d5e26bc4d99741119e454c5ba80db04f20c2492e973705bd5d0660f8791279e4adc61d90ab2e7f310c3829241182542ae38b87370a8e42aab9ec27524714c169828c40ae7705ac04584370882127a982c67b26095cd62219262a60b5cd45ba90090a865cec382870d18864c145e1573b98821dbc462886303aa42f42bc8c13183e159c2d8856922ce) (q (ReplayFast.packedGroup 6 0x19a468386710b8a172412e822f05c235642e18cc700d6180c1bc838705fa47d26b7c5c30b8a35ba6accd591a0d35be22194549ab317142e4825d045e19a433885c305c2476c18497349a0f01ac3ac85c50b92097411785c3070e0e3c9148d5923b6110c9318d6f1a0e55546ce4d078b862eb44b68d071ad155562e185c50886498c36a9461858e362a6b7c5c50b9209741178d769ab31bfc2e185c5199a331c5d38bf5043e35bc6ac83b903f630e498a8b46a3eb2fd45a3831f0e1e3d9a8f6c25d0df6170c2e286f724c647b4bce51db80d61d648758d958786366a683cb6912de07eca0991db161101ae2e285c30c820974aaa86472f3e111421c841d0d825e6c2e4822f0cd2198cab986dd2efa0f1c87594611a8a36646cb8d5f1ada36540ab80f1009608dc03591f5107211fc2628d072672364a6b2c7f505210d4e07f835321c135866b28ced08ca3582bcfc6690cc60f0436e51b98cd2198c8dc579b8b86171412e979aaf3b19a433186dc9b2733cc6c984651b2d5e6e21f8646af33483c4a342b984260d3415c4d5d9af235741448cf0af2f09041228d5aaf2b20c41fd57938df61bdc3af5791876a0f4abc7c5c50b8e147c20b578d8d0e4f82bc5c52f09f917ae39685eaae035c042e757878d2e1a6c64f577186420ceabb5cd691b220cdc68f57618b861714ba5c08301021912141c5c50b8e0a0aac3c5c52b0e18443028cdeab0f170c2e2958719b15d0e3618d8aae57170c2e4829f2cb3094c10953ab801a4eaab02c75f088a46b26c6c11f1b1949e639087070c0e49e42f5557b888a1912aaac4432f0954a657d8aef0c0e2bd2a6fc6670cda1b6287fc71b21fd534e57a8afb0c122be2a53c0e9029e065c0e05411a8223c640ca8df4a823063c0cd8de6a7cf4f9c754819b1bc14f9e0cc93e6a36f11048db54039f323fa41448e3ca7db3cf46fa82891e8d4f9e0ce8df4817b41b483d8fe51f2e414c71d8e9720f2120c361828901794f467b4906d0b2641e2949cf6920e6166c83652279fc23e4c1448e34a4231984a9451cb8d22189ca954ba58b32165c8344b758a8e1d6a4dbc6870e0a1824a0d9240933b18f431f808a933326645ba89a9217a26724cccba5136e2664037807508ee12bc26c906f00aa013c8cdce91212f121c82c50098e0a40225d2cba522b627025d2c999212e013c02a8b751352489c4ce8ba5009e0154913899d232341bc830847f1d31425e027805516ea26a4913899d0b4e456c4e0909720f215dc47a509796ea26a45d2c5810a8626825bac05500a6013c028852f174a27045ba852d0e7a1cdc0e389bd0e0a26642b8918720120efc4db962b12a52dd65d289c10b0e01c403a852f1342158c394857d133215c484b899d08a62dd284bd4df212d2e962c3806f00aa013c03a8ecd2322071c4db8ba5133a137425a9115134215ec1fc9056974b114c5d2519180e201d49178563222b1cec6234b75935201bc02a8053009e01d44cc857116ea128425484df0b3a48944369403038d2dd634a86af0eea2dd44db50fd88964a4a865ce351e5e064476a48bb8e4222ea182c6a506093b3635987392b95385621b84410939381eab38c730ad1345631495d090174b74405833e99c31a24ba14cdb8086529a667c43711b6147c0178412998b381c70a824f045532ee34882072aa9311e02880550a59310e4f889ef0065124689b857923be150c9f686650cde124427d84f90e2e32ea35cc0b718f5177635c8c470bba06142b49273280e422c4f7857f0af228aa2eec6b91892177461a857d0afe30ac61090a70ade310c3b686871829310e229908b2eb6071c4db89b5118a22f48ce908122a62ddc6218275193517762bc85dc99430bf415b45dd936e26d435c8c49217a30842c08c2b1942559c2b48c730ace116433786730cca150c38b84f709f61244aed95052cd2082439b81ef24221772248c54300b243bcb95852700fe1242650c5690ace26dc4da8543194232ec27b9761273532ee2a1856927de021c21990ef2e9613ea650c5430ad2159c38d966909ee4fbc881843b0a4e069c2d846b998f22ac43c1873b0d7230ac8d58c79038e3054343857725f62974922870516ee087c3b793d1188131e60c294110dfa5daa623cc4914c62984a0346b98f0a19ac35c856d030a30825dac5090a1a3c4a5a2c0c1018a1a3c04e4491886a43f426c84910ce92bde02a94d294bf0ca48e54a5d95ee311c52f8a5d280d2bde5da8ce1186e161c57b8c790aea2d1445e90811976328426a90ca997732ec5da8ce108a6422cbad8cdb0776453265dcbb519c230dc65d857d18f215c41dd8cc4999758142b64bb5a356336c9228bb5043e455c3c28cbb0cd61ae42b68ca102e24f9c6204cc599c221d488d8b44986f30dc5184829a206149a066c06b0f3620a43d880cd07f932ae3518ecc992309941de8c698d4e442261bc5790ad20614623926d19c24bac8ef8171064e0eec2298ca10d4a1ddc68a88ce968b2d143b64ba58d72129a5a2c68718f12b9621a84169463333c5a2868915ca55ec6348ba514625c2c61b4c69999e2d143448a31186e099466991ab199616f465587692ee2231464886a12b3631a2655ca31186e334c8d58ccb247e32ac86c86f5199e2d14344826515ca1c2c6628c690aee1db446288bd0fe6467440d909d232207c4a5085dd1922) (ReplayFast.packedGroup 6 0x55cc18b86d7088a0d4a5fbcc370b861714b02864117ee34440738dae80c717b402d8c0501be50ec0b186ff0b86172437b8063026e30dc9a283c506b130162f6805b180a018c672c3c7186f519468280e71b01301602d80df2875018e01f85c90b8e4be202dcd0100b6018c07580e11a0a1bec37f86f70f0e561caee4787909a0f8437b84fc80c71e1c0319735078e348469f836f1a8d018eb9a80631a620db46bb4063ae6a301202dcd0101da36cc02d8d0101d6038406f84410bda05ac6728d05009e5f0403184dd186e339c03d801924fa46e406e4c378df630da673c6690cc6267436c4063909a339468080eb01c23414be08d7d07ae349403184771b0e14541fd947f106611a405987b91b0a4e0c2748d1699cb17b402d8d0101c23394be08d1299cb0f1c8d684410df61bdc3ae8c378a5a4e4a2f6c7871aad016e68080eb01c203b43c3884d0b8a016c61b85ed0b5a2b942d38d211a0635046a48d511aa646b48a2851508d2355462d4c379b661bec2d68d032f8214b202dc6fb0a52340407580e10f0e21341f086f7186e3394674805b19ce3482674c84d0b8a353c6878d830b5646b48a2886b1b6a4d2c2348c5a80b7161c07580e10f0e0184031884d19d2340c6a08d49235a45141eb850d1aaa016c1ff4ce9909a0f8437b8ce78b5613da672cd010bdb038407687871a9a17b46864ce3909a0f8437b84f68bdb19bc2f64c378b0e340407080ed00c621341f086f715ca34ac6868dab1b5a2fec69b958709f92fee2858c368f0f018c42680e901c65ebc5fd8cf919c646b48a28cff19de5f0467b83d70bce1e1c6738ce519d2045467683ff094a50da676d7c119ee145467e4ce5909a5f0467b83d72b0e339467e8515299e1e923c3c0e917f65ebc67c91ad19fe038c671914519de5f0467b85e719da013c6c6878699db21342e185c5008629042e68cec8f0f03a45fd97af01c6338c8a28cef19f246b467f97c119ee179c37d86690ce21bfc2e28cf5075a071c3c397b697f75ebc07897c317f651546cb57c381c6518c68957c1892e53ce2e285c729e546b622191acaf7f0f5c1fd57af81de362abcdd46b27510ae611a82470492090c15c8d78a75747243dc93ab01751ea607493a90f52367aa89c10f28dd356e6ad9382a95f10948be546b8f721f6c0e251bd8262356e3dc94ae857319c42e186630b92356c15c89f49b3f0634a5f4d8f831635c6087946a9adf10b425f91bd0a7535ae0e5951305e934b60ab81491a5934a6026804b1ae12fee0788bfa980b35acbcd8d8e97ff5aa45544bf78b8a2fdc602918b0c222ffa61bc11523d521366cf8d6f1a5221343348d9f0df619bc2e185c707e610cc292849d1b4e36cc6dd8dbf08fa30da694c84d0b5e5ebc6945743ae863702a25c5c90b8e512abdec4972205512e027809900661bfc0d581a9024530162e28c0517ed34a633186690dae46346e08d29289628c2426c4e509da2132bddd6a915215ee647a96a912355ede1dd806aa6df051c9b7480f8d0a203abdacd1911d95ece04695429adf35bc6cf51ad8b8617148d65525884654928d6c6d5235921362e185c70dee0fcc21e84fa8f5b12fc3d6884caf633704ba18db2986f14242c78c36ae031bec37f86f72bb9368638586812e0134a66d98dbf0b1e36ea61bcd9f1ade13942b78c3690d721ac640cc810a12142c6944c819b4214546964c378cd2170c33185c51902320c340870b0ede23148fe85cf0c06181430386d7231a30dabb9c051023e5dcabd7c5c30b8e29eabd6c66f0acd1ebe3d780b8a83f507c0ba578f886e5e3abd5c6fb2f53014402a852aa5f3013c97c57a787865e4a50ecd5914395e960b384410ac5512e2e185c528955e8e1c390eeaf4316340cd81490385561e027958695cb17142e38ae4aee717242e3803f2ee5451612682db22895df604780eb017148a62e185c92efa0ed4914572b81e2070a9adc6ff0dee5cac1ad935aa9d30aac99c5455813202fa66ec6fb0dee341c66e518b8c0e181452e4d9d8b86171403e94e90c8d3376a2a875c80d701ac6c88d9d06d217142e48cdd23155e763639127221933760358cdd1b8219a433885c30b8a515417083092c0a1902bcdc36f1a4d581637d85c30b8a1bdcb02875cae6b17142e4824d045d561e02085c90b8e028408d8032aaab19ec3408cd6a9d3170c33185c500f601b43224cdd80d61bec33186f70c06480c3ae8cdca8c309949f154558b8a17249bdc251045d476e3ec81c0a37319a433882e0a31708cc6bb406b9b3601ac6e08d0723160f0403591b923b647d66bb94611b39476e2e185c517662edc3028baca31719a433883c105c13a9e663860519a135566aa8d4899bb561c2e185c514ba3a9c66e4d6f8b86171c72d4d559a7e179c6aa4a5b94b637026acc6810e1653a495b4d078b8a1724a204a5b9aee179c6d3487f94b6087c4b742839b82367c2e68d6880d701ac2e185c50506498c2218d071b360f0c43f428380d61d6433182831ade35641c783192799356637d86690cde1714028804f00aa296c250852b13fe462c50d428380d6341c3ac85c50b9209741178663243a0a0c6ac91db0b8a014452d896f26f6087c50d8d751a4614346b851db80d6170c2e3863d1a0e19a41f986630dba134c12e90f90ec9356668386690cc601ac36e84d30ce2453c1c793cc9a0f))))) (q (q (q (ReplayFast.packedGroup 6 0x192c26f8d7d807e0114512ce3f20aa119483849e380f20104022807d214e15bc4f18a250e3613f46768562944b429c2b789e3120e0a1c48b870703ee1c7c96891871186139c430941921c61d1c1bd897c93c70a1c48b81f70e3e241c8dc8d7d13c628948a64d7d83ee1c6c8c34a2593c6587496849e3927e261c4bfc1fb2e41241e14389170e0e07dc38f8041008a278c853856f2482230c43089070e8a14bc27e871b2a9a25fa483c287122e278c4838079008200fc021804500f601f430891a51456158c90784fd126a1c6c05b897f072207ec1bd8df893c701dc03e84d713c6475c51286b71afa180c3088a2b03ee5aa44d291550cca468a6bec1f72d52241c4d2857721764b7c6be9720a3af07dc352871f0c0e46e43bb961d2ea6241a8dcc7070082011446888cf10c21e443a292b70a5e15bc27c51a58c06181c98c8a24a09727bc907892ea0875aa44cd491793ae28c448b84ad13e6287e25495b6922f07dc1438a31143e483c4a289d70ae24adc45e881b0612245c2bf89f32426447c4dc49178ae24adc4638793118a1fcc4208683240a1c6c4c581fb122e427405b9722943f275c2e580770086011403d807d14ba192c26f84b9234a41c2143d04b03ee01dc01f8043008a01f450f8a31148a275c38b85e31d3e19dc3488a5d09be0a1c4a24a1fa09607dc03b803f0086011403e9043143e273438b85e31d3e195c33286911456137c382856f126a1a6489482eb244e12bc8b089e2a08707dc38f904b00ee00fc021804500fa410c38b85e31d3e195c34884df0ade461c49689d50e0a4bdc34c9129118622f417588612102489c3a2858f2c850a1e34c84b91c6a3e4c8278db10d8a117c1439574a30f1c7c02080450e0a4b444618861230d411625c941aa087412c03d807d139e410c822864703ee1c1496888c3117a218484090e31c662814b2e89e6a087273c03b807b00fa192c8218a42a09707dc03c80770086011403d807d0c0654bc4e78a1f148a411452184df09725aa44d592df13020e441bd8ffea08b0114021952f143e29144e792d1117a420418481f71c66279c0fb96a9223e26aa719c57f060936d6352940e83ef49140fb89d88caf010402284fe83ef49140fb8a610cfa36d4532909100820114382904b131e1c6c719904509fe59dc9628579118a251c51c891f1082218c25c80b70cad461ebc58744a12301e403b8043008a01ec03e86030c2254bc525504ba48a07dc5308db514ca1c1402180451c6659dc4618861208a54bc301954ca08b29943828a611c6659dc46288630cfa01dc03d807d1492192c30895ab13f642f451c904389be12e48384e3394c2299403b8041007e011403d807d0ade15c427f8a390e2e42f4524864b13f6136430884af209a11a471941f7a48a27649228e9f03ee292274fc043008a1c5c700c68d0bc507de9229799008201140fb857909fe1c6c4c781fb123e237601f80430aee02dc70041f7a48a28e4bcc86c11b6a299415f92d1118a231c42087f30faa23740fb84ad2b6e27ea0fbca6514724b4446387d5118a1fcc420857103ee27ec8c2891e91bb28e42b8807700fa12a426b81f791ba00d48458171030a247c4df80b704ca11b40d181a1213a3c7c1f2814f037e07dc92a4db5a48a010402287130eca13fc51c856f123e27643438db52f32221c05b8a490e161dbc46288bd1082206c86389fb2b6e422c2548171030a11c44df865d210536d6922804500821c4c27f89d90d0e15bc27e852f0eca28e4a398a1700f201dc021807b00fa298426f84b92b6e27ec2bd92a70d36481438588731496218ca0a952e9b5f16ec8eb4dad8af23aaa6cbc5330e461d226c6d20f1485361e1d88d049b0b158c27e4d838082011438d84fe9b03010402286f509fd35f649a81fb12fd35de38892c29aa312e47f04d4785020eda6a0cdd71d46063474f4d378e7614a2695c6810d1224e2692c9f306f625da68cc68928c11ebe04680e10f5e5cc268bc0b71bf13436686893093bb345c4ee857d13c5345e2bf85811401344620a852c9a1f292c2c089e69a1b251c2be89349a0b0bf4ad04d03808201142a184f885d3014c02786730cd60ba267fc0f92c1133be07d8cee99f310ccb7c4cf582fa0cc4abc4cef886a125c26c4ce781f610d424b94770829339601b8047289d30de2778700980b1c0c6028aab19ca2ad46738aa7186e2aa43898ab308a6422cbad81c7154a1c5c92191872c3a2ab2676c4532eb6422a61bcc05155633b42998c3699db30dc38b8aad19de339455a87290e362a443818ced118533be6738aa7279e4ada676c8612121339e61b8c051556339455a857f0d4a1c0c38f877519ce233a674d319038d339637a8ce521b229f2672cce515623014555871315661c0c34e8717155a1a043088ce90d8a12e45524ce9913e339e3c892431549339637a9170980b301455a86f50f0530166028c378e262aca602c717155a2fdc5548c05156230dc2c090bd154d30de34c868120b530160ea8c05154e132cb6584e70b6d30165fb8aa90e2e2ab434086a50b02416a5fbc5430bdb07541a9c5790b65018e031904b08fe4112031c4870906410a02dc05b00c65464b8040638bda016c031835319ca00fca25435380c617b402d803f109a0f8433486ff0b86198c2e486f709fa05aca258c37268a0f141ae8d1917ee) (ReplayFast.packedGroup 6 0xe1c497480f9a1a203c4ea4d85877a4422407ce9f03ee266c4078d7792ba253c687c70b2b65203e74f89cf101e2652686c68903ee1cac686896313120efc353870d2531343603d81f7003a08ac02180451a1a4894443895512e6273c4e983bf03f6087c7b94d0d83ee010c0228d0d13ae25cc84f831f06f6230c45e880710c2420419d954d22a607ec301952f12b93436382870d1315341674f8980943f15f43ba499b8082010c38d83af21692516347892c925f1c6c020803f008624bcb548935216a24ac44a89b4926b0ed41d7892a925f00fc0218a5d128a0ed444a4907a2ea23ae88d96768ee7050c0db46c78e364a9224ec6990d8d0a1e02180451aed07de0fb872b050e1c4c3b9849d11d6241c49c8d871a0a0ed44d589810e1a5a1a483c1f7050e1c4c022804128e61dc4021952f0bc6189c348892d11f2266c686893511aa12e43c9920491d70a1c021804511d6221c2f18691128512761438713008a01043b981f70d12127449788cf120e484c41088c9140b3cdc3b6490783ee2814352869505020114143804128e6010c4838335143e1d944cd8d0f0c4e54ba687c2871486279c1848d150c520b9424b86de940b07dc3958045050e0104a39877100f201dc03d807d0eea1ddc1dd8a0503ee1cac3bb83bb0eea011414388870bb9241e1438045120e221c4da92df131124be14381f7008a42843c89213213e24bc4438906893b1dcc24e81f70d321a24143871300f201dc021804500f601f4b3389072a5e189c2f1860321ba19843338d0f23261b1a687c045050e0104a39889f113a1e44840876d1ede266a24ec1f70d321a24140872b008a0a1c02094730ee201e403b804300f601f419a909f0e1a2314a07968710c6287c24e952f140b28144d5908d1a1d12760fb869900f6180c6ce86c50d8e12a4175849c943f0a1c00e80450cce09dcaea89aa893b0a1c0fb877100f201dc00e804500f601f424e95d5140a48e4687449d850e07dc3b8807900ee007403d807d0cc21994170822f2996189c24e89e39a1e28124d7c735133f18a43ad47738ee60a1c389899e934b06340c58de0933f01040228f37256d24be4da92df213e2622494c70b24851dce3b9892f06f222f4840828703ee01dc020804500fa51cc389899b0e6a1d7431489a503ee1cac0228287008251cc45e908123521dd44948699133d24be6d682868ee70a1c38988f903ee1cac4978287008a0104a3988bd210201dc03e899b0ee6267c34c8775134b412c4ee499f83ee1cac45e9081118a1fcc5078a2b225e15f44f791a90eea26d432c911f05d64b7c81b8988933707dc03c8077003e01ec03e90dd082e266c31089dc933707dc39587752312266c35289ea933707dc8d49189135e09dcaa047738ee624ba498c52f0eb51dce022807d003e0a1c02094730d62345420987350b8a07dc39588bd210224c43b987770eea0eec2be897da11a2692498c2870e2601140209473117a206c0fb88cb09fe0c742b7870b242659ec4cf92bd12f91dce03e801f008a0a1c02094730d623454209922504361cd42e281f70e560a1c38988c70f26230c8ec88cb063a0dc41dd8773211656dc0c284a9240a2692497c8bd103642040fb872b12520eec19393fe925307dc0228287008251cc45e9081125224ac4cf912f2d76266a494c1f7050e1c4c022804128e6231c3c988bd21021dc46c38931225e24bc3b284ff09fa24d4686856f0a5e287c2ce490793024b7c4d548eb9b1a24e2143c2870af2241c475868b13c61c0c4948d850ed222f48408717050e340c85e81f71bfe1a94225912f133e281413291409bff410c0fb4d8593c61be4af94d8185ca441c16f49e391f20a1a4c6c041008a150c27e493f8b0223e438186a50d0e503a483c1f712521c7c1438041003e011403e89070d62483c74f89390e0a42f42bc892f09f23604681852f1262104c897940123724aa449f4907850e241c0fb89290e3e0a1c4c689431272184485e8579237224bc681912f1261263601f804304da0bf415b866523bd25de2bc856a92530a1c2bc8041008a24a4522871709fd24a64758683050e07dc3858d0314221ca485e89f30d4a245e2c0940e91d7275c14388eb139e241e38b88f98af2195a475c2870e0e07dc38f88eb0a5e150c47c88af117a502c4ea920f125a1a143b7909f0ade360c4b948f9938e07dc840912f217a270a475c041008a15e427c428791d6273448b828703ee5aa44ca92df12e6241c2ba88f8920f1a0418f837b0e0e59ec3b7892d1186483c430955913a923ae143891713c6181c301897711d6241c0fb92df2eb1241e38d80790082011403e93191b0923ae4f18603050e245c3038977120e01e403b803f0086011403d807d230e483c4c68929130e4c64475856312fa02dc2998e2b0b9a37fa8c3c07700fa412e26f95b6931b245c483828713c607dc38f92d11186201c30386030e0e263498c893f03f634961bd831f0675263696888c310c21c1c4c696d1126126361bd85710e0e0c7cb3d4977850e245c4f1890712ee245c48381f725a222f48408e3325be410a4bbc1f712ee18440fb92d1118a230c45e91fd100e4204719904b2132349418f898c92ef25dc6fcce3322364b424f1c90703ee245c38f82870b9637e48dc89e31c6624bc2b891872e421c6c0fd89769bf301dc03d807d241e)) (q (ReplayFast.packedGroup 6 0x1146b18f8f1cae37f42349241118a57341668f8a858319f4036870d0ed212bc33e86a9089601dc03e801b11021364161801903ee037400e807b118a22f442588630d921b1430188f90916342c1fa96312bce0b041168e6091f312bc33e81f7003a01ec16282c92c6208ac6b942c3910201b400d803503ee01e403b807b00fa25b453089fb0d3a1c3433d88f9147212d44ec844b2486231443197090d92247c17782c314ca251c4df828704ce583452548f9806a006c530806d11f2230c430890c923f00d40fb896d0086011430186111492177c4ec869122ce0bbc4a3490d8e1a15e401a8041008a3aac68184f914ca285c29790910e461d1247cc03500362984a71806c91b31c34b3b4881806a07dca50896d110226fc133806d0642006c530867b27ae22f440d888fadca0e72440c03500365284530867b00da1c340fb896d0d3a0b0c4408a3913b2490c25c94fa858700d40fb896d05d60bbc1618946910300d4a5089d9006a006ca508a6103ee25b434e806d00f201dc03d807d1b5a29944408fd5063609c4a33869128b2292a440c03503ee01dc01f807b07620c6c4a39601123d0b0e01f80430585204633d88e685171cbc408406d80da00d43c1898e80db006c4c481f7129600d44c7801d00f601f439c8733045a261c4c586492455006e440806d0d1e19840228887003600d40fb807900ee007403d807d04564894925896d128e292c4ec828b14b1220600d888f00f201ec44083b10722456c74f803500f201dc01f804300f601f45328947123e292c1bd81fb1a2e2762440c881003607dc74f895d1356485448689cf10422324bba488180361c3c2e5803503ee007403d807d063e08ac46c896d12ce0dec46e8f671102249246ec03503ee25b430186072b46258246cc07b00f20e4400d888f006a237453288d9076d237601a88dd137e1a04473c3b92aa523761bd804311b248b434081f71d62554c49548d98b9601ec03e88818d1e0c4c90491ab0c8d006e03d8079006a263c46c8391131607dc00e822b1296006c44091ab1f42261c0a1821f11ba260434695e291bb01ec03e85cb0c0e191c7778fab06d63f0a46cc03511b9223e01a888f11b22376917898e8517098c351828a91b301b4330803f0086225401a88d92496251a46cc07b00da19840228887006a01e403b807d11b2492c52548d98086487a447c07900f60e4403d81f7003a08ac7f98fb906d24042440c6f5006a45c44c7487984ce32aa407c70f26191fd60fb826704ca2492381c21f1881018e0318e891d1611f4743465783223c82230c32126c9117e13390cc88bb0ef463442c387620aca01ac1f7058600d445e908122a6255201ac2c308c215bc01a867b0d3259dc95b870d08ba234c43181f7008601144aa89cf12e654bc96286032c7224b222ec04500820b0c01a84610ade59dc38289d728e61c0c13c89c6858711842b780350cf60b0c1f2c8c50ed90b0e03b807d08ba00d436084df007e195c25c83e51c6a0114827845f00863e4c6d8869908c215bc3ca867b03ee218c43486c50d92180c2e6952f148a2574161879c87cb195c01a84610ade1e5413c81f700820114a3983e48f2b19ec8a4465788c215bc22e80350cf61dc402080450cae334ca3991490e071174500872903ee256401a9175224627741de897c8caf11740fb895908c215bc01a87052e7259da230c45d006a1b0403c807700f601f438184df0f2a195c38b864b1afa1fd42308a308feb15c425c906c8f2b01040228df68e0701040228df708ba2734020804509f214bc01a865713ae1c5c38f89cf27f6429c4e144618c22288222ec8f90e2e1c4c01a8041008a15e485e84f91a0614bc38188bd08ba420423047038e064432230ca11225e27ca22ec8bd2102230c43080350ee201e403b807b00fa1c7cb21940b13c50f968a98956806b00d41f289890e1a203c22e8a2b248622f484084608cbf1ca450f446183ee454c4b1445d806a07dc4b1845d141e263468187170ade290cb9c92b688bb00d44078729217a24fc4f743e58e3607dc01a8963101e1a1c020804522a6233c3c88a0485171a1c2dd81fb051642641f292ff118a1fcc6bb886887cb11742348d650cbd0a2e3438879110221543ca87f511860a4423092fe806b3a7c68a888f101e07dc497894b124a257484f81fb118a47f484c931707ca07dc492894b213e23143f9884111b21a1c020803f006a010c47380b70aee427446e8dd5051619742bc8129048e11c44ac84bb24a924be4478d05125e24e2682cd15125e3414b9c909e9aef117c1484d1583ee3a7c4cd8d77111e203c74f899b0d0e1a9c49789391356098c6c2492fae7248d2447c281111e0114962892e911f361c44786a71a2a203c343953e9b0f1c2c3868d04911f345440781f712961c343478687007e010c4478313129e0adc190826111ce15dc9f14d158d1e203c34381f7007e010c68a83bd12960c849eb8313117a0adc40d82610ce6463c1ce4d1583ee00fc02183bf111e253a4a2c7290afa503a407c1f7007e010c407894513aa25544b9892d1b0e0ef468a4d879d3e273c34081f712aa00fc02195531a2b223c4ca4d0d8d5634524a2c80f008601146868945274e24be0fb899b125e0ed449a8d2b124a3ac4634c26718d124be0208043125d343640780410086250c1da892f86ae) (q (ReplayFast.packedGroup 6 0xec4ab1498184da56124bec70d22c525ce38f935892db110ca8d4967807a4a023f7c23d0fdd258e33e95b892c30064222825b238d04ae086812a92bb051c08685150022515a329c79121420c849eb8653072d256639b931a92af5ce492049558e7a572a4a7c5470e1d128633086650941252e2bb9240928f055c0aa874892871434749493f80aa0144a8849399e0e11fc785493584ca556c3b4435d8e360d72497c09329b924b6316919692570264a6349258032435a41fc019107d00463d98837019600441fd43eb87ae107c1f5491f884e00f407881550f2d243601b80e10f1d23e60a6858909d523c607480f11c692376a9880c105520272440c73723fd212619494208fef020c04086488feb1c8c34d83f90c121dfe2f4884909111d2e89b972909f5104600c86bd0e7a10443009711045211540a0852c8e1f1c4c27d468581d2367a325c44b0d361222323c5710aee2b9a289c7370e262dd2160c2fd261e0b7c8829514851719fc13182ef05190a1e132832103f61c3c34288c5118622f48fe87f3100e206c84c828d2e9e0a44bb8833f073a10ac122819102a235c20fbc513229501f618f837b101d01ee76081971c4101e607d938680ef10a41f3406d8e360cb41af4063829a04f2021c4b9095e3072020c019011646d412d875c807f006408390d5236a1d7201ac68d0c6654aa00ec01900a247c200dc51f11b600bc20b4019806a018c0208019064e26fa00cc01900820c74bb6871b2bf20f0403d81f7003a08ac036801b0b96018c01f804300fa46ac3238327129e26e449a81c70c0e087c7048f7505123e92022c6610cda0aea020c041003648d445e881b008a230c430807706f201ec0fb801d04561c2c90a872511ba1d1a022c06d03ee48544b3404180f2010495b801a80830064031806d13721c940fb894f006a26fc03b837900f60074115801b0e161c6c0208045118a230c8ce88612abe071cad186032f161d2a03bc01900da006c3858063006a07dc020804306ae5db437e8077137e253c4dc893500f25d748b889b480f30a1c00c40778032010c0208357076a006c3fa807700325db437e807b03ee0074115806d00361c2c2e5803500fa0ee44b6896722e2258c32595a3246a597c4b04077aece0e5a036c0770032006c38586810e3600d40fb804100860e1c9008357063a0ed43fa806d051625b2036c019070e480437e80790d82006c2e5871b00f601f4036875c80f300d40fb82c112da01e44b145df9e36473490a42c18032480418e807704ce006c38586810e360a2e1dc87f727c501e600c92010dfa45c203bc07b03ee007400c822b00361c2c34080630e3600d44df894f0e660e1c3ae88f10c0601dc4da9225038e3c6c4ca88850aee4ae203bc063006a26fc00d85cb00f601f4360806da356191200dc06300321c6c0fb8077007e0074021804500f6006c4a789ab274e1784962868d04562654495831b136a0bbc03689b90c4e23c40e380b7043e380a036c06303ee006c4a78045003226ac962892b00864e9c34689b505de1a7438d85e10c061c1414391288037006401a81f700f201dc020803f003a010c022807b00fa0b0403692c514960ed400d822b06ae225417583b906f20e1cab08a432b461a741458a4087cb4854161d195210901b603680190582485441088c9050e1db2160c0190e3607dc021804512ba4e9c2f086610d1a07dc01a896d00f601f492591ab0c910a1e2b78d8280db006402180450cee4e9c69540639336006200fc7f307c9006e00c83b52b41006600f82c303ee006c036806300322552036c043008a1784aab85de8033006c00e807b03ee0b0c8d5822d00da006200dc2c32356006c00e804500f601f43228649050e0b02036d041059e3f32031c2c32356018c00f89d30c0a273a00cc01900ee07dc44080dd1d06007403d81f7058646ac116801900ee220406e806d0082010c7328e591c8a0b1c19b8e6f1cf60f0473943398e1a5a0a031c01f0036275200fc881003e006c4f7807700fa1364161807b235627ac031833913e619243048d7c8673006c16191ab050e007402282c18e665754330877e850f010c022807b00fa0a1c34886490bbd018e440801f13d6006c4f7807700fa136403d864513ce18146be401f83ee006c0318963095e01dc03e888109b20b0c00f91ab082a0b0484b906e858307dc00c807711020374748406385821a2c131844b058601b400d8063095e427c46295b52356293a031c077003607dc03d8063063601f444084d900320374036803f067223e4144890d1b9d0ce6345826300ee006c0fb807b00c60c6c354807d11021364036804100863adc7bd8d7f0672566c46287688583018c00d82c1128524360fb8041007e00740218ddd1bfa383c19b82c91989018e486891f124a01dc03e801b11021364161801903ee037401f801f008a46ac20a806308ca374423e8dcc924b0b0c44081f7003a007c03d807d090611fc16791ab045a10547e3491f921a00fc022891f0906389c232902c923f006403b81f71102037401f80451cfe11946e5490d803601dc03e888109b200640fb80dd1d220b0400d868700da01dc03e888109b224341668db12c6222f49eb490d80361a1c03b807d110213640369553136a0ec480648f9803601b438686a900ee01f444084d9003207dc06e803f0086) (ReplayFast.packedGroup 6 0xeec5524f8b8112137a7bdc02d026d39167228b209eeb07340b74f7381f2022a7b7c3e114f6213490b4f6781ee03e41e84f37a4e606e40d980f701153c2e3028c649e0f014c128808a9ddf3b740c58f6a9d93036c92e4eb7880a5c423bdd0c30ef53ad60d483ce9d6351cc67c88809d574e948374e9f974612bc5c64e93897212b45664e8b95c62aec2578ac89d130efc53e4e878106022418d4e8394ca15b273fc7372d4939ee02193231869010e0218c0f096a302a739cf211e5e1b0c79a4e6f834e15b2732c0db00b939861dd8c929cb30eec6664e578b2616448344e45877e2bf25a4c3bb169137ee01e803b006e37ea715ce2b18720ee45d34e2b87760efc5b84b75800e07ba5a7c72b06e12d362d3971696970c7c5e44b4987722c2259fc73d0b8a4c6c195942e964f1abca234b19830a2dd2587c8d50f2642fa581c4b9215129c638695b2945707340e8899c9277285c04581d1079122de22b84590065157e2af893b14e215d42398b3e8abf157c58c8327116e2d3c1dd872b207a2c9c2bc8b3f116e2d3c3438a712c3e4f6a49dcb4d116e2d3cb548b190abf24ec52741d783b2075c515899d0abe16b43704a2b83b2075c515899d09a2507245bc8b725f62d3245bd15b248a2c0c8d58b49169618249aa919d116e553458792f52e362c62713c267077a0e6a704c4571a0922fe2d188bf0ed9381e38084f707c22132701d4ef2f0517a6391911710c24c4c2f485050e890e9e198817d074d215635195f08ba31c1c42a88610ba21d1c0f8837906b137fe5738af909722b126fec37b0e4a1d22365c67d09721b2a6fbd147045529fe78d8a7e9bbb203428a914a9bab021c96444a184ae09741ae430b899e0c2c06a84a10db9374633e84b92e0d0ce61dc833891d723ac13c4dcfad8e13ea441c5470a8628c23fec26f29d51fa61a78058801f039440087fd0fd2474c441800f0191373613696fa9b5b0404aca4d9f806e03ac8be4a238d3612d45114d9d8cca19ac04e94c69b1b170c38887009b0f0ebc87f4d858d2254aa6c1ca392b5135fe07091d5131535f622995192db935de1de93369ae70f2c12983589ae31cd431387110eb9359621a84972a01358e39a862f1011356606981d1036d34ae2c88fe2950f133c9734a57a16252da529c09d21c1293622184de947f17cc86f401f8d0e15dc00f909c88db02dc42087f3263e11b2511c59d2bca1b12504c1d1039a022a44bc68b0fe6210405b889693d30fbc099803290171c3440549e38cf6452413c43b38e1a0eca4e8c7130aae1ccc3af49858c6613d24afc38921f1256621d84d88e971c4c2ab874b21a511be01b803d089619f4257846e927b229c899912e898f075454385b7098e2492487c54d29ed22b61df89e288e7075486943b3807600e4b1e433f867e24f434489590ed22314420847313d20ecc45689d087670ecc4874959867e24f44878689006e00ec4ac81c704ca0a443f988c512bd256638689850e0a294c19f893d121e1a2423989e9007a213419489591412232c3998a57225e233c3c8895f8eda0ece2bb89d087571a4413883b30756083c9f8433f92be0cfc0e383b122ca0b040d49260867f00ec01c8a23130a1c34190833f100e230c9eb868713a1288e4af966d147e1a043858d6310aa230c3b4495f88e627a401b803b007a257c4e88687149a288c2b88d59218e28fc41e8841118a490496886e50e1a294cb278985070e570c0e34a4d949a49b452b4a4d93a21a1c23989e912be1aa485d81c704ce3612456c037007a3ad232ec313006a18cc10586df115a29241c7876288e727443438d2b149a00f442680370076114c85e8a230ae2359446288bd10821fcc40d84730cba0a4449e90f30312071c90a895e9acb5e344e84d63807600f438585d29a57243c4e8867b006e00f42bb876d118a210423684b9217a288a68bc0eb04723b24bbe4d15846208cc04480310829006600c91b6830f00640c34d0b803247b24cec0191339341600c95da95ef006457b4d0380323eea67fc0191c0d1ab600c86ac9937006464d49ad803226b2370c0190dc1334e00c973a998b0064b5e4cab80325c72639c019261131a600c96c2988b0064af44c3b803259a20e7c019039d2dd600c913a94cb00646394a61803255a2102c0190409296600c958e949f0064a034a4b803244fa524c01923b9291600c91c094870064a7f4a418032541251cc019236928ce00c90d494570064a094a21803228ca50fc01926b9285e00c9246916700644594a118032469a4b8c01912e1223600c888c915b00644564a0f803246ca22ac01908a9281600c913c9403006487849fb803243a2019c0190065022e00c808a93e7006434793dc93c7087c4f149ef9c420a247c449eb877e5d124f3d6c110991d9e3408707256e58743b349e3988244ccb0b49dd84624b34128876293b315342d749d7803211048d049d58906162c25f908f296d274e1899698926b1a2449a49cf81d24eaa19cc3210671273607497a0938f0134a9249c38cf256aa4dfc68f2d251bce38586f28c9712bc32549b98e1a5dc21eec66b07b902ae0c080aa936b1c1462249ab8772598a095c1470255266e20f97be932b0944a66401b886e006a4c7c2db19fd263634c8c3a93170384b9849898e364b1a1acc71b06b10d7e38d835e86b71c6c1ad49878626)))) (q (q (ReplayFast.packedGroup 6 0x1e4404a8ab1154a4b442b893f709722acc30183870ec214bc2a3877b0afa2aa204ac09506520cac05382c3156a0d244678791022e173c55641178d1a480c3198ab325a22a9204ac3290656029c1618ab50692234c4318a7d0d662ab41bf8ab1012a180c3129037038d025619486b3155a1be419582c3156a029c1a488d310c629f41bf8ab10d1a37dc35388d123b246743fd872b11de23cc37e831d240e13d48e181c714d207c42de821f1e365244344826303c242241bb837105a20b5421283d924a2052c176809526921e3c3c48705022d0dfe353867b06fe180c27a8aa5223a29a2359c3290656029c1618ab50692233c3c885cfa16a4ada2b0c34707990d2639595ef10ea29f42be856115510b0e85f8a7d0652029c19582c30d66071c11992d485871bf43c040b58e0a14cc95340a786560cb419480b511ea0b0c55880a714fa0efc55a8a6125f646ac2b78ab3038e087c4da40a7865202d41a48ab30e0a02d419480a707932aac47a90cc814f02d419480a715520d24559872505862ac437e85330b9e436455a827911a20f2442b88612cc2180c3a481c706d64b4c94b45cf8afa436455a40d7a16a23aa053c329016a0d24559872505862ac4195923f156a1c1436580b506520d24559870505862ac433d85cf247e2ad434c88f506560cb437e81d51936029c0e386092cc2236c45088c30d8a59dc254856f0b61029e35b929714b2035c05381b499370bac6ff81c719364a5a6ffd6611142565a64dc1d514b21024bb7813f142d173e19480b506922acc1618ab106560cb430185cf11b714bc39288f50e0a1d14458879121e659da2e7c329016a0b0c5588349156648fc55a86990e4a23d4195867b0e0a173c365caab0ac242d44834561a47e2ad447a857f0ac1173e30186fd03aa4ff429485b7068604fc51987f88ac32a9c259cc9b21150f26469886306ff4fdc5524349865202d41618ab10cf6436c55a8699070e23d419586fd0df21d7438a84450ac22aac1a48f57142d0d2686d8ab50e5623d41e881cd03a237fc7838aad2bea1c2c553857f281d0b0e19480b511ea1bf437c9171156a0efc53e830905862acc1c3875d060f28ac1e842c3816a0ca437f832b0dfa45c455a83bf14fa43a455582c315521c1447a832d149629842b28c9b0ade06245538a691c66446c97b42c3a16a1c14299857d0e5623bc47992a30b42167425480f12b6e2a9c71984b311a20dfc96d40b58dfa1e0c195832d063a1be41dc83bb12462a3c1618ae7016a0d2c1a483b514f2099434483c90d962bec39287050ed211d446288c302e247f443081b501ae00cc18386030e8a438c2978add09fa0f6c87d430792460cac196803315f61c9437e86f921e20c1c27e852f0e8a54a494b88db03650c1e57783e107b60c1c2e750f187de1782365c3c9077602d41a183b90d962a3a6ffc6390c4e18ec9bd960b01151b2e49186fd0df20f443ae875f088a157450b43c9877602d41da8a790d120d0c0e681d10d960c7413283c8948710ec26f46cb92461bf437c870b0e0a2bbc57d875d24e218ec04540b587760ee45478923016a1b2c53c82c10352292a365c3bb0d962be433f82650586248c194831d1f1e191c3b688bd10360e740b88a4a8d970eec1dc8a8f0612560c53c86cb070e0f2a365c3bb15f61c1418e82650d120f2623a81711246292a05ac3bb07722a3c05a92f114f10a360a181ae816b09941948f8f07760a3457d872507722a3c1618ae70e0a4b4446288c30fe6218c43080b5079d0c1e94b9528816b1a2c57d8ae7123a24841758309051e2be405a86cb1ea6186c30e894722fd0a361dd83b9151e0b0c57383290dfa1be41c383c905d60c1c181830905fa2be453c867b04ca3e3c6ff85710eda23143f98863051a1b2c36481f10c061a5c1ab876115ea059c57b929685870eec56283bb07722a3c8748af921e22b440ea8a4321fe2bec42d86ff0dfa0c7488483c9068a0b0c53c9117858252ac15942c384ca0b0c1ce510985d60bf48b38a79113e0994b0d50ff870e0f32878c3bb07722a3c8748af90cf60754abe817107760ee454796bb14f2099418e93e50739290e1dd83b9151e43a457c81d512460cb418e86f906960ed453c867f04ca43c45688a432afa036cb8881b702e2236c1ce882111921db42b784faa1e30eec491832b065a43c4879c56f14c143c61dd83b514f20ee454790e915f219fc1a486f90eda23144208863158a1a6c33f84af0896258c362961907c2180c2f08aeea1d35ad41a1954ea1bb1a3c86bc3b52b4d43562bf86a50d0e09948ac876d0dd65bbc46250cd86560cb42bc8a60a17f1bf486c50b58ae22a92858d777006542a61a390ec83273da40c98ea8961f2c3c71949ad8e2226b284cc5b30b5e425e0b48105107d424630485e8a11f0994884504b9036420419383bb2f01410e38d95fa99231a246485037a5ca454a816c54509f900660278018a01b03844ae4fc7943e07b43804fc388764e72053c0a1014e0b927ddc5d72a06522a7d5c1010876058c9af953128be022c015820b1cb53b26080843b09ad39160ab91d08be3041c36a844309b10a560f185f1087e175c87a93ef05292c7608694368a7b1434086853c960b2c1458e4b51810a59d22b0c561142e1fe2582cb0513562d425a4c6bd1d9108be5a48e4483d707ac1174f8f958a) (q (ReplayFast.packedGroup 6 0x4bc607d84d8a5cf03ec2da82e6a5cb00bc1f952db9ca23c3471a8ed520b241bc1bb8e909eef378c0cb8e9c9b8f090411d8f769b87370c6e352d58b4e1352964c14f02923a72823c42b084a411a963cf311db6064471d52bd84b23dca780c331040e3c0295cce3f032e3b7a004ce510012481a954d21f032e481a904d1ab088a433c904528185aa401a6e9c0e301d2374a93ed27d07990cbe0cb8e12830306041978032a4fb5cbc1e84e1d9c3a3d52938cf63248f38d40cb8ed49fa33da471d906d1fa23b6a7a4cf491dca0db479f504f8d86413a91cd2472471064e93881931db6063c750527783d208aa92ac18b1e5147c692a8feaa1cf3b0c73990e7031647c26e1c0ef1b8549c60c9818b03323cc20c9c1931e3149860c88e209bcf065c6f34967a00e3fac838906320aa3c540a580f312cd496678a8ef30d863c3292acfa70bce3f7a928c6c32081463e13782b69ca7463c7294dcd9b9a4df415b4ef19f8a3ecc1b58ef0a48f0dbc1b68ff8a4733c1477883691df148b64c1833303da0b8a7a6cde51e9948ae12a9294a44713bc75e521f9c2638fc3618e34a43301d40388562a40f481c75c52178ac605b41e8520f9baa158a904d1ab24be0f42903cedf0d863b52902c71b069e1d7283dd06d1fca1b0c83d520194220eda152c2a52b2547febb18feaa303110426f4d51a30205d23d4c10f0f523544a37404181f201028f8ceb90d863b7a8f6cd7121bd47767b18ed503163cba8edcf251e8d439e7398ec303163b526c7cd8f1d713d46318808a9e4b3ae40c58f209d87439c7a34e238b7653e270ece23032e3b0a6f2cde51c3a063479241eba1be07ac1ae4e1f8336386a1d2ce1f1ea109f61d283a704f9475e1378cfea3ab29041ad4fd1832e3a2a7c2c32b06b93de615392229deb3bd47c28f7904863f427b9c16d07213afe8d284129c3f387c0cb8ebe8cf31b047b991b30cf231428e8c089273d23867a1867b11c21db26f2c19b031e379275ecebd186d4736348942c9d7b0d2c8e642bb8cc619c415d4ea3aace5b62631c299055219d2628cc51191631442578c629baf3a8c75e81990336375a751cdeb2b323a8a73cc4831cf131b6308860918d920be360882e9d171b047458e93096a2ada417d451105d0ab621b841885370a6c15651cd82ce49628e3c1611b9e158a8e0ca4106b946f6a5681b690f716ec2de8cd48cf319e4383887b281546e634c97869e031c5cbbc8032938b1b048d98f011d3e27141bd870924ee289a198c71727650abe1988032853b0abc14e51b78cca57228dac02d046546ce32b8a30858b0f7c0194285850a0b143d7517ba23a440688093a89feb0584a564fad8cf6506ca714d8f829e363a6f7c44522f5376e01c803d006e376a4f7d4c926fe27ba6f4cde91bdd3dfe4c18eea9e031b045ee84b52d9d3bd67c28f7e9dc7012c0248ee29bd303bc6f44def9bd203cc0758dee93cf1bdc4f34eeb9dd63fd4780836d1f7d3bae7d68ef506d23baa7d6c36b06de3eb28d3c415234b171c90b51a3a86a5bdc1b0518f81de463a35dd1ab0d764972729ce53231d35ae0778d6a9e7708fc1228f3a9ca703cc7294f85848e08fc12289bb1f09243604680370f3624343d382ef01713dfe4dd8f7e93df172438049bb846a26ec4f74f7f848209247bf43ed8076173421583ec921b24348e9936c9e173c2c63151a188c6318a755c053049a022a4e2c4b9096a271272bce571d5509d6333827504da4c028c3c249102945c607680f11be93dce36091711e87461c5184d8b9b161c02735c04f1ee539467289071084a4162728c42f0842418a707c0e101da39aa1abc25304b20d5a6f4cde901d203c47074de99bd203b47a14dc79b8e39440708de8a32f080c1ae5193809e03d4045518fa6a24d3473551878c1258428b8c6570c2231428b2c14f2379458e129825906b9371e07480e31b8d45262228562a28f16647f0513f8cf61c14bce513d887e0f6c67c862708292966195832d148229641ef513ba46a1c2c9a947bf848a1efa899c6b72b951efe0a887bf07013a7e360942b1d3e2e02729c0e51ca544a602a84330115447e0138142a23b053c0e04dc381ca03ac6e15109a52213fa0afc15f295943fe06591d323b543ce76f8fcf1e2943a60a7969b294d433602694ae9b9303940758dc8a17f03ec521481588622052720c2c70596390248fc7b9123d42d6348871121654226901830900b9414e1338474a01b053c0c594c527513f3e2b185011f631e9499e93829f4b10dc28f8f9d82c2158a7c1c50d14190d661e38359268a0a8401494c29ae70e0c6b94f7d8b9a32ca6ffc47f290a4ef44cd4df78bce0cfa6a0c2a12865326e64d8fcf047e3e0a64dc241048a3df24f7c9ef1936091c11c8fb0993727bc7ce823d1fa127be11d8249048a3e924aec04708fe108406648db8492574a3c0caf7088a4a5a3bdc2db0d97093411546b3977e2fb41de8b5e84fb09f4019465794ba12e425a8c528b9f1cf429543d9a43235021e4cc8d183a26ac5c6437f884211f44ae4377890e40321b8c37106ee38ec2318e2c86ef1194233905286e3413c71a846920d90d261ef8a4085db4644241847d1d1d0b5612082451f010b464f78fd48587195c70941e1ad522be204ac329012a0f2208bc3871865025619482c3156a029c19586fd0df20d2446988cf10c6) (ReplayFast.packedGroup 6 0x37fc7b047838d821e0c22095090012151c3c186c10f52139436084d508a24c6423b918101f6037c037854909ce11042748db7095215bc29785010cf6422c0bf818514ca26ec486851f125e2fe24ddc8e11ed924be98c91fb08ee1404486851d092a1c04195922d17524ae23d4c4e509ce1104926952f125e198433287a9208524be26a931923020204220924d2a5e47343308665252a1c043d4c51d27951e0e2a3800909ce152427284e9137601442908fa50282481c3c181a7035629843d48d9d0ad91ea6739810f243e06446e78e8b0e02293c9b48a4b293a489a3c1c14100a21e0ca55849f0f52026c9b98565058a0204380938507a11ea69038ec31ce6439c9a2810f125e3a2c74847839d863d042808de90f0606b4176890c8f0737a46f3921f240e3b0c0a780391ce61e0c3d4859318d926ee2a39259137638bc6ce963f0ad938bea5581b6937700242749207028e043428087a50f8a1ee409783350f861f242a485451f9e012401c84e509ce487c6f381911ce606a46e789bb1c5e413a823d37322752c7658e8e8f8f861f64a534c6d98da41c2746d05920c61b0c7ef4e47832239ca71fd33929ca06e24ddc3c3137538be878878e9bb70f0c3ae490d9bb624347098fdf1fb638bc7384ddb9c7e418c82a8e2f1d3524366ed9047048e2434000814f1bc23b3c7238e2f933602349de80ca8003015c3cd80010f1e1ec441880cb13363a32486c0571da238bc8bd8e8f029e2432716ce2d032e3b3a8bdced1032e38ba89dc0c11ca3027c2b64c6d9ca2091c3618c6d20b143ce3ec87db0f864724a4b813ca1e353542159070a1d30454a1b4fd1a3de127a7ddce35033a3b5279dc0e30385060637c8f3a82fb05f40c04f018d0244ea5a5c32716952a1e3578a869afb35f4845430b8d620c2a76dc67b2e11394e0a393b69bdf1c5c8784d8584ae3eea682c63b1b0911462289672994319f493547198d161c6247cc04911f100fe220803e988b09b4650400b8076002a3bfc6a10efd26de34b89b698771cf462242058e3608124f3c71b1875273e64984af18d50806928903880130804004948d0ad1002610083c30d8208044f385470a8a002402789cf24be4e2c39e87170e024eb467f49cf8012341483d94ab240e3b0c0cc8de9243e45ec88e8e730fb606b44e784672691341636080fb2301002610083c30402151c00481b5269a159cab3958126e63414b4740099bde394c1008545021247bc0db801d046a09746f38ec320f63d042c680089bdf1b0485384d498db01348bf4c3d84460b82100c2010ad12fe641790f2967f29dcb548a6894c3127c28f81b8938b110408284dc840308040d483d089ff3c1c1704201840258fc1e84201a14e1b0426a85470ace19bc33295670a92080427690ef09de3af41b8835518da1cf429093a717f219044b342018a8e159c33586730cca429c0c1817f1db6069c17284ff056e15240e883b5138a015457b820114c1271685386c109aa151c2a2852d26fa1bd439e8eeb1d4637bc4e28f0089ff429c36084d50ace19acab394090a8a0edc38d8ea309fe31b459f8c3c98db015428e8d04967f1b0426a852d167e1bf41ae95f70bae3bac6368e8a9db71b0426a8fd124123a2c7b18ed51c6a3ffc837858d21d20dec5184e3b9dba4c348024a579c763b6c74b8f1114ae1e929a9cfd91de60dac7e94d158bea34529a8c7011deb19bc33484a2937726ec77a534d8a4206da1d0c3a1030e1c029a5c7a50f861f6488e5349a0de3b54a388f0ca09f41548278fda9c0b0b2470253459ce64ea490353378b325caa991d37324114c7e7b5819b1c794c3619b8f98a61306a489b4f41a0de4e447f44f3b8dfe3af279ccf1319bf40141b5903e99b32d1c1778ba698db481c0ce921e987b41b476d8e9720be3f94788907901ca0dfa5d8cf3b1e7209047a049eb93d62ec41dc8c4a976327ac5dc4babaf72248a5d4cba90c22181466f8bb108ba071a5d4cbab0c122ea40e3845d19a92eae66c8c3d08ba2eaa5fccc6d17f14496891912509394bc6330866705c1082e1058330a03b19ec9784e1fa03a387c7a548b7916e15aa97cc72908c10abe52083b704f60aba6c2c20b1b094bd69ea86c8a5e32b9c542845d15554a061d38a5f026d459672c81c698df50447b48e3b031a3cc25fccbf918dd259e94089668cf319e42749164a41f1114a168640a33711049785191870e0f4a33cd4a10cf2483c8c8919aa5cf069c96dd58d0f09466e9228ff52c414646907867901fa0584a1d814285db0bb48cd9190a5ab3b040cc8f52a553039c0798e70a41f19e4a55920f036d48869b981b0a41f19e490792452942516a907c0fd26e606e2904d3e72bd9471e2128d9ea2cb58d43c24ea18882483a707c0eb01da3f826e7c0eb1c1d01ee03d8f528f0737a476192072a2639ca33cd4a1248a4bec36087830dea19e49048dcf25aa3a847fa953d036e37cc04080df05ce3d9c9038de71d86161c7b9833522c93a8692292fb036606d40b08143004e042c06e80df05ce03e42c392071bce51bc7614dcf9b9e3a847fa953d25ce06da750c1b3036a4bd48e346798f0a19ac33686610f061c7437e91ab055a491497d852f02d6527c0ea85632292474490c843d1bbe49341188e6f0ada29940d481ef03e219e496d4de7a5523b0a4d2d221134a379c75052f58b6a))) (q (ReplayFast.packedGroup 6 0x6a40d3892b03a205ac100492ba72610dc1768c7f191e49647a085151d1908062ad8713246e1cd4156892b27fa259c61e9373040130f602982df2831080604582011879259e6688ca90b02323a100c20109d213b4a14907b06aa15dc2f08f0b12cd08066e28e2b04020dda6e2c22305bd30f60c1817f19fe1394858492b9e8233446478c3507762062091d2731a060f140e88123035624ac7d282ed19263074647867b08ba15b4ac48b8c925748dca998735287e00b4013856d018219cc33582e51c5608cc6e2901c824749cc0dc816b024628c42b4892b09d2487a091c55b246e022c37e85690ada13a4339866b014a115c09180dd187a00caa17c4412a113f167828ff906da3f128b9c05d22e53a9e7538ccc9c334f8c7158e18a83b3fcc1b58efe9e8728c47a194d0a43f39347238e429c1b08047ec4dc59c1a391c6e28ba29c8f481c723921ea83715dc6334f11a07a3c441b59002a833289c5018a3d13ca22b44ad54158cca19acaca54139ba6038472a5411862658ca149c43905263c1a7b1c08700fe137272bd4111cae3d8aa08ce571ec918d631b86350115502e35794b31cb5501e21f8f069b9703ac0728dca85af07a416b827ea8030b1c11c87ea9ebf108c7af52fd8cf64bf27b5c7550e9e1c027b1cf6b0b1e3d8a9ffcd41054200a4a9a53a7a7de4e9a9fecae715a6160456453fb821a47aa78bc5032c1d35ae1228d6a9bd72d1c1dd8b169bcb37946f581951e2d4fc60cd8f52a7cf2b9c5378aab2d2e2b8a9f2c57727c7303cb548c6aa7bb390c51853d59c5640429e8cc3121a22e7a9e5c72319594ef63238c6aa03b407457153b78e1a4eb619084749ebf10c47af53ab8992133c87c53a799f23a5a757ce8b1d5d4e965ff8ada94d30eec534539f88a613529c8c92915814e364e78e3087bb1cd41ee50ff81c643fa8c3c159230d3e2e6ea968f1f160e429c5ce8727394e1e29c8535197d4e1613b94e6a6f710ec21a83de9b831a246e0531d8e0a4c729b6c81d261b21846fe4a4dae962932949c9cf19a12e965d292929ed34c347b4536395a62b2456f87290d4a1a04a07535d8e2613da8ebc45323ae45429acd3590d12423c3528c4f0aee2b229accb250aee29ba1c5c68720b50e261c5838892bf257c92d5351810e50e2839c26f00653da67b490730b2241e29a2c24722f92e965d28f650b2a3d8a986d30d26894d260f88034a68b3dac2cb9074a61b16242c68f64a5931a1c22e52b98c8e2b12935c0fb2e2d497e1c19196a2a31a3c8a84a598e362962928c6650cd61b72923cb2d227630620c3c6710dfe061c1d6409fa672030ca98809f094507860f08a5ca4733b7471e81971ed5465e19591969e5b0f44838816d0706022a0f0c1e115613c767998e3d03223b72730ccc72d5230c227fc3131cc213fa769cc39038e1d9c6184eaf9d262b02727cc6b016e2d1a726ccd12d5230d2721cae71c835aa45554e3198f612b46514e059c623b4c0c88f2c9b8b390470282c705963712702ce051b95390672081911c860b1c1658e4c9c87393c1648f1c9c83390475782c91c8548b65c483b91831483eb939350a31f418483e85e71f9524be199892f231d47be358965689ff09b4b4e86b109fd4706344905ea2f72c5cb118c1c9e033c04663513b8d120c8482fc26508e93a5e35784a694af417c83c8e97090e295a878c2df0d6208a4111925ca0e3111422086dea0ab19bc510856c862b013c02a849e861f0c3c18a808aa09f48545d14f678aea4b72761c6870ae212b445f4e9187c2221a730c6b101a24c3a1c4c3890115376e16597b29aef428c6bb4dc18d02157a1a4c0d312490ae6462828726c5002600483490d820f041e296050572170c2e286c11aae59046d98f430b2636fa688ce611839010602780408bf717ec68849cf9d22273c25a8c54937726ec92347838cf611721a4c009069215242a283c507821e0c7e8958101b239ac5088253214e13a42728451149e47041db434980120f041a48f67009e15142a48a1701ba0284597c0a50ad90d2600483c5269a06d48f791570f0656040db81610a8a28440c18185076e2cbc704931b09ca0d22597c2ed0b32324c5979697183926ee2c98edd032e38f22ccd3d10b323d8c2c6906e8b33162c2cc8f6a91c319eca7d93e88f07002415cc4410d824e72004c0090f061bec4dd97b1088213a43608db72e8621342e185c50dee15bc2978ec31b82340415c842b209e23846ed8d56a09f34c40248d1f00b6213401e92c9032e45fa761c6c12f621104334866f2f1e4f2a4ddc6c100121e0c27286f70cc617142a3920e8f071e0c76189bb078605ac0d381d1088a3c1c778d2391de13d8673393529d870024272854709ce1e0c3608ec30e7a483c76cc6650ad93b0e3c18445137605ac0e8800909ce311c0458257188e1c042b68d03149636748db83b69d2312e44e74e679db20b1c1658e6686ef3fa47f08ef31c263ae47ef8e7108420dda739cef31b9f0dac7ec4c6d9d8e38a40c88f2a85870b0c75c4a5994b24c0a4ddc7830d8226ec9c683d09377002427284e713761e0c39e8c470aca1c040c18a5926f20f425fccad1159e5aa455349bb937606ca5d4c56d2116298622c80dc93771e0c29083d126f20d0c98d43ff87ae107c1ff492fa08652723f0c7e10b050cbe1978eb8921b164c0e147a99eb6) (q (ReplayFast.packedGroup 6 0x34c051851120e2158c0b381928a230d9c069896706260b9c8458b4d24a215b21b3c0d305ce1444a72836712ce028c90497a509da059c1b8856318d6303c592907119220c245c0464f855e45ea288c36712ce034c17380a320a60ed4a14932286cf034c173901929ca13a4051807b20320edc06982e729ca15bc4b380a30aca0b9c90c8a311c3a0d9c61c8c6b168e4cb413288c50fe63c7c1758f2c86cf28c4297871f2d52309c6078b17055e1c1499680b70d5e3854461856310c205843a48de30a220dac1b3864ea0a70c4c838926707a54066069896701460c4c80bd071242d3fb6190905292cf034c90c8a4f12ce034c9ee496792ce034c90c8a4e92cf034c17380a3208e387406982e7208e259c853856f211605c475095b7146238ac2ff8e4c92cf034c7508a310146259c83d82af0e0a3fb4ad989ce9fdb41b427492708fe3061c3f84fb58e620c9c45547f18e26156c2ae966f141e0f4468e875927861b8493581ae861f1fc4357868f28be0c3c9e696329f471ac418095709ec33b0492a8f529aef0ef46bb909a9d8b3b147a34efb8dfa4f0a777d2fd1c4e11742bb8c0e9cf31a649934a2f9c8e28bc6334e47a9c64fa42bb8bce9c4f4bf43b64d539c424fc48134d1d8ea20f42069d2fb01a533f66a98d1d032e33f2187d45f061e564a70ed239263e13a483c4e199dde3cca572c6fb15c93566af790a31c4d340e1978f4699574b5481347539c561d4a3e0c06b0f82288263fd08b27f930f667f892b8ace19cc0f7475781fe411a376cf291ea649540c78ec109d2409a2ffc67b0bfe1db437486ed117a42048918ba7247a30e23a9d2fd0bff1db445e908110360e6461c954718690ea6274856881a7157406942af984e30f461c40d3855e028c06984450e9a1d4c0208303a37a06d2157c0d30146560418182af0aba17fa157c0d301460ea40519581149e157418180d30146560415781b3036a050ca1f80f901b204842ad8a1101164f9c870916324020f62157c30301a6028cac08ff52c523564715855b0e263aac04582af24021d7437e916309d2429a2ffc31713ae09f21d4c16d11121d443ab855b00810c0e06980a32b020c0c0d981b502c2050c07c802701ba15742ad8a168607028c0698ff5036e37cc181855b0aba39aa069c0a301a61d641e840d3814656042ff816d071a222400c83a901a624aa444c1b502be06da1d4c5ff0eae1d440b680a311120ea40d94889814617fc0af81b7079e52340b89581149e05fc51086df01460f3c1c38751111224ae2ad8924911352ac1db80a301a2232c715901d063a24bc70e88890cee39ec5ee856f0732465497645ff87a2028e0b580a306f217fc9c9949f22920f0c1e386df125619e49458cc9248a4b2c5d189ab186924ae0b585ff2292028c173949f078e1b7c1e190471256422c2b4902909d24ff47238966925705ac8a4949f0dbe0b9c90c91d10352069c669892a95cb1bfc51095dc8bff05ac0e880a3071a2bdc1e387590ea2156c50089250bfe013c51382df23e2399c4ad4a2faeea2fca051c16b0146527c0828441145e2b940c29273141e2674a6f932f246d2b96051949f145e110497d810502d62b940d38c7f078a0c2418b8a0f1c562bdc501900b201e145477d4c7f82d6028c082949f088228bc57281a703524beca4c8c7f1c56114c74b8055133a48dc39a9493006208cc7e24c7fa1123c1cafa4ae5945e028ca4f8441020a05ac9398a0f133a5a542b64a2fa85e028a4f2cff71e060db47e0481985960b3c7d143158cd22b942534201a7863cda051c16b03a2028c8ad820104fa4524222863f195509f635783150d7638543704201814608040c2816b24e609f4515914884fb05ac36f86bb0dc20f146ef827c8403028c0e8816b040228c49c99149087a20640d4907121120f1418994e51c3120660b582012292028c2b686bb8cca19ac36b42018146074410081a9034e1aec5158055140628f44f289a90776160440c46bb82d61b7c84483c5062e2bdc68682311c560abe7f68efb06da3ed2100c0a303a205ac939899d0ab61b82051c0a30d760c545274123a4e6340a051c123014611140b581d11e0e1aec18a89612c6e0abc0d382008d77048c051844502d645240e88f07055e06a40d3921f12c2022c31882ad05be0bb47b08b8c855f048c051844502d645240e8874d0ea649cc4b0808b0796095c2b695dd0cde116422b9415236e0aba091c679145e293c33c8c3529424bec9c9843723a219e48d58cc91952323c1fc92db02e206a4633844b064e048c1e286bb17464bf4a294123a03239e480b40a381460c5452780a3062a074409191d119a606a484541238146048c1e29637211606a40d3849f086e48dc39a9493006208cc100ce2b1f89048e051831503a20f2c09181a919a60c0c9ea4123a116028e05181850146069c0d4812304024e4c21b8a3105da31fc6498c8f0e4659c4382867b281e406c28a8efe8403028c0d4812302d6080490fc05505da279283dd3fd277a15dc62b8581189d3c2e38d835b1d1b1bf43ae4dc5ab66309c61ec58118390ea6b8093c28147048c0b583cb187a0e9c1d48143014606e261ec12303a230f49c9843d146240a49fe89670ad215b427486650cde5054865924d18a218448154c3da4e6048c0b582018796156c50b93d48247048c0c283c50246) (ReplayFast.packedGroup 6 0x5ce15f8a3b146e1b049de8c6b089643745a38e4f04ca3c7c1488471210608fc0fa80f302e61ffc17c45078e620dec6fe807d0a0e2d1c5168374850f2e9c1f293e281a70bdc0688a51118a22f440d9215174e1ac40698035110e07c41f093bd18d6225c5a383012969034e52888bd103648545d38713147a028c0698b250e26489468686290e6a08a42f5876081a732b466380a317ea26bc66688c5233a47f41848287114e4c5c64980d3168d0a1e51d8603050e5a745a34a51a77a4c9463546db8db6324a449c89314611b6e35087170d1a1ac446288c3233a17a462086030436589c36d82df07e25ab2449d08518d517fe2f488c285ef294417b889301a2028c2ff8b2586121ac41c3876307a218f431f9655039a06ac0d48f368bd71cd42e2871b119617ac1a3929109f92c062e28e652e7a17ae2f5862085ef224c06886b106120bdca5a85fe85ef0bdcad94a5181a2028c2ff8a2f8c521cd4389875a945b086cb59496794561d8a449c0d101461cac71588930bfe4bccb6d8ba12b661a7c3859667173e26145804893864e4d94b42870d16c11416304913e8403393451840d1840230e40688a310e0a334433d8769118623144258cad164a028c44989670ee60c9c6498cd118d64a4c26a864b1b6241a428288aa92cf224c1008c3901a228c43828cd10cf61da44628841164a028c3b98c9312ce2fd49de8c6b25261354895962f2041259e668867b195a4a4c26a8db11e2e41a2449c20118720344518870519a219ec3b488bd103648545d3420181a228c47268699112619ec0688a3120b608043b982ae912703442ffd6a914610e96301903687175aec60e40d381b65ae2068c0d1074a0e1c1c58c3917ea224c069438b874a1cac1c380d101a624ecb38838b055e30d45e0867b29d90e2e2ff838a92770e3406d8b49078e22221d2c0d101a60e946568c3911262fd43b98c9319a2333434b85bd277a31ac9498e270896238446296d305d646745a388a7076a592c753489399a2333434b85bd0cf6538c46288410ee64ef4635929319265924a7e8fad168e0f8430190b51d4d0e9606880d3074a30d426d95b30d3e1c34385966717e6330cb368b42874b034406983a501a6224c3b981c7184e307402190fd181d224e06988930ee7036c84586212b6e05fc6ea84352a121dca449c6992b661c2c4498ca72cce59b459b48938d32224cb3683bb20964d6445e8e269127322c1dd96670b02157c1da900e900359b45a043a58d32028c1d296bb076e20046139667166d20061d296bb0d3219ec39585ff1782071cb3c870d063e2314461954b281e4b848ce85030a1e3fc41b4914a8f0b412c45e43a58d3219ec39585ff17820abca7640d39c56034c1008cad187233445d38ccd0e620c9c133869d2e06087c43c881f19b246741da8ddd201d08063958201186a5b6c5d142019cf21cac7158777119e1e447778b8281a738ac100867b01a659f461c40d38cf61cac73c95472532233c38690a1178248545b040d181a60e941c380d119a230d41c5ca7117e503461c3838f06f21cd4051838b16962fd438694e31186201c19e81250e2603449558cc681a31c4c40386b7101e2d1c17e96bb04da4c3c27e82e101a24a44a0395d08717028c1c387350e260e2c3868bc10bff412c45e8e4687174a841c543a581460a941d28cd1186a343c66145eb881a1446532908a874b028c39a87130ec218c43178603054a034c89985c5074a3c041f084fd287e232c08e8511026a0d2c49d45118e6a1714a1894952c5237544e78f7e874b19ec34c838b0e1630c48259667113a157c36296bb18a10e2e34c872b0cf64434a078dc5118a218c24e86c505d612a4b1b42f78e1a1c2c5f74201986a2e8c90a8821119228ba069c38b01a60e1c17b838d071e1cd42e280a30e260e946b18200874b38ac0b890ed0bfe15bc38740d381460a9406981710e6a1c4c3b087350b8a422c2b688cb0cd60f74528928481a738ac0698c3919a2331c33d870b064e11d41338ba681a71cac73c93d10d02034a1c5cca9195a309c3c18b9485ef334461a8ba325f22fca152c7350e224fe2069c70b2531028e0699219149e0bdc15280d301462aac33c8ae3202e0c248d582eb150a21e457042f785ee15b4335878505490bde0699219149e0a9433c80d305ce28c4051915b208e46ac6548c351d42319c9d08cc90e0a4bf42bb876f118a230c45e88c70fe6467440d87d505ee14446eb83a507161394a248b432a5e099499d451182e2049427684e90346404c2328e1e8717375c1d284e52dee512217bd1ab199216f461a87050e4628a451681710a220a041da838b17e650a4190889311560e7427284e109c61964133826b04d25bdc3c68ba32892200417e8fe705ee17aa288cc352e8e2d0a1c5c5bd076a2fcc19088ab073a143c32c826722962e8c1b3c21b233d0a9615280d306ce31fc5188ae721162b2455d86a507150d9e0698a31054a061472142a586ce259c06982e701460a942888313018a0f642748de51e99144606982a501460d9c4b382e721165c5c5a683d912ce034c17380c50146414a152c36701a6144415282e721165c5c4b380a3134a059c27491490d7615aa288c0d312ce0d9c173908b2e2e2d340518511018a26925a6c4e924a215aa592c71f27950d9e0c283668a230ec44b3831306ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ce853856f03e50a2e37e892e83e7196c33d873116961db446288c3117a467443181f310361b9c14586f3251a584c9168bb30c0a3742379cb7b038e087c89a465baaaa0a3a227c1c72c262eca145cc3f2c262eb20f9cb4b03e60a2c5e0428f9892301c19c8bb685174fa438688bd10361cc44558daf0cb60e7461f41f38de62ff204fc6af013d024613186970b7a231446187f310d20abcad2828b051e5a24048844f09c607cc3c64bc1aaaa388c66b4ba18e0a1c345f54b9f846e46fa5cad4ab06c246da5c6c7052ced2e0697f977516592d8642387912ee92d36bba92ff16452cae1d8962c912701f489c85be8b9b4d04996932516550a360f8867b0d3612bc44989631f5a32e42e691cb196501fe06180c52672009c03f828c8d6f1adc1724b438e1a30225a0d209285231ba147c67f05de098c1474b37893e10e435d4b259ea638840c68f28880f1ad4203862f2ba118c639a8631044a523a113c2270c6237b23a2c7050e8916fe03e90bd0b7d29461c38d70930f1284abd464f8bfe193c1908be88b7f16fc8ad85bf130e01f251dd6a9190d28de35883b70d1e09b4b59930f29565b1415b4a2f860a28b688d932c930f11cc0ea91370af2477cab385b30b6a199433585550ab2134ca8c958114ca283c524893b0db245e412b873f07a646dc70483b692cf27fcb5489f69277022c507892c912f2e4cb548b90901b081c4064893895e258c36283e10c06181440fd6f719652036137957f03dd20061f089688fff15bc2d945bf8b7e01f23bec20f2395045e39a81168c9f17fcb4293650e1a2d922ffc67b224611742f4c8cf0f222e0a2dfc1d50af244dc2da85b31fea466c0db44e18cf615dc22584af22ce44ac23880b30fd50e5e5f29615172501f603e94a100fa456c051839715a601f45718ae115924bec33d8a310e0a5a9ca06888487330c048d896b3031252ac86f91b6872f46ac03e40a380fa456c05143678e2e589a051c07d18f2028a1b2d5bb06ca17a2157c5bf09c222aa068c8770d89028e03e82af014603446138c35181e15dc39892e9146246ac3829241038e230c34b8609136a21842f483650e8d034603e92fd055e028c9748a310e0a1da446288c3117a21048ce8863103646ac068877306ce32a46648c8f18ce16f445386a12c92180ca2484f516850d9e1b38577189e315cb538c6486cf0c9c38283672cc2319464689c32256200466043678e0a0e5c1cc8d190cb205c42b6866521ae2d048488b3681a31c143b488bd1036413c3828769117a206c462919d11860d9c068908b02e20c9cb0983992cc22e821b3d215172a5a9c5d042af80fa4bec51891ab055e43643b986f50bfe32a461a8bf318ce332464792fd27ae16f435088c5233a59246208367168517fe2ff8bcf17e22f742bb89b6855f46ac157864d0c9e30d45f988e71745193e34e8697174117fea7188c30c9e31942bb85fe8c9f2184304954c8bff230c43088c510c621046328c8d2256258c4e1954d16820f846608603233e468c96142af855e2f045e783e516c10abe8d58709063e0abc5ca8ba31742538c30485fe855f193c1578c348c9f1c24157966b038d0abe97e88e683eb26dc0e3407d80fa28d4327407d80fa2aac0fa8a6f15ce0abc6488a84855f1df403e864f0146390c1578a308efb01f49f381f580fa193c051877d12160ed418993dd070e07d23bec07d15c61df455547ad877a35623bec07d15ce19ec22e8a850c9e01f457396bb2cda4ff456f870b26c51c6637e875e8db73374b59464f80fa2b9c5698a990c9e1c343948abb21161a1c9fe8db51591193e0c2807d15761a1c0b88a990e1a242c55583211442193c82f8a6e8c9f01f454c870d15762aac19086870c9e390c518807d15ce2b4c394890b01461c4c4d78ae107761a7c1cc88211192235c3b7877d0ade475c9fe464f80fa2b9c5698a990e1a1ca4571901d0d325aec9fe940e8bd744ac42088c527d1079e95a898706260ec498a83cf07961bf40e6966503ce444c1c8450781ce1eb2174c45908ae0ba4019407d80fa048e0c281228717408c77f850b20510be6386975485ef4b14278930a83ef1a8c10f881f103a20348ce81f72b490a1e06d8e6523dd034e1848c41114e086c30192f12405034690a8b8c80fb0a1c06980d100fa1c6c4d48c271872028c18482af14620bdc2e1868d2cda193cafa8b012e7a541a17bc9a91872398491a88bd210244bc60e90a7160215bc76942afa5e62c9203ec0d317820c7c3868287184e30e406882af14620dec03e8c310d1a1c5c17c88c3100e2184b96833a80fb48d446188bd100e420403e912f07162c5a157c28701a20c240698bc10e1a1ac461c8c270e52028c51794b5038e30c434f8681281e0abc49d80db2caa1d8a143c0d316e2034405182871872454c4678791246a30c417b82f9946242149f142f78c6649d2143c0d316e230e46138729178238ac38686a725321a1c60741f592ce46420b9c6b1061252d2069c2f7064e32b406880d314621c14143830902e6331c38b8893118a230c45e88410fe6201c430881b03ea2fd4b368b4704ca4ef46359083072e1c640b88e5921161b6a0fac37b2a9a26e430181f1238505ce3828731064e16ec3409235118a230c45e88410fe6201c8ec88611156206c27084e30a0e2fd486e8173168e324c132977f2115) (ReplayFast.packedGroup 6 0xc844fc89fd0e1a224c2ba8587194619eca7188c510c61c4c0f38c9f23721cb41ee83b7166a099415c809119322e4c26a8c55139e02dcb79846d0982386a1eec28129c62314431867b13f227f42ba858718aa273c6e896f3117e182c30681bf037a0f7415f87ea83cf07cc44985871946048c61294e30e2623143f9857513fa079c1db8b3504ca0ae464c8c55139e135405b96891e3e11b470d8b9309830bac99c805c83cf07cc44985871946048ca7188bd1036231442085750cf6273c0f343dd8cf6239c5c94271824607cc61289fd112609c4651839718aa5dd446288bd0fe6206c1ee8b3504ca0ae484e934919310f760358399242a2e4a1cbc9ff13fa15d439a86ab0c5226b4a088c99166a09de15c92b684e3048c0f98c25064227e44fe870d112615d42c3867b29c6231446188bd118e21048ce886310361e4c62a89cf044e2cd40f38c9f23721cb4ad28dd10d92140c287860b0c1a16948a581bf037a50044be87ea844f099405b93b72dda11c20f3c06b0e6a232c61281e702e205fc1cb82fd04da4ee419941e798aa30942b6866508920f742358471242a0f840568b93188a0d8431391a2815709c41d88b2b0626079c4d983cb039a41c41c684c080ff1cd4ae588930b0e42ec0c2807f0c521c4c4049237135e0e3450487f080ff061413d87350b8a2e3c465827719ea089c174807f0cea4a5405586930dce310a3fec643230a2d523c6c8c5108246123c1cb57230a31ea373c6271bdd1ace2ba8a2e8c9f2d8432145db8772099c193976888c32f145b29215232a4cb20f9d4a103e50d262999008860f3754181426f8e3e1c1448341f383e609bc18383490246118432785db02460edc9e7908b02e21acc38486e7016e44ec60646e7813e3882359c123185a1c3434488a88bb7048c59d96a916291186137830711120d265f6870d167a1a240918c2f0642099481a4307860e09bc09183b72e7e224a183c26f03e6048c8458171060e2f246048b1104ca1a243828b4b08e90c1e09183b7060e422cabb817106921c247109247016e1abc091845300d62c84343832108ea0984133867516120c24732434998962d641328782860f048c44985870ee6176a137c6e7069207ccb5d889308a6423484593cf060e05c4510916f04c209bc2308bbf0d662e849184461a11605c43c6871f0e121ff4190846116fe1a1c23a47fd8e124f3c3fe478d985a317c9648b9a84df114c1838a2122de09bc7418171211a5aec18986af0e521e345a688110a6615f439486af0e0a235495190b9231216745b184a92ad520462be872916b61c1435388d50ee91e362be872908a60c1c510916f04c205c484696bb06261a3c35788110f19235629988d111aa21843c990e32dfa1672408c7090a6615f439492dd2546230c2ce88610952577c871478da5ba22f4840881b0eea1a9c9608b788dcf0d240f990bb2d761b9c5f68c61185e2e745d086870642099c81a46e7912642ecb5d806b22de422c0b886e704c21e0c29987090f1a0c849b6839c8f1b1c2460c9085261a230a3c1cc7d1686312c34393ac8c9f2facb548bbe8693423457f81f3211605c4b5d8349279e1e0c5f58bbf0d661c7c327478390221c7c3c18c2b0f5a2e623c1c78d16fe1e0c606478dad521c243c6481194ba30b43c18b9a8693224c8458171214e15bc1a48810969b2f1c3d68b66964f1c246fe4affa17607ccb5d85db9126422c0b885db17422fb465e8c2f173a19ec7f645db8bb61b9e5e48c0917b20f945b445db8aea4b7438688c3117a218440d85db0642584c14d8bb88bb71c34625829b8a6637f20f9c893053607ca03fd577267e01fa14dc5db08a60a6a0f9c1f30dce22264498587211605c40c2877311122c9c34c867b15fe2c345df86b3211d2c9e59c8b99192230aa57fc67b0aea1c345a688c50fe62c9c190845d08ea099457f4b27962a3034b448b6e91130d2444448ab8aea278a373c1f31126422c0c296bb0dce22ac5f48bbf0f062d7a455d08b030a05c4444c57510231ca44f18bc50f5a2d92373c1f311261b9c2ba870d25ba22f482596bb211606143fecc0d0f1b255c5b746e79126422c0b881852d760d22318c52f0ec10d262be87290aea1c3496e88eb117a420440d87750cb21a9c9608b7683e707cc44983490bb7048c1db86af08a6422c2ed84c91c2a2c9c0d4920a8bb7422c2298307150e24942ed90a6869318c431088930b0e036cadb8435069118c609183b7211655dc7109011045e02dc91645db8f1a12160d38403a83a40421a4cdd52a120c0a0f9d0bb2d76224c0f98c2f17da2e742ba8c610d0e0ce20f9c45303e60a6e14d8307809e015474b429b8d1e0c4c3579411090a114c5438925060d07ce85d90a72d760d24373908b030605fc0b8806b1126161c38981f31a0a0a6c65d833314ca0fbc858896908063dac9e38a0907a64e7472b429b8e26060c0bf84532d76341411885db0dfa1ff453283ef21624b0c4b4840305364f1c50484951cad176e68286910e26161c38085db293a282496184e50ebe395c85f8888869301ac39a908b080e1ad4ae588cb214e05fc44983330c6228241a4878da0523d4c2c885932046408427486f3aa3201ea1a4c4070e6a1ad4ae5908b02fe01ac46583330c6228242298f790e6a1ad4ae5840707a20d2444446e79382298c4c8881112dd)) (q (ReplayFast.packedGroup 6 0x2ce2057d1ab015e31e434d84b51f5a182461686c1231632c42ba860329c622f440d88c5108219ec90a8b9b21b21bd462f82272e1e200459d40af996e1a6c25a8fad0c3631e40e38a0b067e15d4470824729c622f440d88c310c2231443188410e1a37f490a853909c2316a055d2fb003d0246449857525f6321c99688c510c6321c8ad91ab190a320c3048dd1189901fe449801f00fe31e47b388c3118e1e4c43088c5117a1c348ad92fb01a646ac40d8863108215d42bd869b0cf612d476d92a70d925a8c45f85310a6a091c0df80ab05d6467442583f918820244247804b04361ec406382c90f360b7c4b240ab838e0cfc52a921509c231d2048d19d10960fe46208489091e1134a41407f803e07cc38688931ece230c4308c7900fe456c97d80d280ff224c97d91ab1ece230c430870d053619ec3608f67118a218c420857513ee314c32b8c9d1846089c6e886051666180c64b96f70662081c1f083ef08d62994b75401f83e6224c00f807f17b62fb42bf8575179a1a1c0488be9015642ec5df845d145e2d7c0598bea815715d40848b0c812301fc00f81f311262fb45ed86870aea02ac85d8091177d02ae2f58b0c80ff07cc4498575003e01fc055857b024e44bc4678791015e28bc5eb41278af62f6460487052e4902ae2ba8be512ea25e45e58be30e5215f434392d10e0a14cc98e88c3117a4a8c2ce85a110ae218484084bb096e06f48718749231209243c7836306d620c415783fd0a3501fe449857500fe02ac89788cf0f224adc0578bd1024e1a3444386332522480c6868b5d115a2f4a093c89300fe02ac89788cf0f2202bc2ba89e317a902be2ba932481572f64343807f0896264403588930aea02bc09380ab072e0c4c3478bc916d2486c3b682672bfa300a093c575162204263c69340815f2f64343807f0896224c25689910af615d42c38c0709aa1a6c3898ec30eda23840dd88c5118e0bac420884b10c61e4c863970f0c86505c2468edb0b3a02b41f08c0307ea031c301852f02121cd422389250ec101fe4498be517961a1c03f8bbd01231e149ed407f91260244360857d0e5225ec2ba80ab1616456434a86a70d3e01fc5ef40918aea278c5f0401f83e6024400f8123015e224c7b388bd2102049c51d8c1a815f224c7b38c89185e32fc4618807118a218c420857518c212b42258687230a11c42358b3d015a0f84057868f02522e7462281f106f626e2094c3211ece22f440d88c50aea1aa41339613228256d40c88cb31972202c31281f12e6d02be6448cbf197a3b6cad68603103d007e04881f3112615d438680af0e5215f44758f67118622f44309081225e1dd432c86a7003e0a6cad98c22803f1c347b388c310c2034c14d89f71722061c85d818519ea2ccc13d82e918a6007c0fd91310d1a325a069c29b14b902be0f988931ece230c4308091015e048c069857b0e1a0a6c7b388c70f2622f440d88c51096210462583210252584c1ce8bb904c2196418491af18fa031c7b8412998fa1a1c2b940af8e1a07cc449809101a615ec0578a5d0a664a3c63d40af83e6224c04885750e1a3d9c46288631186231c3c98123015e034c094857b100e0ecc34d867b096a3b6c95396a3117e2384218938714ce06ec0df82eb048e1fac6a383ce82535c2c7b340d38e1a3d9c461886105363292057cc4b189230942999304812302bc048812303e6224c7b388bd2102034c093c57f2191034e38695b3183502be0f98893024602bc04840b38db60e5a057c5750e1a23ac7b3857d117a42048c4912f0e1a56cc61082b9038d02460f98893012232240918c2f016632e42de86a1015e32f4386806b18c25dd48a188c5173a59241cb8b3c816715d450d8a190e6a02cc65e86ab0c5226b4a088cb304ee2cf2059c1f3191202be630869b096a3eb430194e3118a218c420857511c2091c33d8321142a2864225970f218e46141f0842b016602bc59e90b5051a32cc405960d07c6049c09482691171024609181f3112602440f382b904e20c843868575051e2e044628841109646743fe8c77165a3464069922c851f0c842bd870d0aea01ac1898397051e5dd497692b718ee2e24326865118e20fe460f84a9077212249888846872f0c4c35891b12d660624a5a8b94851f231442083210af61c341cb864f051e2e221cbc57518ee2ecc343970f22860f84443887a84e309c444942b98e261cd46868d631d7d0a3e35083f9118a22f4425919d1036229c62097030c060b3cb4086de83cf02440f988930246161c0f3828f076e0ae425a96e8851f09c42c3828f0573136c3278c7a851f0a04a7188c3100e0ecc4638793117a206c462884b108212d42ba857b0cf622fc0df869b1f5a2384123870d254e14d4298828f057e1fac026864b13b50a3e190857b0aea0a3c3218573089d0a3e916897d171109c60e3864f1831079e048870d112615d439a827103ce2d5c97b88c510821e0a0f3c71303cd09c60f9809102461cd403588cb0e26224c2bd85750b0e13540f38a631c6231ec3439775118a210486380ad04e20bf413693b9234a0ccc532811d1c0909c63438575051d079e2bd870d0d3612d495393211f59024638681f3112615d40918c2513fa02441cb8271166a1a2497b82b903ce05cc64c427180d63154343839903cf309419c8b92812309c409181f3184a) (q (ReplayFast.packedGroup 6 0xf4767429f85fa113c508427b9ea640a42c990208423374ca098df4840f10d421d85250dea40b2003c207003e001c248420784f6081c1e2848504f6081c10883c50eae04a2108c27b040e0f140e680592e5204dc0dc802d0ef6084214bd03f2076163c81c421180b2193a103c01f04f6001c1e682070422061400f800704f6081c1e6821124fa448490483b724fa0f34ac0801f1d4a09ec003915705fa0c441d8829f052e0a9c715817f030641542b28675061a04fc50885451cae25b426a849514864c6487d839d05890c3618681b70bd614b42a28e6a85cb10d472b4211934a51540da4207879a3a948ab850100b25dbc0db81b3017e50a487785270a52081c0438085028a1cf472b90cf14622ebc92b88f103921f643ee87a110ba0b941d88b512c520ecc20a910304220e5c7a1853b20ed0b962c183b708ee0bf46f9428b832e3b5a13dc01f1d4a1b9c0c2801f07a2075437381a704f6146c2fa800722ae074482390a723020cc47dd906c84f71b9c0c283d10dce06a40d381d5000e007c8ab83cb0a360edc13d96bb04da0b9434a82df04361adc270805d0a060ff429780090a8a139c4e285e314ba136c326876084f70f2c1db856f07a21b9c0d481a703aa001c00f91570a3607440dd817f208e14b42739181003e002452e852f076e393413d870908da0cc49078ef524220a2a236c46d0b491b9e9398a4f0dcd1d86176927919291b9e00f83d103aa001c8ab851b03a2422c82384d50662432a361c58f0d8641da36dc6bf1fc1146e1e881cd026e008c52786db003e0f440e6813702165ca402c85010a360edc7108fd51e523bfc7f980eb032a0124122814b204e04f427484f10f92408ca3690148a371b6c00f83d12e521b9c28d470fa5e23112373c26d00b215b41d4866b236e5134b26451b87a25ca402c81d10a35111e02e84468db70f440e68137004e531a350d5311cad1a4e1188233010a3dea0ccceb91e8e06647f2464b9e321ea472a461baa321662296c527089a14a427e86fd0e7a33e425d86911019126eb6489a4800f192c00381a7079a0f441898185076d100e58f8b0710f22d4a1bbc6df0db21abc26b41e980aa07440e689fb141210d436f40078c96007c003942903d2015421b83770bd6283a1bbc00703d210dc00f80550c960f441e58a092c7e048c0bf9055076e1a3c4968377214e559c20a43778d1e1474273892f0e0107a60f4801f0c96001ca1485eb0a8a0c5c735852d269a0f1420141e9803e192c003942922ae0f443fc83cb20e207440d486a12c7e061400f8501076e28dc0f48fc50c36295c2b28e9709ae0ddc1768e670747225c5b642199cce3f647d382cf1ce1001e325801f0a4e001c7ba821903a206a42938055089a13f429483db08661cf450785030d261b6c9d3421980aa0f441848df3080a283a003c52700aa5ca408d83d1079a06dcbb78309062637ccac38529076e1abcb4f849b08161bf41d195eb000e00cc346821903dd1b6e31a940a8c9f3fcc77f836d1f7107a6347864f2a3207a2281c5030be9192e36d830906322ea436d83132b26192c1e28319061204a402c851a8c971b6c18995930c9606ba36dc3d103aa074432b46bf9fbe39c47ed8dff1e41199e33391e28a1f1aac28792e28d431cdc2a3852b0ec6015451546938d5e484436e46578ada422c328d2512ca25a52327c64f0db907a634781e88c9f1b7c35596468c9b14748d3464b80b226921f6d713134907a60f48dcd125a08ca0f4c1e92bc1090e12183ec8c5f381c27b96af0a4d186e2ba8e2a8c1709146ed45f5889a13ea2f5c5491ee9170602c8e7e8ae74154b9e84b28aa711946b7455180b213a4a1892690a4d146e845856d14c206e2287c73d0bf2572c3168a088a07138422684fc85370b1c14d44e189ca20a2260c56d20aa505204ec7870139089e728935e8157089c05544bb80aa0f6c53244b7a6f6135a247c5270a521cf420a417d82fa213a236c86f0f221daa235c7370a52016438744618cde5052227c40508121afa226c6f50a51111e13683fd056d081e07d81ad040e149a1ccc0fb040d0e5e1cc839720ce10ac8244293852617d43fb4399885a0e621fed30f220a0b7a1eec233046200a404080dc876700c40168415010e04da103c497040d0e765ba82b68733109c2179050872f10a4218904c86c700e401e8eca8693154c2a8808a867f18bc7a8428f9fde0a3c77e4331a3660a34b548e7a857301cc038839085370b2c72e428f86da3eda146d38d252509ee2308a5c84ef5aacae04271885a13aa113c5910b1e3d2a103c43509b907ce7cf8e6883cf3aec79181911c2d04a60948f28830f05749e14129a4c23b02093c4352a110426a158b8e81a715f45818278816b02d462684b9190902d625a9332815f0994ad840918af612d4b51407f89aa407a00fc1f31126007c03f809117b615d405740b38c1259dc8938eda815f46ac5f3915b25f62fa45f584b5136e2f32048c07f003e224c04891ab25f602bc2bd915b14ba1c14299928f17a902be2bd85750cf602d460093db17ae49fc46240aba03e166c7a7409183e6224c2ba807f003e46ac5ef915b25f62f841a48be280ff007c0f9807f0122224c05580af22b646ac65a8f671186218440388c51082297463c8c2b0aea0decaa689b90b82180c0f88caf18ba0cc42568687044e) (ReplayFast.packedGroup 6 0x34a200fc78702ca5e8c3c3801f1a0e517437d86f70eb646b4035805b0396016ca2e86fb0ce2198c37b875b235a0adc1a786710dfe0c3a0e5c84d007a366469a855119e6357c6bd8d6d08520a240258d1680b74d7c013838724b5007e3c3801f291a072c035805b21d621341f081cb00d607e202dc83b21d6242a00fc06b0396007c875805b109a0f840fccd931575016e875884d07c2007c1d6878728ba072c03585c3069e1fa454c8abb15be242402d853d1ac207e411b401f8f0e366c37b86fb0eb619a4331834f003e140a15ec84d07c21bec2e186f704aa0d344f741cbaf26072c1c784a900d61bec2e186630b8a1bdc3ad8d2f0c0646b412e9263243a134c52494f3003a2444bd5890311fa23ec3968c8107f2112c3bf41cb8dee1bec0e5875e846f213401e879723c247246a68d33057a33aa0e5c5d5075a161c1c3945d0e82213401e85c50b92016402d853d288214b40e58d4f1a7a2e7c69f41cb80d61d04426803d039647843ee885d23ca359c11b8d7485770aec42683e10b86364c6af8abd152607ec53545519a8a055c6cc453d9a5a1542260c04d008e34221d6c84d084e10a46d5430f875a0eda17dca47083a01ac3a08dbb1b4e347c29e8d3080d717d400386ff00d642b433786cc80d719bc03586cd0be901ae03585f5078a1bec37f85c30b8a1bdc1e180070eba13044c3406b8bea01ac17d830f09d2354a17dc5f500d6059c2a3830f0cb604cc0a182fa890b1e5c3f183ea85f701ac2fa830f0cb60d3c24285c50b8e17ac2a38b1b278a016c42685fb09d21b4420f8355066a1d0437d85c3240a46b452686c105f62ec464d9797033633c2368cd4919ee066c6d142fb909a00f43cc8817070235e46ae82fa862b46b43ae406b861e33f42fd8669249601ac2fa85eb0a8e19bc37b80a315ca15f42bf804f062a277a187c5f50bd617ec22095311b6e36942ae830e8bf7001c2fd86fb0dee4a922fdc5f50cde17ec366c4e90acd196e2748cfa8c9b095cabd45fb8bea1d6433486ff0b86198c2e2800709420d74abd935b0db9140e0b285fb2f3e140a2fdc10128be20fa2fac6fb0e2a001a2f9c57d0afe277a2f5c5570af2338a2eac84d07c21d922a8cd4f029a3482296c04b0092348a28dc6690cc61b74281d7610181138603a806f09bd13661899592898f41c42b144c18cd21bfc33183c306ba48a436c449b80ea01ccbc24485890a350c0a58d20890b05240aa8d2688db4df47c2822a88d701748f7444f9c523e341448fd8888f3c3c81d836b200106367958f59031a38a220ad33d1ca502ce38280b287671b34368439da6fa3e1494343918e363bea1c6c15502b23d121bbc1e51f0a09fa188c3b5000d060637e81808323378c77081911d390b460148021004e09cc63942b9a04e408c2ca90208563021c04483908537114c9a8416f8be61902094c54902dd027604080852781008e0048678803f009c92d809c800f007c0948007004607441c68e7f0a26220421c801c8253007c003802302d20e4412a824f04ba022415c8129214e159cab38569187a19ac0d386fd0bf504a6091812883e70a6c0f94129800e008c0b4839104aa093c12e82b129e202241e383c3003e455c1689011045e57d4b4882df0aa206a409442b180460a7e07e9046841752ac9104023803e008c2a380070046007c95e8543053e01641d9820b035a2692105c3b3004606d45a0829f079e0ecc011801f028254cc02c80510ade139c10583a1076d0a7e011829f1c5e2d0214fc1b7004613a424d8eb51c5e008c274856f063a082e00f80230012455c1d88007004605b49bc8391049e0954105831122421c3c14f4023800e007c15885b706ee1cdc1c695d700a231a426380232b8a10d4292429f8cb60efc20a4023853e007c15885b70b660ddc003838d2bae0f3c02884c729ea31a40d681410e6e15bc25490ed22ae008c8908d03073a1d5448787010246180c1db84471a2a24bc73386770d2210544c686c5113e1e449f444158cb60eec5bb43fda8e644f4440439d803e144c1bbc007053e43b4011839d06ee0a7c75a82b1035a007c2db8527092e10d4050807901f613640918a3686ef048c00381b727620a7c00f813f072209641e78255046a0224b4782b9056216dc41f858721da008c28083b705020c4426c84771b8648e46818e670b060bd440188668623537cb1242b1853e007c15881ad1c4a0a7c00390ed00464824091801f00460a7c00390ed056201ec1db81ad0a4e455c8908d651cae1f042b2852d031238aa158c29f030a001c18883c1003e008c14f90ed056238940a0838d0e6e0edc45988cb0a261c4ca398f6f0baa24ba188c29f000e008c18842b1800e007cb47829f21da455c01181b7027e4ec41c8808904ba09641e782df05623e2c1bb868f063b048c1db42b19cae379c36f8ba319a20efc890429f8046269402c81b28403395c10040238046089c2db4023a9565c4c09180232a3206d2011c3b3003e11ac1d98007071e007c39b9157004615bc0da8e2500a25dcc2b28525053e0ac439b852502e2395c8ab85130e2651cc46591a5097629ec89e831d2e7a42ac3a9429fac5a0f3c14f8c628767001cb479046844f54641134023800e0164876925b0362008c07a84c0873b0f0403d4331847a4332188d0ed00f50c367168f5a858b163c7ff42a78072)))) (q (q (ReplayFast.packedGroup 6 0x3f2a496c54306a515562ac8555141d247e2748598882b10543d2490f80a23ea21a2cd8d0e2217844b495cf068a48aa484d15700f900d61068034920f1cdc38048fd8d2e1412356ce090ad901fe356807e91f717ac03f45b18af216c2356c1d522b6317433c888880ff315c55c8575000e01fc4838c610d5a456c97d91ab0ed6317462f8c5b118a19ec34b90090c12218c2c786c480ff2ae40038a35181a315c4848171211623f459183b511f6456c03f48fd8d1224240b8908b189a2ae40038a35181a315c2ba9341118a218c47e88fb91f6318247ecc5722b6317497d91ab11fa5c22484cab9000e28d4606890916461a24132890718c21ab4193847492132ae40038a35181a315c2ba83b5204a3c9c2b289090312456c5bf90b918c1242655c8007076a28d46068c570aea31749f488bd103601fcb5d839f16fd01fe05a807e8d5b1c143858c5f18b21ab497449079572315c0038a35120d23f647e8c5e920f23ec60646ad93921ab433c8c5c91fb182462d48fb8e560eec1938ab90aea23e6a9d904b2231136e8c484da91331cdc3a5436586ca2a3c53e88992b651ffe1a5805886cb4bec546915b22ae46ac3ff8a85150614cc545889915120d9493d856f214e2a02478c57924751ffe3ff88f115051ffe28081d511f22a3c97d915b23562a3454583650cf21ffa47cc1d514fa5aa48698a8c91e329f48ab8a8f03aa5aa454688e18a9a0d4a426c387109923763869335213d170e2e18add0e462bea46ac27320e52336073847f0021232e0a6810d270122fe2a5854f141d199e382926e85c7199c17148b3888a1aec70a44a38d5e128a454c7050c0649ba44bc6d1151e0ee455a489182e24eda444d1570b6e4914a50970d060621aca87911f036521ee301860919d11b7636e8aa48de71bcc7b0486b8142543a1b2ca8b15060d94544484faaba2272426c3132f2120ee225884122d1207e39b88178e361d7c40ac3430e0120462de826711990b461d783ce803f007c16843b3803e0eca406c01f1b590e4600f8390830f007c0c3480b803e3daa404c01f2e79200e00f91509003007c91147fd803e56523fcc01f27850a7600f829c8fe3007c75e47eb803e410a14ac01f05291f0600f8fc68f7f007c6ce47a9803e294a3c6c01f11b91e1e00f95fe8f07007c61b4781803e2d12054c01f0151062600f81888eff007c9194499803e12623bdc01f29290d1600f83448ecb007ca12453f803e14fa3b0c01f28791d5e00f931a8eab007c9e44753803e4f1a3a5c01f1195047600f811c8ceb007c33a4701803e1c02396c67b2de11c6609f8135070a3dd2387c383070a292237fc0f31bb11bee38d82091c011bde33d86e78d0e2b0236ed6a915851b5e13881c68da30eec74446718dc659da337c6b12dfd19a622b856c8cc70ebc4c4465ba5624c92326d6a9182912f62e2879c84e31c14b3b88c310c22314431867b201226d44db95972b76012c11c84bd04e117ee96f8a7e86cb1c14b3b88c310c21a5c3048365136909c60ac82708beb007c0b292831ed517ae2c388928bab0eec55945c98d2e59122e3c1710f591716bc19661038d170e38f97488aa31a643528acc8a7b1be438c452d8afa47da28dd40b0dbd0bee04482fa857b119c15e42078882081a281c0ad282508de043823689830afc650449b8e623772066c04701990eb60ac881486b3142c47c4315878a0d62187c0e712b90bee0398d82857b03b44ea42bb883a0f9a0e7c1d5039d0ade9788980850705546b5423781121e020fcc57121a905a6344908e80d715e43a5405b9c8228c200fd7ad003e1bec82a807500b601ac2d48c472725016e82a857900b501ae82a97ab003e126c02a805300a217146dd8d3114b63e0c6d3405b803e126c02a805300a21bec2e185c5188e48644358a131406281c50686071b72355201fc107088228e200fd7ad003e05a401f84e900d61bfc2e1805b215a07e200fc01f007e014c03586690ce20f148a791f511d107e644897b482d31bdc37d875f00b7365400f403f83f2007c11b816b02d2016c37d86f7007e0f2a11bd79302d3007c0fc810502d211044924169803e05a40fc8105107e46320fcc1f9003e1bec37b8237050625843ae428380b607e41e58237803e0f1c3ac86690cc61b5c035884d07c2170cbd88aeb070e27d414141f98dee1bec3af801f078e1bec37b875b003e342c02d806b070e27d415d86fb003e0e1c37b875b0cde146c01394311cde0bea02dc66f0ace08dc15b805b0882007c0b5810501161bec37b83c50eba095c0fc405b8df61bdc02d82370eb9016e15b801f0eb2258402d97ad03f313a40fc42b7af4e007a11bc3c3003f007c6cd41cb8882169c9ce405b8df619a42e186630b8a1bdc36e864d0eb9007e00f97ac808319e4560401f803e13a437d86f70396010418a81cb07a101060e586fb0dee1d7400f81cb088a08dc02d82bd2e5e007c37d86f70aba010415b42bd803e072c0fc82378cd2170c33185c526b6095c36e957a80b701ac0e5801f046e17142e385471636016c4268d571b6635a468f8d3b1b22090448f947a856f21346ab8db31b7e344c680842708ca547a11bc1cb03f301ac3a086fb0dfe1bdc6c58d1f1b225dac3df41cb8b8a171c00f854716361d6415e806b109a0f842e18d0714b60a0c574401f803e5e4a02dc4c1228a) (q (ReplayFast.packedGroup 6 0x5240ab814f1de63f8ca528eb885f7006c044811b1b4a3f4c00d851b0bde3d1c04080890236137c23b825504ba47fc7ed842b1f0200ec0408089010a28047d3804b1fd608d408d86c10d5e34e4a7282fb26723c84738934f0f62209441a879b2902188c0a481571fbe1d047798fa51fc5146e08d8ec91a361abc4c8442b9fd6046c217842b084a3f847ed8fdf1d92346c1ed851a84433d1c1978ec5291a3f5200dcfd30bde3d1c70980e904aa3e0401d8081011202145008fa703ba012c12e8feb046a3f6400d8e710f963bcc0d68fe91e423b1404787d11fc61fb43e9814f1d7213b47ed82210f461f342748fe527461afa3f6c42f085610947f08fdb1fbe125c1ed851f29611f4e0748fa7009645fa3e8c157086216448f047cb810202240428a011f4e0dbc7ec42219c26023c074949b09d23f9200dc0e91f4e012c7f5808d059e521c3d887ed04420dbc2f291f11de6006c7f181572d6d17be1e18fd48587000473940619fc613a475c400182ba00042f78fe1020a069c0d58e711fd23ae4790810f0f960b0c0498fd90d7e1f443e987bb0f6604b40308151290e26247e942c38236007c16147cb9d721074220843b086a3f8c7ed8fdf02a60f5c243850907f620cc3dc812f825a04bc36dc335000d1afe0ba8f208bdf000475c8fd507863f4c0a88fd9034e3c8401c815d00a207440d58fe900ae39c49548483269e1ec446d8feb0bde09441b48fa68bdf022c8c189fb088a1afc7ef85091fc5000600087ff0bde0f2a000c5ef1fa6069c08c87cb1fca13a4a1884f11fc63f6c0ac81ab1fd210a47388fdb007a13cc7e983cb076a0d5416a943f0a0214fc7ef86db090e0004a9880e11c251f2e0d3862f8ade15a22f7c05902bf0d3c7ea411b8af2046c7a3885b02bd046e2bc811b1de616b60d385688b53507c065458388863c1a1acc24921990bee07480e31c264ce4738419d8fa205d20bdcaf71fbd04e61bf81c48237046c2bc82fa8237161c08d8fe102723c8408a817b0b523fa47f1850b085a47aa0bdcfe502723c8408a811b1fc2161c7f481c11c2606740bd82d98a02224a0cecfe1090607120bdc11529ae219443387c70f6604f4030934f038904e608d8fe1035239c416c8fe502f63ae40a3810d033a04e20bdc2d902f63f6c08d84ed0b5d0b660bd8fdb02363f842c385a909e23fa47f18eb90a1610b49fd417b8352046c7f082d902f6109c2c38e712552528a16cc1a91ce2120c7f4419d833a4dd4a6c417b88ca04e208dc5870b5a16ac7f48fe31fca0534285811b1fb610a45fd8f2123d6004c4168469027358fc709411b9fd216b47f1850b0b563f9408d8eb905b23c84b1f8e13033a232a08dc98d07b604e408d97bd23ce1cf48bb411b9fd216b47f1850b029a16ac09c85871ce2046c79081150126018c9b587c50f96001c3e788231faa1c6c0bd858306960e4c23b862f0b7d046e4c6810502c644a411a83db00aa16ac7f285ad1fc63fa408d97292c7e384c01b80e106b210c47f593af19b6501c2f780a900662904495498d9fd216b47f1850b029a161c7ef8423261239c48f5853b090e004cbca8858931328047d342fb9e8e047c2b441c5a95639c20e0ce0f032a023c23393670175057e790811f9fca262408f412b8ea21c0208fd1c5023e3ae4a4681bb079d047e0dd8199238a07040e289c50b6a3fa44c6812b1de6047c0af81ad26ee3f648ab89db2d1e2a8c17d86d0825707040cc946b025526360a78125038a47140e081991fca1c6c4e4815f1de64dbc09585150f723f7c3ed898d1ce2125c88449c98e3614044e449c5953201f438d8501138a3ae44e4d36f1de614847ec80a70e0127160b6811b10fa42a4a6d84ed00d254bc8ff8ade838b07048e281991fca06ec7f18597038a3bcc7f485b30a162a6403e88cb0e363ae485490a70c5d07167f28fe30b2e07040cc81bb13923f6428081c50e36029c29f8fdf08463f947f18597033206b473880e31c8907162d98a98838347140cc8fe503760cd48768eb9029e07047f18597038a1f7442e89c90a0213e427d87170a76108c67c8fde838307040718e71035a27120e0c9d90a02471419a90ed1d72053c01c819903821f643ef87c30f4a3bcc28f8fdf0a8e276c11a825d219a3faa4edcf73238927668e2815f138b271477949d581e2038c7f080191ce127168e2816d066a43b47ec836f1f4e271406f80f1140211047f049c59d72053c0cc81c1138a1f6a4e4c5b300f927163dc938293732cfc53c49afaa661c020cccfe51faa063c79081bb033252347e989af1ce2038c02b81550236001c38d834b06aa3e0416a803b13723bcc0ad8fe90b1a07243ee879b060614fc3ab8fdf2a66108c7f149b9837606647f2818f1e423f54a46813926a526be0d68e72935b043ca3c499182021e023d4c7a90d1a54da00fd35f2a6236dc6d2868f003d26362c68f3a931316347f4498789922cda49cc9391c911b5611d823d200d1a7671e8df50b2238da068c69d0c1203449aa454d8daa16e21c7c54d0e6e2624bd48763071e1b7c26884d312490e3e2a689890ec6096439b97a9071e15e45248986931315e42a6863d0c7e27642d98a451c49261e3b183c70b7126062a38aae92f7166c4bcc0f1085a25d6a22853a92d3119c0bc4965a1be078c88395d083971d940e5495d888a5c54045492f843e) (ReplayFast.packedGroup 6 0x1a25fc69925e912562be877104f2136a240d075176a418223cd0c30ee910ae02980510c9d0fa61b68ff2816740e423f903281231c14b3b88c70f26024450680b313bd02462998091201227b21d0c571136d0e3602a8053009e27044b7887f13fe0ee472f8fbd08fe3efa197c053009e58aa160c94320ad01c69398071030a23d2038d27302e20cbc491807112261a640278a712cce434447688e511d20ed41604071a4e6048c0b888f5065e248c1ca890b071a244434f807100ea599c86888e509fe23a21cac1d52b010e36197892300aa014cb468d0d0d5618043018bab1236255437e87051206438c45795f32102454c1b2437fa68e438a197c32f22b6244a197d2fb12363b34488869700a6013c19788e905be0bac282432fa5f6246c76689110c1201cc36080750c92014c10f8fcc85f71a2422e836485ab47a43b642cd8d365bd215dd39709f613e4292871719f109de397885484e71c7ca02879c84ab21e457942218e02070419595bc823f047c96241c5ae161daa0e0c71b14821c020ccd70b27b5047638d8273023a23520c5c0950ead047608e91d482f70ed427a92c524a60e0c84941798d0e1a942b8857f2486231445e8841109642048638f7122ba1dd43d782cd0dd658c20bbc0071541057e293844d2d6213da09cc8bf0a9e152c37096950b4e159a08fc3ef11a9046e3268c7a818f151c40f40bba35647ec13b40b98a8e19e2033c18f239d012e37a84f6808f346c3578da480274efc9a740018236011c73880671fc235940008fe300263bcc7f4850b00363d1c2c8804b1c2603a408d8fdf0a4e108c0518e4480cf00040638fe28097011c0e2400180363d1c033800100963f82000c013008e39c4000801902da4d4a033c0471ce200040338fe1003205b4009935280cf006c7a380131de605240238e71000203c40338eb91fd23f641b58fd302da02e43d287c30fb2070c19780f5027205ea05cc0131de6019c75c801b1e8e03c40a4811b0a02028c6ad40679fd2006c7a380671e4213a408f406782ce006c7a380131de605240338e1302f211942768fda80cf004c77980471ce2006c7a3800101ea464c57b843d1fbe3f6c28a94a9094a43a2009c0471ce2006c7a380011fd202e475c815b0176275400c8fe10b2613a47f2801301ea464c57b841d087a3f7c7ed847d07ae118c25f885110560aea009c0471ce23fa40d68f21003602e475c80bb1e8e056c00080191fc2164c2748fe513aa3f647098ec512d2119c0e080670d0a004c3d387a30f5613b441587cd10723f6c0bb84bf07d20e542408479228102ee7f180bb1fc2031e7f4801b1e8e164408d815700fa14044bd40bb8176011c7388fe900363d1c2c880b91d72056c0d6804f000203ec045841d086a3f7c2848e4528c63b1205dc0471ce2006c05d8f468173011c738801b1e8e02e405dc0f101d209547f040b98172011c73881ad1e42006c7a3818b223902e600d8f47008e39c40d691011e41011e05d850100363d1c0af8f210172047c2748eb9008e038c7f480c726963bca063c0b9017614040af8f2100363d1c08f84e91d72011c071851f09ca3f7c7ed8487083e00443ef911c81773fa408d807d02be3c8405c801b1e8e047c2748eb9008e164c7f095191c2602ec23b84870af615fc7ef8add23560ab205dc08d029e43fa05ccfe900363d1c7f18157008e046c2c88f3b0fba217405c842d018d02e600d8f47008e3f8c0ab85911e761f7442e87db23921f648e9815f1e42047c2b780e3023636247f095191c26023405d80b91afe52dc34582630d52210c21480c78a76140403e404782be3c8400d8f4701c6011c08d8199000e3fa40638fe302ae1644051850105f63f84a8c832f04423f4c7ea84f103920d547ed87df05aa51b217dc59102ae10b429d885d2885031e0af8f2105f63bcc7f48fd900a2001c38d801b1e8e0664063811b09d20cbca8c8fd51fc2164c24180a30a42455c7e883a11a210bee003871b00363d1c0cc815f1e42038c08d8dcf1fa60884a8c8fe105f63f8c2748eb91faa0d0c7f4837f0b261c047ef851d01450bee0af8f2100363d1c6e78fd3044254647f0814901c6046c2cd842d014614044ba415f818e006c0b881b102be12540b8801b1e8e038c2b48fe90232056c00d8f4709d213c47f18fdb0286164421485011c89057e24a801b1e8e038c023811b03320bec0af842b09d213c47c08fd301463f8c1c68fdb00760904280842909d5146e1a58700892b006c7a38eb902e2476c071911d1d72006c0b891db021e024c6a8415f82be001a215c01b1e8e13a46958fe885f705c400d8f47000e3c941aa8fd48587001c1b2401b8bde006a12ad4631c25006e1618fd28003006c1bc83d11fb20004779836b003503162808085800e0cd420a40619b6e369424a87808097164c7f4401b9fa617bc7a3801b05f603147ef8fe101e2097421582551f0200ec0408089010a28047d3804b046a046c0308fe50332451c8f08157029e3f8c75c84ed09de3f6c8ff85e12341018611a808126e63c8428d8157029e018228dc0f10076012c3c791d3290a0712062cfd30bde3d1c17d8fe101e2097400d842b04aa3e0401d8081011202145008fa7009608d428d917d0f2e1f7c3f3862326e63c8406284f11b1d03167f58f811fb607fc14080c48c473f940cc93368a37))) (q (ReplayFast.packedGroup 6 0x1c8c29988c31036215c28c85170af62b44ba38a792d7617b228cc1710e0a1dbc45e8185156a1c8c2998667118621843a48249118e1e4c40d8857124224741fa84250a3215ec56886210bdb0e7c1b245198a661c8c2d0851925b21672171d08b158a04e4568407f8bd22b7403f915b15b101fe03f8ad30bd22b7433c85ec80ff187c56d85e915ba528456384b505c601fa30fc67b0bd22b7433c8aa90c3e0d9497488e7152d187e86d8adc8bd32aa447d85e91a1e2b522f4c68707de2b6455485e90c664e922f4c68d08ba480c1b243ef8d322aa41f7811d2cce29b21f7ca9714e22aa208ed2b511f60ed433d8aa90e361a645ff978315b6234c467838710c61e4408e8ad512524adc569856f0aae559c27b8a7b0ec50476962820f27e60fbc9f5811c899f5e0c0918aa8874315c413784b90cfa1a64436889d0b3a168c36486c50862055c077824724190c2e97d8ad9096a2b6c171d1ab07422b5a15dc15f00b20aea136c30104da589200bc01728d10b0e0dc81b301ee03720c5c18b15210b0604a890681ab152c26780d5061643dc17141e5895a190c835859c82731c14299857b251d006e1b2801b0d2a2dc409c8b6f0af615f40f2401b85861a545b8857500361c1409c8b6f0a661c8c2ce84a90582230c45e885710c242043a490e30bd22dcc3088b7722b62dec3ba87792e9a0dac22992d32ea117a64a8869516e215d400d82c302722dbc299859d0e0a168416088c310c2438c21781bd037e2534391874904921e6440288bd2102172c2f48b7b29422db4953915b16ed17a62f491890c3d0b0634a8b710582006a161c69516e215d400d8705058604e45b7887110de21843c890e3256e4bdc30187c116e51b5e2ba92ae8d2b04e42c385be83cb1ebc5bd413996d607945b8801b02722ddc9688571097222f44db9081038e33b45b68e3323562dea0f2c01b02722ddc280894d0b0e15e434a8b6b06ca1cf42bb86d6827307945b8801b1f422dec38f8b6b0d0e07541b2857706a614bc45481388f8313d457e41e583ca3e845bd47afa9422db20f2c01b03ca233c3c882c1a5a22daa0f2c01b1c662db4357908b08a633b485381c70ade2a1c0c1817f06ca001c3b38b730d1a19d438d811f04fe079437d91c309ca1c6431a401b96f24bec5bd801b16de151c16088bd21020d943d78007229a11540e342c185822ddc00d8b6f16f21f048558b728f832de400d8b6f0e6e4adc2b786948583006c5b78b790e6e1f345b892fb16f6151c3a58365000e2e0c356832b117a060c84082c10f8242da34ac56706ca14b4003401b86ca001c38d8b7925f62dec3e68b710afa1ca42ba85e916ee1f2c45e9081231244bc3ba81c716da1a5439a908b0306006a3e5d341256e1f2a2f4c5e904f11f362c385bf16f2075447047cb96e6261457e47c18afe2db23d7c7370a8e1c5400386d08f475c7c166479d83aa22223cbc7370443144c3898ea50bea253a00dc01b0441047e00d811e8383006c0e0411d8036047209cc01b02711e0600d895c8aab006c2aa46ad80361ab2387c01b0e1d00fe00d803e8ed7006c84b4573803615ca19fc01b067d05f600d817c8693006c1a446f580363a0a375c01b16311b8600d8a088d7f006c49d451180361442354c01b16011a7e00d8c3c8c6b006c31a469780364eaa345c01b12bd1a1600d8a588713006c1c4465d803622da327c01b2161193600d90988c93006c3e041d78036075a311c01b1455180600d89e88be7006c32e45ef8036275a208c01b0821169e00d89f28b37006c4b0454f803620fa2a5c01b133914b600d8e088a1f006c67f45058036274a259c01b096513e600d8cd289c3006c66244558036279a0e7c01b039d10ae00d8a64840b006c10243c78036292a1cac01b14910e3600d8a4086df006c519432f8036460a160c01b143d07f600d8a168123006c508408b803625c203ac01b111901ce00d8a0e80e3006c22a406f8036281202ac01b21f100ce00d803280a7006c045405180362492027ceeb1e92164c0278eed1dee0da4781404f809e3f041b58fae809f0db41b78ff6804b16440fe40218e361d2c1a584fc80370094449801b00a63b3402780550042127c01280710aea024402892fb1425014602780550042127c0388575004a3b3404880510af601ba028c0250cf2013c02a8021093e0144037d2fb13ed01460108055009e014425a82c11271014e00d804f00aa008424f802500e2014c4ef88ab13fd014e01084f88037013c02a8021093e006c17689f0804b01c40038021009e015424f890f146a445449f899905da259a010c39509c2006e1ca958122b601c4029804f000e006c51e88930a1e289c395869f004228c438296a913524e1419483af257e256cbab89368043006c49f8892803701c40379581000e456c02a8021004a01440398075078e0ebc1da83c5065e43842a5801b1a1a39fc2a784d7071a304c28282132805006e0389581000e0f1c1e1832f078a0ebc8ad8053009e0144296801b1f8a399c4f596a912dd0f1eac0915b00a6013c2cd842b078e0b7c00d92731cce25bc4b596a9030a254a296c9c1133226f4487852d1341166e038800700a601441c3864e8a9f456c029894912662504493857d125d152e02a804f0a131abc22984a68a0b01c42f980a289f3015402782ec89d715943b244db946a) (q (ReplayFast.packedGroup 6 0x29bc0f2966d15bd079605d8ae315ce048c5559783119e1e4491a405b82462aac57381d900fa016c868873702e21ab20ecc123155602ec571867b03b20d940bd845d15cd05ee03e873b02f507660ec8a990e1a048c55595b315cd076691f807c82f702ec57188c1004a2aea08ec71b2c4e082430040bb8176456c57340bb8176048c02d40bb80fa1d044418095a1564bbc2e08eb080df1cd43149236804b076436080b9004a01bc34d867d0176025408e817b02ee1c340bc8a310922170ca07417b8176009404a8a77256a076405d8025012a29dc48c891500de145c0f2872b02f628c20f2c579004a2acc2b4856702e2199486890d706c90476012839f226e05c40c285d51c062aca04ac0250176246448a81d900de1a6c28b811d0e360254380871d02f628c42bc8569030a599c559417b8d3615fc14293d90741047605d81d90d820094037851702ee427c46288bd210244bc56d849109aa28c41cf8db10ae21e6205dc06f03b2047405d869b0cfa1b04091830b1c8104762bf857104dd02ee08e81d9004a01bc34d8517017605ec09187050cfa5aa40e386092de2228444e96612ab902560538169012905ee38d83350e7a4c0c424818b014e05a459f40bb83b202ec37888ce817701bc1828e33225e02ec569411d83b20094037851703ca1c6c34d867d0d825b84842905b014e23142c0870110c6047439e872d02f620ba0f2c1d900de1a6c33e86c103ca0c2e24880bb20b5079603781d90e0a0a040bc90bb1c81076605c802500de145c57d870503b2180c3088aef0e2e4214461880703ca13d49d98aa303e234920f2c6c115f6184457794d30e46421445e881b1186218440388c5108219f434d86c90e2e1c142258a792f120d940f28aa306f60c7c59388dd067614bc09282892dce13ea0f2c70525be2ad4b24832704ca1bbc23a80a702e2508489b8add040a2b9a0ecc0b9004a2bec037867d0e4656ba012c0250af2009436085570b6616bc0ec861e817701bc2c09137030a0fba012c0b900de1a6c28b80250a5e151c05d807d0afe15c423c86e3251d02ee225869b0cfa2b9c3238add0af607941a2928f0b3a288c57a83f50dca21cc3018735252e21a442588630d29009636084d50e2602e4037851701762b9c185857b15ba226473f83f7078e029c0d380251ea90c2e3238713068a0fd41858add0e6e14ac97783f78c8e19f4551805911b213f441d88c4868b112c34d867d09124fd4423430b95ce0fd41fc8af506162314494929f15dd0c2e39a87130d3619f443192a10d8902ee03785170176140403e82858cfa160439484bf225e234c431872d048e112c34d884b091a039424483f7009a210423788cf0f2215c423c892912c614d424240bb80de02ec48088ff15a615fc2679081074102ee389806f08961a6c28b867d0e6e02ec380856f061622041fa85191082212c431896308e2122c39686c907c2180c14283452c1a2b7a28cc8c511a62364bc1809515310c2e39b869b0afe0aec425848907ea149215dc8c511a619c48ba40bb8e6e159c29682ba8173146405c806f0a2e1b042de84d50e261ccc614875b20de0c2c2fa80ba861701f42bd830a8b7b274494d85790c9914668d587af0b9257041fa873b0bda145c03786c109aa146486c836515e616f4518857108961a6c33e872f10aa22143c8908719c22364133879c8b931ebc2f6851700de1b0426a851908961a6c33e854500462bcc39d86c121b20d948b596070cc219b427284e7225a50b4559882f102114662808519120a2b84138856f2c0d146639d867d0a3214bc2a285c90c121c84ad788a110c21d122e4c69b0cfa1b042b892d1118a210443190d929fa270c364836507c22ba41778717239a29ca28cc73b08961a6c33e95c10a520fd42e492d1118a212c24492d1117a1cec86c83650a3231e42c881c71b52593a2e4c7210b9114669688c790a3222f40e38d4b2c9d1ebe36085ed09aa01bc22585170cf21ebc8d587c106162b4a3e0c7c10af601f23e0c7f520ca14cc57047af8d8217b426a806f0a2e2b6c518857b20dd17b636091570bd91e765598a77256a05da2e4c67d0c12172443b95ae8f33112c34d867d1082212c431886908e23dc414282cc8d2b22d41b2461f92b24d722d8c57909a901be2d88acf0a2e01bc5648571136e2b2c30f91ab15a1187e2d8877102462fe2037c5b10c3e2b445fc86950f3201bc1b247998b622b3c391c89f0de31e44842406f95a21a642d88acf0a2e19f439686c90c120bac56593bb23be01bc89b46958b622b3c321c3bf2dc1187e2d88acf0a2e19f492291ab06ca034456545b188e64bec56885170d82135456485b1158e15f483745b1a5f6151c5688123154e29c49778a948a2f1b0474584af0a2e2b442d885ed8cf21e722d8c4af0a2e16c42a18e8a8b633a2c56884a91a6e16c428cc1a71995145e25785171d161dc489c8bf88a2f3a2c254855703aa16da1cfca310afe2b3a171c0f108fa0012102c587040a0e7c17192b90a2d081638285330e46081428c8748840b14cc39182050e8a146645887910a310816102839f8d0e2b12102c37905c6061455a81710de21c141cf820520be29e21cfc37b1545081630182e3030a2ad40bf817109ea0ed457782050c222be40c48365073e20844648519a5a22b1228bc1710e0a1dbc45e8185156a) (ReplayFast.packedGroup 6 0x1248138d53031e3ca404d84f726be10cc81080f1085a14ec42c885f23a61f0c0318003001a45f4a448235027a39f40b29192800b00440098353003a001403e4011803a00140098f53002250fc7fa8ec12f363ca200ec0131ea640a42c690270b22408c2c99021088200142c3816109d23b040a784e5054e3e7438980e71fea050c3fc8f29005e1d543a893a9292640ac7f987bd06b2406a008c00500263fd437640058022408c0098f5302ae14048148591003a4054214853b10ba1f74002902101e20722002c04d0216001480d843502020182026d02900263d4c00890230b22042c0ab8501003a4054214853b10b2474c002901b0192388407485532042013424b8ac9035a2c92026c0c9296e39f200ec00520360f6c0098f530022408c0ab90290b2214040648cf90e2e013481080f1085a35bc29d885910ba00743ee94ab00263d4c0ab90291c42119c81384f100f60792026c00520360f6c67c871700263d4c008902302ae40a42c8810b1aca39f400e87d910b23cec379822709e2354a00ec10b2052004c7a980112046164473e80e3000a406c29185010192474c3d0934f019e161479482bf0ee205f49ea400580263d4c00890232052164408583f5000a22045184005809a408428080112046108c06480131ea6055c81485910a76216441883fb07aa266c80a840110be007400280ef01d2038c04c401d846a183c09e801d20560004a45823f1f11013628080c90022408c21180131ea6055c81485910a76216441884010bca266c80a885f10a60fd487d80f105c6130c11a860d0d8240ac44c90928023140406480131ea6147c80d804d204200440a78ec109d213b481394bd202900460098f5320520134810859301e2057428f901b0216140406480bb0dda06b473e801123f101360098f5300ca039c02640658a3e406c29085010192004c7a9902902aa053c7f98ec109d213bc27690270e0240542c683471336001c418967e809b057428f901b009a148428080c900263d4c81480cb0b1a409c27484e509ce3b043799015054e1c044cd883310621ee43f1878f02620fac11a8065066a172c9bf8f888197148428080130196001c37985610f05057628f901b0216004c7a990290842107c810901509da139437990270b1a02ea085c013125902667ea8e21013239f2065c0c900263d4c81487e10385032606485870216004c1a980c98192032c03e40c98192032e23b80131ea640a42c985912042408c14c926b1cf9032628080c900263d4c814810b204605748108483019639f40d68f6082bb032400986f30175042e0648ec100263d4c14c8e7d035a3ca47b080e72a25032606484e9053239f40d685688193032402c40e781d2038c1978e20819703c42168e44819350fc00990290e360324810847d2036158429f40c980260d4ca1f80c90e36140481180cb203614fc3b083471462580c4b683d28197032405d80131ea6055c8148423090e14ec73e885d035a1f7414a8b248193004c7a99029002b16342c8902709d2408a009d0290026408400a8483035639f200ac0c9034e3ca408c80152046004c810842d2052163c0658501035639f4073934f0f621ed4412885d1046535c81384f3286213c480a853b2976056480d8ff3068e14fa064cec10192069c794829f24c1032600a80cb0a02408c0099021085a40a42c78ec1034e26b479440138b5a032408c81a71e52042c08280cb002a408c0ae84f3286213c419a9015035600f402b8e7d002610d429f8053003e0d1c11a8e211fe60f2c070836f075a40aa009d02308521404814901b21f60f5c243801301c203947108fd5267e0bdc18a40c98196069c794810b002a408c760820702a6043c0a8812d0f76069c79481ab019239f20a8c01f24c1042e0ff85ab2d41032e0d38f29002a06ac73e943f1d82032c93087bf0ad9032e760810f2046054c04994dd02590326049819c802b075411d8441148a069c794810b0a3e14040ae9029035639f48088299002a0ea476040159cfa024c08284412036049406580010596039406480150f6210943dd902b0ed61e0412b8ff3000e51ec7c440cb84b23aac7f983691f71005601c8e7d012608d402680cb02f61ec400a879b02a23fcc12e8259049e40ac0f987ef1f7108ee0d38f290216147c80d850120524084210847d035639f46ff88cd202a219ca6b84e5204d042e0ae8143034e3ca411d8e21011e04647609261021640a40d583a71cfa03841204299a05211dc2438ccf2035090605d807f0af616a211dc7bf1cdd07fe0d38f28827b3fcc120823b1f1103d6a558e21092e406c81485150092045409e87c901ea07767f9836b202103d63b580752056000412391c681334ce4140809901ea350414c82a91f121264a2d85f1057e0c0416d902b12b233bc7dc9015203607740ff879f27690cbea558e7c852b072407880e32042518c73e4227a0463d4c2808227204e165c0c78f29013614ec9af842d2041089e28090230af20a5429d822724150a5620e842d003e408211dcff3047609141248fb91faa0a54815431f8a421d5a185c6c1271d0c163608dd4850b10ec08080470f52346a137d47d094a14341ff401d8876041c00e421584b60cba0f2c0f11219076610a8031291505ee2438012817705ec02dc05b06ca02ec5718ae70d3207640918aab2cce))))) (q (q (q (ReplayFast.packedGroup 6 0x7a2047c717011d03863848d2481bf1c1c45d40cf84962592065c5490e31020e041823681930f2c04c83cc818b156c2ae80528117022c2bc854d0ec502761e0800481370c6475280510c7a144a04cc3c50009023e1f886352c4d0216b828afa81033a94a1f4077a3da43d203ac5450812173a033d4b9038d018e2cd836f0b5d017e7fc903b0e864102026c0250db90056a558f31258e31bc00a8007069e06ac78840318e6e38e2015c4451e0d004e0428fb0800b00ac811800507163bfc0098ec1021a051c03187c50f72551436d812c8057001477f80131d820434015858700623d4c073946f005600c40098579195500c60ea802b800a3bfc814802b2042004c760810d028e01347a9816b00be001c0968fb10f7a140428a901b086e158c01881dc80bf05ac0028eff205200ac81080131d820cd472984150f7a140428a901b086e158c0188ff31e160db404c404d821a03c42c9946f018a028a018c0051dfe004c76081470072012403a8759000240ac079842f268900ae0188f530056004c0738f29201a3b02018c16b088200ac01880051dfe004c7608fcf202211040828051000a5072018cf2900260544760402b8882004c01586f302d60414029800706ae0e0c1e5402b805614040098ec1000a3ec477f402b802600ac22086f302d64e4c082805300a2001c1ab83ca805711040028eff00624e4c082802a806301f4a8c8e212052001477f80131d8204340a38031009a406c2bd812d0f6e474ca5b8d651cf901367a980051dfe004c58e8ec080633d4c0028eff00263b0408685151d1e50da009c01320420054794803108820132018c011000a0e2c02f807f002200c4001801500fa40a48118589024a06ec0cf87d7119200141c58065a64a23ea02fc003002a3ca451a9728806307540014015800a3bfc08a8171002a0ea40028eff00ca408a00ac0152046000c0099021020a11040028eff0022527c015c05103b900563e488370f8a1f3c0028eff022a05c400180132042041400881630a5e053400a8e7d005600c481385ab071601f4940901100fe001c02f805307060dac7f9405f8e3640442978005071640a480a80132042004477f8443086a40ac80d836b04de019c4cd8ff30bca3ee423b857f06a20f747c485e1248a3df2018c7c5002a39f43e7803129563882018c0051dfe045404780308057001477f811529563884047802b204e00c60ca81748057004c810843b000604140028eff0b5603d426b4015800a3bfc08a80030026408408281630126005402f80e101ca38847ea836f0062405421d935f00a64cfc04e802b09ea0fca018c0132042000c0b1836f20561f140028eff00623ee4033901b086a01d41f440678bce09ba018c003002640840828163000a3bfc0248eab049a10d480d83d704de1e2c2f281db045a0b743c640158126001477f814d0f921ecc3e281150006004c810810502c601246de82bf002a3f541b7902b26623e241298053087610d480a901b007a0f5c13783310f1617947dc81db045900560028eff029a1ecc0018013204204140b180492a923ee42c1902b0862091c998946d19ca3e2480a8fab1c41004e00880131e52005406f80030206000407b8e7d01fa388401b8067204610b404d8477010611fc80d84130062020403b8dbd2a920afc1158fb880ef000c00a80fd1c4200440098f2901be040c00080f71cfa00dc0339023085a026c23b847f20364a4480a84650106104c1ea87b1105601da04dc0051dfe04549a787b10f8e54b4a3e82470472406c8158099a1ee3ee200ac01500cf13a4009856880cb0e2c031401580ca004403380152045019e2bc807c80cb408c21680051dfe05340098f290952000c0b18049204e0ae40328e21006e065423380ed297e1e9c3d5885d0f3620e411a84c500a614ec2a0850d0c3a406c21c902a80cb000c0b193c1002604cc060806180521972009c013204e40a42c580030952004403e81a90b5e074c73e84ed202a109c15e90471c41004e00884e92046004c03e80158b1e40a2009c0051dfe000c2749023029a13c480a930920520e2c73e963f00c23882008c003002a004c00897292c7e38840028eff2046053480a8501035240a429385291cfa1bf40309021086a35cc370406181c2163c2418552802b004c80a8011204610a40028eff1e5240a45fd85010022408c0028eff1e52045481480630f92149c00990150852053400181630092161c2c79021086a1b8400f82351c42367c6728fd51cfa01cc1cc4011800600547948011035239f2008c4e9204e004c80a8545002a3ca4026902108c6109c00197292052140424182bd28fe388480d809b00210136001972902c6001477f810500a60e0c0ee401589d25a82009c4ed09e20014853815e801b0a84ac940039ea640a400a800309d200340038d530ace411cb89850f0cca03fc95940118a3a559c0e0400d8176000c2a18003001a13a42da84ed202a0014ab391e7296239f423b84cd0416409c7108d532a2d003600184e90b6a409c27690151ea6039c81480051dfe406c28a80671e52546481380051dfe3d4c0a48e211aa6273423490f280070d4c002838b20463bfc7a99029029201f4293844d00060034810843509e2007c80a8e21085203a44ba400d800a3bfc811838b029225e2001cf53204602ec0028eff0292) (ReplayFast.packedGroup 6 0x6ac0ea809903a239bc23084530102194405d8453273e40fc7428e292072120c7499370810339bc22981d108c219940ea81a7078e0ed438d83c3035602642b481570b6231b41aa84f10bc650fc04093030a7e1904059844f1c1a2cc20abc6510ad905561da800482a312cc7328808829315f42998bc2811f08340478052828b0e141c18052827b206473182c71cd9013602681e0826303f43fe412d804a2b12086c2df021708641b24047808e03661e18004808f02ec0d981b529562c943f489a4807b152c36f400d807200ec06c8ead054e00f42eb85d9001a00dc6f093ff02161b7c36c843b008d00f600680390076036475680371bc20a9c1b08eb327fe07640858cf91dbe5a346fb8ed0801b003401e810b939600e401d80d91d5a00dc6f082a71452346c9038ed5087e175c12b8d85095e4fbc32289e10d6a0a7201ec9cb0176003401c803b01b23ab401b8de1054e00f408585771439042e10785d7050a1b7a006c037007203646f0803b001a3ab2074c34f0009036606c80070175036601d803d017603647c884f11f2e15dc4e540d986aa0012066c57114d5032e07f87628153001c03540a181b6036413f4087a0020b148024055824e129c26a404f905e4d5c52e4003809e000c18b805502ce01cc2f784450d76159a02ac4d900060264904404f800e000c2b383190e3613dc27d813500e6085421d86ba800713640018099134a02640458123000e1364001856f06120c4c18b831902e215940c1817f00aa0f041bb87650766028408584e500f2013c0438ddf086e09f4019838d01ba0d74890927113760c3417681e31bea395479f8465059e2df2027c71b2c4e161c0298f9d028a013c365965924e226ec18691711e7a3b8c7b6865b048502862b281830612026404581230006001c189805507820ddc3b2915b0b7e073c08680798a92151403940558132136403d80038006026418481b50ada199433584530efd000e04c84e90626022c1848003035a02846f9915b000e1abc38d856500aa03241a587010152395c085950b00f25ccc29385fd0e7d02a600385790146032c293840500e5015604c8579062e0c6402a86971cae5d4420280a28007026427485790612000c051800722b6032c2798073054602a41bc83c1068e06dc0c2853f0aca38ac74b900b1cee403c24383c8815313a42bc8003000e028c184808b1462032c0398319011e456c18981710ade0bac06483af0aca38ac02f83b304c204b2001c09901520f0400140a98132022c2748e570da61b3c05483130612542ca9082eb079a13c400381b72eca0d540ad810b05ae37ec039841d086a17f409e869d0a0603a40988baf24ae16440de8e9520ba3b9c7e48487059e0332098c3090626022c1758130827b017c7148131880602dc63a8b8710f2305a096ca311cc238ac9f192b7118a22f43f9881b1e3e0e6c58b410d8e360ddc27d810b0aca28c41d98e2b00bd042e72b84eb1ed1013e195835d03c608241bb871b010e05842a4807d1be63a8c22981cb009d039e04583d0812b508c09185c1012a15b4845866507fa226473f8eb12e6e0484a4e4095a2ae039c0b885c100d6048c386810b012a2ad45a58af9038a19ec1b293b7251a099453c96bb004a3e3a085c56f129d0256035870d0246226473f8547012a1bdc090833313061dbc0f688bd210229c45528ab12a8e0094aa086d082031b7456240ff83ae16dc26984d100a1012e0eb80ff0aae15bc2dc84d309a2012c389868d222651d402a939680970e2438984fb02ca1dec34592e5009503fe61985570ade4e5c924863f01fe0e540b1835281ff075c47840b381663a12079c0f301d638d207ac3bb064e1cac47c406b80d603d4229810115464554bdd40f580d6429c0bb806b02022a8c2b780ff0d5e15e405d8a930d0e040c54b87290afa022ca5a8a9b0e1603d498341038e261abc22987372116151c2e08eb10d1a19d4054864881ff01ac85e8a9f0cf602ec54980ff119e1e449f040ff81760404551806b04f22a5c6768a9d01ea4532035c06b152e03fc54a810115462a4c0858177071e040c05d8a9b0e1605e40fc81231521042e0808aa302465eea081c68702022a8c352838f0e6e221c05d854707c215fc2b885252e1e0fd441e8845282d01ae07f8a9502022a8c03580bb225e234c46788410f222a4c09c86870ae224a4b8781771d222a6a035ca9502022a8c2c086a515261a1c035905b02ed03fe07f8a9e82030404a508a948203456c54f847701ff009454940f79e263fd483a40f582460eec54840e78a8e0252033c3b7000900d601a8387019100d604580f52d2a477c045838707a20e1c1d7808b01ea1b7c38d8763018e1d7439a871d20e214bc254809b2d2a0ed491786e1006a039c03386cd06b9019e35382bf26fa117c03340e7857e039c44b807f156a2bbc57a8267242a0c9c38581f681cf01f4073886f110a03dc10f86a3037637042ba859f01fe099c19383b909365da43858cb281ff09dc1fa8c2f0e0615b461281a91d2d03de66a81c70d021c2c2ed40f5870e03be045862307a103b655a85df15e9039e8508791242a30fc4498575256d02767e08fd705923a02045c319062e027418983090116542c07340e99b8e1b547d9409b8df23a32045c09b01320c6418b809d0116031472b807c81cf03143b140e38132)) (q (ReplayFast.packedGroup 6 0x7a62ba807c83cb07740f1963f00fa13b40b18099000e0d54a4f91490aea02f20f1c00f037207760d483a883b70854a0382de83b30d3c00341d38e960d1c27d400d8aea00320e7c05b0ae204020e5c4c9094500560d4801483872adc0128acc83571644145416f8afa05ba01dc03b006e0a4446f41a5a1be26fa0cec6b916ad06565688af507f22b720c3c737023105f681d903f0b223d620bdc145019105e63438c7a82df0eec90990a310e905b634c884f0d89018e2da85af24a21aec0b5806282cf2fdc47d40cb8aae032a0aec861100e5534ac880e082b74e6420c84d10dbd052e33d876f118e1e4c4628863096a15ec1669709254e168c0a0c247086214d4b66413daeca0b446c383831cd64d32082c443020a014a08cc5250816422c086c1830381042e39b86ac813b04f404e4109869a4b340f740f382da1d648a440eb823226ba072c71b0a3502ce38d881481271a844d2408d88a62024310840d0de9020600585be80e31cf4356405d94ba00945614059848e1e6a026ceaf01750126026812d03c1007600e8b468017002c002401d94625aa458b400b81320f0c0078e7f0016075405d915703a200740248ff90246016455a8afb064e1c141bd80a9158a0ed42b88d1913710166395857f17f2422c85381710ade05441b287ad2bde28b455940499cfe02ec8ab80490246225c1db815d0e36029c98180590afe05445fc40598d1202ec8ab8ab515f62bd419382650e0a3bc423a8f8f043605c42b889b50cae0782024c0bb076a0ec444b96bb17f215fc51b8f8f004a2be200ec3c3001e3ce2005c00b001e3c4c00583c319bd002e005801d0aea002c00e81a9000e0ed40e8800f03aa031c71f83350786140404c81cd0002015c02482bf05be011c02c805d1bc6392c77c803701d6182c4c580090f62149c787952705263c5202ec36b1cea400c70b8dc9131600dc3d887c70f4a3aec278835509d23fec7c39001085208fca96405980ae3a147fc8e291e0a372c046898b048a00dc0a587b12a86204c3cd8009070214dc81d4049801606a402b8099000205c400383b503a2003c0638e3f075e0cd41e19157039a06ec77880491ff238a4782903d1b9600dc02c8ec702660d2ca6d84e92c8e40ec8c3904080b314040094049a6fa27ac117932d118e1f540d082891f0e0dac774404785be05e4844401d83760754007850122ae001c1d783b502e2031c518800d0e0a4f8c343876f118e1f540cf81a1002602dc6f58f04801b4f94518400b8c5e075400581d10132455c1e18007075e0ed4063800d1462003c0dc8e3f0a02005400e86570d5a393439e93e304e2459200ec0011ff23cac6368e291e0a091427484f1006e03ac02481150296111c8178429249d002e0ea8007018e003c0dc83b503a238fc38d8335078602645d482bf01b6195c35685690ada0f1c39e84d50cca19cc335800101e60b8486f957f06ba05bc27484f1072e111c043858f02b2489c0058f92801f075404c81d1034e06ac00782df003a00148ab810d000e297c06382190cae422c35685690b620e8c29182ec803b06ac04c800f05be00740e6804700b204f402e836480b34b9c02381a703aa073402c805d800e0e44a1f835f07860d7202cc07d0246422c0ad404f8afa15fc5c540478356026400782df003a069c0e681d1008e04f41b28143004e50fc00290e51e39011e0d58099001e0b7c02380070215011e00281a714be07340a1802703e207540d58099001e00740e890e5076a011c84581ab0132003c16f801d034e297c97d81cd028607540e88657112e1c6c016943f00fa061c287856d0e6a16c483f821921960bb40844047a5b601f416f8897045e15d4344876d0432231400d87f304ca422c84e83a30af623ea007c1ab034e02640e6800507860164007943f07220d749be804721bd003e0028059034e0cd41e1801d0356075404c80c70002015c027800f1d323ccc8028f99059603940498dbd048a00ecaa187b10d82002483a9187138e41f41499060809f092c9be808121bd003e0028059018e05041da81a714be1c6c19a81cd01660f0c00e81ab03aa02640dd800102ce04941a5942102fa0afc02e846b0eae0c7c29f957f02de05ec0278f43001e2d24111807082f7015c83b8f9b200e3a6c79a90630846056401d823f01ca4b5c6de400f80ae15d46e0876d118a231c43187930faa069401b80eb001e29748dc86c30d8a13547ff91870b49003e075817b047e0a2417a800f251105f600081bb112e38ac11789eb2c8e1c1484a8575118e1f540d2831f051205ee7c38f950e863e6a0b3c00500b2069c1e183c706b9020604086e082bf1d9c0e34059839a001405983c3003a06ac0d381d501320744054805902f605f486f8e3b02ce05040af8053044605d20b3c007028633d403f800702ce02ea0bec0990356069c00e81cd0166011c0bdc0070246225a059d2452356455c05941798b0645ca0bac2e90ad9059e2be857b02cb422c568415f81120204ac6925c82bb29a453c40818e7a0572023d0c10d6d00760af81a70102075400e8046806719a42b684590065057e04080c880e333b403897110465057604182a282b701fc087c57d2ebd02ce8da8142810302640d381ab0786020400380590152048c1db828100023fe47958e851d8e0cdc08780e51f1a4da41558e288103) (q (ReplayFast.packedGroup 6 0x1c0af82ef17721a64b338a350035057e002828102ba001c1d789eb00020f0404c8f5902be40f40b6959d031905b693e912109d215e40be8a3082bf066c0c78e292e5e3caa0aec15f02ba0bbc9368a310cfe05b439c819904a905b60af815d04c60bbc9368a310cfe23040b68acf07721e8c888416d82be05749368a310cfe06620afc15d24da5284518815f18f2308a0afc15f18f22aca0afc2ef0cfe0b3444f879127b505769368a310cfe52845c8836527b623144209185170d019656d889302ba31e461685bf02be2e6cb85806482bf30b42df8575248a03d465f415d8aea32fc0ae80f518590576003857502ba233c3c892b7268232c41d58b3a82bb32fc8a992df173501962ba806482b307f41e84137879e06a410c410f8d621a3c7d1880d04d90346aa68afa819718146e891271251023606580d118320234608870b021e060460786990d0204dc0e38ced128a23ea09bc0cb01a23064395808d18221c2c0878181181e1a64302813702b223ea09bc4770a02429c2b792b71b422314a3f93d2821f034460c80e1182e032c0468c1108ee1cac4c98997021e23ec2f58c0f0a6615f455286810e1615d436b81bd037e199c95186170c3246ec2ce410f81c2305c0468c110196034460c90a719da15bc0af40e1982a032c0688c1901c2454c00d808b01b60a1c314908881c3023460888cf0f224adc0258137181d028604594b4811b02340038aa4811b023460b8a5101a230640e3810f1626023460b80e10c0618cc31d863901a230640e38c15206e006c1c38b1302ba07f488788fb0142224a0aec0d11832071c81b801b1692032a070c08d182e032c0708c150d1a1abc04586d881c3023460b838701c223ec0509249181d03860468c17070e1c444c040a18b0e034460c86c1092a233c3c88aa50aea4d02046c08d182a03840ae80a1038d057638280cb01a2306498c88fb112605669e788ea81c3023460a815d16261a24065847701a230644c989970c0603840ac83bf003505660688c19019602840e38705082223ec449837f04f10386382872b257609cc4b9816d224a0df40ac40a181a2306406593cf0e0a59dcb2f92ba811b034460c80cb011a180c3128637038e40dc00d83091691023604680e10e36470c104868d2166032c357815d08a619d40508509039612ec452408d81961a340688c192632074c1df808d0035074e47d80cb0d5e0574589868901c21c6c0688c190e0a1cac84a9299118a22f432c87f3210242bc3bc84cb0afa303a0aec0e109ea180c0e980d118321c1406584770e56264c4cb810f2cda071c00d8625182a19ec95d827312e605b489282f102b305642ca86fe81c3034460c87050e560384589815d182a19ec34c929903a7032c0688c19077e074a0aec0e11626057460796d7019503860ae8c0f1776427c46188bd100e218484080e12a9a07c430181dd2a1a30520eec60301a23064382954b0b8a442c8ef415d9776032c0ae8b13213e230c403886101c2553459381f10c0614cca8688fb10f630520aec69117761c5c0ae88d10196034460c915303a75aec00d4167865a5dea065c0cb1549043eb3684f5074a006a065c0d118321cac60580cb038e043c60a81e901a23064352857f0aea07948c49159182e233c589879125ba4adc5dd89851821043e60580d118321cac08788bd210245d40b3857f181d043e33d93db0ed2303c382810f182d032e60580d118322a940658c1503a6303c2bf90b70aea1e520e9c67b02ce233c3c894e317761c6c3b492350e0a304460b86272539059e0688c19225e059a065caa501a2306460586a50e56032c31286291822305c385868103ca0774a0740cb81a230645528c0b03a61cac0658c1703ca07a66078bf70b7d07962bf86b28197034460c8aa518161a9468683f50196303c2bf85750eea45644698b1310960624337844924c9078e38b815c83bb303c2c0816683a7034460c801b077e077460a81e3182e2a9439a80d11832551c46787910cf6538c5dd871327d24f6c91a856f181e30442ab81d30549078e00d81dd182a03443218c1883bb034460c801b077e1cac60586a50302303c3bb88cf0f220774312862918224adc2ba81ce83bb034460c801b077e1cac60586a50302303c3bb88cf0f2207746088137256d0776355868d0e2e589cb9b937d2b3e5a2a0c0c1670b0e0b6209bc5751549034609b94a1247e006c5fb915b182a39ec33d92fb182e46ac06881c6826f17aca5088fb25f6305c607853322b623ec6058c0f0af6305473d84d50cf24192087c10f0bda3062087c167217a302c2c085010aae1c4c2bc84f709f64a44a1f8480802b07440ea801501b20322030c20515f5005627480152c7e15a200ac0150176060404c84ed02c601849228137017a58dc026837120de043c47d4137813211049c484df050e135a030c0150786060404c84ed02c60d94030949f088203149c487532302221c01a94df2d2a04dc34984d7005a097c401821680c302ec27680bd10021c740308371024615a455285c71589018697d8679294229745608ad902722b3200ac099002a58fc060802709d2018205ec03d098d005644984e90aea005427484ed03ba224c2c3800701920d440a280f3088202f20eec1d509d2001c276809903ba0d540c081e32c7e07940f487530ace429cb4a84d50179) (ReplayFast.packedGroup 6 0x194c035806d0b0e1e44469886300760bac18981e10cf6127430184f510c61a9c33d86c9093a10bc1de87fb05a6099c06992b72c1a11ec22d850721a101b601d806d014203341b283bd0e521a9c3bb88cf0082194c03583b506261e449b080d3039e4ada069d6a915d901b605d857d0e5202840668365077a1a9c3bb88cf0f22234c43182670076010406983b503c219ecb5490d102e203c4576820f01fe04cc03640f1ac1a112407840ff823e4fca078d0a5256d034e0508d7700d5033606680d3017615f481f40d380760104b5d803d009103361dd80a0807b075417e86b12b06138451b403b814200ec07f803d119e42843c8885b126900f6069803d01e20334020912f17f103fe06980cd008226e2078d0bd0075034e01d80d3014203c4069868904ca057c89b889100d503c601e96970141034e53a8a6b217a0092066c0f1007500f601d84730142010453c803b15f61c1484a88bd1036099442d90828077034c05080cd04ca00f40208689212a23143f9803b2b664ae402080a12b662be44909095117a206c13280bb210605c40a5816481a71ba405080cd017605bc05080cd04ca00f402092b915f24d0445e8ac51036223c01240cd807a02ec0208a7511c6237c53c86990cf609e4394857d14d6234c06684b910c6034c23c84bf02821b1201ec0ff007a052453b810f0e160d940b9855e829300f407f80bb008202840b6806702d21c2c0a4416d82de2bea0b4c03502e60d920a4c16f15dd00f601e8365021f010406a80a0807b03fc05d8041007a29dc53c8a690e5605cc2be8dc1019a4c1a01ec0a101fe02ec020816f15f6032c0338735070e00f207fc04101421d04b54808b80c202ea01ec08b01ce11ac0e681d101b6188c01e97170ec503c60eb808b00ba1344269805107a60edc01a96b506c9017604586df0196075c3a685b6809b1cd40654041a5f6456ca50850100ba070c93680bb09aa01342998139008241a206bc4f5105d035690a88211192235c8a98ac50c8e4c92065d22f0142032c03f80d506ca225c01a806b12fa15bc11040d5819601fca1186b101aa18fc31480670d1e3e8c0c482ff23320d24a7b40d58d62504403340cba45e03c407f8aef0d02035c05d80a1021e0d9406583870d8e03544948ac481ab48bc3148af50c061ac4280808b118a46744538f5701aa2b42065c68100d6019c9eb91f30195043e01a88e700d503fe917808b01421c440b986330caa0d943ae8af506f226aa078c0d7017602842be80bb011646a453888cf00d642843c88035070e1c54363921306ca41c43198f5709fe157c4948a6a81af155c07f8c328197043cab7969c8143032c0508ab5245e035c0a440a181ae032c05080bb01e205a43a880ff029305245584169817201fc06580f10e6a071c06b8aa7014202ec49e8603249103c605080bb0196035c5528025156203c42ab80fe82071cd419f875c81e3032c0508c330175032e06580d7814205b2065c0cb156a2a9455386a515661c7c3438705014202ec5fb891700fd032e050926d017502e60508bf7017502860508ab52942028455a80cb156202e404640cb81962acc050922f1569032e55380a1156a2a94012813915623e8403f40a181422acc0658aa71bf22a92065c0a11566032c3b88aa525a222f484080d70afa01fc67681c7229a225c22991610ae61b4c0a840d781422acc38f877523121a9c0e38365082201fc04680a1156614cc38f870511e623bc968857111864a8c43090e30b4216743a4842f01e2251c124917e8143035c0508aa681af2a9434380d70ae2032c352857f0eea234c46788410f225c3c49483e1110e2ab2050c0cb180a028403f82c10205028606586af014222f4840857d0cbe462435381c706ca48946868229081a1442050caa5019624a40508aac81af032c602871d0e521c9c03f81c70a8e267a065cab101ae2acc0658149804a023206bc08d029212e42b881f48197032c0e387270d3219ec6028aa501ae01fc2a387370eb6062c301870d02d1035e2b884b90d3219ec47988ef0afa034c15d8479097e218c29a85310e5a091cb6640cb81962ab434c8c050e6a189c5529319097215c403f857d0e5224c423c40cb8e16032c0e38ced01ae01fa065c0cb011905b685e80ba82d341149214149804a052467685e88293009485e80bb0ae205220afc71b146a2ac40af80a702d20eec57c4169a9424bec9368787159a297405d8ad902722b020afc16d02be5284ab38acd24da46acb0380bb15e2106c56c83f90af640c20afcaf9146a2ac43c2805b95622be40b6815f00b629d40b490a70aa1057e03586e727ad016e0f0815f08e6016a0afc58715f207840bb8aeb0e16057a0bbd66d0efa13d41b283a515e105b60bb818d15f202542bc8ad9017615f443a88cf0f2205b40c28a5f21764caa0bbc177031b31e40b6417794ba15bc57c81e12d52177498e8689217629d20b6c16d03c252842bc804d09aa40e20b6c16d25f62be20b6cab10ade03d20afc0bb24862b0209bc00702aa0bac0ae8b070cf629dc0b68b5902be001c1d78a5f06524ab409b8d7324ed05b663c816d1462057453b867b160e066458f416d8bda057433d8b0716b244e40afc45d163d0576002815f02ba05b40af815d0cfe0ebc57d83650e5605dc34c82f883035d0457d416d95f65a5c559415f82ba)))) (q (q (ReplayFast.packedGroup 6 0xc6a042c5791f85020e0038ad880ff03cc039c0c9005a0f42020c00b009500c637c83d10a7a00c4036402d813200b48ab915b248a52840178df300fe2d4407c9718805b026401681b3036e010401783c100e6000c4c78ef080eb1a740d59238805b01040418099005a01d47fa8e57035a0c1a03ac02d0082000c039c185009500b6020802f010602640da802d02c2395c03983090d9e1b4c3bf80830132395c249856c80e701d47b1402f87620212016c099036a01040398143287e00bc0168027024202441d8808a812302640da804101223a1cabc80bf012d024607c83c10132056428880dc81170bf40458090812f2694025408b9d0e0216188804a80e703e4041804101320c2403997190d5e13244598e568107010403e407581b62d4202fc705038e1c946668e592d09010604180990366010417e80750639010604180990082429c6f9404181160264041804109d2149ca268e5719ce06da020c0851462022c04183c1013202ec0db8df30246001c07c90a71c560ed402084e904b6017a045c099012e5cbc04581231c56448405d4097810602640d9408b810602640458097013639ac0db409b87820934778408b87820264041812880eb020c1e08099011604a4041809901161c6c03a81fc812f1514172852680eb151403a902d2c5220a2045c08506120ebc041972f01320d54072873d026a07f42a28527086610e421a952f1cae3d0c5188a2527c5020e045856d08b2422c0418099027e06d407c80dd061207f49cf85451cad022e04180992e5e04fc0458003000e0ed404b8f691cae1594083938b0b623adc26f4097800e1c6c0c181ad0a3e4d343f8852d0382482427283de8117048c042808b001201e40f0408b824602647b4817d0aca225c18481fd1d6e0122042c3c11d49020e04c890907820bac05d807d0006001cbb280c7076a0034518801d1c9a4cb400488fd117a206c22a8ccd2426071a03fd15722b62d44181406f801601b6015805d8246012a027c219009e0bb45c9402b80ba005400381d1001e00ac06c8ef080bb01740e881d523a2422c0d484f880bb036400a80070cc607440ea971700ba020c037939323a210dc23681d1013201fc176806c80df0744003801500560314003801501b2465c007806f0352059c019406f83aa036404c801500fa003c0e8971700ba020c00391970a1e1394331816b037205c40bf81830c9e0ab4037833f0e6a02143f5808b051a0a3a045c08b0afa15fc02790d11835022e04e89e50776006a041c1d1001e001c00a809901b2020c01582df035203148cb816702e900ae06c816b00560214067824b15ed021604d835c810707549c9843d02d645248e88007002a026406c808503d6020c9dd86fd06ba0d6c13a83b51b024c040d48ed8810b07549c9843702d6452402e800701320b7ca9c81a90e7e1ab202ed24502d602640ea81d12e2e02f40078007002a036497d805d23a211b4775405d800e19e40ea81d12e2e01f400a80d902d602d497d939323a2452421e843708da017403fc1a9165e037202ec00f013201742bd8219171d01b610c83a280c74b4452e405d813a0d8c7e58e991e263b7483e918f20de418411e8147061d016e1c3800680a315d407a404d8b0e2fdc449404b806a01fa020c003063500ee01a807f0076025457d403b8e3600d403f80a10e0a055453c8265212a231446188bd233a218440d91112cb6029c9818af4806b00ec0aa804d00a20d94025803b06261a3c01a804103aa15e48ef80630b665a5426884d30ab2180c35f80ec80a300ec01e804b809600d4020808a809b00d40208af900962bec01d806b29c6230c02680850d22078a026c041006a01aca7188c310c20344025c03500820284025803b009a0e1c035805115f219ec47383652d7604b2028c0a1008200ec01a804b009a032c06a874f2d3a0d92026c04d15f203541b280ef2d3901360268af50e6a1c4c6b18f57020602440e883d0809b0134442879129c601ac1da80c8809b19ec026836511ce3c6caa895d900d5013617e96bb07a22b440078c4104363bc2025c1d50b0e010401a803b05021404050857900b60c4c02696d5009617cc02e884d032a056c7ae8fdd2dc61344269806b067201441418ffc80b7010401a8af9217a04b201ac06d014229c4035838707761ca401d80350dee016c08b877d0e6a02ec2be8779119e1e4404b939115d5025e1dd83270e5215f43bc88d123b25b7c467879111a6218c8fe8a7100d614b438d8699012e23dc55e85bb0e164adc1578fb50ade138c2b58171114609ac13487890fca209c066912503be55b2066c6130c2a0f9c44585d2812f1a649fb84b90ae2180c318847880b701b40508a7100d600d404b836522a6233c3c880a121a205c41dd804100b6422c0e18025115a2afa04bc0a114e201ac01d83b505fa445c01d80a114e201ac17e83b521be0ada01ac03b076a00d402682b5034a0d92036c0a1019a0d9407f90d1064e01b40ea80f100760ef439486a70eee233c020865300d60ed43c888d123b2234c431826700020f4c1bc838506e62d3c09d8115043608e410f821d2aca2bcc28281e10cf60bcc04b96f1095216dc287856f09ca4adc96280d2812f245448c860309ea2bb4385960d0c260abc04b88b881ff5aa405040f1814203341b283bd0e521a9c3bb88cf0082) (q (ReplayFast.packedGroup 6 0x5e02e8123002e1dc401280110196028401789b905f6022c5fc86a52ccd00be00880a1004a032c001801700f2018c959850f0ade007c017812d2d52005c579934315d900be012811b0da1007e38d80830e7a4c0c356852d065a060c05e8c3a802f00940678017004a048c0654017807615e405d801700c22b7200bcafb0e0a00ec2b78017002202841938049003e26e48e08d19005e05c4053831f0189007e30180250006018c27a95290e7a508404180d102160cb405c840f003e0362024cafb002e0044392803b0af202ec56292d111862184462884123fa1a1c382856f004a000c33387470a5e0de401789b900c64f7c57796bf03e20274a8a80ad1afa431c568402f802e0284008832715f600ec2bc80bb158a4b4445e86870e0a47040b884550ada422c57a8449015e2b4200bcafb007615e405d8ac525a2230c43088c5233a2104343856f004a42ec53c8017005e2bbc024809b2a9a2bd42fd806a805f25fc0358329075e361c38e85d0802f00ec2bc80bb15f600bc29c90bb14f22b1496888c3100e231442086870e0a15bc49086030e860124577952919da2124568806b218e5c3c40781fb068202c41f183250646005a024c02500ce49341f0970f211a2b42017cafb007615e405d8ac525a2230c43086870e0a15bc01280490c061c943a48379164e01ac19483af1092198c8af802f2a5101263928666807700ec3cb803b214e2b445fb80bb004a2bec38285690ace2b1433286730cd6191c3439241095a2314461884110c253f41f0800b009214bc0c2850f00220cac090942115de037c57a4049974a04d49cd403ba812012a012c05d012a0124012801122ae00ea012cbf7017631e457d92b9158a009425c89b719da2bd2024c77102460044050804919da022cb54809081af04cc2408f090a16417204bc0630009024600889eb02ba1cacaa388d3233a02442ff8af313720d9481b860301ad02460ae801b163e071caa895c7206d014e04b809100a504d614d8674820312dc72d40c5801606ca054c14d28fa108c286932880c70ed41d8801080833b9478985911e1d00d624784128023001c0258095000e012c002804101520edc8ab8011026a0d94b5d8bf70176002403980631cad004609a8365014200d400880cb018a086c08088c3100e476438683212b662bec392837b06ea004c19e410181961c3405d9243020104d605082bf112e426c41088c929c601e406580a1057e225c84d882111ae232440e8181246a58ec0f18aee8197032c025406385625a3c03140cb8e6e032a099c3f5176a4e5424040858436437c44d860301a501163608044807b1b040424011807a0042065c0cb002104b69b0801080ab1b0402a408f811e0042073c0e7002104a60ab8010808f011c00840498d820122017c02f002100860108010824f45b4008400380060042090c6fb0021047e1b38010823b1b042d840e381c6004208dd5830021045e3608126821f1b041cc40b58d8202d204fc09f0021042ea708010820f18d400841038d824e7a07fd3a7002103e6928801081ef26cc00840f5a1e20042078c6c12a1103be3608ea081db1b0452140e1a112004206ec623002103662d3801081ab1b043fb40d3a3860042068c5f90021033e8ad8010819b5a3400840c5ad66004205fc6c1285902f60c480108173548c00840ab8d82346a04ec8950021026e3128010812f18b400840918c560042041c6ab002101e6347801080cf1a3400840638d82137201fc6c10c8100e636f8010805f0474a86401f8af2007a010c9870395005e01c80168023025c008807d01060084017809714ba1c1400880670122026c03185710272230c03c88612116365c02580ab007e0272055c5330afa4c741b580f68137008408d8a5c80f3008452e8ca32d523082033c083002252840259245004200bc52e809b00f2019c0cc808c813700bc0088c2b03322e62033c021005e297403c813903323082017c02114ba1c94594802f256a019a017c68716520044010809725fa19dc52e8705011a00bc02595a7170a15d40e240978b0e00444494091804229740088c2b2d5232f2010c021010700440418731146a019e0038185211631e41c985dd2176502457c8a75159a15bc0334083946a020a010c011009616fc01080110bd615d497d80f502f206645db803fa7b623144208011197a15d463d87731946135414690c7033a00bc2bd85751d860b540dd80aa8043004402585eb0b7e15d497d8c2b1892008445e908122a644bc24a801b1842101cadb939d0d51008699280e08023455c091803f17ee024409191570022334407a8c3480232fdc048812322ae0044005802114ba4bac002932d076a00b4461971310c2025c04d83d0813b31ec62483e5176d026e382837906860d341a78749284248e42c893ed1609025e52e870517ee002c091815100e613541bc95bf040100860918bf70022002c39b874b0a8e2204085832b030e12ec26a8021241502462ba941a81171c6c005962909661884195853e80f32e3c09c8b8480cf1a948ac403f812a0782008c007015202e45388af880070264001802d0aaa0d4a001c0030626048c03340038e36000c18c80c9146a051403c803f087613f4008804a80f328d4001808b00f2012a045c0c901160264001920b0175022e04c85550e1e16da022c0450d7a) (ReplayFast.packedGroup 6 0x8e1c380e6802b01cc007c92d0bd5001e0078001000e01e4860806301ee5634098400f800e008c0318f60800f001c007800128460e1c00a802b0011005601183ec801f00540028023078600940f38c6d001e0dac0c84025a67e00560008003005a005401680272672000400180050046027c0d88025001a00e40498e1923ba064c2c984451f3a333c27285010c9500b6a988027934a008e89b800701d2000403981d10006422c094401d803600340288bb8802b03e44bb400981ba1d8a000c04d0012000400283c3248a46aca508015061608c40078ef0802b00540028009078600040118c79001a021c92291ab0132003c00e96471de100060138031020600b403e80150012527c0d481a70952026400080f12982045c02a80892e22035c35a813711f608c42ba89b704322e5a018c00b001100b60168027800e005400480270132002c00781b9211600cc0528031058500ce013856c806315b4296873f02ce4eec0194027824600240d481a7002a003401a80270132002c14b80371e1a41bc83480311daa00141b581d9010d00de00084b5006e10e401d403580de0022013c015001a00240d481a7006a009c1768527006f035c03540358012001c017c1d102f5009e00a800d0012069c1e18087004e00d4ab3809900161b8400e825100d23baa013c015001a00240d49211034e001c38d8015288e026435a802708160f6c39f80bf016600fc00e8086804f002400584168013136c0048015001a009c01b8e57009600bc8ee4037801200b6081856c8013004438d8015001a009c2b78037035a00f40048e5702fa12a4a8c810f01f600b434e852701ae27ac03980490cf62e340a28699118a10ec43188fb09fa1b2405b887d291a0bac159822e807b00dc06d8009002a0034a608e56806f06dc0138015001a002472b803709e254642b28011287e115408e811908a21bf4291842b0c42129ca8e80730706042443e83cf284e011201bc1b70022002400a8027001a1c6c72b951900ea3d9402084551d52054c72a869d006e084402b94c109fa11dc08c80ed007a52dc29180d500021ec47af80591ed9010600a8009001a395ca8c80751eca3aa491c803100820c14a5640318a16004a004c02709d200c400a8027005e01ec938800901dd00c600a818301820b9c0048004805b52844354027800e00540188027001a028c2a485450279009e016861b004d00c67b4802d000e009c00a800d21765484168402d800e00546a9802d075e0032016cf69002a354c004807d24125e940254029a91a01ca013cc6f000a018cace4015805a001c38d8907002a013c2b44015800e1c6c02f80710052009c1a780150ebe1cd43b18163287e01f4027874100624e6402d806920b23c347979069022a02a202dc30b020900c6027908a8053009c02f8007069e01ca013c0270052013c4d2402980de016c01680070ec6003c1ae871b0ebe28fc7784027805a001c02f802700de03f41e1835d05564394014876309420182013c02d000e1c6c018802702560d72013c04f00be0aaca7481af02c2050c01380c28063001c38d8031015613f2018c04f00be00c43b183c121cd00c6016880b00e500b6003805f068600b4018407180be008c63c8733102e0042035c49f0085013e003838700be4bec031802d00d6508c01883d100fa0d7403781a703a207340d480770ec6336c16f8f390942041424f804e80d7017c012806b00be523401680710ade01fc008871b0ec60f440b181d10352076c27b407f80e201ac02f807f0e6a27740088355069615bc34f407f8e2a0042038c05f005a01c409281710376067c3eb88c927d101c6a4683d080d7017c2a38015285200b468e80e480d315bc05a89e3139d018610986390dc1017e02d80c8803f10ec27e401d807249641b58e0c801b242400680a3121228c400893e30e0a007c343894b187222f419381c5174e022c649844b012e007405791c100be05c4038401f94625aa40468a310e0a028c00889570036252c45e9081118a218c42588411186022c60e801f098212f200fca3101460204382808d1296230c4628841117a420400889570036022c60e80610896467434389090e36000c03493bb08aa007c01790c5162d01a60e395b10ece09847308085024d018600d801110c202344d189a70e3e159c33284590a5a435c061873d162e12f405b90c5000637c470884ab0962251c4d8404b923e395a017c06f024600bc274804b0022411c1e381b3063e0b9a025c017134a00be25484e9005e0b9c823801700f600b403f804a805f048c00884e509ce060c2b2802f0d0a0182033c5210a3e5ddc0864061802212a413d84a9005a002401c807300bb0d34034402f805e01bc02e801709d21394518852f0ade001c03e86eb27c61a1c030856d03061a14392805f2012019c3018607023e3982033c6671461018600b80070aca14b41ec85212d910176037801700ba15b4003807d0a5a14840d9405d895200bc03784e50ade159402e405f80be0c9c0e3405d82e2005c518800700fa45540c1800927c61a1434387050ede230c46387d50006018cabb801d1bd202dc0d081a3029e07243ed87b9025e044c088931300bd012e6f38038809330bc1dc8b9c8087306c0288c8880771b0c7a0402fa9422424067867b18f2010c00b8199248a3a7a012c3af000e))) (q (ReplayFast.packedGroup 4 0x19a001c0150012002c008800d001e001400080030e360d0c01c85990e0203cc272873d00b9002e0048007001e0014014801b0012004400581b701f61c6c00a801f0289002e008800b000e00140d6801d00420d0c00a40218002000c07a80110e361c044ca80e0802b002400a401d800e0044004800b02fe003c039965308aa4b3200dc0091cae0032005c007001200340028011001606b400080230006395c1e880fb070a02cc0a2854f086a0092006c009001e0014008800d018e01f2005c00100060b7c005800100060862005c009001e00040088023000a018c0038171003615d400e932d117a206c013400980020044005802b001207540104009870e0022013c0272e8e08ba013c00702e24b3a010c001019e009c016800b00da001c0d481cd03a200040018011005e011c0448020805b009c00381a70002000c06780110e360f0c0378183001607440e681a9008e0084044802d2ace115c0188ef109fa0e7407f8101007100c622b8001019e0d5427880e507be1cfc2fb805304bd00b60e681d10016000400180cf0022001c215820303821cfc029822504bd008600381a90016069c0dd800d0aea000437080e30042035c03288fb00862c3c6598c2f173a1a0c0cc402780221c6c00081d1039a041c04780d2804b000429380cd0e7d) (q (ReplayFast.packedGroup 3 0x18c0048011000e003c00580032b160034904850f06561c6c07590a724d606da006c00900220004011800b00061104004800f0022001c00a8009001e001c00584e90006110400280632b1600440068de3002614048e882e7028a135c70b962906da11b470540139bc2004c6f1400d8032001c00584e90ade000c00280632b1612a4297800d0036231c3c98f770b490066004800f001613a400184410022007400c91d105ce051426b962908da3acc1b68eba8033002c2728011001213a4001800f0a9206dc00c926b24be1144288401d8ade000c254800b0a5e00340cb85a510de1e4400dc00500c6173200acf9d09ca) (ReplayFast.packedGroup 0 0x2e136c00080cf000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37133 : (runProg 6 (evenMask 217) (s37133,get4 s37133 0) p37133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h62 h64 h78 h79 h91 h95 h96 h102 h106 h109 h111 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s37133 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R (R Z7726 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z891,Z4594,Z891,Z891⟩,⟨Z1790,Z5409,Z1790,Z1790⟩,⟨Z2665,Z6802,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z169 68),Z3783,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R Z4773 u78 78),Z1076,Z1076⟩,⟨Z1985,Z5719,Z1985,Z1985⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7006 u95 95) u111 111),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4015 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1212,Z5066,Z1212,Z1212⟩,⟨Z2189,(R (R Z6026 u64 64) u128 128),Z2189,Z2189⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7259 u95 95),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u79 Z639 79),Z4290,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1420 u32 32),(R Z5251 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,Z6470,Z2418,Z2418⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z7511 u64 64) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z940,Z4652,Z940,Z940⟩,⟨(R u4 Z1825 4),Z5538,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,(R Z4796 u78 78),Z1114,Z1114⟩,⟨Z2026,Z5747,Z2026,Z2026⟩,⟨(R u53 Z2818 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4047 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5114,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6174,Z2225,Z2225⟩,⟨(R u57 Z3001 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4388,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1479,Z5293,Z1479,Z1479⟩,⟨(R Z2477 u64 64),Z6634,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3359,(R Z7569 u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4674,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5577,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2713,Z6888,Z2713,Z2713⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3875,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1130,(R (R Z4845 u78 78) u102 102),Z1130,Z1130⟩,⟨Z2053,Z5838,Z2053,Z2053⟩,⟨Z2859,(R (R (R Z7136 u30 30) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z532 79),Z4172,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1314 u30 30),Z5173,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2268 u42 42),Z6302,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3052,Z7423,Z3052,Z3052⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4420,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),Z5333,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6710 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,(R (R Z7602 u95 95) u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u4 Z152 4)⟩,⟨Z1023,Z4718,Z1023,Z1023⟩,⟨Z1933,(R Z5679 u102 102),Z1933,Z1933⟩,⟨(R u117 Z2737 117),Z6965,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3978 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1177 u95 95),(R Z4884 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2097 57),Z5870,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2911 u128 128),(R (R Z7187 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4234,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1340,Z5201,Z1340,Z1340⟩,⟨Z2287,Z6370,Z2287,Z2287⟩,⟨Z3102,(R (R Z7473 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z833,Z4525,Z833,Z833⟩,⟨Z1712,Z5369,Z1712,Z1712⟩,⟨Z2610,(R (R Z6747 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3475,(R (R Z7677 u64 64) u128 128),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R (R Z7733 u30 30) u95 95),(R u1 Z9 1)⟩,⟨Z899,Z4601,Z899,Z899⟩,⟨Z1799,Z5416,Z1799,Z1799⟩,⟨Z2671,Z6816,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R Z4779 u78 78),Z1088,Z1088⟩,⟨Z1998,Z5724,Z1998,Z1998⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7010,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z384,(R Z4023 u78 78),Z384,Z384⟩,⟨(R u96 Z1217 96),Z5072,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2194,Z6074,Z2194,Z2194⟩,⟨(R u57 Z2950 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4298,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1435,(R Z5257 u102 102),Z1435,Z1435⟩,⟨Z2455,(R (R Z6489 u64 64) u128 128),Z2455,Z2455⟩,⟨Z3317,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u65 Z29 65)⟩,⟨Z956,Z4657,Z956,Z956⟩,⟨(R u4 Z1833 4),Z5554,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2697,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1118,(R Z4817 u78 78),Z1118,Z1118⟩,⟨Z2030,Z5798,Z2030,Z2030⟩,⟨(R u53 Z2822 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z452,Z4126,Z452,Z452⟩,⟨(R u121 Z1268 121),(R Z5134 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2238 u105 105) u111 111),Z6206,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨(R u57 Z3011 57),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4396,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5298,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2493,Z6653,Z2493,Z2493⟩,⟨Z3376,(R Z7579 u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,Z7803,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z4690,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5583,Z1871,Z1871⟩,⟨Z2717,(R Z6914 u111 111),Z2717,Z2717⟩⟩,⟨⟨(R Z302 u15 15),Z3879,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1135,(R Z4852 u78 78),Z1135,Z1135⟩,⟨Z2062,Z5843,Z2062,Z2062⟩,⟨(R Z2883 u64 64),Z7145,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4188,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1319,Z5178,Z1319,Z1319⟩,⟨(R u106 Z2272 106),Z6322,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3075 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4480 u102 102),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5339,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6720,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R (R Z7626 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R (R Z7836 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),(R Z4754 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1942,(R Z5690 u102 102),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z6972 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3984 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1181 u95 95),(R Z4889 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2175 106),Z5966,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2918 57),(R (R Z7214 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4243,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1346 27),Z5207,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R Z6398 u64 64) u128 128),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z7485 u64 64) u128 128),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4533,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5386,Z1735,Z1735⟩,⟨Z2634,Z6781,Z2634,Z2634⟩,⟨Z3491,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,(R (R (R (R Z7740 u30 30) u64 64) u95 95) u128 128),(R u1 Z14 1)⟩,⟨Z911,Z4610,Z911,Z911⟩,⟨Z1808,(R Z5526 u102 102),Z1808,Z1808⟩,⟨Z2677,Z6825,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z182 1),Z3801,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1101 u30 30),(R Z4785 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2004,Z5735,Z2004,Z2004⟩,⟨(R u117 Z2786 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4032 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1222 96),Z5087,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2202,Z6094,Z2202,Z2202⟩,⟨(R u121 Z2974 121),(R (R Z7289 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z657,Z4312,Z657,Z657⟩,⟨(R Z1444 u91 91),Z5265,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2461,(R (R Z6530 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3331,(R (R Z7545 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R (R Z7779 u95 95) u111 111),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),Z4662,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z5566,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,(R Z6871 u111 111),Z2701,Z2701⟩⟩,⟨⟨Z238,Z3859,Z238,Z238⟩,⟨Z1122,(R Z4822 u78 78),Z1122,Z1122⟩,⟨Z2034,Z5804,Z2034,Z2034⟩,⟨(R u117 Z2836 117),Z7099,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z466 u42 42),Z4154,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1280 121),Z5144,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R (R Z6230 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7394 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4403,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u96 Z1528 96),Z5304,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2502 u111 111),(R (R Z6669 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3385,Z7586,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,Z7810,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z4696,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R Z5657 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),Z6934,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3883,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1151,(R Z4858 u78 78),Z1151,Z1151⟩,⟨Z2073,Z5849,Z2073,Z2073⟩,⟨Z2898,(R (R Z7157 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z560 4),Z4199,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1328,Z5183,Z1328,Z1328⟩,⟨Z2276,Z6334,Z2276,Z2276⟩,⟨Z3088,(R Z7451 u30 30),Z3088,Z3088⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4493 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5357 u102 102),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2582,(R Z6728 u111 111),Z2582,Z2582⟩,⟨Z3445,Z7641,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3760,(R (R Z7842 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z4762 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,(R Z5697 u102 102),Z1948,Z1948⟩,⟨(R u117 Z2748 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3994 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1189,(R Z4894 u78 78),Z1189,Z1189⟩,⟨(R u106 Z2180 106),Z5986,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2928 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,Z4258,Z599,Z599⟩,⟨(R u27 Z1363 27),Z5228,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u62 Z2362 62),Z6422,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3211,(R Z7491 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z864,Z4540,Z864,Z864⟩,⟨(R u106 Z1752 106),Z5398,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2646,Z6789,Z2646,Z2646⟩,⟨Z3527,(R Z7692 u30 30),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7751 u30 30) u111 111),(R u65 Z20 65)⟩,⟨Z916,Z4619,Z916,Z916⟩,⟨Z1816,(R Z5531 u102 102),Z1816,Z1816⟩,⟨Z2681,(R (R Z6839 u30 30) u95 95),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z202 65),Z3809,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,(R Z4792 u78 78),Z1105,Z1105⟩,⟨Z2013,Z5742,Z2013,Z2013⟩,⟨(R u53 Z2808 53),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4039 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),Z5109,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2212,(R Z6130 u30 30),Z2212,Z2212⟩,⟨(R u121 Z2981 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z665,(R Z4376 u102 102),Z665,Z665⟩,⟨(R (R Z1470 u30 30) u61 61),Z5281,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2469,(R Z6550 u30 30),Z2469,Z2469⟩,⟨Z3352,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4670,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5571,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,(R Z6878 u111 111),Z2706,Z2706⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨Z1126,(R (R Z4840 u78 78) u102 102),Z1126,Z1126⟩,⟨Z2044,Z5810,Z2044,Z2044⟩,⟨(R u117 Z2846 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z493,Z4166,Z493,Z493⟩,⟨Z1308,Z5161,Z1308,Z1308⟩,⟨Z2261,Z6278,Z2261,Z2261⟩,⟨(R u121 Z3036 121),Z7399,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4410,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u27 Z1564 27),Z5311,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2506 u128 128),Z6682,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3413,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3725,(R (R Z7822 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),Z4706,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5674 u102 102),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2729 53),Z6957,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3907,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1158,(R Z4872 u78 78),Z1158,Z1158⟩,⟨(R Z2079 u102 102),Z5861,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2907 u128 128),(R Z7167 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4226,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1336,Z5191,Z1336,Z1336⟩,⟨(R u106 Z2281 106),Z6350,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3098,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u96 Z804 96),(R Z4510 u102 102),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u1 Z1672 1),(R Z5362 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,(R Z6739 u95 95),Z2605,Z2605⟩,⟨Z3469,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R Z4767 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1979,(R Z5702 u102 102),Z1979,Z1979⟩,⟨(R u53 Z2754 53),(R Z6994 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4002 u78 78) u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R Z4900 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6006,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 Z2934 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z623 u15 15) u45 45),Z4271,(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨Z1394,Z5232,Z1394,Z1394⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6450,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7501,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z879,Z4549,Z879,Z879⟩,⟨Z1782,Z5404,Z1782,Z1782⟩,⟨Z2660,Z6795,Z2660,Z2660⟩,⟨Z3539,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R (R Z7729 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z892,Z4596,Z892,Z892⟩,⟨Z1792,Z5411,Z1792,Z1792⟩,⟨Z2666,Z6806,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z170 68),Z3784,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1077,(R Z4775 u78 78),Z1077,Z1077⟩,⟨Z1986,Z5720,Z1986,Z1986⟩,⟨(R u53 Z2759 53),(R Z7007 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4016 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1213 96),Z5067,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2190,Z6042,Z2190,Z2190⟩,⟨Z2946,(R (R Z7262 u95 95) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z4291,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R u96 Z1431 96),(R Z5253 u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6474,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128),Z7518,(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128),(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z944,Z4653,Z944,Z944⟩,⟨(R u4 Z1827 4),Z5539,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2692,(R Z6850 u95 95),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,(R Z4798 u78 78),Z1115,Z1115⟩,⟨(R Z2027 u111 111),Z5749,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2819 53),(R Z7072 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4048 u78 78),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u57 Z1244 57),(R Z5129 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨(R u57 Z3002 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z677 u30 30),Z4393,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1481,Z5294,Z1481,Z1481⟩,⟨(R Z2478 u64 64),Z6638,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3372,(R Z7575 u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,Z7797,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4678,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z5578,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2714,(R Z6892 u95 95),Z2714,Z2714⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3876,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1131,(R (R Z4846 u78 78) u102 102),Z1131,Z1131⟩,⟨Z2055,Z5839,Z2055,Z2055⟩,⟨Z2878,(R Z7139 u95 95),Z2878,Z2878⟩⟩,⟨⟨(R Z543 u91 91),Z4174,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1315,Z5174,Z1315,Z1315⟩,⟨(R u106 Z2269 106),Z6306,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3072,Z7428,Z3072,Z3072⟩⟩,⟨⟨(R Z780 u15 15),(R Z4470 u102 102),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1644 96),Z5335,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6716,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z7603 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3750,(R (R Z7832 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z4720,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1935,(R Z5687 u102 102),Z1935,Z1935⟩,⟨(R u117 Z2738 117),(R Z6968 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3979 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R Z4885 u78 78),Z1178,Z1178⟩,⟨(R u57 Z2099 57),Z5954,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2914 57),Z7189,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4238,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u27 Z1342 27),Z5203,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2293,Z6377,Z2293,Z2293⟩,⟨(R Z3103 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4526,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,Z5370,Z1718,Z1718⟩,⟨Z2611,(R (R Z6763 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3481,(R (R Z7681 u64 64) u128 128),Z3481,Z3481⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R (R Z7734 u30 30) u95 95),(R u1 Z10 1)⟩,⟨Z903,Z4603,Z903,Z903⟩,⟨Z1802,(R Z5521 u102 102),Z1802,Z1802⟩,⟨Z2672,(R (R Z6817 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z174 68),Z3795,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1097 u30 30),(R Z4780 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2000,Z5732,Z2000,Z2000⟩,⟨(R u53 Z2763 53),(R Z7013 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,(R Z4024 u78 78),Z387,Z387⟩,⟨Z1218,Z5077,Z1218,Z1218⟩,⟨Z2196,Z6077,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7280 u111 111),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z653,Z4302,Z653,Z653⟩,⟨Z1436,Z5259,Z1436,Z1436⟩,⟨Z2456,(R (R Z6490 u64 64) u128 128),Z2456,Z2456⟩,⟨Z3319,(R Z7533 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z4658,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z5555,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z6858,Z2698,Z2698⟩⟩,⟨⟨Z225,Z3837,Z225,Z225⟩,⟨Z1119,(R Z4819 u78 78),Z1119,Z1119⟩,⟨Z2031,Z5799,Z2031,Z2031⟩,⟨(R u117 Z2833 117),Z7082,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z461,Z4134,Z461,Z461⟩,⟨(R u121 Z1270 121),(R Z5135 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2239 u105 105),Z6210,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4398,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1498 u125 125),Z5300,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2495,Z6654,Z2495,Z2495⟩,⟨Z3380,Z7580,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z7805 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z4692,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z5585,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2718,(R (R Z6916 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R Z303 u15 15),Z3880,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1137,(R Z4854 u78 78),Z1137,Z1137⟩,⟨Z2064,Z5844,Z2064,Z2064⟩,⟨(R Z2885 u64 64),(R Z7149 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4190,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1320,Z5179,Z1320,Z1320⟩,⟨Z2273,Z6325,Z2273,Z2273⟩,⟨Z3076,(R Z7447 u30 30),Z3076,Z3076⟩⟩,⟨⟨(R Z784 u32 32),(R Z4485 u102 102),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5352 u102 102),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2560,(R Z6722 u95 95),Z2560,Z2560⟩,⟨Z3430,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3757,(R Z7837 u111 111),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R (R Z4756 u78 78) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1945,(R Z5692 u102 102),Z1945,Z1945⟩,⟨(R u117 Z2744 117),Z6976,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3986 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R Z4890 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2176 106),Z5970,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2920 57),Z7221,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4244,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1347 27),(R Z5223 u102 102),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6406,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R (R Z7487 u64 64) u111 111) u128 128),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4534,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u42 42),Z5387,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,(R Z6783 u30 30),Z2635,Z2635⟩,⟨Z3498,(R (R Z7687 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,(R Z7744 u30 30),(R u1 Z16 1)⟩,⟨Z913,Z4612,Z913,Z913⟩,⟨Z1813,(R Z5527 u102 102),Z1813,Z1813⟩,⟨Z2678,(R (R Z6828 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z186 1),Z3803,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1102 u30 30),(R (R Z4787 u78 78) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2007,Z5737,Z2007,Z2007⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z7028 u111 111),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4036 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1223 96),(R Z5103 u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2204,(R (R Z6098 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z659,(R Z4373 u102 102),Z659,Z659⟩,⟨Z1447,Z5267,Z1447,Z1447⟩,⟨Z2463,(R Z6538 u30 30),Z2463,Z2463⟩,⟨Z3337,(R (R Z7556 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z4663,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),Z5567,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2703,Z6872,Z2703,Z2703⟩⟩,⟨⟨Z243,Z3860,Z243,Z243⟩,⟨Z1123,(R Z4823 u78 78),Z1123,Z1123⟩,⟨Z2035,Z5806,Z2035,Z2035⟩,⟨(R u117 Z2843 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4156,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1282 u91 91),Z5145,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2248,Z6234,Z2248,Z2248⟩,⟨(R u121 Z3026 121),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4404,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1531,Z5306,Z1531,Z1531⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6670 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3386,(R (R Z7587 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3692,(R (R Z7814 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z4697,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5660 u102 102),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2725 53),Z6940,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3884,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1153,(R Z4869 u78 78),Z1153,Z1153⟩,⟨Z2076,Z5851,Z2076,Z2076⟩,⟨Z2901,(R Z7160 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z561 4),Z4200,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1329,Z5184,Z1329,Z1329⟩,⟨Z2278,(R Z6338 u111 111),Z2278,Z2278⟩,⟨Z3092,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z793 79),(R Z4494 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5358 u102 102),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2585,(R (R Z6730 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3446,(R (R Z7642 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,(R (R Z7845 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z4763 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,(R Z5698 u102 102),Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z6990,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3995 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1192,(R Z4895 u78 78),Z1192,Z1192⟩,⟨(R u106 Z2181 106),(R Z5990 u30 30),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7237 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z607,(R Z4266 u102 102),Z607,Z607⟩,⟨(R u27 Z1364 27),Z5229,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2363,Z6425,Z2363,Z2363⟩,⟨Z3231,(R Z7492 u95 95),Z3231,Z3231⟩⟩,⟨⟨Z869,Z4542,Z869,Z869⟩,⟨(R Z1761 u102 102),Z5399,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2648,(R Z6790 u111 111),Z2648,Z2648⟩,⟨Z3531,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z917,Z4620,Z917,Z917⟩,⟨Z1817,Z5533,Z1817,Z1817⟩,⟨Z2683,(R Z6842 u30 30),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1107,(R Z4793 u78 78),Z1107,Z1107⟩,⟨Z2016,Z5743,Z2016,Z2016⟩,⟨(R u53 Z2809 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4040 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,Z5110,Z1231,Z1231⟩,⟨Z2214,Z6154,Z2214,Z2214⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7307,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z667,Z4378,Z667,Z667⟩,⟨(R (R Z1471 u30 30) u61 61),Z5282,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2472,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2472,Z2472⟩,⟨Z3353,(R (R Z7566 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3665,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4671,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z5572,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2707,(R (R Z6880 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z250,Z3868,Z250,Z250⟩,⟨Z1127,(R (R Z4842 u78 78) u102 102),Z1127,Z1127⟩,⟨Z2045,Z5811,Z2045,Z2045⟩,⟨(R u117 Z2847 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u27 Z503 27),Z4168,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R Z1310 u30 30),Z5162,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2264 u42 42),(R (R Z6290 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3037 121),Z7400,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,Z4411,Z758,Z758⟩,⟨(R u27 Z1566 27),(R Z5328 u102 102),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,(R Z7597 u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3726,(R Z7824 u111 111),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),Z4708,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1926,(R Z5675 u102 102),Z1926,Z1926⟩,⟨(R u53 Z2732 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3963,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1161,(R Z4873 u78 78),Z1161,Z1161⟩,⟨(R Z2080 u102 102),Z5863,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2908,(R (R Z7169 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z574 68),Z4228,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1337,Z5194,Z1337,Z1337⟩,⟨(R u106 Z2282 106),Z6354,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3099 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z811,(R Z4511 u102 102),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5364,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6740,Z2607,Z2607⟩,⟨Z3470,(R (R Z7666 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R (R Z7851 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R Z4768 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1981,(R Z5704 u102 102),Z1981,Z1981⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6999 u30 30),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4004 u78 78) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R Z4902 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6014,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 Z2936 121),(R (R Z7248 u30 30) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4272,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u27 Z1398 27),Z5234,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,(R Z6454 u30 30),Z2406,Z2406⟩,⟨(R (R Z3235 u61 61) u64 64),Z7506,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z882,Z4550,Z882,Z882⟩,⟨Z1787,Z5405,Z1787,Z1787⟩,⟨Z2661,Z6798,Z2661,Z2661⟩,⟨Z3540,(R (R Z7711 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u1 Z7 1)⟩,⟨Z895,Z4598,Z895,Z895⟩,⟨Z1796,Z5412,Z1796,Z1796⟩,⟨Z2667,(R Z6809 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z171 68),Z3786,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1079,(R Z4777 u78 78),Z1079,Z1079⟩,⟨Z1988,Z5721,Z1988,Z1988⟩,⟨(R u53 Z2760 53),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4021 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1215,Z5069,Z1215,Z1215⟩,⟨Z2191,Z6054,Z2191,Z2191⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z4293,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u96 Z1432 96),(R Z5254 u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2426 u15 15),Z6478,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128),Z7520,(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128),(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R (R Z7763 u30 30) u111 111),(R u65 Z26 65)⟩,⟨Z947,Z4654,Z947,Z947⟩,⟨(R u4 Z1828 4),Z5541,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,(R Z6852 u95 95),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z4814 u78 78) u102 102),Z1116,Z1116⟩,⟨(R Z2028 u111 111),Z5751,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2820 53),(R Z7073 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,Z4122,Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z5131 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2236 u105 105) u111 111),Z6186,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7358 u30 30),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z678 u30 30),Z4394,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5295,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2480 u64 64),(R Z6642 u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3373,Z7576,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3680,(R Z7800 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4682,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5580,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,Z6899,Z2715,Z2715⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3877,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1132,(R (R Z4848 u78 78) u102 102),Z1132,Z1132⟩,⟨Z2056,Z5840,Z2056,Z2056⟩,⟨(R Z2880 u64 64),(R Z7141 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,Z4178,Z546,Z546⟩,⟨Z1316,Z5175,Z1316,Z1316⟩,⟨(R u106 Z2270 106),(R Z6310 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3073 u64 64),Z7429,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4472 u102 102),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1646 96),Z5336,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6718,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3753,(R Z7834 u111 111),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z4726,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R Z5688 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z6969,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3980 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1179 u95 95),(R Z4886 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2173 106),Z5958,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2916 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4241,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1343 27),Z5204,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u109 Z2330 109),Z6378,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3104 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4528,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5372,Z1724,Z1724⟩,⟨Z2613,(R Z6769 u30 30),Z2613,Z2613⟩,⟨Z3488,(R (R Z7684 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R (R Z7735 u30 30) u95 95),(R u1 Z12 1)⟩,⟨Z905,Z4604,Z905,Z905⟩,⟨Z1803,(R Z5523 u102 102),Z1803,Z1803⟩,⟨Z2673,(R Z6820 u95 95),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z176 1),Z3797,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1098 u30 30),(R Z4781 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2001,Z5733,Z2001,Z2001⟩,⟨(R u117 Z2780 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4026 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1219 96),Z5079,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z7282 u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z654,Z4303,Z654,Z654⟩,⟨(R u96 Z1438 96),Z5261,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2458,(R Z6494 u30 30),Z2458,Z2458⟩,⟨Z3321,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R (R Z7773 u95 95) u111 111),(R u65 Z31 65)⟩,⟨Z966,Z4659,Z966,Z966⟩,⟨(R u4 Z1836 4),Z5556,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,(R (R Z6862 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨Z228,Z3854,Z228,Z228⟩,⟨Z1120,(R Z4820 u78 78),Z1120,Z1120⟩,⟨Z2032,Z5801,Z2032,Z2032⟩,⟨(R u117 Z2834 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4142 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1271 121),(R Z5137 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2241 u105 105) u111 111),Z6214,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R u57 Z3013 57),(R Z7385 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4401,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5302,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2498,(R Z6662 u111 111),Z2498,Z2498⟩,⟨Z3382,Z7582,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3689,Z7806,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z4693,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1887 53),(R Z5654 u102 102),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2721 53),Z6919,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z304,Z3881,Z304,Z304⟩,⟨Z1143,(R Z4855 u78 78),Z1143,Z1143⟩,⟨Z2065,Z5846,Z2065,Z2065⟩,⟨Z2892,Z7150,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z555 4),Z4197,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1325,Z5180,Z1325,Z1325⟩,⟨Z2274,Z6326,Z2274,Z2274⟩,⟨Z3086,(R Z7449 u30 30),Z3086,Z3086⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4486 u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5354 u102 102),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,⟨Z3441,(R (R Z7632 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3758,(R (R Z7839 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1053 117),(R Z4759 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1946,(R Z5693 u102 102),Z1946,Z1946⟩,⟨(R u117 Z2745 117),(R Z6979 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3988 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1185,(R Z4891 u78 78),Z1185,Z1185⟩,⟨(R u106 Z2177 106),Z5974,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2922 57),(R Z7224 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4250,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1349 27),Z5224,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z6410 u30 30),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R Z7488 u64 64) u128 128),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4536,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1738 u42 42),Z5389,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2639,(R Z6784 u95 95),Z2639,Z2639⟩,⟨Z3501,(R (R Z7688 u30 30) u95 95),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z914,Z4617,Z914,Z914⟩,⟨Z1814,(R Z5528 u102 102),Z1814,Z1814⟩,⟨Z2679,Z6833,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z188 1),Z3806,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1103,(R Z4788 u78 78),Z1103,Z1103⟩,⟨Z2009,Z5739,Z2009,Z2009⟩,⟨Z2806,(R (R Z7030 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R Z4037 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5106,Z1224,Z1224⟩,⟨Z2207,Z6110,Z2207,Z2207⟩,⟨(R u121 Z2976 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z661,(R Z4374 u102 102),Z661,Z661⟩,⟨Z1461,Z5278,Z1461,Z1461⟩,⟨Z2465,(R Z6542 u30 30),Z2465,Z2465⟩,⟨Z3341,(R (R Z7560 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7782 u95 95),Z35⟩,⟨Z970,Z4664,Z970,Z970⟩,⟨(R u68 Z1851 68),Z5568,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,(R (R Z6873 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1124,(R Z4825 u78 78),Z1124,Z1124⟩,⟨Z2038,Z5807,Z2038,Z2038⟩,⟨(R u117 Z2844 117),(R Z7109 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u106 Z482 106),Z4162,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1288,Z5147,Z1288,Z1288⟩,⟨Z2249,(R Z6254 u30 30),Z2249,Z2249⟩,⟨(R u121 Z3027 121),(R (R Z7397 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4406,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u96 Z1537 96),Z5307,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6674,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3390,(R (R Z7588 u30 30) u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z4699,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z5662 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z317,Z3885,Z317,Z317⟩,⟨Z1155,(R Z4870 u78 78),Z1155,Z1155⟩,⟨(R Z2077 u102 102),Z5856,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2904,(R (R Z7162 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z563 4),(R Z4206 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1331,Z5186,Z1331,Z1331⟩,⟨(R u106 Z2279 106),Z6342,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3093,(R Z7455 u95 95),Z3093,Z3093⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4498 u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1659,(R Z5359 u102 102),Z1659,Z1659⟩,⟨Z2598,Z6734,Z2598,Z2598⟩,⟨Z3456,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R Z4764 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1950,(R Z5699 u102 102),Z1950,Z1950⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6991 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3996 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z4897 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2182 106),(R Z5994 u95 95),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2930 121),Z7242,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4269,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u27 Z1365 27),Z5230,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u62 Z2364 62),Z6430,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7499,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z871,Z4543,Z871,Z871⟩,⟨Z1765,Z5402,Z1765,Z1765⟩,⟨Z2649,(R (R Z6792 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3534,(R Z7699 u95 95),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7755 u30 30),(R u65 Z22 65)⟩,⟨(R u27 Z928 27),Z4649,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1818,Z5535,Z1818,Z1818⟩,⟨Z2684,(R Z6844 u30 30),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,(R Z4794 u78 78),Z1108,Z1108⟩,⟨(R Z2024 u111 111),Z5744,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2810 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4045 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5111,Z1235,Z1235⟩,⟨Z2223,(R Z6158 u111 111),Z2223,Z2223⟩,⟨Z2999,(R Z7323 u95 95),Z2999,Z2999⟩⟩,⟨⟨Z670,Z4380,Z670,Z670⟩,⟨(R (R Z1472 u30 30) u61 61),Z5284,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2475 u64 64),(R (R (R Z6598 u64 64) u95 95) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3355,Z7567,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,(R (R (R Z7793 u64 64) u95 95) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z4672,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5574,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2709,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z251,Z3873,Z251,Z251⟩,⟨Z1128,(R (R Z4843 u78 78) u102 102),Z1128,Z1128⟩,⟨Z2046,Z5813,Z2046,Z2046⟩,⟨(R u117 Z2848 117),(R Z7133 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4169,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1311 u30 30),Z5164,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2266 u42 42),Z6294,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3039 121),(R (R Z7410 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z771,Z4412,Z771,Z771⟩,⟨Z1568,Z5329,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6702 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,(R Z7598 u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3727,(R (R Z7826 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),Z4710,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1929,(R Z5676 u102 102),Z1929,Z1929⟩,⟨(R u53 Z2735 53),(R Z6961 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z330,Z3971,Z330,Z330⟩,⟨Z1162,(R Z4875 u78 78),Z1162,Z1162⟩,⟨Z2081,Z5865,Z2081,Z2081⟩,⟨(R Z2909 u128 128),(R (R (R Z7171 u64 64) u111 111) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4230,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1338,(R Z5196 u102 102),Z1338,Z1338⟩,⟨(R u106 Z2284 106),Z6358,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3100 u128 128),Z7470,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4518,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5366,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6742,Z2608,Z2608⟩,⟨Z3471,Z7669,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z4770 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1982,(R Z5706 u102 102),Z1982,Z1982⟩,⟨(R u53 Z2756 53),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4008 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1210 96),Z5059,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6018 u111 111),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 Z2938 121),(R Z7251 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4278,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u27 Z1403 27),(R Z5247 u102 102),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,Z6466,Z2407,Z2407⟩,⟨(R Z3237 u61 61),Z7508,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z885,Z4551,Z885,Z885⟩,⟨Z1788,Z5407,Z1788,Z1788⟩,⟨Z2662,Z6800,Z2662,Z2662⟩,⟨Z3545,Z7714,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R (R Z7732 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z897,Z4600,Z897,Z897⟩,⟨Z1797,Z5414,Z1797,Z1797⟩,⟨Z2668,Z6812,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z172 68),Z3787,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1082,(R Z4778 u78 78),Z1082,Z1082⟩,⟨Z1995,Z5722,Z1995,Z1995⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7009,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4022 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1216 96),Z5070,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2193,(R Z6062 u30 30),Z2193,Z2193⟩,⟨(R u57 Z2948 57),(R Z7275 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4294,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1433 96),(R Z5255 u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2454,(R Z6482 u111 111),Z2454,Z2454⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R Z7521 u64 64) u128 128),(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R (R (R Z7765 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z950,Z4656,Z950,Z950⟩,⟨(R u4 Z1831 4),Z5552,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,(R (R Z6853 u95 95) u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z218 65),Z3833,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1117,(R Z4815 u78 78),Z1117,Z1117⟩,⟨(R Z2029 u111 111),Z5796,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2821 53),(R Z7079 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z446,Z4124,Z446,Z446⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5132 u102 102),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2237 u105 105) u111 111),Z6190,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u57 Z3010 57),(R (R Z7359 u30 30) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4395,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5297,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2491,(R (R Z6650 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3375,(R (R Z7577 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z4683,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,Z5581,Z1865,Z1865⟩,⟨Z2716,(R (R Z6900 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1134,(R Z4850 u78 78),Z1134,Z1134⟩,⟨Z2061,Z5842,Z2061,Z2061⟩,⟨(R Z2881 u64 64),(R (R (R Z7144 u64 64) u95 95) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4186,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,Z5177,Z1317,Z1317⟩,⟨(R u106 Z2271 106),(R Z6314 u95 95),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3074 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4478 u102 102),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z5337,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6719,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,(R Z7615 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3754,Z7835,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z4727,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,(R Z5689 u102 102),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3982 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1180 u95 95),(R Z4888 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2174 106),Z5962,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2917 57),Z7202,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4242,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1344 27),Z5205,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z6382,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7483 u111 111),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),Z5385,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,(R (R Z6778 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3489,(R Z7685 u111 111),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R (R (R Z7738 u30 30) u95 95) u111 111),(R u1 Z13 1)⟩,⟨Z908,Z4606,Z908,Z908⟩,⟨Z1805,(R Z5525 u102 102),Z1805,Z1805⟩,⟨Z2675,Z6823,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z180 1),Z3799,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1100 u30 30),(R Z4783 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2002,Z5734,Z2002,Z2002⟩,⟨(R u117 Z2783 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4029 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1221,Z5082,Z1221,Z1221⟩,⟨Z2200,Z6082,Z2200,Z2200⟩,⟨(R u57 Z2955 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z656,Z4310,Z656,Z656⟩,⟨(R u96 Z1439 96),Z5264,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2459,(R Z6498 u95 95),Z2459,Z2459⟩,⟨Z3323,Z7540,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R (R (R Z7775 u64 64) u95 95) u128 128),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),Z4660,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z5558,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,(R (R Z6868 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z237,Z3858,Z237,Z237⟩,⟨Z1121,(R Z4821 u78 78),Z1121,Z1121⟩,⟨Z2033,Z5803,Z2033,Z2033⟩,⟨(R u117 Z2835 117),(R Z7098 u95 95),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4146,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1279 121),Z5141,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z6222 u111 111),Z2242,Z2242⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7387 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4402,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u96 Z1527 96),Z5303,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6666,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3384,(R Z7585 u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z4694,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1893 u45 45),(R Z5656 u102 102),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2722 53),(R Z6923 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3882,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1146,(R Z4856 u78 78),Z1146,Z1146⟩,⟨Z2066,Z5847,Z2066,Z2066⟩,⟨Z2895,(R (R Z7151 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z557 4),Z4198,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1326,Z5182,Z1326,Z1326⟩,⟨Z2275,Z6330,Z2275,Z2275⟩,⟨Z3087,(R (R Z7450 u30 30) u111 111),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z791 79),(R Z4490 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5356 u102 102),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2581,Z6725,Z2581,Z2581⟩,⟨Z3443,Z7639,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z4761 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1947,(R Z5695 u102 102),Z1947,Z1947⟩,⟨(R u117 Z2747 117),Z6980,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3993 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z4893 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2178 106),Z5978,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2927 57),Z7225,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z595,Z4252,Z595,Z595⟩,⟨(R u27 Z1358 27),Z5226,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2348,(R Z6414 u95 95),Z2348,Z2348⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z7490,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨Z859,Z4538,Z859,Z859⟩,⟨(R u106 Z1746 106),Z5397,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2645,Z6787,Z2645,Z2645⟩,⟨Z3506,(R Z7691 u30 30),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R Z7748 u30 30),(R u1 Z18 1)⟩,⟨Z915,Z4618,Z915,Z915⟩,⟨Z1815,(R Z5529 u102 102),Z1815,Z1815⟩,⟨Z2680,(R (R Z6838 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z193 1),Z3808,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1104,(R Z4790 u78 78),Z1104,Z1104⟩,⟨Z2010,Z5740,Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4038 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1226 96),Z5108,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2210,Z6122,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7297 u30 30),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z663,(R Z4375 u102 102),Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),Z5280,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2467,(R Z6546 u30 30),Z2467,Z2467⟩,⟨Z3351,(R (R Z7563 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R (R Z7784 u95 95) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4669,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5569,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,(R (R Z6877 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z248,Z3862,Z248,Z248⟩,⟨Z1125,(R (R Z4838 u78 78) u102 102),Z1125,Z1125⟩,⟨Z2041,Z5808,Z2041,Z2041⟩,⟨(R u117 Z2845 117),Z7112,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4164,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1302,Z5158,Z1302,Z1302⟩,⟨Z2259,Z6270,Z2259,Z2259⟩,⟨(R u121 Z3028 121),Z7398,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4408,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5309,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6678 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3412,(R Z7591 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3719,(R Z7820 u111 111),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),Z4705,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5673 u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2728 53),Z6953,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3886,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1156,(R Z4871 u78 78),Z1156,Z1156⟩,⟨(R Z2078 u102 102),Z5859,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2906 u128 128),(R (R Z7166 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4218,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1335,Z5189,Z1335,Z1335⟩,⟨(R u106 Z2280 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3094,(R Z7457 u95 95),Z3094,Z3094⟩⟩,⟨⟨(R u96 Z803 96),(R Z4502 u102 102),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1663 1),(R Z5360 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6738 u30 30),Z2602,Z2602⟩,⟨Z3458,(R (R Z7657 u95 95) u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R (R Z7848 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z4765 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z5701 u102 102),Z1977,Z1977⟩,⟨Z2753,(R (R Z6992 u30 30) u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4001 u78 78) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1204 u32 32),(R Z4898 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6002,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 Z2932 121),(R Z7245 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z622 u15 15) u45 45),Z4270,(R (R Z622 u15 15) u45 45),(R (R Z622 u15 15) u45 45)⟩,⟨(R u27 Z1367 27),Z5231,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u62 Z2368 62),(R (R Z6446 u64 64) u128 128),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7500 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z877,Z4544,Z877,Z877⟩,⟨Z1770,Z5403,Z1770,Z1770⟩,⟨Z2659,Z6793,Z2659,Z2659⟩,⟨Z3538,(R (R Z7702 u95 95) u111 111),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R Z7756 u30 30) u111 111),(R u65 Z23 65)⟩,⟨(R u27 Z935 27),Z4650,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1822 4),Z5537,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2689,(R Z6846 u30 30),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,(R Z4795 u78 78),Z1113,Z1113⟩,⟨(R Z2025 u111 111),Z5746,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2817 53),(R Z7058 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4046 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5112,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2224,(R (R Z6166 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z3000 57),(R Z7334 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z675 u30 30),Z4386,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1473 u61 61),Z5292,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2476,(R (R Z6626 u64 64) u128 128),Z2476,Z2476⟩,⟨Z3357,(R Z7568 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3672,(R (R (R (R Z7795 u64 64) u95 95) u111 111) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4673,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2710,(R (R Z6883 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R Z275 u78 78),Z3874,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1129,(R (R Z4844 u78 78) u102 102),Z1129,Z1129⟩,⟨Z2052,Z5815,Z2052,Z2052⟩,⟨Z2857,(R Z7135 u30 30),Z2857,Z2857⟩⟩,⟨⟨(R u79 Z526 79),Z4170,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1313 u30 30),Z5172,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2267,Z6298,Z2267,Z2267⟩,⟨(R Z3050 u91 91),(R (R Z7422 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z773,Z4418,Z773,Z773⟩,⟨(R u27 Z1571 27),Z5331,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,(R Z7599 u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3729,(R (R Z7829 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1018,Z4712,Z1018,Z1018⟩,⟨Z1931,(R Z5677 u102 102),Z1931,Z1931⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6962 u95 95),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z334,(R Z3977 u78 78),Z334,Z334⟩,⟨(R Z1176 u95 95),(R Z4883 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2082 u102 102),Z5867,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2910 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4233,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1339,Z5199,Z1339,Z1339⟩,⟨Z2285,(R Z6362 u30 30),Z2285,Z2285⟩,⟨(R Z3101 u128 128),Z7472,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4520,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1706 u105 105),Z5368,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2609,(R Z6745 u111 111),Z2609,Z2609⟩,⟨Z3472,(R (R Z7672 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1070,(R (R Z4772 u78 78) u102 102),Z1070,Z1070⟩,⟨Z1984,Z5718,Z1984,Z1984⟩,⟨(R u53 Z2757 53),(R Z7001 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4013 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,Z5064,Z1211,Z1211⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6022,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 Z2943 121),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z4286,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R u27 Z1404 27),(R Z5249 u102 102),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,Z6469,Z2409,Z2409⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7510,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z887,Z4552,Z887,Z887⟩,⟨Z1789,Z5408,Z1789,Z1789⟩,⟨Z2663,Z6801,Z2663,Z2663⟩,⟨Z3546,(R (R Z7722 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37133 ok37133)
